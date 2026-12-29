#!/usr/bin/env python3
"""用 Lean 验证上游导入闭包，并在空目录中离线编译。"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import graphlib
import heapq
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from prepare import BUILD, LOCK, REPOS, check, read_checked

BUILTIN = {'Init', 'Lean', 'Std'}
EXTERNAL = {'Mathlib', 'YesMetaZFC', 'Batteries', 'Aesop', 'Qq', 'ImportGraph',
            'Plausible', 'ProofWidgets', 'LeanSearchClient'}


def module_file(name, suffix):
    return Path(name.replace('.', '/') + suffix)


def verify(lean, env, repos):
    modules = LOCK['modules']
    sources = ''.join(f"{repos / row['path']}\n" for row in modules.values())
    raw = subprocess.check_output([lean, '--deps-json', '--stdin'], env=env, input=sources, text=True)
    graph = {}
    for name, header in zip(modules, json.loads(raw)['imports'], strict=True):
        if header['errors']:
            raise ValueError(f"{name}: {header['errors']}")
        imports = list(dict.fromkeys(i['module'] for i in header['result']['imports']))
        if imports != modules[name]['imports']:
            raise ValueError(f'{name} 的直接依赖与锁不符')
        for dep in imports:
            if dep not in modules and dep.split('.')[0] not in BUILTIN | EXTERNAL:
                raise ValueError(f'未锁定依赖 {name} → {dep}')
        graph[name] = set(imports) & modules.keys()
    order = list(graphlib.TopologicalSorter(graph).static_order())
    needed = set(LOCK['roots'])
    for name in reversed(order):
        if name in needed:
            needed.update(graph[name])
    if needed != graph.keys():
        raise ValueError(f'锁与入口闭包不符 {sorted(needed ^ graph.keys())}')
    print(f'已核对 {len(graph)} 个模块的导入闭包，{sum(map(len, graph.values()))} 条内部依赖，无环。',
          file=sys.stderr)
    return graph, order


def expose_external(search_path, dest):
    # 不将调用者的路径直接拼入 LEAN_PATH，尤其不能让同名的旧 .olean 兜底。
    dest.mkdir()
    for item in filter(None, search_path.split(os.pathsep)):
        base = Path(item).resolve()
        if not base.is_dir():
            raise ValueError(f'外部库目录不存在：{base}')
        for entry in base.iterdir():
            if entry.name.split('.')[0] in EXTERNAL and not (dest / entry.name).is_symlink():
                (dest / entry.name).symlink_to(entry, target_is_directory=entry.is_dir())


def parallel_build(graph, order, jobs, compile_one):
    # 优先启动后继链较长的模块，缩短末尾的串行等待。
    depth = dict.fromkeys(graph, 0)
    for name in reversed(order):
        if name in graph:
            for dep in graph[name]:
                depth[dep] = max(depth[dep], depth[name] + 1)
    scheduler = graphlib.TopologicalSorter(graph)
    scheduler.prepare()
    ready, active, count = [], {}, 0
    with ThreadPoolExecutor(jobs) as pool:
        while scheduler.is_active():
            for name in scheduler.get_ready():
                heapq.heappush(ready, (-depth[name], name))
            while ready and len(active) < jobs:
                _, name = heapq.heappop(ready)
                active[pool.submit(compile_one, name)] = name
            for task in wait(active, return_when=FIRST_COMPLETED).done:
                task.result()
                scheduler.done(active.pop(task))
                count += 1
                if count % 100 == 0 or count == len(graph):
                    print(f'已复建 {count}/{len(graph)}', file=sys.stderr)


def build(args, lean, env, graph, order):
    out = args.out.resolve()
    if os.pathsep in str(out) or args.out.is_symlink():
        raise ValueError('输出目录不可为符号链接或含路径列表分隔符')
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError('请指定空目录或新目录')
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        work = Path(tmp)
        external = work / 'external'
        expose_external(os.environ['LIBS'], external)
        env['LEAN_PATH'] = os.pathsep.join(map(str, (out, external)))
        required = set(LOCK['proofExternal'])
        for name in graph:
            required.update(LOCK['modules'][name]['imports'])
        for dep in sorted(required):
            if dep.split('.')[0] in EXTERNAL and not (external / module_file(dep, '.olean')).is_file():
                raise ValueError(f'缺少已编译外部依赖 {dep}')

        def compile_one(name):
            row = LOCK['modules'][name]
            rel = Path(row['path'])
            options = LOCK['rootOptions'][str(rel.parents[name.count('.')])]
            src = module_file(name, '.lean')
            dest = out / module_file(name, '.olean')
            (work / src).parent.mkdir(parents=True, exist_ok=True)
            (work / src).write_bytes(read_checked(args.repos / rel, row['sha256']))
            dest.parent.mkdir(parents=True, exist_ok=True)
            cmd = [lean, '-j2', '-M6000', *options, '-o', dest, src]
            proc = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True)
            if proc.returncode or not dest.is_file() or 'declaration uses `sorry`' in proc.stdout:
                raise ValueError(f'编译失败 {name}\n{proc.stdout}')

        parallel_build(graph, order, args.jobs, compile_one)
    (out / 'upstream-modules.txt').write_text(''.join(f'{m}\n' for m in sorted(graph)))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--repos', type=Path, default=REPOS, help='已核对的上游源码目录')
    parser.add_argument('--lean', default='lean', help='Lean 4.33.1 可执行文件')
    parser.add_argument('--check', action='store_true', help='只检查，不编译')
    parser.add_argument('--out', type=Path, default=BUILD / 'upstream', help='输出至空目录或新目录')
    parser.add_argument('--jobs', '-j', type=int, default=4, help='并行 Lean 进程数')
    parser.add_argument('--target', action='append', help='仅选择此模块及其依赖，可重复')
    parser.add_argument('--list', action='store_true', help='将选定的联合重放模块列表输出到标准输出')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs 必须是正整数')
    if not args.check and not os.getenv('LIBS'):
        parser.error('请设置外部库搜索路径 LIBS')
    check(args.repos)
    env = os.environ.copy()
    env.pop('LEAN_PATH', None)
    env.pop('LEAN_SRC_PATH', None)
    # 固定实际二进制，避免在临时目录运行时 elan 重新选择工具链。
    prefix = subprocess.check_output([args.lean, '--print-prefix'], env=env, text=True).strip()
    lean = Path(prefix).resolve() / 'bin' / 'lean'
    version = subprocess.check_output([lean, '--short-version'], env=env, text=True).strip()
    if version != LOCK['lean']:
        raise ValueError(f'需要 Lean 4.33.1，实际为 {version}')
    graph, order = verify(lean, env, args.repos)
    if args.target:
        selected = set(args.target)
        if unknown := selected - graph.keys():
            parser.error(f'未锁定目标：{sorted(unknown)}')
        for name in reversed(order):
            if name in selected:
                selected.update(graph[name])
        graph = {m: deps for m, deps in graph.items() if m in selected}
    if not args.check:
        build(args, lean, env, graph, order)
    if args.list:
        print('\n'.join(sorted(graph)))


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as exc:
        sys.exit(f'build-upstream.py: {exc}')
