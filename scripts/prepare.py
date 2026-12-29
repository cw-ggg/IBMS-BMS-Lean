#!/usr/bin/env python3
"""离线核对两份已展开的源码，按上游锁提取所需文件。"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / '.build'
REPOS = BUILD / 'repos'
LOCK = json.loads(Path(__file__).with_name('upstream-lock.json').read_bytes())


def read_checked(path, sha256):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != sha256:
        raise ValueError(f'SHA-256 不符 {path}')
    return data


def check(repos, dest=None):
    files = {'ptopin/Replay.lean': LOCK['replaySHA256'],
             'ptopin/lake-manifest.json': LOCK['manifestSHA256']}
    for name, row in LOCK['modules'].items():
        path = Path(row['path'])
        if (not re.fullmatch(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*', name)
                or path.is_absolute() or '..' in path.parts or not path.parts
                or path.parts[0] not in LOCK['snapshots']
                or len(path.parts) <= name.count('.') + 1
                or str(path.parents[name.count('.')]) not in LOCK['rootOptions']
                or path != path.parents[name.count('.')] / (name.replace('.', '/') + '.lean')):
            raise ValueError(f'模块路径不符 {name} {path}')
        files[row['path']] = row['sha256']
    for rel, digest in files.items():
        data = read_checked(repos / rel, digest)
        if rel == 'ptopin/lake-manifest.json':
            revisions = {p['name'].strip('«»'): p['rev'] for p in json.loads(data)['packages']}
            if revisions != LOCK['externalRevisions']:
                raise ValueError('外库清单与锁不符')
        if dest:
            path = dest / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
    print(f"已核对 {len(LOCK['modules'])} 个源码模块、Replay.lean 和外库清单。", file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-only', action='store_true', help='仅核对，不写入')
    source = parser.add_mutually_exclusive_group()
    source.add_argument('--inputs', type=Path, help='含 ptopin/ 与 tb1/ 的离线输入目录')
    source.add_argument('--repos', type=Path, help='已有源码目录，配合 --check-only 使用')
    args = parser.parse_args()
    if args.check_only:
        check(args.repos or args.inputs or REPOS)
        return
    if args.repos:
        parser.error('--repos 只用于 --check-only')
    if REPOS.exists() or REPOS.is_symlink():
        parser.error('.build/repos 已存在，请用 --check-only 核验')
    BUILD.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=BUILD) as temp:
        dest = Path(temp) / 'repos'
        check(args.inputs or BUILD / 'inputs', dest)
        dest.rename(REPOS)


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, KeyError) as exc:
        sys.exit(f'prepare.py: {exc}')
