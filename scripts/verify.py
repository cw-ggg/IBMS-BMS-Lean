#!/usr/bin/env python3
"""Rebuild Proof, audit all local declarations and replay the joint proof closure from scratch."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import subprocess


PROOF = Path('Proof')
BUILD = Path('.build')
OUT = BUILD / 'proof'
CHECK = BUILD / 'verify'
REPLAY = BUILD / 'repos/ptopin/Replay.lean'
UPSTREAM = BUILD / 'upstream'
STRICT = ['-j2', '-DElab.async=false', '-DwarningAsError=true']

# Theorem names and their defining modules, checked again in the imported kernel environment.
GROUPS = [
    ('R5IBOrderFinal', 'ZeroY.IBMS', 'first_question iRank_eq bRank_eq iDomainWO bDomainWO'),
    ('R5IBOrderIBMS', 'ZeroY.IBMS', 'step_wellFounded rank_le'),
    ('R5IBOrderGenerated', 'ZeroY.IBMS', 'generated_order_rank generated_typein ordinary_typein common_rank_le'),
    ('R5IBRank', 'ZeroY.RankBridge', 'Laws.generated_order_rank Laws.order_rank'),
    ('R5IBRankBoundary', 'ZeroY.RankBridge', 'Laws.typein_eq'),
    ('R5IBRankInstances', 'ZeroY.RankBridge', 'ordinary_order_rank'),
    ('R5IBStrict', 'ZeroY.IBMS.Strict',
     'n2_counterexample n2_not_strict endpoints_as_written closed_domain_eq strict_domain_eq same_rank'),
    ('R5IBStrictDirect', 'ZeroY.IBMS.Strict', 'both_runs'),
    ('R5IBCoreStable', 'ZeroY.IBMS', 'I_prefix'),
    ('R5IBPathBase', 'ZeroY.IBMS.StrictPath', 'greedy_iff_strict'),
    ('R5IBPath', 'ZeroY.IBMS.StrictPath', 'common common_four greedy'),
    ('R5IBGap', 'ZeroY.IBMS.Gap', 'choice unique identity strict_rank strict endpoint'),
    ('R5IBGapMatrix', 'ZeroY.IBMS.Gap', 'native native_endpoint'),
    ('R5IBTreeChoice', 'ZeroY.IBMS.Tree', 'put_I'),
    ('R5IBPricePath', 'ZeroY.IBMS.Price', 'right_path'),
    ('R5IBPriceJoin', 'ZeroY.IBMS.Price', 'join_mono copies_mono'),
    ('R5IBPriceRank', 'ZeroY.IBMS.Price', 'sandwich_matrix'),
    ('R5IBPriceThree', 'ZeroY.IBMS.Price', 'three_bound three_common three_interval'),
    ('R5IBPriceNative', 'ZeroY.IBMS.Price', 'native_interval native_three native_n'),
    ('R5IBPriceRoot', 'ZeroY.IBMS.Price', 'root_compare five_child five_compare'),
    ('R5IBPriceFive', 'ZeroY.IBMS.Price', 'five_common five_bound five_interval native_five'),
    ('R5IBTreeCut', 'ZeroY.IBMS.Tree', 'wide_pair'),
    ('R5IBTree', 'ZeroY.IBMS.Tree', 'copy_wide local_steps'),
    ('R5IBLiftEmbedding', 'ZeroY.IBMS.Lift', 'finite_embedding'),
    ('R5IBLift', 'ZeroY.IBMS.Lift', 'source_path frozen_source'),
    ('R5IBPriceChoice', 'ZeroY.IBMS.Price', 'identity'),
    ('R5IBPriceFour', 'ZeroY.IBMS.Price', 'four_bound four_price four_interval'),
    ('R5IBPriceAlign', 'ZeroY.IBMS.Price', 'aligned rebuild_copies rebuilt_interval'),
    ('R5IBPriceFit', 'ZeroY.IBMS.Price', 'fit_child Fit.one Fit.tag_value'),
    ('R5IBTreeBody', 'ZeroY.IBMS.Tree', 'mark_old wide_body'),
    ('R5IBTreeRebuild', 'ZeroY.IBMS.Tree', 'rebuild_body'),
    ('R5IBFour', 'ZeroY.IBMS.Price',
     'Fit.ready ready_child parallel_front rebuild wide_copy four_closed native_four_k native_four'),
    ('R5IBBranchMap', 'ZeroY.IBMS.Branch', 'embeds_iff of_same Graph.copied_columns'),
    ('R5IBBranchCopy', 'ZeroY.IBMS.Branch', 'Graph.aligned Graph.context Graph.adjust'),
    ('R5IBBranch', 'ZeroY.IBMS.Branch', 'simulate simulate_path ordinary_rank_le ranks native'),
    ('R5IBBranchLift', 'ZeroY.IBMS.Branch',
     'lift_bottom lift_rows lift_parent lift_ancestor lift_outer Embeds.lift lifted_ranks'),
    ('R5IBThreshold', 'ZeroY.IBMS.Threshold', 'below_seed common no_freeze'),
    ('R5IBThreeColumns', 'ZeroY.IBMS.Threshold', 'encoded same_children native'),
    ('R5IBSupport', 'ZeroY.IBMS.Threshold', 'chain_step chain_ordinary chain_two seven_two'),
    ('R5IBSupportPath', 'ZeroY.IBMS.Threshold', 'chain_below descend below_seven below_eight'),
    ('R5IBFreezeBase', 'ZeroY.IBMS.LocalFreeze', 'Site.site memM Site.allowed'),
    ('R5IBFreezeBlock', 'ZeroY.IBMS.LocalFreeze', 'W_root W_step dparent'),
    ('R5IBFreezeRows', 'ZeroY.IBMS.LocalFreeze', 'drow dtop dsite'),
    ('R5IBFreezeSource', 'ZeroY.IBMS.LocalFreeze', 'source_eq verified'),
    ('R5IBFreezeGraph', 'ZeroY.IBMS.LocalFreeze', 'subgraph accepted'),
    ('R5IBFreezeChoice', 'ZeroY.IBMS.LocalFreeze', 'only trial_le choice unique'),
    ('R5IBFreeze', 'ZeroY.IBMS.LocalFreeze', 'identity first_block certificate bound formula'),
    ('R5IBFreezeExample', 'ZeroY.IBMS.LocalFreeze.Example', 'internal_formula empty_formula'),
    ('R5IBAscentParents', 'ZeroY.IBMS.Ascent', 'parents_ext Aligned.shift'),
    ('R5IBAscentCopy', 'ZeroY.IBMS.Ascent', 'Aligned.copy Aligned.edge Aligned.expand'),
    ('R5IBAscentStep', 'ZeroY.IBMS.Ascent', 'site commute align_first bottom'),
    ('R5IBAscent', 'ZeroY.IBMS.Ascent', 'take zero simulate step_up strict path rank_lt'),
    ('R5IBAscentRank', 'ZeroY.IBMS.Ascent', 'active between gap spacing bound reflect rank_iff path_iff'),
    ('R5IBAscentDistance', 'ZeroY.IBMS.Ascent', 'no_site distance rank_cases native strict_iff four'),
    ('R5IBClosed', 'ZeroY.IBMS.Closed', 'C.edge C.top C.graph Graph.closed C.height C.take expand_of_prefix C.expand C.column of_columns C.source C.site C.direct C.descendant C.child'),
    ('R5IBClosedNine', 'ZeroY.IBMS.Closed', 'nine_outside nine_child nine_descendant seven_choice'),
    ('R5IBDeepBase', 'ZeroY.IBMS.Deep', 'Site.one Site.prevOne Site.two Site.site last_not_candidate sibling_diff'),
    ('R5IBDeepExclude', 'ZeroY.IBMS.Deep', 'earlier_bound source_reject no_sibling_freeze'),
    ('R5IBDeepOnly', 'ZeroY.IBMS.Deep', 'high_cases only'),
    ('R5IBDeepSource', 'ZeroY.IBMS.Deep', 'verified'),
    ('R5IBDeepGraph', 'ZeroY.IBMS.Deep', 'accepted'),
    ('R5IBDeepChoice', 'ZeroY.IBMS.Deep', 'choice unique identity certificate bound'),
    ('R5IBDeep', 'ZeroY.IBMS.Deep', 'phase_valid phase_top phase_parent head_parent phase_diff phase_high_parent phase_anchors phase_pair phase_exit'),
    ('R5IBDeepExample', 'ZeroY.IBMS.Deep.Example', 'prior_candidate prior_rejected pair_formula single_formula'),
    ('R5IBThresholdHigh', 'ZeroY.IBMS.Threshold', 'Link.trans ten_two fourth branch_step branch_ordinary tip_ordinary fifth tip_path descendants'),
    ('R5IBThresholdGap', 'ZeroY.IBMS.Threshold', 'fixed_index varying_index interval tip_matrix tip_criterion tip_interval'),
    ('R5IBThresholdCriterion', 'ZeroY.IBMS.Threshold', 'active_uniform active_equal reduction reduction_matrix'),
    ('R5IBThresholdCap', 'ZeroY.IBMS.Threshold', 'triangle_succ triangle_gt cap_values cap_common cap_site cap_height cap_matrix'),
    ('R5IBThresholdNative', 'ZeroY.IBMS.Threshold', 'start_raw right_raw native_test'),
    ('R5IBMoreSeed', 'ZeroY.IBMS.More', 'ordinary_agrees direct_agrees singles again rise seed_end common_end children'),
    ('R5IBMorePath', 'ZeroY.IBMS.More', 'floor forest_floor forest_more witness leaves support'),
    ('R5IBMoreSource', 'ZeroY.IBMS.More', 'w_zero w_large w_head base_four tail_four origin'),
    ('R5IBMoreRank', 'ZeroY.IBMS.More', 'canopy piece_more canopy_many sync one_more padded uniform'),
    ('R5IBMoreNative', 'ZeroY.IBMS.More', 'child_form end_bound interval_end interval_repeat native_end native_repeat native_four_five native_three native_distance'),
    ('R5IBMoreSixPath', 'ZeroY.IBMS.More', 'two_up seed_six common_six crown_five above_three crown_nine'),
    ('R5IBMoreBlocks', 'ZeroY.IBMS.More', 'Put_pre put_join put_at_node crown_shape tip_floor crown_floor Blocks.bases Blocks.sevens Blocks.left_prefix Blocks.duplicate follows.descend at_crown'),
    ('R5IBMoreLift', 'ZeroY.IBMS.More', 'high_base four_at frozen_label block_more block_tag Blocks.block_eq Blocks.four_prefix Blocks.formula'),
    ('R5IBMoreMirror', 'ZeroY.IBMS.More', 'Blocks.grove Blocks.mirror Blocks.bare'),
    ('R5IBMorePlan', 'ZeroY.IBMS.More', 'seven_step Blocks.plan crown_room nine_room start_seven Blocks.cover'),
    ('R5IBMoreLabels', 'ZeroY.IBMS.More', 'Blocks.paid paired_compare'),
    ('R5IBMoreSix', 'ZeroY.IBMS.More', 'six_room compare_six six_bound interval_six native_four_six native_closed'),
    ('R5IBMoreWindow', 'ZeroY.IBMS.More', 'three_not_generated right_interval remaining'),
    ('R5IBNextEnds', 'ZeroY.IBMS.Next', 'up_five seed_high common_high'),
    ('R5IBNextOrigin', 'ZeroY.IBMS.Next', 'site_seven W_add origin_seven'),
    ('R5IBNextRoom', 'ZeroY.IBMS.Next', 'three_up crown_ten crown_many repeat_step repeat_pre repeat_mem pair_room full_room'),
    ('R5IBNextStack', 'ZeroY.IBMS.Next', 'Roots.high bill_floor Roots.next two_phases Roots.source Roots.first prepared prepared_source'),
    ('R5IBNextMirror', 'ZeroY.IBMS.Next', 'canopy_pairs ready_grove ready_mirror ready_bare'),
    ('R5IBNextPlan', 'ZeroY.IBMS.Next', 'ready_plan ready_nine ready_start ready_cover'),
    ('R5IBNextCompare', 'ZeroY.IBMS.Next', 'ready_compare add_pair compare_pairs uniform_pairs'),
    ('R5IBNextInterval', 'ZeroY.IBMS.Next', 'common_first first_child first_cost first_interval native_four_six_five native_first rightFirst_interval remaining_first'),
    ('R5IBNextRows', 'ZeroY.IBMS.Next', 'row_floor wing_floor Rows.bases Rows.sevens Rows.left_prefix Rows.duplicate followsRow.descend followsRow.lower row_at wing_at'),
    ('R5IBNextRowsOrigin', 'ZeroY.IBMS.Next', 'stem_step row_root rows_block row_label row_block_tag Rows.block_eq Rows.four_prefix Rows.formula'),
    ('R5IBNextRowsMirror', 'ZeroY.IBMS.Next', 'many_nine Rows.grove Rows.mirror Rows.bare'),
    ('R5IBNextRowsPlan', 'ZeroY.IBMS.Next', 'row_step Rows.right_sevens spend_nine Rows.plan Rows.cover'),
    ('R5IBNextRowsPay', 'ZeroY.IBMS.Next', 'Rows.paid row_room wing_room pay_leaf'),
    ('R5IBNextRowsCompare', 'ZeroY.IBMS.Next', 'row_compare crown_six wings uniform_rows'),
    ('R5IBNextRowsInterval', 'ZeroY.IBMS.Next', 'common_rows rows_child rows_cost rows_interval native_four_six_seven native_rows rightRows_interval remaining_rows'),
    ('R5IBSevenSupport', 'ZeroY.IBMS.Seven', 'extra support'),
    ('R5IBSevenInside', 'ZeroY.IBMS.Seven', 'first_inside tall floor_one cap_start'),
    ('R5IBSevenCap', 'ZeroY.IBMS.Seven', 'four_up lift_mark bump trunk_in Enclosure.data Enclosure.column Enclosure.stem cap_source ordinary_cap'),
    ('R5IBSevenTranslate', 'ZeroY.IBMS.Seven', 'Hang.len Hang.val Hang.root Hang.parent Hang.small Hang.gate Hang.internal Hang.base_pair Hang.ancestor Hang.one Hang.zero_anc Hang.outer Hang.above Hang.rows'),
    ('R5IBSevenReplay', 'ZeroY.IBMS.Seven', 'last_seven rehang Rehang.sync Rehang.transfer LastSeven.len LastSeven.atCol old_row LastSeven.first Rehang.len Rehang.old_row Rehang.rows Rehang.base Rehang.high Rehang.graph Rehang.bound rehang_bound'),
    ('R5IBSevenTag', 'ZeroY.IBMS.Seven', 'below_tag skip_graph middle_L short_L fixed_cap'),
    ('R5IBSevenBlock', 'ZeroY.IBMS.Seven', 'Inside.width Inside.len Inside.fp Inside.top Inside.old Hang.site Inside.bot Linked.place Hang.edge offset Hang.newParent Hang.firstRow Hang.botRow Hang.copy'),
    ('R5IBSevenInitial', 'ZeroY.IBMS.Seven', 'stemFour stemSeven start_site init_front z_child one_branch fixed_children'),
    ('R5IBSevenChunks', 'ZeroY.IBMS.Seven', 'Chunks.high Chunks.base Hang.w_low chunk_step Chunks.block_eq Chunks.formula'),
    ('R5IBSevenGrove', 'ZeroY.IBMS.Seven', 'nil_pair raise_lo root_parts whole last_forced last_root Raised.opened Raised.init Raised.base Raised.bare_end replant pay_bare'),
    ('R5IBSevenGate', 'ZeroY.IBMS.Seven', 'add_inj add_shift Low.pre Low.more Low.tag Hang.front Hang.drop Hang.pos Hang.snoc Hang.base Hang.trim Hang.tip Hang.last Hang.noHigh Hang.inner Hang.room Hang.external'),
    ('R5IBSevenRoute', 'ZeroY.IBMS.Seven', 'add_join Hang.again Hang.repeat_site Hang.write Hang.step_path Hang.greedy Hang.route Hang.path'),
    ('R5IBSevenPanel', 'ZeroY.IBMS.Seven', 'Hang.relocate Hang.child offsetMap.ext Hang.edge_eq Hang.val_eq Square.bottom Square.size Square.graph Square.fit Hang.square Hang.first'),
    ('R5IBSevenWide', 'ZeroY.IBMS.Seven', 'rebuild_any Hang.wide'),
    ('R5IBSevenLabels', 'ZeroY.IBMS.Seven', 'endings limb_add HasTag.locate tagged_expansion'),
    ('R5IBSevenRenew', 'ZeroY.IBMS.Seven', 'add_repeat tagged_shift Chunks.many Chunks.renew moved_snoc tagged_children'),
    ('R5IBSevenFront', 'ZeroY.IBMS.Seven', 'rebase moved_floor moved_pos front_low Hang.two'),
    ('R5IBSevenPair', 'ZeroY.IBMS.Seven', 'Seats.fill Seats.narrow Seats.leaf'),
    ('R5IBSevenCompare', 'ZeroY.IBMS.Seven', 'visible compare_last compare'),
    ('R5IBSevenInterval', 'ZeroY.IBMS.Seven', 'cost strict interval native_four_seven native endpoint_interval remaining'),
    ('R5IBSevenHeader', 'ZeroY.IBMS.Seven', 'Generic.above Generic.blocks Generic.formula'),
    ('R5IBSevenGeneric', 'ZeroY.IBMS.Seven', 'Generic.Raised.opened Generic.Raised.init Generic.Raised.base Generic.Raised.bare_end Generic.replant Generic.pay_bare Generic.moved_snoc Generic.tagged_children Generic.moved_floor Generic.moved_pos Generic.Seats.fill Generic.Seats.narrow Generic.Seats.leaf Generic.visible Generic.compare_last Generic.compare'),
    ('R5IBSevenIterate', 'ZeroY.IBMS.Seven', 'Generic.start Generic.two_nodes Generic.Header.next Generic.Header.plus Generic.Header.entry Generic.Header.origin'),
    ('R5IBSevenSeries', 'ZeroY.IBMS.Seven', 'Generic.target_eq Generic.paired Generic.fronts Generic.charge'),
    ('R5IBSevenRoom', 'ZeroY.IBMS.Seven', 'Generic.five_up Generic.increase'),
    ('R5IBSevenFirstRow', 'ZeroY.IBMS.Seven', 'Generic.first Generic.first_block Generic.under_ten'),
    ('R5IBSevenSkip', 'ZeroY.IBMS.Seven', 'Generic.insert_before'),
    ('R5IBSevenCapacity', 'ZeroY.IBMS.Seven', 'Generic.extra_high Generic.pairs Generic.first_space Generic.full_space Generic.bank_binds Generic.banks'),
    ('R5IBSevenBanks', 'ZeroY.IBMS.Seven', 'Generic.compare_pairs Generic.uniform_pairs'),
    ('R5IBSevenLimit', 'ZeroY.IBMS.Seven', 'Generic.common_first Generic.first_child Generic.first_cost Generic.first_interval Generic.native_four_seven_five Generic.native_first Generic.rightFirst_interval Generic.remaining_first'),
    ('R5IBSevenPeg', 'ZeroY.IBMS.Seven', 'peg_after Sprig.len Sprig.val Sprig.root Sprig.parent Sprig.small Sprig.past Sprig.gate Sprig.internal Sprig.base_pair Sprig.ancestor Sprig.one Sprig.zero_anc Sprig.outer Sprig.above Sprig.rows'),
    ('R5IBSevenPegCopy', 'ZeroY.IBMS.Seven', 'Sprig.site Sprig.edge Sprig.newParent Sprig.firstRow Sprig.botRow Sprig.copy'),
    ('R5IBSevenPegGate', 'ZeroY.IBMS.Seven', 'Sprig.front Sprig.drop Sprig.pos Sprig.snoc Sprig.base Sprig.trim Sprig.tip Sprig.last Sprig.noHigh Sprig.inner Sprig.room Sprig.external'),
    ('R5IBSevenPegRoute', 'ZeroY.IBMS.Seven', 'Sprig.again Sprig.repeat_site Sprig.write Sprig.step_path Sprig.greedy Sprig.route Sprig.path'),
    ('R5IBSevenPegPanel', 'ZeroY.IBMS.Seven', 'Sprig.relocate Sprig.child Sprig.edge_eq Sprig.val_eq SprigSquare.bottom SprigSquare.size SprigSquare.graph SprigSquare.fit Sprig.square Sprig.first'),
    ('R5IBSevenPegWide', 'ZeroY.IBMS.Seven', 'Sprig.wide Sprig.two'),
    ('R5IBSevenBridge', 'ZeroY.IBMS.Seven', 'Bridge.new Bridge.span Bridge.map Bridge.len Bridge.old_row Bridge.rows Bridge.base Bridge.high Bridge.graph Bridge.bound'),
    ('R5IBSevenShift', 'ZeroY.IBMS.Seven', 'instance_shift bridge_bound'),
    ('R5IBSevenLayers', 'ZeroY.IBMS.Seven', 'Sprig.w_low Layers.row_more Layers.Rows.high Layers.high_after Layers.seven Layers.row_block Layers.left_peg Layers.right_peg Layers.with_low Layers.Rows.header'),
    ('R5IBSevenLayersSource', 'ZeroY.IBMS.Seven', 'Layers.plus Layers.origin Layers.derived'),
    ('R5IBSevenLayersGrove', 'ZeroY.IBMS.Seven', 'Layers.translate Layers.copies Layers.same Layers.cut'),
    ('R5IBSevenLayersFront', 'ZeroY.IBMS.Seven', 'Layers.unpack Layers.paired Layers.ceiling'),
    ('R5IBSevenLayersPay', 'ZeroY.IBMS.Seven', 'Layers.charge'),
    ('R5IBSevenLayersTags', 'ZeroY.IBMS.Seven', 'Layers.strip Layers.inside Layers.Rows.repeat Layers.root_tag Layers.inner_low Layers.tags'),
    ('R5IBSevenLayersLow', 'ZeroY.IBMS.Seven', 'Layers.Seats.fill Layers.Seats.narrow Layers.Seats.leaf Layers.Rows.floor Layers.Rows.opened Layers.visible Layers.low_end'),
    ('R5IBSevenLayersCompare', 'ZeroY.IBMS.Seven', 'Layers.high_end Layers.compare'),
    ('R5IBSevenLayersUniform', 'ZeroY.IBMS.Seven', 'Layers.twelve Layers.room Layers.single Layers.uniform'),
    ('R5IBSevenLayersInterval', 'ZeroY.IBMS.Seven', 'Layers.common_first Layers.first_child Layers.first_cost Layers.first_interval Layers.native_four_seven_eight Layers.native_layers Layers.rightLayers_interval Layers.remaining_layers'),
    ('R5IBSevenDeepBridge', 'ZeroY.IBMS.Seven', 'Deep.Bridge.new Deep.Bridge.span Deep.Bridge.map Deep.Bridge.len Deep.Bridge.old_row Deep.Bridge.rows Deep.Bridge.base Deep.Bridge.high Deep.Bridge.graph Deep.Bridge.bound'),
    ('R5IBSevenDeep', 'ZeroY.IBMS.Seven', 'Deep.Wood.high Deep.Wood.repeat Deep.Focus.base Deep.Focus.close Deep.Focus.put Deep.Focus.repeat Deep.Slope.push Deep.rootLeft Deep.rootRight'),
    ('R5IBSevenDeepBlock', 'ZeroY.IBMS.Seven', 'Deep.low_step Deep.Up.next Deep.Wood.blocks Deep.Wood.first Deep.Wood.header'),
    ('R5IBSevenDeepSource', 'ZeroY.IBMS.Seven', 'Deep.Focus.up Deep.Focus.left Deep.Focus.right Deep.Wood.body Deep.at_shift Deep.origin'),
    ('R5IBSevenDeepTags', 'ZeroY.IBMS.Seven', 'Deep.old Deep.Clean.step Deep.Focus.clean Deep.Clean.locate Deep.strip Deep.inside Deep.top_tag Deep.focus_clear Deep.no_tag Deep.tags'),
    ('R5IBSevenDeepFront', 'ZeroY.IBMS.Seven', 'Deep.translate Deep.bend Deep.rootStem Deep.new_front Deep.raised_site Deep.transport_row'),
    ('R5IBSevenDeepPay', 'ZeroY.IBMS.Seven', 'Deep.low Deep.recover Deep.bound Deep.paid Deep.charge'),
    ('R5IBSevenDeepLow', 'ZeroY.IBMS.Seven', 'Deep.Seats.fill Deep.Seats.narrow Deep.Seats.leaf Deep.open_wood Deep.visible Deep.low_end'),
    ('R5IBSevenDeepCompare', 'ZeroY.IBMS.Seven', 'Deep.root_end Deep.high_end Deep.focus_end Deep.compare'),
    ('R5IBSevenDeepChain', 'ZeroY.IBMS.Seven', 'Deep.climb_last Deep.climb_first Deep.grow'),
    ('R5IBSevenDeepUniform', 'ZeroY.IBMS.Seven', 'Deep.chains Deep.link Deep.single Deep.room Deep.uniform Deep.children'),
    ('R5IBSevenDeepInterval', 'ZeroY.IBMS.Seven', 'Deep.first_cost Deep.first_interval Deep.native_four_eight Deep.native_deep Deep.rightDeep_interval Deep.remaining_deep'),
]
ROOTS = [(m, ns + '.' + n) for m, ns, names in GROUPS for n in names.split()]


def sources():
    files = {}
    manifest = []
    if PROOF.is_symlink() or any(p.is_symlink() for p in PROOF.rglob('*')):
        raise SystemExit('Symbolic links in Proof are not allowed')
    for path in sorted(PROOF.rglob('*.lean'), key=lambda p: p.as_posix()):
        name = '.'.join(path.relative_to(PROOF).with_suffix('').parts)
        if not re.fullmatch(r'[A-Za-z]\w*(?:\.[A-Za-z]\w*)*', name) or name in files:
            raise SystemExit(f'Invalid or duplicate module {path}')
        if path != PROOF / (name.replace('.', '/') + '.lean'):
            raise SystemExit(f'Invalid module path {path}')
        code = path.read_bytes()
        manifest.append(f'{hashlib.sha256(code).hexdigest()}  {path.as_posix()}')
        if re.search(rb'\b(sorry|sorryAx|axiom|unsafe|native_decide|admit)\b', code):
            raise SystemExit(f'Forbidden token in {path}')
        files[name] = path
    if not ROOTS or len({n for _, n in ROOTS}) != len(ROOTS) or any(m not in files for m, _ in ROOTS):
        raise SystemExit('Incomplete proof root inventory')
    data = ('\n'.join(manifest) + '\n').encode()
    if data != Path('PROOF.sha256').read_bytes():
        raise SystemExit('Proof sources differ from PROOF.sha256')
    return files, data


def environment(files, lock):
    if hashlib.sha256(REPLAY.read_bytes()).hexdigest() != lock['replaySHA256']:
        raise SystemExit('Replay.lean differs from upstream lock')
    if (UPSTREAM / 'upstream-modules.txt').read_text().splitlines() != sorted(lock['modules']):
        raise SystemExit('Upstream inventory differs from lock')
    for name in lock['modules']:
        if name in files or not (UPSTREAM / (name.replace('.', '/') + '.olean')).is_file():
            raise SystemExit(f'Conflicting or missing upstream module {name}')
    libs = [Path(p).resolve() for p in os.environ.get('LIBS', '').split(os.pathsep) if p]
    if not libs or not all(p.is_dir() for p in libs):
        raise SystemExit('Set LIBS to the external libraries first')
    if any(os.pathsep in str(base.resolve()) for base in [UPSTREAM, *libs]):
        raise SystemExit('Invalid input directory')
    for base in [UPSTREAM, *libs]:
        for name in files:
            obj = base / (name.replace('.', '/') + '.olean')
            if obj.exists():
                raise SystemExit(f'Stale Proof object in input search path: {obj}')
    for dest in [OUT, CHECK]:
        if dest.is_symlink() or os.pathsep in str(dest.resolve()):
            raise SystemExit(f'Invalid output directory {dest}')
        dest.mkdir(exist_ok=True)
        if any(dest.iterdir()):
            raise SystemExit(f'Use a new or empty directory for {dest}')
    env = os.environ.copy()
    env.pop('LEAN_SRC_PATH', None)
    env['LEAN_PATH'] = os.pathsep.join(str(p.resolve()) for p in [OUT, UPSTREAM, *libs])
    return env


def dependencies(lean, env, files, lock):
    headers = subprocess.check_output([lean, '--deps-json', '--stdin'], env=env, text=True,
                                      input=''.join(f'{p}\n' for p in files.values()))
    graph, direct = {}, set()
    for name, header in zip(files, json.loads(headers)['imports'], strict=True):
        if header['errors']:
            raise SystemExit(f"Invalid imports {name}: {header['errors']}")
        deps = {i['module'] for i in header['result']['imports']}
        direct.update(deps - files.keys() - {'Init', 'Std', 'Lean'})
        graph[name] = sorted(deps & files.keys())
    expected = set(lock['roots']) | set(lock['proofExternal'])
    if direct != expected:
        raise SystemExit(f'Proof imports differ from lock: {sorted(direct ^ expected)}')
    order = list(TopologicalSorter(graph).static_order())
    depth = dict.fromkeys(order, 0)
    for name in reversed(order):
        for dep in graph[name]:
            depth[dep] = max(depth[dep], depth[name] + 1)
    return graph, depth


def run(lean, env, args, log, cwd=None):
    with log.open('w') as stream:
        result = subprocess.run([lean, *STRICT, *args], env=env, cwd=cwd,
                                stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode:
        raise SystemExit(f'Lean failed ({result.returncode}), see {log}\n' + log.read_text()[-3000:])
    return log.read_text().splitlines()


def compile_all(lean, env, files, graph, depth, jobs):
    logs = CHECK / 'compile'
    logs.mkdir()

    def compile_one(name):
        path = files[name]
        obj = OUT / path.relative_to(PROOF).with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        if obj.exists():
            raise SystemExit(f'Unexpected existing compiler output {obj}')
        run(lean, env, ['-R', PROOF, '-o', obj, path], logs / (name + '.log'))
        if not obj.is_file():
            raise SystemExit(f'Missing compiler output {obj}')

    scheduler = TopologicalSorter(graph)
    scheduler.prepare()
    ready, pending, done = [], {}, 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while scheduler.is_active():
            for name in scheduler.get_ready():
                heapq.heappush(ready, (-depth[name], name))
            while ready and len(pending) < jobs:
                _, name = heapq.heappop(ready)
                pending[pool.submit(compile_one, name)] = name
            for future in wait(pending, return_when=FIRST_COMPLETED).done:
                future.result()
                scheduler.done(pending.pop(future))
                done += 1
                if done % 10 == 0 or done == len(files):
                    print(f'Compiled {done}/{len(files)}', flush=True)


def audit(lean, env, modules):
    log = CHECK / 'audit.log'
    script = Path('scripts/Audit.lean.in').read_text()
    script = script.replace('-- MODULE_IMPORTS', '\n'.join('import ' + m for m in modules))
    script = script.replace('-- MODULE_NAMES', ', '.join('`' + m for m in modules))
    script += ''.join(f'\n#check @{n}\n#print axioms {n}\n' for _, n in ROOTS)
    audit_file = CHECK / 'R5IBMSAudit.lean'
    audit_file.write_text(script)
    lines = run(lean, env, [audit_file], log)
    for _, name in ROOTS:
        report = [s for s in lines if s.startswith(f"'{name}' ")]
        if len(report) != 1:
            raise SystemExit(f'Missing or duplicate axiom report for {name}, see {log}')
        prefix = f"'{name}' "
        text = report[0].removeprefix(prefix)
        if text != 'does not depend on any axioms':
            match = re.fullmatch(r'depends on axioms: \[(.+)\]', text)
            if not match or set(match[1].split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}:
                raise SystemExit(f'Unexpected axioms for {name}, see {log}')
        print(report[0])
    summary = next((re.fullmatch(rf'Axiom audit passed for ([1-9]\d*) records, ([1-9]\d*) '
                                 rf'unique declarations across {len(modules)} modules', s)
                    for s in lines if s.startswith('Axiom audit passed')), None)
    if not summary:
        raise SystemExit(f'Incomplete axiom audit, see {log}')
    print(summary[0], flush=True)
    repeated = [s for s in lines if s.startswith('duplicate ')]
    if len(repeated) != int(summary[1]) - int(summary[2]):
        raise SystemExit('Inconsistent duplicate count')
    print(f'Duplicate records checked: {len(repeated)}', flush=True)

    log = CHECK / 'replay.log'
    lines = run(lean, env, ['--run', REPLAY, *modules], log)
    if lines != [f'{len(modules)} modules, {summary[2]} unique declarations, 0 unsafe or partial',
                 'joint kernel replay complete']:
        raise SystemExit(f'Unexpected joint replay result, see {log}')
    print(*lines, sep='\n', flush=True)

    closure = CHECK / 'R5IBMSClosure.lean'
    script = Path('scripts/IBMSClosure.lean.in').read_text()
    entries = ',\n    '.join(f'(`{m}, `{n})' for m, n in ROOTS)
    closure.write_text(script.replace('-- ROOTS', entries))
    log = CHECK / 'closure.log'
    lines = run(lean, env, ['--run', closure.name], log, cwd=CHECK)
    if ([s.split()[:2] for s in lines if s.startswith('root=')] !=
            [['root=' + n, 'module=' + m] for m, n in ROOTS]
            or not any(s.startswith('empty_imports=0 ') for s in lines)
            or not re.fullmatch(r'closure kernel replay complete: types=[1-9]\d* '
                                r'values=[1-9]\d* unsafe_or_partial=0', lines[-1])):
        raise SystemExit(f'Incomplete proof replay, see {log}')
    print(*lines, sep='\n', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-j', '--jobs', type=int, default=1, help='parallel module builds')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('jobs must be positive')
    prefix = subprocess.check_output(['lean', '--print-prefix'], text=True).strip()
    lean = Path(prefix).resolve() / 'bin' / 'lean'
    lock = json.loads(Path('scripts/upstream-lock.json').read_bytes())
    if subprocess.check_output([lean, '--short-version'], text=True).strip() != '4.33.1' or lock['lean'] != '4.33.1':
        parser.error('Lean 4.33.1 required')
    files, manifest = sources()
    env = environment(files, lock)
    print(f'Lean 4.33.1, PROOF.sha256 digest {hashlib.sha256(manifest).hexdigest()}', flush=True)
    graph, depth = dependencies(lean, env, files, lock)
    compile_all(lean, env, files, graph, depth, args.jobs)
    audit(lean, env, sorted(files))
    if sources() != (files, manifest):
        raise SystemExit('Source list changed during verification')
    print(f'Verification complete. Logs and proof graph in {CHECK}')


if __name__ == '__main__':
    main()
