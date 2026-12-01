#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
n22_endgame_solver.py (v3.2 - Bucketed GAC MDD + 21-Way Symmetric DP_2 x DN_2 Sub-Sharding)
===========================================================================================
Endgame Multi-Level Sub-Sharding + CaDiCaL (python-sat) / Pure-CDCL (OR-Tools) Solver
for Closing All Remaining Shards of D_mono(22) in {33, 34}.

v3.2 Upgrades (100% Backward-Compatible with Existing `n22_shards_checkpoint.jsonl`):
-------------------------------------------------------------------------------------
1. **Bucketed Generalized Arc-Consistent (GAC) MDD Compiler (`encode_pb_equals_bucketed_mdd`)**:
   - Groups identical pseudo-Boolean weights (only <= 34 distinct weights across 216 literals)
     via exact iff sequential unary counters before building the forward-backward MDD.
   - Cuts auxiliary MDD variables by **6.6x** (16,562 -> 2,514 at rem=112) and MDD clauses by
     **3.4x** (79,596 -> 23,675), boosting CaDiCaL unit-propagation speed dramatically while
     preserving 100% forward + backward subset-sum GAC pruning (zero `pindakaas` needed).
2. **2-Line `DP_2 x DN_2` Sub-Sharding with Main-Diagonal Symmetry Folding (`21` vs `36`)**:
   - **Seamless Rescue of Stuck `5/6` Shards**: Any shard that already has 1..5 `DP_2` sub-shards
     proven in `n22_shards_checkpoint.jsonl` keeps all proven `DP_2` sub-shards and splits ONLY
     its remaining unclosed `DP_2` composition(s) 6-way along `DN_2` (`legacy_split` mode),
     breaking 90-minute stragglers across all CPU cores immediately!
   - **21-Way `sym21` Split for Untouched Shards**: Because `sigma_main: (x, y) <-> (y, x)` fixes
     every diagonal shard `D0_i_j` and maps `DP_2` point-for-point onto `DN_2`, untouched shards
     restrict to `idx(comp_DP2) <= idx(comp_DN2)` (only `21` micro-shards instead of `36` — a
     41.7% algebraic reduction; the 15 off-diagonal pairs need zero `lex_leq` clauses!).
3. **Zero Timer-Thread Tracebacks on `Cadical195`**:
   - Replaces unsupported `threading.Timer(..., slv.interrupt)` with native C++ `slv.conf_budget`
     when `--conf-limit > 0`, and runs exact unlimited solving (`--conf-limit 0`) by default so
     zero CPU cycles are ever discarded as `UNKNOWN`.
"""

import argparse
import json
import multiprocessing as mp
import os
import tempfile
import time
from collections import defaultdict
from itertools import combinations
from math import gcd
from ortools.sat.python import cp_model

try:
    from pysat.card import CardEnc, EncType as CardEncType
    from pysat.formula import IDPool
    from pysat.solvers import Solver as PySatSolver
    HAS_PYSAT = True
except Exception:
    HAS_PYSAT = False

N = 22
PTS = [(x, y) for x in range(N) for y in range(N) if (x + y) % 2 == 0]
IDX = {p: i for i, p in enumerate(PTS)}
UPPER_PAIRS_IDX = [(IDX[(x, y)], IDX[(y, x)]) for (x, y) in PTS if x < y]


def build_geometry_and_dual():
    lines_map = {}
    for i in range(len(PTS)):
        x1, y1 = PTS[i]
        for j in range(i + 1, len(PTS)):
            x2, y2 = PTS[j]
            dx, dy = x2 - x1, y2 - y1
            g = gcd(abs(dx), abs(dy))
            dx, dy = dx // g, dy // g
            if dx < 0 or (dx == 0 and dy < 0):
                dx, dy = -dx, -dy
            lines_map.setdefault((dx, dy, dx * y1 - dy * x1), set()).update((i, j))
    all_lines = [sorted(list(s)) for s in lines_map.values() if len(s) >= 3]

    a22 = [63, 48, 35, 24, 15, 8, 3, 0, 0, 0, 0]
    b22 = [0, 0, 0, 22, 40, 54, 67, 80, 92, 100, 104]
    c22 = [117, 115, 109, 99, 85, 72, 60, 44, 24, 0, 0]

    dual_lines = []
    for x in range(N):
        wa = a22[min(x, 21 - x)]
        if wa > 0:
            dual_lines.append((f"V_{x}", wa, [IDX[(x, y)] for y in range(N) if (x, y) in IDX]))
            dual_lines.append((f"H_{x}", wa, [IDX[(y, x)] for y in range(N) if (y, x) in IDX]))
    for s in range(N):
        wb = b22[min(s, 21 - s)]
        if wb > 0:
            dual_lines.append((f"S_{2 * s}", wb, [IDX[p] for p in PTS if p[0] + p[1] == 2 * s]))
    dual_lines.append(("D_0", c22[0], [IDX[(k, k)] for k in range(N)]))
    for v in range(1, 11):
        wc = c22[v]
        if wc > 0:
            dual_lines.append((f"DP_{2 * v}", wc, [IDX[p] for p in PTS if p[0] - p[1] == 2 * v]))
            dual_lines.append((f"DN_{2 * v}", wc, [IDX[p] for p in PTS if p[1] - p[0] == 2 * v]))

    rc = [0] * len(PTS)
    for _, w, idxs in dual_lines:
        for i in idxs:
            rc[i] += w
    rc = [val - 187 for val in rc]
    return all_lines, dual_lines, rc


ALL_LINES, DUAL_LINES, RC = build_geometry_and_dual()
DUAL_DICT = {name: (w, idxs) for name, w, idxs in DUAL_LINES}
DIAG_RC = [RC[IDX[(k, k)]] for k in range(N)]

DP2_CELLS = DUAL_DICT["DP_2"][1]
DN2_CELLS = DUAL_DICT["DN_2"][1]
DP2_SEGS = (DP2_CELLS[:7], DP2_CELLS[7:14], DP2_CELLS[14:])
DN2_SEGS = (DN2_CELLS[:7], DN2_CELLS[7:14], DN2_CELLS[14:])

DP2_COMPOSITIONS = (
    (2, 0, 0),
    (0, 2, 0),
    (0, 0, 2),
    (1, 1, 0),
    (1, 0, 1),
    (0, 1, 1),
)
SYM21_PAIRS = [
    (DP2_COMPOSITIONS[a], DP2_COMPOSITIONS[b])
    for a in range(len(DP2_COMPOSITIONS))
    for b in range(a, len(DP2_COMPOSITIONS))
]


def pick_pysat_solver_name():
    if not HAS_PYSAT:
        return None
    for cand in ("cadical195", "cadical153", "cadical103", "gluecard4", "g4", "m22"):
        try:
            with PySatSolver(name=cand) as _:
                return cand
        except Exception:
            continue
    return None


PYSAT_SOLVER_NAME = pick_pysat_solver_name()


def verify_witness_34(pts):
    if len(pts) != 34 or len(pts) != len(set(pts)):
        return False, f"Invalid length/duplicates: {len(pts)}"
    for x, y in pts:
        if not (0 <= x < N and 0 <= y < N and (x + y) % 2 == 0):
            return False, f"Invalid cell {(x, y)}"
    for i in range(34):
        x1, y1 = pts[i]
        for j in range(i + 1, 34):
            x2, y2 = pts[j]
            for k in range(j + 1, 34):
                x3, y3 = pts[k]
                if (x2 - x1) * (y3 - y1) == (y2 - y1) * (x3 - x1):
                    return False, f"Collinear triple: {pts[i]}, {pts[j]}, {pts[k]}"
    return True, "VALID_ALL_SLOPES"


def enumerate_121_shards(order="high-cost"):
    shards = []
    for i in range(N):
        for j in range(i + 1, N):
            if i + j <= 21:
                cost = DIAG_RC[i] + DIAG_RC[j]
                shards.append({
                    "shard_id": f"D0_{i:02d}_{j:02d}",
                    "i": i,
                    "j": j,
                    "diag_cost": cost,
                    "rem_budget": 112 - cost,
                    "central_sym_pair": (i + j == 21),
                })
    if order == "sweet-spot":
        shards.sort(key=lambda d: (d["diag_cost"], d["i"], d["j"]))
    else:
        shards.sort(key=lambda d: (-d["diag_cost"], d["i"], d["j"]))
    return shards


# ---------------- Self-Contained Bucketed GAC PB Equality MDD Compiler ----------------
def build_bucket_exact_indicators(clauses, alloc_var, b_lits, mc):
    """
    Given bucket literals `b_lits` (len >= 1) sharing weight `w` and max allowed count `mc`
    (1 <= mc <= len(b_lits)), enforces `sum(b_lits) <= mc` via an iff unary sequential counter
    and returns `eq[0..mc]` where literal `eq[c]` is True iff `sum(b_lits) == c`.
    """
    nb = len(b_lits)
    if nb == 1:
        return [-b_lits[0], b_lits[0]]

    prev_ge = {1: b_lits[0]}
    for r in range(1, nb):
        x = b_lits[r]
        if r >= mc:
            clauses.append([-prev_ge[mc], -x])
        top = min(r + 1, mc)
        cur_ge = {}
        for c in range(1, top + 1):
            g = alloc_var()
            if c == 1:
                p1 = prev_ge[1]
                clauses.append([-p1, g])
                clauses.append([-x, g])
                clauses.append([-g, p1, x])
            elif c == r + 1:
                pm1 = prev_ge[c - 1]
                clauses.append([-g, pm1])
                clauses.append([-g, x])
                clauses.append([-pm1, -x, g])
            else:
                pc = prev_ge[c]
                pm1 = prev_ge[c - 1]
                clauses.append([-pc, g])
                clauses.append([-pm1, -x, g])
                clauses.append([-g, pm1])
                clauses.append([-g, pc, x])
            cur_ge[c] = g
        for c in range(1, top):
            clauses.append([-cur_ge[c + 1], cur_ge[c]])
        prev_ge = cur_ge

    if mc == 1:
        return [-prev_ge[1], prev_ge[1]]

    eq = [0] * (mc + 1)
    eq[0] = -prev_ge[1]
    eq[mc] = prev_ge[mc]
    for c in range(1, mc):
        e = alloc_var()
        uc, ucp1 = prev_ge[c], prev_ge[c + 1]
        clauses.append([-e, uc])
        clauses.append([-e, -ucp1])
        clauses.append([-uc, ucp1, e])
        eq[c] = e
    return eq


def encode_pb_equals_bucketed_mdd(clauses, alloc_var, lits, weights, bound):
    """
    Compile exact pseudo-Boolean equality `sum(weights[k] * lits[k]) == bound` into compact
    generalized arc-consistent CNF by bucketing equal weights first (6.6x fewer MDD variables
    and 3.4x fewer clauses than flat layer-per-literal MDD, zero `pindakaas` dependency).
    """
    if bound < 0:
        clauses.append([])
        return
    if bound == 0:
        for lit, w in zip(lits, weights):
            if w > 0:
                clauses.append([-lit])
        return

    buckets = defaultdict(list)
    for lit, w in zip(lits, weights):
        if w > bound:
            clauses.append([-lit])
        elif w > 0:
            buckets[w].append(lit)

    if not buckets:
        clauses.append([])
        return

    w_sorted = sorted(buckets.keys(), reverse=True)
    m = len(w_sorted)
    max_cs = [min(len(buckets[w]), bound // w) for w in w_sorted]

    reach = [set() for _ in range(m + 1)]
    reach[0].add(0)
    for k, (w, mc) in enumerate(zip(w_sorted, max_cs)):
        nxt = reach[k + 1]
        for s in reach[k]:
            for c in range(mc + 1):
                if s + c * w <= bound:
                    nxt.add(s + c * w)

    if bound not in reach[m]:
        clauses.append([])
        return

    valid = [set() for _ in range(m + 1)]
    valid[m].add(bound)
    for k in range(m - 1, -1, -1):
        w, mc = w_sorted[k], max_cs[k]
        vk1 = valid[k + 1]
        vk = valid[k]
        for s in reach[k]:
            if any((s + c * w) in vk1 for c in range(mc + 1)):
                vk.add(s)

    if 0 not in valid[0]:
        clauses.append([])
        return

    eq_by_layer = [
        build_bucket_exact_indicators(clauses, alloc_var, buckets[w], mc)
        for w, mc in zip(w_sorted, max_cs)
    ]

    st_var = {}
    for k in range(m + 1):
        for s in sorted(valid[k]):
            st_var[(k, s)] = alloc_var()

    clauses.append([st_var[(0, 0)]])
    clauses.append([st_var[(m, bound)]])

    for k, (w, mc) in enumerate(zip(w_sorted, max_cs)):
        eq = eq_by_layer[k]
        vk = valid[k]
        vk1 = valid[k + 1]
        for s in vk:
            sv = st_var[(k, s)]
            for c in range(mc + 1):
                if (s + c * w) in vk1:
                    clauses.append([-sv, -eq[c], st_var[(k + 1, s + c * w)]])
                else:
                    clauses.append([-sv, -eq[c]])
        for t in vk1:
            tv = st_var[(k + 1, t)]
            supp = [c for c in range(mc + 1) if (t - c * w) in valid[k]]
            if len(supp) == 1:
                c0 = supp[0]
                clauses.append([-tv, eq[c0]])
                clauses.append([-tv, st_var[(k, t - c0 * w)]])
            else:
                clauses.append([-tv] + [st_var[(k, t - c * w)] for c in supp])
                clauses.append([-tv] + [eq[c] for c in supp])
                for c in supp:
                    clauses.append([-tv, -eq[c], st_var[(k, t - c * w)]])


# ---------------- CP-SAT Pure-CDCL Backend ----------------
def add_lex_leq_cpsat(model, x_vars, y_vars, prefix, strict=False):
    pairs = [(a, b) for a, b in zip(x_vars, y_vars) if a is not b]
    if not pairs:
        if strict:
            model.Add(0 == 1)
        return
    m = len(pairs)
    same = []
    for k, (xk, yk) in enumerate(pairs):
        sk = model.NewBoolVar(f"{prefix}_s_{k}")
        model.Add(xk == yk).OnlyEnforceIf(sk)
        model.Add(xk != yk).OnlyEnforceIf(sk.Not())
        same.append(sk)
    model.Add(pairs[0][0] <= pairs[0][1])
    prev_eq = same[0]
    for k in range(1, m):
        xk, yk = pairs[k]
        model.Add(xk <= yk).OnlyEnforceIf(prev_eq)
        if k + 1 < m or strict:
            eq_next = model.NewBoolVar(f"{prefix}_e_{k}")
            model.AddBoolOr([prev_eq.Not(), same[k].Not(), eq_next])
            model.AddImplication(eq_next, prev_eq)
            model.AddImplication(eq_next, same[k])
            prev_eq = eq_next
    if strict:
        model.Add(prev_eq == 0)


def solve_unit_cpsat(shard, dp2_comp, dn2_comp, mode, workers, max_time, forced_zero_names):
    i, j = shard["i"], shard["j"]
    rem = shard["rem_budget"]
    model = cp_model.CpModel()
    z = [model.NewBoolVar(f"z_{u}") for u in range(len(PTS))]
    model.Add(sum(z) == 34)
    for idxs in ALL_LINES:
        model.Add(sum(z[u] for u in idxs) <= 2)

    for k in range(N):
        model.Add(z[IDX[(k, k)]] == (1 if k in (i, j) else 0))

    if dp2_comp is not None:
        for seg, cnt in zip(DP2_SEGS, dp2_comp):
            if cnt == 0:
                for u in seg:
                    model.Add(z[u] == 0)
            else:
                model.Add(sum(z[u] for u in seg) == cnt)

    if dn2_comp is not None:
        for seg, cnt in zip(DN2_SEGS, dn2_comp):
            if cnt == 0:
                for u in seg:
                    model.Add(z[u] == 0)
            else:
                model.Add(sum(z[u] for u in seg) == cnt)

    for u, (px, py) in enumerate(PTS):
        if px != py and RC[u] > rem:
            model.Add(z[u] == 0)

    slack_terms = []
    for name, w, idxs in DUAL_LINES:
        if name in forced_zero_names or w > rem:
            model.Add(sum(z[u] for u in idxs) == 2)
        else:
            s = model.NewIntVar(0, min(2, rem // w), f"s_{name}")
            model.Add(sum(z[u] for u in idxs) + s == 2)
            slack_terms.append(w * s)

    rc_terms = [RC[u] * z[u] for u in range(len(PTS)) if PTS[u][0] != PTS[u][1] and 0 < RC[u] <= rem]
    model.Add(sum(rc_terms) + sum(slack_terms) == rem)

    # In `sym21` mode with dp2_comp != dn2_comp, main-diagonal symmetry is ALREADY strictly broken!
    need_main_lex = not (mode == "sym21" and dp2_comp != dn2_comp)
    if need_main_lex:
        add_lex_leq_cpsat(
            model,
            [z[u1] for u1, _ in UPPER_PAIRS_IDX],
            [z[u2] for _, u2 in UPPER_PAIRS_IDX],
            "main",
            strict=True,
        )
    if shard["central_sym_pair"] and dp2_comp is None and dn2_comp is None:
        add_lex_leq_cpsat(model, z, [z[IDX[(21 - x, 21 - y)]] for (x, y) in PTS], "r180", strict=True)
        add_lex_leq_cpsat(model, z, [z[IDX[(21 - y, 21 - x)]] for (x, y) in PTS], "anti", strict=True)

    slv = cp_model.CpSolver()
    slv.parameters.num_search_workers = max(1, workers)
    if max_time > 0:
        slv.parameters.max_time_in_seconds = max_time
    slv.parameters.linearization_level = 0
    slv.parameters.cp_model_probing_level = 0
    t0 = time.time()
    st = slv.Solve(model)
    dt = time.time() - t0
    st_name = slv.StatusName(st)
    witness = None
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        witness = [PTS[u] for u in range(len(PTS)) if slv.Value(z[u]) == 1]
    return st_name, dt, slv.NumConflicts(), witness


# ---------------- Pure CNF + CaDiCaL (python-sat) Backend ----------------
def add_lex_leq_cnf(clauses, alloc_var, x_lits, y_lits, strict=False):
    pairs = [(a, b) for a, b in zip(x_lits, y_lits) if a != b]
    if not pairs:
        if strict:
            clauses.append([])
        return
    m = len(pairs)
    same = []
    for xk, yk in pairs:
        sk = alloc_var()
        clauses.append([-sk, -xk, yk])
        clauses.append([-sk, xk, -yk])
        clauses.append([xk, yk, sk])
        clauses.append([-xk, -yk, sk])
        same.append(sk)

    clauses.append([-pairs[0][0], pairs[0][1]])
    prev_eq = same[0]
    for k in range(1, m):
        xk, yk = pairs[k]
        clauses.append([-prev_eq, -xk, yk])
        if k + 1 < m or strict:
            eq_next = alloc_var()
            clauses.append([-prev_eq, -same[k], eq_next])
            clauses.append([-eq_next, prev_eq])
            clauses.append([-eq_next, same[k]])
            prev_eq = eq_next
    if strict:
        clauses.append([-prev_eq])


def solve_unit_cadical(shard, dp2_comp, dn2_comp, mode, conf_limit, forced_zero_names):
    """Compact Bucketed-MDD CNF encoding solved via C++ CaDiCaL (zero `pindakaas` / zero timer threads)."""
    i, j = shard["i"], shard["j"]
    rem = shard["rem_budget"]
    vpool = IDPool()
    z_lit = [vpool.id(f"z_{u}") for u in range(len(PTS))]
    clauses = []

    for idxs in ALL_LINES:
        lits = [z_lit[u] for u in idxs]
        if len(lits) <= 5:
            for a, b, c in combinations(lits, 3):
                clauses.append([-a, -b, -c])
        else:
            cnf_c = CardEnc.atmost(lits=lits, bound=2, vpool=vpool, encoding=CardEncType.seqcounter)
            clauses.extend(cnf_c.clauses)

    cnf_tot = CardEnc.equals(lits=z_lit, bound=34, vpool=vpool, encoding=CardEncType.totalizer)
    clauses.extend(cnf_tot.clauses)

    for k in range(N):
        u_diag = IDX[(k, k)]
        clauses.append([z_lit[u_diag]] if k in (i, j) else [-z_lit[u_diag]])

    if dp2_comp is not None:
        for seg, cnt in zip(DP2_SEGS, dp2_comp):
            seg_lits = [z_lit[u] for u in seg]
            if cnt == 0:
                for lit in seg_lits:
                    clauses.append([-lit])
            else:
                ce = CardEnc.equals(lits=seg_lits, bound=cnt, vpool=vpool, encoding=CardEncType.seqcounter)
                clauses.extend(ce.clauses)

    if dn2_comp is not None:
        for seg, cnt in zip(DN2_SEGS, dn2_comp):
            seg_lits = [z_lit[u] for u in seg]
            if cnt == 0:
                for lit in seg_lits:
                    clauses.append([-lit])
            else:
                ce = CardEnc.equals(lits=seg_lits, bound=cnt, vpool=vpool, encoding=CardEncType.seqcounter)
                clauses.extend(ce.clauses)

    for u, (px, py) in enumerate(PTS):
        if px != py and RC[u] > rem:
            clauses.append([-z_lit[u]])

    pb_lits = []
    pb_weights = []
    for u, (px, py) in enumerate(PTS):
        if px != py and 0 < RC[u] <= rem:
            pb_lits.append(z_lit[u])
            pb_weights.append(RC[u])

    for name, w, idxs in DUAL_LINES:
        line_lits = [z_lit[u] for u in idxs]
        if name in forced_zero_names or w > rem:
            ce = CardEnc.equals(lits=line_lits, bound=2, vpool=vpool, encoding=CardEncType.seqcounter)
            clauses.extend(ce.clauses)
        else:
            max_s = min(2, rem // w)
            if max_s == 1:
                s1 = vpool.id()
                ce = CardEnc.equals(lits=line_lits + [s1], bound=2, vpool=vpool, encoding=CardEncType.seqcounter)
                clauses.extend(ce.clauses)
                pb_lits.append(s1)
                pb_weights.append(w)
            else:
                s1 = vpool.id()
                s2 = vpool.id()
                clauses.append([-s2, s1])
                ce = CardEnc.equals(lits=line_lits + [s1, s2], bound=2, vpool=vpool, encoding=CardEncType.seqcounter)
                clauses.extend(ce.clauses)
                pb_lits.extend([s1, s2])
                pb_weights.extend([w, w])

    encode_pb_equals_bucketed_mdd(clauses, vpool.id, pb_lits, pb_weights, rem)

    need_main_lex = not (mode == "sym21" and dp2_comp != dn2_comp)
    if need_main_lex:
        add_lex_leq_cnf(
            clauses,
            vpool.id,
            [z_lit[u1] for u1, _ in UPPER_PAIRS_IDX],
            [z_lit[u2] for _, u2 in UPPER_PAIRS_IDX],
            strict=True,
        )
    if shard["central_sym_pair"] and dp2_comp is None and dn2_comp is None:
        add_lex_leq_cnf(clauses, vpool.id, z_lit, [z_lit[IDX[(21 - x, 21 - y)]] for (x, y) in PTS], strict=True)
        add_lex_leq_cnf(clauses, vpool.id, z_lit, [z_lit[IDX[(21 - y, 21 - x)]] for (x, y) in PTS], strict=True)

    t0 = time.time()
    with PySatSolver(name=PYSAT_SOLVER_NAME, bootstrap_with=clauses) as slv:
        if conf_limit > 0:
            slv.conf_budget(int(conf_limit))
            sat = slv.solve_limited()
        else:
            sat = slv.solve()
        dt = time.time() - t0
        stats = slv.accum_stats() or {}
        conflicts = stats.get("conflicts", 0)
        if sat is False:
            return "INFEASIBLE", dt, conflicts, None
        elif sat is True:
            model_set = set(slv.get_model())
            witness = [PTS[u] for u in range(len(PTS)) if z_lit[u] in model_set]
            return "FEASIBLE", dt, conflicts, witness
        else:
            return "UNKNOWN", dt, conflicts, None


def format_unit_id(sid, dp2_comp, dn2_comp):
    if dp2_comp is None:
        return sid
    s1 = f"{dp2_comp[0]}{dp2_comp[1]}{dp2_comp[2]}"
    if dn2_comp is None:
        return f"{sid}__DP2_{s1}"
    s2 = f"{dn2_comp[0]}{dn2_comp[1]}{dn2_comp[2]}"
    return f"{sid}__{s1}x{s2}"


def worker_entry(task):
    shard, dp2_comp, dn2_comp, mode, engine, workers, max_time, conf_limit, forced_zero = task
    unit_id = format_unit_id(shard["shard_id"], dp2_comp, dn2_comp)
    use_cadical = (engine == "cadical") or (engine == "auto" and PYSAT_SOLVER_NAME is not None)
    used_engine = f"pysat:{PYSAT_SOLVER_NAME}" if use_cadical else "ortools:cdcl"

    if use_cadical:
        st_name, dt, conflicts, witness = solve_unit_cadical(
            shard, dp2_comp, dn2_comp, mode, conf_limit, forced_zero
        )
    else:
        st_name, dt, conflicts, witness = solve_unit_cpsat(
            shard, dp2_comp, dn2_comp, mode, workers, max_time, forced_zero
        )

    if witness is not None:
        ok, msg = verify_witness_34(witness)
        if not ok:
            raise RuntimeError(f"Invalid witness in {unit_id}: {msg}")

    return {
        "unit_id": unit_id,
        "shard_id": shard["shard_id"],
        "dp2_comp": list(dp2_comp) if dp2_comp is not None else None,
        "dn2_comp": list(dn2_comp) if dn2_comp is not None else None,
        "mode": mode,
        "rem_budget": shard["rem_budget"],
        "engine": used_engine,
        "status": st_name,
        "elapsed_sec": round(dt, 3),
        "conflicts": conflicts,
        "witness": witness,
    }


def load_checkpoint_state(ckpt_path):
    """
    Seamlessly loads Stage-1/2 whole shards, v3.1 6-way `DP_2` sub-shards,
    v3.2 `legacy_split` (`DP_2 x DN_2` rescue of partial 6-way shards),
    and v3.2 `sym21` (`21`-way symmetric `DP_2 x DN_2` micro-shards).
    """
    proven_shards = set()
    legacy_started = set()
    proven_dp2 = defaultdict(set)            # sid -> set of proven c_dp (6 -> proven shard)
    proven_legacy_dn2 = defaultdict(set)     # (sid, c_dp) -> set of proven c_dn (6 -> proven c_dp)
    proven_sym21 = defaultdict(set)          # sid -> set of proven (c_dp, c_dn) with a <= b (21 -> proven shard)
    total_conflicts = 0
    total_cpu_sec = 0.0

    if os.path.exists(ckpt_path):
        with open(ckpt_path, "r", encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                rec = json.loads(line)
                total_conflicts += int(rec.get("conflicts", 0))
                total_cpu_sec += float(rec.get("elapsed_sec", 0.0))
                st = rec.get("status")
                sid = rec.get("shard_id")
                dp2 = rec.get("dp2_comp")
                dn2 = rec.get("dn2_comp")
                mode = rec.get("mode")

                if st in ("INFEASIBLE", "OPTIMAL", "FEASIBLE"):
                    if dp2 is None:
                        proven_shards.add(sid)
                    elif dn2 is None:
                        legacy_started.add(sid)
                        proven_dp2[sid].add(tuple(dp2))
                        if len(proven_dp2[sid]) == 6:
                            proven_shards.add(sid)
                    elif mode == "legacy_split":
                        legacy_started.add(sid)
                        key = (sid, tuple(dp2))
                        proven_legacy_dn2[key].add(tuple(dn2))
                        if len(proven_legacy_dn2[key]) == 6:
                            proven_dp2[sid].add(tuple(dp2))
                            if len(proven_dp2[sid]) == 6:
                                proven_shards.add(sid)
                    elif mode == "sym21":
                        proven_sym21[sid].add((tuple(dp2), tuple(dn2)))
                        if len(proven_sym21[sid]) == 21:
                            proven_shards.add(sid)

    return {
        "proven_shards": proven_shards,
        "legacy_started": legacy_started,
        "proven_dp2": proven_dp2,
        "proven_legacy_dn2": proven_legacy_dn2,
        "proven_sym21": proven_sym21,
        "total_conflicts": total_conflicts,
        "total_cpu_sec": total_cpu_sec,
    }


def print_status(ckpt_path):
    shards = enumerate_121_shards()
    st = load_checkpoint_state(ckpt_path)
    proven_shards = st["proven_shards"]
    proven_dp2 = st["proven_dp2"]
    proven_legacy_dn2 = st["proven_legacy_dn2"]
    proven_sym21 = st["proven_sym21"]

    partial_legacy = {}
    for sid in st["legacy_started"]:
        if sid not in proven_shards:
            done_dp2 = len(proven_dp2[sid])
            sub_dn2 = sum(
                len(proven_legacy_dn2[(sid, c)])
                for c in DP2_COMPOSITIONS
                if c not in proven_dp2[sid]
            )
            partial_legacy[sid] = f"{done_dp2}/6" + (f"+{sub_dn2}dn2" if sub_dn2 else "")

    partial_sym21 = {
        sid: f"{len(pairs)}/21"
        for sid, pairs in proven_sym21.items()
        if sid not in proven_shards and len(pairs) > 0
    }

    print(f"=== Checkpoint Status: {ckpt_path} ===")
    print(f"Active SAT Engine (`auto`): {f'pysat ({PYSAT_SOLVER_NAME}, Bucketed-MDD v3.2)' if PYSAT_SOLVER_NAME else 'ortools pure-CDCL'}")
    print(f"Fully Proven INFEASIBLE Shards : {len(proven_shards)} / 121")
    print(f"Partial 6-Way Shards (rescuing): {len(partial_legacy)} ({partial_legacy if len(partial_legacy) <= 8 else '...'})")
    print(f"Partial 21-Way Shards (sym21)  : {len(partial_sym21)} ({partial_sym21 if len(partial_sym21) <= 8 else '...'})")
    print(f"Remaining Unclosed Shards      : {121 - len(proven_shards)}")
    print(f"Cumulative Logged Conflicts    : {st['total_conflicts']:,}")
    print(f"Cumulative Solver CPU Time     : {st['total_cpu_sec'] / 3600.0:.2f} core-hours ({st['total_cpu_sec']:.1f}s)")
    rem_bands = defaultdict(int)
    for s in shards:
        if s["shard_id"] not in proven_shards:
            band = f"rem {(s['rem_budget']//20)*20:3d}..{(s['rem_budget']//20)*20+19:3d}"
            rem_bands[band] += 1
    for b_k in sorted(rem_bands):
        print(f"  Pending in {b_k}: {rem_bands[b_k]} shards")


def run_self_test():
    print(f"[Self-Test] Detected python-sat solver: {PYSAT_SOLVER_NAME or 'Not installed (using ortools pure-CDCL)'}")

    # 1. Exhaustive 2,048-case repeated-weight truth-table test of `encode_pb_equals_bucketed_mdd`
    w8 = [1, 1, 1, 3, 3, 5, 5, 8]
    for target_b in (0, 1, 4, 7, 12, 19, 27, 26):
        for mask in range(256):
            bits = [(mask >> k) & 1 for k in range(8)]
            nxt = [8]
            cls = []
            encode_pb_equals_bucketed_mdd(
                cls,
                lambda: (nxt.__setitem__(0, nxt[0] + 1) or nxt[0]),
                list(range(1, 9)),
                w8,
                target_b,
            )
            mt = cp_model.CpModel()
            vs = {v: mt.NewBoolVar(f"v{v}") for v in range(1, nxt[0] + 1)}
            for k in range(8):
                mt.Add(vs[k + 1] == bits[k])
            if any(len(c) == 0 for c in cls):
                feas = False
            else:
                for c in cls:
                    mt.AddBoolOr([vs[lit] if lit > 0 else vs[-lit].Not() for lit in c])
                feas = cp_model.CpSolver().Solve(mt) in (cp_model.OPTIMAL, cp_model.FEASIBLE)
            exp = (sum(b * w for b, w in zip(bits, w8)) == target_b)
            assert feas == exp, f"Bucketed MDD mismatch at target={target_b}, bits={bits}"
    print("[1/4] Exhaustive 2,048-case repeated-weight truth-table verification of Bucketed MDD PASSED.")

    # 2. Verify point-for-point main-diagonal mirror `sigma_main(DP2_SEGS) == DN2_SEGS`
    #    and verify all 190 x 190 = 36,100 (DP_2, DN_2) point-pair configs map onto `SYM21_PAIRS`!
    for a_seg, b_seg in zip(DP2_SEGS, DN2_SEGS):
        assert [(PTS[u][1], PTS[u][0]) for u in a_seg] == [PTS[v] for v in b_seg]
    comp_to_idx = {c: idx for idx, c in enumerate(DP2_COMPOSITIONS)}
    sym21_set = set(SYM21_PAIRS)
    assert len(sym21_set) == 21
    for i1, i2 in combinations(range(20), 2):
        s_dp = {DP2_CELLS[i1], DP2_CELLS[i2]}
        c_dp = tuple(len(s_dp & set(seg)) for seg in DP2_SEGS)
        for j1, j2 in combinations(range(20), 2):
            s_dn = {DN2_CELLS[j1], DN2_CELLS[j2]}
            c_dn = tuple(len(s_dn & set(seg)) for seg in DN2_SEGS)
            if comp_to_idx[c_dp] <= comp_to_idx[c_dn]:
                assert (c_dp, c_dn) in sym21_set
            else:
                # Mirror under sigma_main lands in sym21_set!
                assert (c_dn, c_dp) in sym21_set
    print("[2/4] Verified all 36,100 (DP_2, DN_2) pair configurations fold onto 21 `sym21` micro-shards.")

    # 3. Verify checkpoint backward compatibility (`5/6` legacy rescue -> `6/6` promotion)
    with tempfile.NamedTemporaryFile("w", suffix=".jsonl", delete=False, encoding="utf-8") as tf:
        tmp_ckpt = tf.name
        for c in DP2_COMPOSITIONS[:5]:
            tf.write(json.dumps({"shard_id": "D0_03_11", "dp2_comp": list(c), "status": "INFEASIBLE"}) + "\n")
        for c2 in DP2_COMPOSITIONS:
            tf.write(json.dumps({
                "shard_id": "D0_03_11",
                "dp2_comp": list(DP2_COMPOSITIONS[5]),
                "dn2_comp": list(c2),
                "mode": "legacy_split",
                "status": "INFEASIBLE",
            }) + "\n")
    st_test = load_checkpoint_state(tmp_ckpt)
    os.remove(tmp_ckpt)
    assert "D0_03_11" in st_test["proven_shards"]
    print("[3/4] Verified seamless `5/6` legacy checkpoint rescue & auto-promotion.")

    # 4. Smoke-test all 21 `sym21` micro-shards of D0_00_01
    shards_map = {s["shard_id"]: s for s in enumerate_121_shards()}
    forced = {"D_0", "DP_2", "DN_2", "DP_4", "DN_4", "S_20", "S_22"}
    t0 = time.time()
    for c_dp, c_dn in SYM21_PAIRS:
        res = worker_entry((shards_map["D0_00_01"], c_dp, c_dn, "sym21", "auto", 1, 15.0, 0, forced))
        assert res["status"] == "INFEASIBLE", f"Unexpected: {res}"
    print(f"[4/4] All 21 `sym21` micro-shards of D0_00_01 proven INFEASIBLE in {time.time() - t0:.2f}s total.")
    print("ENDGAME SOLVER v3.2 SELF-TEST PASSED SUCCESSFULLY.")


def main():
    cpu_total = os.cpu_count() or 4
    default_jobs = max(1, cpu_total - 1)

    parser = argparse.ArgumentParser(description="Endgame v3.2 Bucketed-MDD + 21-Way Symmetric Solver for D_mono(22)")
    parser.add_argument("--status", action="store_true", help="Print checkpoint summary dashboard and exit")
    parser.add_argument("--self-test", action="store_true", help="Run built-in partition & solver verification")
    parser.add_argument("--subsplit", action="store_true",
                        help="Enable DP_2 x DN_2 micro-sharding (rescues partial 6-way shards + 21-way sym21 for rest)")
    parser.add_argument("--engine", choices=["auto", "cadical", "cpsat"], default="auto",
                        help="Solver backend: auto prefers CaDiCaL (python-sat) if installed")
    parser.add_argument("--order", choices=["high-cost", "sweet-spot"], default="high-cost",
                        help="Order of remaining shards (high-cost closes narrowest budgets first)")
    parser.add_argument("--jobs", type=int, default=default_jobs, help="Parallel worker processes")
    parser.add_argument("--workers-per-job", type=int, default=1, help="Threads per worker (for cpsat)")
    parser.add_argument("--time-limit", type=float, default=0.0,
                        help="Time limit per unit in seconds for cpsat (0 = unlimited exact solve, recommended)")
    parser.add_argument("--conf-limit", type=int, default=0,
                        help="Conflict budget per unit for CaDiCaL (0 = unlimited exact solve, zero wasted work)")
    parser.add_argument("--checkpoint", type=str, default="n22_shards_checkpoint.jsonl",
                        help="Shared JSONL checkpoint file path")
    parser.add_argument("--witness-out", type=str, default="n22_witness_34.json",
                        help="Output JSON path if a 34-point witness is found")
    args = parser.parse_args()

    if args.status:
        print_status(args.checkpoint)
        return
    if args.self_test:
        run_self_test()
        return
    if args.engine == "cadical" and PYSAT_SOLVER_NAME is None:
        raise SystemExit("Error: --engine cadical requested, but `python-sat` solver unavailable.")

    shards = enumerate_121_shards(order=args.order)
    st = load_checkpoint_state(args.checkpoint)
    proven_shards = st["proven_shards"]
    legacy_started = st["legacy_started"]
    proven_dp2 = st["proven_dp2"]
    proven_legacy_dn2 = st["proven_legacy_dn2"]
    proven_sym21 = st["proven_sym21"]
    forced_zero = {"D_0", "DP_2", "DN_2", "DP_4", "DN_4", "S_20", "S_22"}

    tasks = []
    # Priority 1: Rescue partially started 6-way shards first (unlocks 5/6 stragglers immediately!)
    if args.subsplit:
        for s in shards:
            sid = s["shard_id"]
            if sid in proven_shards or sid not in legacy_started:
                continue
            for c_dp in DP2_COMPOSITIONS:
                if c_dp in proven_dp2[sid]:
                    continue
                done_dn2 = proven_legacy_dn2[(sid, c_dp)]
                for c_dn in DP2_COMPOSITIONS:
                    if c_dn not in done_dn2:
                        tasks.append((
                            s, c_dp, c_dn, "legacy_split",
                            args.engine, args.workers_per_job, args.time_limit, args.conf_limit, forced_zero
                        ))

    # Priority 2: Dispatch all untouched shards via 21-way symmetric `sym21` (or whole-shard if not --subsplit)
    for s in shards:
        sid = s["shard_id"]
        if sid in proven_shards:
            continue
        if args.subsplit:
            if sid in legacy_started:
                continue
            done_21 = proven_sym21[sid]
            for c_dp, c_dn in SYM21_PAIRS:
                if (c_dp, c_dn) not in done_21:
                    tasks.append((
                        s, c_dp, c_dn, "sym21",
                        args.engine, args.workers_per_job, args.time_limit, args.conf_limit, forced_zero
                    ))
        else:
            tasks.append((
                s, None, None, "whole",
                args.engine, args.workers_per_job, args.time_limit, args.conf_limit, forced_zero
            ))

    eng_label = f"pysat:{PYSAT_SOLVER_NAME}+BucketMDD" if (args.engine != "cpsat" and PYSAT_SOLVER_NAME) else "ortools:cdcl"
    print(f"Loaded {len(proven_shards)}/121 proven shards from {args.checkpoint}.")
    print(f"Dispatching {len(tasks)} {'DP_2 x DN_2 micro-shards' if args.subsplit else 'shards'} across "
          f"{args.jobs} processes using [{eng_label}]...")

    t_wall = time.time()
    with open(args.checkpoint, "a", encoding="utf-8") as ckpt_f:
        pool = mp.Pool(processes=args.jobs) if args.jobs > 1 else None
        iterator = pool.imap_unordered(worker_entry, tasks) if pool else (worker_entry(t) for t in tasks)
        try:
            for idx_done, res in enumerate(iterator, 1):
                ckpt_f.write(json.dumps(res) + "\n")
                sid = res["shard_id"]
                mode = res.get("mode")
                sub_tag = ""

                if res["status"] in ("INFEASIBLE", "OPTIMAL", "FEASIBLE"):
                    if mode == "whole" or res["dp2_comp"] is None:
                        proven_shards.add(sid)
                    elif mode == "legacy_split":
                        c_dp = tuple(res["dp2_comp"])
                        c_dn = tuple(res["dn2_comp"])
                        proven_legacy_dn2[(sid, c_dp)].add(c_dn)
                        if len(proven_legacy_dn2[(sid, c_dp)]) == 6:
                            proven_dp2[sid].add(c_dp)
                            if len(proven_dp2[sid]) == 6 and sid not in proven_shards:
                                proven_shards.add(sid)
                                ckpt_f.write(json.dumps({
                                    "shard_id": sid,
                                    "dp2_comp": None,
                                    "status": "INFEASIBLE",
                                    "via": "legacy_dp2_plus_dn2_rescue",
                                    "elapsed_sec": 0.0,
                                    "conflicts": 0,
                                }) + "\n")
                        sub_tag = f" [rescue dp2:{len(proven_dp2[sid])}/6 dn2:{len(proven_legacy_dn2[(sid, c_dp)])}/6]"
                    elif mode == "sym21":
                        c_dp = tuple(res["dp2_comp"])
                        c_dn = tuple(res["dn2_comp"])
                        proven_sym21[sid].add((c_dp, c_dn))
                        if len(proven_sym21[sid]) == 21 and sid not in proven_shards:
                            proven_shards.add(sid)
                            ckpt_f.write(json.dumps({
                                "shard_id": sid,
                                "dp2_comp": None,
                                "status": "INFEASIBLE",
                                "via": "21-way_DP2xDN2_sym",
                                "elapsed_sec": 0.0,
                                "conflicts": 0,
                            }) + "\n")
                        sub_tag = f" [{len(proven_sym21[sid]):2d}/21]"
                ckpt_f.flush()

                print(f"[{len(proven_shards):3d}/121 shards | unit {idx_done}/{len(tasks)}] "
                      f"{res['unit_id']:22s} (rem={res['rem_budget']:3d}){sub_tag}: "
                      f"{res['status']:10s} in {res['elapsed_sec']:6.2f}s (conf={res['conflicts']})")

                if res["witness"] is not None:
                    with open(args.witness_out, "w", encoding="utf-8") as wf:
                        json.dump({"n": 22, "size": 34, "points": res["witness"]}, wf, indent=2)
                    print(f"\nEUREKA! Verified 34-point witness saved to {args.witness_out}!")
                    if pool:
                        pool.terminate()
                    return
        finally:
            if pool:
                pool.close()
                pool.join()

    print(f"\nEndgame batch finished in {time.time() - t_wall:.2f}s. Proven shards: {len(proven_shards)}/121.")
    if len(proven_shards) == 121:
        print("COMPLETE PROOF ACHIEVED: All 121 canonical D_0 shards are INFEASIBLE -> D_mono(22) = 33!")


if __name__ == "__main__":
    main()
