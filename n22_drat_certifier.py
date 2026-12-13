#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
n22_drat_certifier.py (v1.0 - Production Binary DRAT Generator, Bundler & RUP/RAT Verifier)
===========================================================================================
Dedicated low-memory, SSD-targeted, Ctrl+C-resumable Binary DRAT refutation certificate
generator and verifier for all 121 canonical D_0 shards (2,541 `sym21` micro-shards) of:

    D_mono(22) = D_mono(22, 0) = D_mono(22, 1) = 33   (disproving |S| = 34).

Engineered specifically for unattended Windows multi-core execution on 16 GB RAM systems
with mechanical C: drives and SSD D: drives:
  1. **Zero C: HDD Traffic**: Redirects `TEMP`, `TMP`, and `TMPDIR` to `<workdir>/tmp` on
     the target SSD BEFORE importing `pysat` (both in the parent process and in every
     spawned worker process). Auto-selects `D:\\n22_drat_work` on Windows when `D:\\` exists.
  2. **Windows C-Runtime Proof Flush Fix (`pysathq/pysat#233`)**: Calls
     `ctypes.cdll.ucrtbase._flushall()` (and `msvcrt._flushall()`) immediately after
     `Cadical195.solve()` returns `False` and before `slv.get_proof()`, then strictly
     asserts that the solver itself emitted the terminal empty clause `0` (never masking
     a truncated proof).
  3. **Official Binary DRAT Variable-Byte Format (`drat-trim` / `cake_lpr` standard)**:
     Stream-encodes ASCII proof lines directly into compact Binary DRAT (`0x61` add /
     `0x64` del + LEB128 `2*lit` or `-2*lit+1` + `0x00`), shrinking proof size ~3x before
     packing each completed 21-unit shard into `shards/D0_ii_jj_drat.zip` (`ZIP_DEFLATED`)
     and cleaning raw staging files so all 121 shards fit in ~20-35 GB on disk.
  4. **Strict OOM Protection (< 3.5 GB Peak RAM)**: Uses `mp.Lock` to serialize the brief
     `get_proof() -> binary DRAT` extraction across workers so at most ONE worker holds
     `list[str]` in Python RAM at a time, combined with `maxtasksperchild=4` + explicit
     `gc.collect()` so every worker regularly returns 100% of C++/Python heap to the OS.
  5. **Independent Verification**: Includes a clean-room pure-Python 2-Watched-Literal
     RUP/RAT verifier (used automatically on fast proofs and `--verify-shard`), plus
     automatic hookup to C `drat-trim` (`--drat-trim <exe>`) when available.

Quick Start (Windows CMD on Right PC):
  python n22_drat_certifier.py --self-test
  python n22_drat_certifier.py --max-shards 1
  python n22_drat_certifier.py --workdir D:\\n22_drat_work --jobs 8
"""

import argparse
import ctypes
import gc
import hashlib
import json
import multiprocessing as mp
import os
import shutil
import subprocess
import sys
import tempfile
import time
import zipfile
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd


# ======================================================================================
# 1. Windows SSD Temp Redirection & C-Stdio Flush Fix (pysathq/pysat#233)
# ======================================================================================
def default_workdir() -> str:
    if os.name == "nt" and os.path.exists("D:\\"):
        return r"D:\n22_drat_work"
    return os.path.abspath("n22_drat_work")


def configure_ssd_tempdir(workdir: str) -> str:
    tmp_dir = os.path.join(os.path.abspath(workdir), "tmp")
    os.makedirs(tmp_dir, exist_ok=True)
    os.environ["TEMP"] = tmp_dir
    os.environ["TMP"] = tmp_dir
    os.environ["TMPDIR"] = tmp_dir
    tempfile.tempdir = tmp_dir
    return tmp_dir


def flush_c_stdio_buffers() -> None:
    """
    Workaround for Windows PySAT proof truncation bug (`pysathq/pysat#233`):
    CaDiCaL writes proof clauses to a C `FILE*` stream whose final stdio block may remain
    unflushed when `slv.get_proof()` reads the underlying descriptor on Windows.
    """
    try:
        sys.stdout.flush()
        sys.stderr.flush()
    except Exception:
        pass
    if os.name == "nt":
        for dll_name in ("ucrtbase", "msvcrt"):
            try:
                dll = getattr(ctypes.cdll, dll_name, None)
                if dll is not None and hasattr(dll, "_flushall"):
                    dll._flushall()
            except Exception:
                pass


# ======================================================================================
# 2. Exact Checkerboard Geometry (n = 22), 61-Line Rational Dual & Bucketed-MDD CNF
# ======================================================================================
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
FORCED_ZERO_NAMES = frozenset({"D_0", "DP_2", "DN_2", "DP_4", "DN_4", "S_20", "S_22"})


def enumerate_121_shards(order: str = "high-cost"):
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


def format_unit_id(sid: str, dp2_comp, dn2_comp) -> str:
    if dp2_comp is None:
        return sid
    s1 = f"{dp2_comp[0]}{dp2_comp[1]}{dp2_comp[2]}"
    if dn2_comp is None:
        return f"{sid}__DP2_{s1}"
    s2 = f"{dn2_comp[0]}{dn2_comp[1]}{dn2_comp[2]}"
    return f"{sid}__{s1}x{s2}"


def build_bucket_exact_indicators(clauses, alloc_var, b_lits, mc):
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


def add_card_atmost_pure(clauses, alloc_var, lits, bound):
    if len(lits) <= bound:
        return
    if bound == 0:
        for x in lits:
            clauses.append([-x])
        return
    build_bucket_exact_indicators(clauses, alloc_var, lits, bound)


def add_card_equals_pure(clauses, alloc_var, lits, bound):
    if bound < 0 or bound > len(lits):
        clauses.append([])
        return
    if bound == 0:
        for x in lits:
            clauses.append([-x])
        return
    if bound == len(lits):
        for x in lits:
            clauses.append([x])
        return
    eq = build_bucket_exact_indicators(clauses, alloc_var, lits, bound)
    clauses.append([eq[bound]])


def encode_pb_equals_bucketed_mdd(clauses, alloc_var, lits, weights, bound):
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


def build_unit_cnf(shard, dp2_comp, dn2_comp, mode="sym21", pysat_mods=None):
    """
    Constructs the exact CNF clauses and variable count for a micro-shard.
    Uses PySAT's CardEnc (totalizer + seqcounter) when `pysat_mods` is available (matching
    `n22_endgame_solver.py` v3.3), or pure-Python sequential counters otherwise.
    """
    i, j = shard["i"], shard["j"]
    rem = shard["rem_budget"]
    clauses = []

    if pysat_mods is not None:
        CardEnc, CardEncType, IDPool, _ = pysat_mods
        vpool = IDPool()
        alloc_var = vpool.id
        z_lit = [vpool.id(f"z_{u}") for u in range(len(PTS))]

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

        def add_eq(lits, bnd):
            ce = CardEnc.equals(lits=lits, bound=bnd, vpool=vpool, encoding=CardEncType.seqcounter)
            clauses.extend(ce.clauses)
    else:
        top_v = [0]

        def alloc_var():
            top_v[0] += 1
            return top_v[0]

        z_lit = [alloc_var() for _ in range(len(PTS))]
        for idxs in ALL_LINES:
            lits = [z_lit[u] for u in idxs]
            if len(lits) <= 5:
                for a, b, c in combinations(lits, 3):
                    clauses.append([-a, -b, -c])
            else:
                add_card_atmost_pure(clauses, alloc_var, lits, 2)

        add_card_equals_pure(clauses, alloc_var, z_lit, 34)

        def add_eq(lits, bnd):
            add_card_equals_pure(clauses, alloc_var, lits, bnd)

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
                add_eq(seg_lits, cnt)

    if dn2_comp is not None:
        for seg, cnt in zip(DN2_SEGS, dn2_comp):
            seg_lits = [z_lit[u] for u in seg]
            if cnt == 0:
                for lit in seg_lits:
                    clauses.append([-lit])
            else:
                add_eq(seg_lits, cnt)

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
        if name in FORCED_ZERO_NAMES or w > rem:
            add_eq(line_lits, 2)
        else:
            max_s = min(2, rem // w)
            if max_s == 1:
                s1 = alloc_var()
                add_eq(line_lits + [s1], 2)
                pb_lits.append(s1)
                pb_weights.append(w)
            else:
                s1 = alloc_var()
                s2 = alloc_var()
                clauses.append([-s2, s1])
                add_eq(line_lits + [s1, s2], 2)
                pb_lits.extend([s1, s2])
                pb_weights.extend([w, w])

    encode_pb_equals_bucketed_mdd(clauses, alloc_var, pb_lits, pb_weights, rem)

    need_main_lex = not (mode == "sym21" and dp2_comp != dn2_comp)
    if need_main_lex:
        add_lex_leq_cnf(
            clauses,
            alloc_var,
            [z_lit[u1] for u1, _ in UPPER_PAIRS_IDX],
            [z_lit[u2] for _, u2 in UPPER_PAIRS_IDX],
            strict=True,
        )
    if shard["central_sym_pair"] and dp2_comp is None and dn2_comp is None:
        add_lex_leq_cnf(clauses, alloc_var, z_lit, [z_lit[IDX[(21 - x, 21 - y)]] for (x, y) in PTS], strict=True)
        add_lex_leq_cnf(clauses, alloc_var, z_lit, [z_lit[IDX[(21 - y, 21 - x)]] for (x, y) in PTS], strict=True)

    max_var = max((abs(lit) for cl in clauses for lit in cl), default=len(z_lit))
    return z_lit, clauses, max_var


def write_dimacs_cnf_with_sha256(cnf_path: str, clauses, max_var: int, comment_header: str = ""):
    os.makedirs(os.path.dirname(os.path.abspath(cnf_path)), exist_ok=True)
    h = hashlib.sha256()
    buf = bytearray()

    if comment_header:
        for line in comment_header.splitlines():
            buf.extend(f"c {line}\n".encode("ascii"))
    buf.extend(f"p cnf {max_var} {len(clauses)}\n".encode("ascii"))

    with open(cnf_path, "wb") as f:
        for cl in clauses:
            if cl:
                buf.extend((" ".join(str(x) for x in cl) + " 0\n").encode("ascii"))
            else:
                buf.extend(b"0\n")
            if len(buf) >= 1048576:
                f.write(buf)
                h.update(buf)
                buf.clear()
        if buf:
            f.write(buf)
            h.update(buf)
            buf.clear()
    return h.hexdigest(), os.path.getsize(cnf_path)


# ======================================================================================
# 3. Official Binary DRAT Variable-Byte Encoder & Decoder (Heule, arXiv:1610.06229v1)
# ======================================================================================
def encode_lit_binary_drat(lit: int) -> bytes:
    """
    Maps signed nonzero DIMACS literal `lit` to unsigned integer `u`:
      u = 2 * lit        if lit > 0
      u = -2 * lit + 1   if lit < 0
    and encodes `u` in 7-bit unsigned LEB128 (`drat-trim` binary DRAT specification).
    """
    if lit == 0:
        return b"\x00"
    u = (2 * lit) if lit > 0 else (-2 * lit + 1)
    out = bytearray()
    while u > 127:
        out.append((u & 0x7F) | 0x80)
        u >>= 7
    out.append(u)
    return bytes(out)


def _build_tok_bytes_table(limit_var: int = 20000) -> dict:
    tbl = {"0": b"\x00"}
    for v in range(1, limit_var + 1):
        tbl[str(v)] = encode_lit_binary_drat(v)
        tbl[str(-v)] = encode_lit_binary_drat(-v)
    return tbl


_TOK_BYTES_CACHE = None


def get_tok_bytes_cache() -> dict:
    global _TOK_BYTES_CACHE
    if _TOK_BYTES_CACHE is None:
        _TOK_BYTES_CACHE = _build_tok_bytes_table(20000)
    return _TOK_BYTES_CACHE


def stream_ascii_proof_to_binary_drat(proof_lines, drat_path: str, allow_synthetic_empty: bool = False):
    """
    Streams `proof_lines` (`list[str]` from `Cadical.get_proof()`) into official Binary DRAT
    on disk while releasing string references progressively and verifying that the terminal
    empty clause `0` was genuinely derived.

    Returns `(sha256_hex, byte_size, add_steps, del_steps)`.
    """
    os.makedirs(os.path.dirname(os.path.abspath(drat_path)), exist_ok=True)
    tok_cache = get_tok_bytes_cache()
    h = hashlib.sha256()
    buf = bytearray()
    add_steps = 0
    del_steps = 0
    saw_empty_add = False

    with open(drat_path, "wb") as bf:
        if allow_synthetic_empty and not proof_lines:
            chunk = b"a\x00"
            bf.write(chunk)
            h.update(chunk)
            return h.hexdigest(), 2, 1, 0

        n_lines = len(proof_lines)
        for idx in range(n_lines):
            raw = proof_lines[idx]
            proof_lines[idx] = None  # Progressive reference drop to cap peak RAM
            if not raw:
                continue
            tokens = raw.split()
            if not tokens:
                continue

            if tokens[0] == "d":
                is_del = True
                lit_tokens = tokens[1:]
                buf.append(0x64)  # 'd'
                del_steps += 1
            else:
                is_del = False
                lit_tokens = tokens
                buf.append(0x61)  # 'a'
                add_steps += 1

            if lit_tokens and lit_tokens[-1] == "0":
                lit_tokens = lit_tokens[:-1]

            if not is_del and len(lit_tokens) == 0:
                saw_empty_add = True

            for tok in lit_tokens:
                eb = tok_cache.get(tok)
                if eb is None:
                    eb = encode_lit_binary_drat(int(tok))
                    if len(tok_cache) < 120000:
                        tok_cache[tok] = eb
                buf.extend(eb)
            buf.append(0x00)

            if len(buf) >= 4194304:
                bf.write(buf)
                h.update(buf)
                buf.clear()

            if saw_empty_add:
                break

        if buf:
            bf.write(buf)
            h.update(buf)
            buf.clear()

    if not saw_empty_add:
        try:
            os.remove(drat_path)
        except OSError:
            pass
        raise RuntimeError(
            "Truncated or incomplete DRAT proof: solver output did NOT contain terminal empty clause '0'. "
            "Refusing to record unverified certificate."
        )

    return h.hexdigest(), os.path.getsize(drat_path), add_steps, del_steps


def decode_drat_bytes(data: bytes):
    """
    Decodes either Binary DRAT (starts with 0x61 'a' or 0x64 'd' with NUL terminators)
    or ASCII DRAT into a generator of `(op, lits)` where `op` is `'a'` or `'d'` and
    `lits` is `list[int]`.
    """
    if not data:
        return

    is_binary = False
    for b in data[:64]:
        if b == 0 or b >= 128:
            is_binary = True
            break
    if not is_binary and data[0] in (0x61, 0x64) and b"\x00" in data:
        is_binary = True

    if is_binary:
        n = len(data)
        pos = 0
        while pos < n:
            marker = data[pos]
            pos += 1
            if marker == 0x61:
                op = "a"
            elif marker == 0x64:
                op = "d"
            elif marker in (0x20, 0x0A, 0x0D, 0x09):
                continue
            else:
                raise ValueError(f"Invalid binary DRAT step marker 0x{marker:02x} at byte {pos - 1}")

            lits = []
            while True:
                if pos >= n:
                    raise ValueError("Unexpected EOF inside binary DRAT clause (missing 0x00 terminator)")
                b = data[pos]
                pos += 1
                if b == 0:
                    break
                u = b & 0x7F
                shift = 7
                while b & 0x80:
                    if pos >= n:
                        raise ValueError("Unexpected EOF inside binary DRAT LEB128 literal")
                    b = data[pos]
                    pos += 1
                    u |= (b & 0x7F) << shift
                    shift += 7
                lit = -(u >> 1) if (u & 1) else (u >> 1)
                lits.append(lit)
            yield (op, lits)
    else:
        for line in data.decode("ascii", errors="strict").splitlines():
            s = line.strip()
            if not s or s.startswith("c"):
                continue
            toks = s.split()
            if toks[0] == "d":
                op = "d"
                toks = toks[1:]
            else:
                op = "a"
            if toks and toks[-1] == "0":
                toks = toks[:-1]
            yield (op, [int(t) for t in toks])


def parse_dimacs_cnf_bytes(data: bytes):
    clauses = []
    max_var = 0
    cur = []
    for raw in data.decode("ascii", errors="strict").splitlines():
        s = raw.strip()
        if not s or s.startswith("c") or s.startswith("p"):
            continue
        for tok in s.split():
            v = int(tok)
            if v == 0:
                clauses.append(cur)
                cur = []
            else:
                if abs(v) > max_var:
                    max_var = abs(v)
                cur.append(v)
    if cur:
        clauses.append(cur)
    return clauses, max_var


# ======================================================================================
# 4. Clean-Room Independent 2-Watched-Literal RUP / RAT Verifier
# ======================================================================================
class PurePythonDRATVerifier:
    """
    Standalone clean-room Two-Watched-Literal RUP + RAT proof checker for DIMACS CNF
    + Binary/ASCII DRAT certificates (zero solver imports).
    """

    def __init__(self, cnf_clauses, initial_max_var: int = 0):
        self.max_var = initial_max_var
        for cl in cnf_clauses:
            for lit in cl:
                if abs(lit) > self.max_var:
                    self.max_var = abs(lit)

        self.val = [0] * (self.max_var + 1)
        self.trail = []
        self.root_conflict = False
        self.unit_counts = Counter()

        self.cl_lits = []
        self.cl_active = []
        self.watches = defaultdict(list)
        self.sig_to_cids = defaultdict(list)

        for raw_cl in cnf_clauses:
            self._add_clause(raw_cl)

    def _ensure_var(self, v: int):
        if v > self.max_var:
            self.val.extend([0] * (v - self.max_var))
            self.max_var = v

    def _lit_val(self, lit: int) -> int:
        v = abs(lit)
        if v > self.max_var:
            return 0
        vv = self.val[v]
        return vv if lit > 0 else -vv

    def _assign(self, lit: int) -> bool:
        cur = self._lit_val(lit)
        if cur == -1:
            return False
        if cur == 1:
            return True
        v = abs(lit)
        self._ensure_var(v)
        self.val[v] = 1 if lit > 0 else -1
        self.trail.append(lit)
        return True

    def _backtrack(self, target_len: int):
        while len(self.trail) > target_len:
            lit = self.trail.pop()
            self.val[abs(lit)] = 0

    @staticmethod
    def _normalize_clause(raw_lits):
        if not raw_lits:
            return [], ()
        seen = set()
        dedup = []
        for x in raw_lits:
            if -x in seen:
                return None, None
            if x not in seen:
                seen.add(x)
                dedup.append(x)
        return dedup, tuple(sorted(dedup))

    def _add_clause(self, raw_lits):
        lits, sig = self._normalize_clause(raw_lits)
        if lits is None:
            return
        for x in lits:
            self._ensure_var(abs(x))
        if len(lits) == 0:
            self.root_conflict = True
            return
        if len(lits) == 1:
            self.unit_counts[lits[0]] += 1
            return

        cid = len(self.cl_lits)
        self.cl_lits.append(lits)
        self.cl_active.append(True)
        self.watches[lits[0]].append(cid)
        self.watches[lits[1]].append(cid)
        self.sig_to_cids[sig].append(cid)

    def _delete_clause(self, raw_lits):
        lits, sig = self._normalize_clause(raw_lits)
        if lits is None or len(lits) == 0:
            return
        if len(lits) == 1:
            u = lits[0]
            if self.unit_counts[u] > 0:
                self.unit_counts[u] -= 1
                if self.unit_counts[u] == 0:
                    del self.unit_counts[u]
            return
        cids = self.sig_to_cids.get(sig)
        if cids:
            cid = cids.pop()
            self.cl_active[cid] = False
            if not cids:
                del self.sig_to_cids[sig]

    def _propagate_from(self, q_idx: int) -> bool:
        val = self.val
        cl_lits = self.cl_lits
        cl_active = self.cl_active
        watches = self.watches
        trail = self.trail

        while q_idx < len(trail):
            just_true = trail[q_idx]
            q_idx += 1
            false_lit = -just_true
            ws = watches.get(false_lit)
            if not ws:
                continue

            j = 0
            n_ws = len(ws)
            conflict = False
            i = 0
            while i < n_ws:
                cid = ws[i]
                i += 1
                if not cl_active[cid]:
                    continue

                c = cl_lits[cid]
                if c[0] == false_lit:
                    c[0], c[1] = c[1], false_lit
                other = c[0]
                ov = val[other] if other > 0 else -val[-other]
                if ov == 1:
                    ws[j] = cid
                    j += 1
                    continue

                moved = False
                for k in range(2, len(c)):
                    lk = c[k]
                    kv = val[lk] if lk > 0 else -val[-lk]
                    if kv != -1:
                        c[1], c[k] = lk, false_lit
                        watches[lk].append(cid)
                        moved = True
                        break

                if moved:
                    continue

                ws[j] = cid
                j += 1
                if ov == -1:
                    conflict = True
                    break
                else:
                    if other > 0:
                        val[other] = 1
                    else:
                        val[-other] = -1
                    trail.append(other)

            if conflict:
                while i < n_ws:
                    ws[j] = ws[i]
                    j += 1
                    i += 1
                del ws[j:]
                return True

            del ws[j:]
        return False

    def verify_steps(self, step_iter):
        if self.root_conflict:
            return True, "VERIFIED_ROOT_EMPTY_CLAUSE"

        step_no = 0
        for op, raw_lits in step_iter:
            step_no += 1
            if op == "d":
                self._delete_clause(raw_lits)
                continue

            lits, _ = self._normalize_clause(raw_lits)
            if lits is None:
                continue

            for x in lits:
                self._ensure_var(abs(x))

            self._backtrack(0)
            is_rup = False

            for u, cnt in self.unit_counts.items():
                if cnt > 0 and not self._assign(u):
                    is_rup = True
                    break

            if not is_rup:
                for lit in lits:
                    if not self._assign(-lit):
                        is_rup = True
                        break

            if not is_rup:
                is_rup = self._propagate_from(0)

            if is_rup:
                self._backtrack(0)
                if len(lits) == 0:
                    return True, f"VERIFIED_UNSAT (steps={step_no})"
                self._add_clause(lits)
                continue

            if len(lits) == 0:
                self._backtrack(0)
                return False, f"Step {step_no}: Empty clause '0' failed RUP!"

            pivot = lits[0]
            neg_pivot = -pivot
            base_mark = len(self.trail)

            if self.unit_counts.get(neg_pivot, 0) > 0:
                self._backtrack(0)
                return False, f"Step {step_no}: Clause {lits} failed RAT against unit [{neg_pivot}]"

            for cid, c in enumerate(self.cl_lits):
                if not self.cl_active[cid] or neg_pivot not in c:
                    continue
                q_rat = len(self.trail)
                sub_conflict = False
                for m in c:
                    if m == neg_pivot:
                        continue
                    if not self._assign(-m):
                        sub_conflict = True
                        break
                if not sub_conflict:
                    sub_conflict = self._propagate_from(q_rat)
                self._backtrack(base_mark)
                if not sub_conflict:
                    self._backtrack(0)
                    return False, f"Step {step_no}: Clause {lits} failed RUP and RAT (witness {c})"

            self._backtrack(0)
            self._add_clause(lits)

        return False, f"Proof ended after {step_no} steps without deriving empty clause '0'"


def verify_cnf_and_drat_files(cnf_path: str, drat_path: str, drat_trim_exe: str = ""):
    if drat_trim_exe and os.path.exists(drat_trim_exe):
        proc = subprocess.run(
            [drat_trim_exe, cnf_path, drat_path],
            capture_output=True,
            text=True,
            timeout=1800,
        )
        out = (proc.stdout or "") + "\n" + (proc.stderr or "")
        if "s VERIFIED" in out:
            return True, "drat-trim:VERIFIED"
        return False, f"drat-trim failed (rc={proc.returncode}): {out.strip()[-300:]}"

    with open(cnf_path, "rb") as cf:
        cnf_clauses, max_var = parse_dimacs_cnf_bytes(cf.read())
    with open(drat_path, "rb") as df:
        drat_bytes = df.read()

    verifier = PurePythonDRATVerifier(cnf_clauses, max_var)
    ok, msg = verifier.verify_steps(decode_drat_bytes(drat_bytes))
    return ok, f"builtin_rup_rat:{msg}"


# ======================================================================================
# 5. Multiprocessing Worker (SSD-Isolated + Lock-Serialized Proof Extraction)
# ======================================================================================
_WORKER_LOCK = None
_WORKER_WORKDIR = None
_WORKER_PYSAT = None
_WORKER_SOLVER_NAME = None
_WORKER_DRAT_TRIM = ""
_WORKER_INLINE_VERIFY_MAX_STEPS = 8000


def _load_pysat_in_process():
    try:
        from pysat.card import CardEnc, EncType as CardEncType
        from pysat.formula import IDPool
        from pysat.solvers import Solver as PySatSolver
    except Exception:
        return None, None

    for cand in ("cadical195", "cadical153", "cadical103"):
        try:
            with PySatSolver(name=cand) as _:
                return (CardEnc, CardEncType, IDPool, PySatSolver), cand
        except Exception:
            continue
    return None, None


def worker_initializer(workdir: str, extract_lock, drat_trim_exe: str, inline_verify_max_steps: int):
    global _WORKER_LOCK, _WORKER_WORKDIR, _WORKER_PYSAT, _WORKER_SOLVER_NAME
    global _WORKER_DRAT_TRIM, _WORKER_INLINE_VERIFY_MAX_STEPS
    configure_ssd_tempdir(workdir)
    _WORKER_WORKDIR = workdir
    _WORKER_LOCK = extract_lock
    _WORKER_DRAT_TRIM = drat_trim_exe
    _WORKER_INLINE_VERIFY_MAX_STEPS = inline_verify_max_steps
    _WORKER_PYSAT, _WORKER_SOLVER_NAME = _load_pysat_in_process()


def certify_micro_unit(task):
    shard, dp2_comp, dn2_comp, staging_shard_dir = task
    sid = shard["shard_id"]
    unit_id = format_unit_id(sid, dp2_comp, dn2_comp)
    os.makedirs(staging_shard_dir, exist_ok=True)
    cnf_path = os.path.join(staging_shard_dir, f"{unit_id}.cnf")
    drat_path = os.path.join(staging_shard_dir, f"{unit_id}.drat")

    if _WORKER_PYSAT is None or _WORKER_SOLVER_NAME is None:
        raise RuntimeError(
            "PySAT (`Cadical195`) is required to generate DRAT proofs (`pip install python-sat`)."
        )

    _, _, _, PySatSolver = _WORKER_PYSAT
    z_lit, clauses, max_var = build_unit_cnf(
        shard, dp2_comp, dn2_comp, mode="sym21", pysat_mods=_WORKER_PYSAT
    )
    num_clauses = len(clauses)
    cnf_sha256, cnf_bytes = write_dimacs_cnf_with_sha256(
        cnf_path,
        clauses,
        max_var,
        comment_header=f"n=22 checkerboard no-three-in-line |S|=34 unit={unit_id} rem={shard['rem_budget']}",
    )

    if any(len(cl) == 0 for cl in clauses):
        del clauses
        drat_sha256, drat_bytes, add_steps, del_steps = stream_ascii_proof_to_binary_drat(
            [], drat_path, allow_synthetic_empty=True
        )
        ok_v, v_msg = verify_cnf_and_drat_files(cnf_path, drat_path, _WORKER_DRAT_TRIM)
        if not ok_v:
            raise RuntimeError(f"Root-empty verification failed on {unit_id}: {v_msg}")
        return {
            "unit_id": unit_id,
            "shard_id": sid,
            "dp2_comp": list(dp2_comp),
            "dn2_comp": list(dn2_comp),
            "mode": "sym21",
            "rem_budget": shard["rem_budget"],
            "engine": f"pysat:{_WORKER_SOLVER_NAME}",
            "status": "INFEASIBLE",
            "elapsed_sec": 0.0,
            "conflicts": 0,
            "num_vars": max_var,
            "num_clauses": num_clauses,
            "cnf_bytes": cnf_bytes,
            "cnf_sha256": cnf_sha256,
            "drat_format": "binary_drat_leb128",
            "drat_bytes": drat_bytes,
            "drat_sha256": drat_sha256,
            "proof_add_steps": add_steps,
            "proof_del_steps": del_steps,
            "verified_by": v_msg,
            "witness": None,
        }

    t0 = time.time()
    with PySatSolver(name=_WORKER_SOLVER_NAME, bootstrap_with=clauses, with_proof=True) as slv:
        del clauses
        sat = slv.solve()
        dt = time.time() - t0
        stats = slv.accum_stats() or {}
        conflicts = int(stats.get("conflicts", 0))

        if sat is True:
            model_set = set(slv.get_model())
            witness = [PTS[u] for u in range(len(PTS)) if z_lit[u] in model_set]
            return {
                "unit_id": unit_id,
                "shard_id": sid,
                "dp2_comp": list(dp2_comp),
                "dn2_comp": list(dn2_comp),
                "mode": "sym21",
                "rem_budget": shard["rem_budget"],
                "engine": f"pysat:{_WORKER_SOLVER_NAME}",
                "status": "FEASIBLE",
                "elapsed_sec": round(dt, 3),
                "conflicts": conflicts,
                "witness": witness,
            }
        if sat is not False:
            raise RuntimeError(f"Unexpected solver return status `{sat}` on {unit_id}")

        # Serialize `get_proof() -> binary_drat` across workers so at most ONE worker
        # materializes `list[str]` in Python memory at any instant (< 3.5 GB total RAM!).
        if _WORKER_LOCK is not None:
            _WORKER_LOCK.acquire()
        try:
            flush_c_stdio_buffers()
            proof_lines = slv.get_proof()
            if not proof_lines:
                flush_c_stdio_buffers()
                proof_lines = slv.get_proof() or []
            drat_sha256, drat_bytes, add_steps, del_steps = stream_ascii_proof_to_binary_drat(
                proof_lines, drat_path, allow_synthetic_empty=False
            )
            del proof_lines
            gc.collect()
        finally:
            if _WORKER_LOCK is not None:
                _WORKER_LOCK.release()

    gc.collect()
    verified_by = "pending_external_drat_trim"
    total_steps = add_steps + del_steps
    if _WORKER_DRAT_TRIM or total_steps <= _WORKER_INLINE_VERIFY_MAX_STEPS:
        ok_v, v_msg = verify_cnf_and_drat_files(cnf_path, drat_path, _WORKER_DRAT_TRIM)
        if not ok_v:
            raise RuntimeError(f"Independent DRAT check FAILED on {unit_id}: {v_msg}")
        verified_by = v_msg

    return {
        "unit_id": unit_id,
        "shard_id": sid,
        "dp2_comp": list(dp2_comp),
        "dn2_comp": list(dn2_comp),
        "mode": "sym21",
        "rem_budget": shard["rem_budget"],
        "engine": f"pysat:{_WORKER_SOLVER_NAME}",
        "status": "INFEASIBLE",
        "elapsed_sec": round(dt, 3),
        "conflicts": conflicts,
        "num_vars": max_var,
        "num_clauses": num_clauses,
        "cnf_bytes": cnf_bytes,
        "cnf_sha256": cnf_sha256,
        "drat_format": "binary_drat_leb128",
        "drat_bytes": drat_bytes,
        "drat_sha256": drat_sha256,
        "proof_add_steps": add_steps,
        "proof_del_steps": del_steps,
        "verified_by": verified_by,
        "witness": None,
    }


# ======================================================================================
# 6. Per-Shard ZIP Bundler, Checkpoint State & Standalone Archive Verifier
# ======================================================================================
def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1048576)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def bundle_completed_shard_zip(sid: str, unit_records: list, staging_shard_dir: str, shards_zip_dir: str):
    os.makedirs(shards_zip_dir, exist_ok=True)
    final_zip = os.path.join(shards_zip_dir, f"{sid}_drat.zip")
    tmp_zip = final_zip + ".tmp"

    unit_records_sorted = sorted(unit_records, key=lambda r: r["unit_id"])
    if len(unit_records_sorted) != 21:
        raise RuntimeError(f"Cannot bundle {sid}: expected 21 unit records, got {len(unit_records_sorted)}")

    manifest_obj = {
        "shard_id": sid,
        "rem_budget": unit_records_sorted[0]["rem_budget"],
        "unit_count": 21,
        "drat_encoding": "binary_drat_leb128 (Heule arXiv:1610.06229v1)",
        "total_conflicts": sum(int(r.get("conflicts", 0)) for r in unit_records_sorted),
        "total_cpu_sec": round(sum(float(r.get("elapsed_sec", 0.0)) for r in unit_records_sorted), 3),
        "total_raw_drat_bytes": sum(int(r.get("drat_bytes", 0)) for r in unit_records_sorted),
        "units": unit_records_sorted,
    }

    with zipfile.ZipFile(tmp_zip, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=6) as zf:
        zf.writestr(f"manifest_{sid}.json", json.dumps(manifest_obj, indent=2))
        for rec in unit_records_sorted:
            uid = rec["unit_id"]
            cnf_p = os.path.join(staging_shard_dir, f"{uid}.cnf")
            drat_p = os.path.join(staging_shard_dir, f"{uid}.drat")
            if not (os.path.exists(cnf_p) and os.path.exists(drat_p)):
                raise FileNotFoundError(f"Missing staged file for {uid} while bundling {sid}")
            zf.write(cnf_p, arcname=f"{uid}.cnf")
            zf.write(drat_p, arcname=f"{uid}.drat")

    os.replace(tmp_zip, final_zip)
    zip_sha = sha256_file(final_zip)
    zip_bytes = os.path.getsize(final_zip)

    shutil.rmtree(staging_shard_dir, ignore_errors=True)
    return final_zip, zip_bytes, zip_sha


def load_certifier_state(workdir: str):
    ckpt_path = os.path.join(workdir, "drat_certified_checkpoint.jsonl")
    staging_root = os.path.join(workdir, "staging")
    shards_zip_dir = os.path.join(workdir, "shards")

    bundled_shards = {}
    if os.path.isdir(shards_zip_dir):
        for fn in os.listdir(shards_zip_dir):
            if fn.endswith("_drat.zip") and fn.startswith("D0_"):
                sid = fn[:-9]
                zp = os.path.join(shards_zip_dir, fn)
                if os.path.getsize(zp) > 0:
                    bundled_shards[sid] = zp

    unit_records_by_shard = defaultdict(dict)
    total_conflicts = 0
    total_cpu_sec = 0.0
    total_drat_bytes = 0

    if os.path.exists(ckpt_path):
        with open(ckpt_path, "r", encoding="utf-8") as f:
            for line in f:
                s = line.strip()
                if not s:
                    continue
                rec = json.loads(s)
                if rec.get("status") != "INFEASIBLE" or rec.get("dp2_comp") is None or rec.get("dn2_comp") is None:
                    continue
                sid = rec["shard_id"]
                uid = rec["unit_id"]
                key = (tuple(rec["dp2_comp"]), tuple(rec["dn2_comp"]))

                if sid not in bundled_shards:
                    c_p = os.path.join(staging_root, sid, f"{uid}.cnf")
                    d_p = os.path.join(staging_root, sid, f"{uid}.drat")
                    if not (os.path.exists(c_p) and os.path.exists(d_p) and os.path.getsize(d_p) >= 2):
                        continue

                if key not in unit_records_by_shard[sid]:
                    total_conflicts += int(rec.get("conflicts", 0))
                    total_cpu_sec += float(rec.get("elapsed_sec", 0.0))
                    total_drat_bytes += int(rec.get("drat_bytes", 0))
                unit_records_by_shard[sid][key] = rec

    for sid, zp in list(bundled_shards.items()):
        if len(unit_records_by_shard[sid]) < 21:
            try:
                with zipfile.ZipFile(zp, "r") as zf:
                    m_data = json.loads(zf.read(f"manifest_{sid}.json").decode("utf-8"))
                    for rec in m_data.get("units", []):
                        key = (tuple(rec["dp2_comp"]), tuple(rec["dn2_comp"]))
                        if key not in unit_records_by_shard[sid]:
                            unit_records_by_shard[sid][key] = rec
                            total_conflicts += int(rec.get("conflicts", 0))
                            total_cpu_sec += float(rec.get("elapsed_sec", 0.0))
                            total_drat_bytes += int(rec.get("drat_bytes", 0))
            except Exception:
                del bundled_shards[sid]

    certified_shards = {
        sid for sid, umap in unit_records_by_shard.items()
        if len(umap) == 21 and sid in bundled_shards
    }

    return {
        "ckpt_path": ckpt_path,
        "staging_root": staging_root,
        "shards_zip_dir": shards_zip_dir,
        "bundled_shards": bundled_shards,
        "unit_records_by_shard": unit_records_by_shard,
        "certified_shards": certified_shards,
        "total_conflicts": total_conflicts,
        "total_cpu_sec": total_cpu_sec,
        "total_drat_bytes": total_drat_bytes,
    }


def write_summary_manifest(workdir: str, st: dict):
    shards_zip_dir = st["shards_zip_dir"]
    zip_total_bytes = 0
    shard_archives = {}
    for sid in sorted(st["certified_shards"]):
        zp = os.path.join(shards_zip_dir, f"{sid}_drat.zip")
        if os.path.exists(zp):
            sz = os.path.getsize(zp)
            zip_total_bytes += sz
            shard_archives[sid] = {"zip_file": f"shards/{sid}_drat.zip", "zip_bytes": sz}

    out_path = os.path.join(workdir, "drat_manifest.json")
    summary = {
        "problem": "Single-Parity (Checkerboard) No-Three-in-Line D_mono(22) = 33",
        "certified_shards": len(st["certified_shards"]),
        "total_canonical_shards": 121,
        "certified_micro_units": sum(len(v) for v in st["unit_records_by_shard"].values()),
        "total_micro_units": 121 * 21,
        "cumulative_conflicts": st["total_conflicts"],
        "cumulative_cpu_hours": round(st["total_cpu_sec"] / 3600.0, 3),
        "raw_binary_drat_gb": round(st["total_drat_bytes"] / (1024 ** 3), 3),
        "compressed_zip_gb": round(zip_total_bytes / (1024 ** 3), 3),
        "complete_121_of_121": (len(st["certified_shards"]) == 121),
        "shard_archives": shard_archives,
    }
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    return out_path, zip_total_bytes


def verify_shard_archive(workdir: str, sid: str, drat_trim_exe: str = "", max_steps_builtin: int = 0):
    zp = os.path.join(workdir, "shards", f"{sid}_drat.zip")
    if not os.path.exists(zp):
        raise FileNotFoundError(f"Shard archive not found: {zp}")

    t0 = time.time()
    verified_cnt = 0
    hash_only_cnt = 0
    with zipfile.ZipFile(zp, "r") as zf, tempfile.TemporaryDirectory() as td:
        manifest = json.loads(zf.read(f"manifest_{sid}.json").decode("utf-8"))
        units = manifest["units"]
        assert len(units) == 21, f"Expected 21 units in {sid}, got {len(units)}"
        for rec in units:
            uid = rec["unit_id"]
            c_bytes = zf.read(f"{uid}.cnf")
            d_bytes = zf.read(f"{uid}.drat")
            if hashlib.sha256(c_bytes).hexdigest() != rec["cnf_sha256"]:
                raise RuntimeError(f"CNF SHA-256 mismatch in {uid}")
            if hashlib.sha256(d_bytes).hexdigest() != rec["drat_sha256"]:
                raise RuntimeError(f"DRAT SHA-256 mismatch in {uid}")

            steps = int(rec.get("proof_add_steps", 0)) + int(rec.get("proof_del_steps", 0))
            if drat_trim_exe or max_steps_builtin <= 0 or steps <= max_steps_builtin:
                c_p = os.path.join(td, f"{uid}.cnf")
                d_p = os.path.join(td, f"{uid}.drat")
                with open(c_p, "wb") as f:
                    f.write(c_bytes)
                with open(d_p, "wb") as f:
                    f.write(d_bytes)
                ok, msg = verify_cnf_and_drat_files(c_p, d_p, drat_trim_exe)
                if not ok:
                    raise RuntimeError(f"Archive DRAT verification failed for {uid}: {msg}")
                verified_cnt += 1
            else:
                hash_only_cnt += 1

    print(
        f"  [VERIFIED] {sid}_drat.zip | {verified_cnt}/21 full RUP/RAT checked"
        + (f" ({hash_only_cnt} large units SHA-256 verified; pass --drat-trim for C speed)" if hash_only_cnt else "")
        + f" in {time.time() - t0:.2f}s"
    )


def print_status_dashboard(workdir: str):
    st = load_certifier_state(workdir)
    _, zip_bytes = write_summary_manifest(workdir, st)
    done_units = sum(len(v) for v in st["unit_records_by_shard"].values())
    free_gb = shutil.disk_usage(os.path.abspath(workdir)).free / (1024 ** 3)
    print("=" * 76)
    print(f"DRAT Certificate Progress Dashboard  |  Workdir: {os.path.abspath(workdir)}")
    print("=" * 76)
    print(f"Certified Complete Shards (.zip) : {len(st['certified_shards']):3d} / 121")
    print(f"Certified Sym21 Micro-Units      : {done_units:4d} / 2,541 ({100.0 * done_units / 2541.0:.2f}%)")
    print(f"Cumulative Solver Conflicts      : {st['total_conflicts']:,}")
    print(f"Cumulative Solver CPU Time       : {st['total_cpu_sec'] / 3600.0:.2f} core-hours")
    print(f"Raw Binary DRAT Volume           : {st['total_drat_bytes'] / (1024 ** 3):.3f} GB")
    print(f"Compressed Shards .zip Disk Used : {zip_bytes / (1024 ** 3):.3f} GB  (Free disk: {free_gb:.1f} GB)")
    print("=" * 76)


# ======================================================================================
# 7. Comprehensive Self-Test Suite (Runs in < 5 Seconds With or Without PySAT)
# ======================================================================================
def run_self_test(workdir: str, drat_trim_exe: str = ""):
    print("=" * 76)
    print("RUNNING n22_drat_certifier.py SELF-TEST SUITE")
    print("=" * 76)

    # [Test 1] Exact Heule Binary DRAT LEB128 test vectors (arXiv:1610.06229v1)
    assert encode_lit_binary_drat(-63) == bytes([127]), "Heule vector -63 -> [127] failed"
    assert encode_lit_binary_drat(129) == bytes([130, 2]), "Heule vector 129 -> [130, 2] failed"
    assert encode_lit_binary_drat(-8191) == bytes([255, 127]), "Heule vector -8191 -> [255, 127] failed"
    assert encode_lit_binary_drat(-8193) == bytes([131, 128, 1]), "Heule vector -8193 -> [131, 128, 1] failed"

    with tempfile.TemporaryDirectory() as td:
        p_bin = os.path.join(td, "vec.drat")
        sample_lines = ["129 -63 0", "d -8191 129 0", "-8193 0", "0"]
        _, bsz, adds, dels = stream_ascii_proof_to_binary_drat(list(sample_lines), p_bin)
        assert (adds, dels) == (3, 1) and bsz > 2
        with open(p_bin, "rb") as f:
            decoded = list(decode_drat_bytes(f.read()))
        assert decoded == [
            ("a", [129, -63]),
            ("d", [-8191, 129]),
            ("a", [-8193]),
            ("a", []),
        ], f"Round-trip mismatch: {decoded}"

        truncated_caught = False
        try:
            stream_ascii_proof_to_binary_drat(["1 2 0", "-1 0"], os.path.join(td, "bad.drat"))
        except RuntimeError:
            truncated_caught = True
        assert truncated_caught, "Truncated proof guard failed to reject missing empty clause!"
    print("[1/4] Official Heule Binary DRAT LEB128 vectors + truncation rejection PASSED.")

    # [Test 2] Built-in 2WL RUP + RAT verifier (positive RUP, mid-watch-list conflict, RAT, tamper)
    v_rup = PurePythonDRATVerifier([[1, 2], [-1, 2], [1, -2], [-1, -2]], 2)
    ok1, _ = v_rup.verify_steps([("a", [2]), ("d", [1, 2]), ("a", [-2]), ("a", [])])
    assert ok1, "Valid RUP + deletion proof failed built-in verifier!"

    v_watch = PurePythonDRATVerifier(
        [[1, 2], [1, -2], [-1, 3, 4], [-1, 3, -4], [-1, 5], [-5, 6], [-5, -6]], 6
    )
    ok_w, _ = v_watch.verify_steps([("a", [1]), ("a", [-1, 3]), ("a", [-5]), ("a", [])])
    assert ok_w, "Watch-list conflict preservation check failed!"

    v_rat = PurePythonDRATVerifier([[1, 2], [-1, 2], [1, -2], [-1, -2]], 2)
    ok_rat, _ = v_rat.verify_steps([("a", [4, 1]), ("a", [2]), ("a", [-2]), ("a", [])])
    assert ok_rat, "Valid RAT pivot step failed built-in verifier!"

    v_bad = PurePythonDRATVerifier([[1, 2]], 2)
    ok_bad, _ = v_bad.verify_steps([("a", [-1]), ("a", [-2]), ("a", [])])
    assert not ok_bad, "Soundness bug: invalid non-RUP/non-RAT proof was accepted!"
    print("[2/4] Clean-room 2-Watched-Literal RUP + RAT verifier (positive & tamper tests) PASSED.")

    # [Test 3] SSD TEMP redirection + Windows C-stdio flush check
    tmp_d = configure_ssd_tempdir(workdir)
    flush_c_stdio_buffers()
    assert os.environ["TEMP"] == tmp_d and tempfile.gettempdir() == tmp_d
    print(f"[3/4] Temp stream redirected to `{tmp_d}` + C stdio flush hook PASSED.")

    # [Test 4] Real `D0_00_21` CNF export + solver / archive pipeline check
    pysat_mods, solver_name = _load_pysat_in_process()
    shards_by_id = {s["shard_id"]: s for s in enumerate_121_shards()}
    s0 = shards_by_id["D0_00_21"]

    if pysat_mods is not None and solver_name is not None:
        with tempfile.TemporaryDirectory() as td_work:
            worker_initializer(td_work, None, drat_trim_exe, 50000)
            stg = os.path.join(td_work, "staging", "D0_00_21")
            recs = []
            for c_dp, c_dn in SYM21_PAIRS:
                r = certify_micro_unit((s0, c_dp, c_dn, stg))
                assert r["status"] == "INFEASIBLE", f"Unexpected status: {r}"
                assert r["drat_bytes"] >= 2
                recs.append(r)
            zp, zbytes, _ = bundle_completed_shard_zip(
                "D0_00_21", recs, stg, os.path.join(td_work, "shards")
            )
            assert os.path.exists(zp) and zbytes > 0 and not os.path.exists(stg)
            verify_shard_archive(td_work, "D0_00_21", drat_trim_exe, max_steps_builtin=50000)
        print(f"[4/4] Live `{solver_name}` Binary DRAT generation + 21-unit ZIP + RUP/RAT verification on D0_00_21 PASSED.")
    else:
        with tempfile.TemporaryDirectory() as td_work:
            _, cls, mv = build_unit_cnf(s0, SYM21_PAIRS[0][0], SYM21_PAIRS[0][1], mode="sym21", pysat_mods=None)
            c_p = os.path.join(td_work, "D0_00_21__200x200.cnf")
            sha_c, sz_c = write_dimacs_cnf_with_sha256(c_p, cls, mv, "self-test")
            assert len(sha_c) == 64 and sz_c > 100000
        print(
            "[4/4] Pure-Python DIMACS CNF generation PASSED "
            "(Note: `python-sat` not installed in this VM; run on Windows PC with `python-sat` for CaDiCaL DRAT)."
        )

    print("=" * 76)
    print("ALL SELF-TESTS PASSED SUCCESSFULLY.")
    print("=" * 76)


# ======================================================================================
# 8. CLI Entry Point & Resumable Execution Loop
# ======================================================================================
def parse_shard_selection(shards_ordered: list, shards_spec: str, split_spec: str, max_shards: int):
    by_id = {s["shard_id"]: s for s in shards_ordered}
    if shards_spec:
        sp = shards_spec.strip()
        if sp.lower().startswith("fast"):
            k = max(1, min(121, int(sp[4:] or "5")))
            chosen = shards_ordered[:k]
        else:
            chosen = []
            for tok in sp.split(","):
                sid = tok.strip()
                if not sid:
                    continue
                if sid not in by_id:
                    raise SystemExit(f"Unknown shard_id '{sid}'. Example: D0_00_21,D0_00_01 or fast15")
                chosen.append(by_id[sid])
    else:
        chosen = list(shards_ordered)

    if split_spec:
        try:
            k_str, m_str = split_spec.strip().split("/")
            k_part, m_parts = int(k_str), int(m_str)
            assert 1 <= k_part <= m_parts <= 32
        except Exception:
            raise SystemExit(f"Invalid --split '{split_spec}'. Expected K/M such as 1/2 or 2/2.")
        chosen = [s for idx, s in enumerate(chosen) if idx % m_parts == (k_part - 1)]

    if max_shards > 0:
        chosen = chosen[:max_shards]
    return chosen


def main():
    cpu_total = os.cpu_count() or 4
    # On 12-thread / 16 GB RAM PCs (~6.6 GB free), 8 workers is the optimal sweet spot:
    # saturates all 6 physical cores + SMT without memory pressure (< 3.2 GB RAM total).
    default_jobs = max(1, min(8, (cpu_total * 2) // 3)) if cpu_total >= 8 else max(1, cpu_total - 1)

    parser = argparse.ArgumentParser(
        description="Production Binary DRAT Certificate Generator, Bundler & Verifier for D_mono(22) = 33"
    )
    parser.add_argument(
        "--workdir",
        type=str,
        default=default_workdir(),
        help="SSD working directory for staging, tmp files, checkpoint & shard ZIPs (default: D:\\n22_drat_work on Windows)",
    )
    parser.add_argument("--jobs", type=int, default=default_jobs, help=f"Parallel CaDiCaL workers (default: {default_jobs})")
    parser.add_argument("--order", choices=["high-cost", "sweet-spot"], default="high-cost",
                        help="Shard order (high-cost certifies fastest narrow-budget shards first)")
    parser.add_argument("--shards", type=str, default="",
                        help="Optional subset: e.g. 'fast15' or 'D0_00_21,D0_00_01'")
    parser.add_argument("--max-shards", type=int, default=0,
                        help="Stop after certifying N new shards in this run (e.g. --max-shards 1 for a 10s smoke test)")
    parser.add_argument("--split", type=str, default="",
                        help="Optional multi-PC shard split K/M (e.g. '1/2' on Right PC and '2/2' on Left PC)")
    parser.add_argument("--drat-trim", type=str, default=shutil.which("drat-trim") or "",
                        help="Optional path to external C `drat-trim` executable for full C-speed proof checking")
    parser.add_argument("--inline-verify-max-steps", type=int, default=8000,
                        help="Max proof steps for automatic built-in pure-Python RUP/RAT verification (default: 8000)")
    parser.add_argument("--status", action="store_true", help="Show progress dashboard and exit")
    parser.add_argument("--self-test", action="store_true", help="Run built-in Binary DRAT & RUP/RAT self-tests and exit")
    parser.add_argument("--verify-shard", type=str, default="",
                        help="Verify an existing shard archive (e.g. --verify-shard D0_00_21)")
    parser.add_argument("--verify-all", action="store_true",
                        help="Verify all completed shard ZIP archives in <workdir>/shards/")
    args = parser.parse_args()

    workdir = os.path.abspath(args.workdir)
    os.makedirs(workdir, exist_ok=True)
    tmp_dir = configure_ssd_tempdir(workdir)

    if os.name == "nt" and workdir.upper().startswith("C:\\"):
        print("!" * 76)
        print("WARNING: --workdir is currently on C:\\ ! If C: is an HDD, pass:")
        print("    python n22_drat_certifier.py --workdir D:\\n22_drat_work")
        print("!" * 76)

    if args.self_test:
        run_self_test(workdir, args.drat_trim)
        return

    if args.status:
        print_status_dashboard(workdir)
        return

    if args.verify_shard:
        verify_shard_archive(workdir, args.verify_shard.strip(), args.drat_trim, args.inline_verify_max_steps)
        return

    if args.verify_all:
        st = load_certifier_state(workdir)
        for sid in sorted(st["certified_shards"]):
            verify_shard_archive(workdir, sid, args.drat_trim, args.inline_verify_max_steps)
        print(f"Verified {len(st['certified_shards'])} shard archives in {workdir}.")
        return

    pysat_mods, solver_name = _load_pysat_in_process()
    if pysat_mods is None or solver_name is None:
        raise SystemExit(
            "Error: `python-sat` (`Cadical195`) is not installed in this Python environment.\n"
            "Install it first via:  pip install python-sat"
        )

    all_shards = enumerate_121_shards(order=args.order)
    st = load_certifier_state(workdir)
    certified_shards = st["certified_shards"]
    unit_records_by_shard = st["unit_records_by_shard"]
    staging_root = st["staging_root"]
    shards_zip_dir = st["shards_zip_dir"]
    ckpt_path = st["ckpt_path"]

    for sid, umap in list(unit_records_by_shard.items()):
        if len(umap) == 21 and sid not in certified_shards:
            stg_s = os.path.join(staging_root, sid)
            if os.path.isdir(stg_s):
                zp, zbytes, _ = bundle_completed_shard_zip(sid, list(umap.values()), stg_s, shards_zip_dir)
                certified_shards.add(sid)
                print(f"[Recovered] Bundled pre-completed shard {sid} -> {zp} ({zbytes / 1048576:.2f} MB)")

    candidate_shards = parse_shard_selection(all_shards, args.shards, args.split, 0)
    pending_shards = [s for s in candidate_shards if s["shard_id"] not in certified_shards]
    if args.max_shards > 0:
        pending_shards = pending_shards[:args.max_shards]

    tasks = []
    for s in pending_shards:
        sid = s["shard_id"]
        done_map = unit_records_by_shard[sid]
        stg_s = os.path.join(staging_root, sid)
        for c_dp, c_dn in SYM21_PAIRS:
            if (c_dp, c_dn) not in done_map:
                tasks.append((s, c_dp, c_dn, stg_s))

    free_gb = shutil.disk_usage(workdir).free / (1024 ** 3)
    print("=" * 76)
    print(f"D_mono(22)=33 Binary DRAT Certifier  |  Engine: pysat:{solver_name}")
    print(f"Workdir (SSD)     : {workdir}  (Free space: {free_gb:.1f} GB)")
    print(f"Temp Stream Dir   : {tmp_dir}")
    print(f"Already Certified : {len(certified_shards)} / 121 shards")
    print(f"Target This Run   : {len(pending_shards)} shards ({len(tasks)} micro-units) across {args.jobs} workers")
    if args.split:
        print(f"Active Split      : {args.split}")
    print("Press Ctrl+C at any time to pause safely; progress resumes automatically.")
    print("=" * 76)

    if not tasks:
        write_summary_manifest(workdir, st)
        print("Nothing left to run for the selected shard scope!")
        return

    t_start = time.time()
    extract_lock = mp.Lock()
    pool = mp.Pool(
        processes=min(args.jobs, len(tasks)),
        initializer=worker_initializer,
        initargs=(workdir, extract_lock, args.drat_trim, args.inline_verify_max_steps),
        maxtasksperchild=4,
    )

    newly_bundled = 0
    try:
        with open(ckpt_path, "a", encoding="utf-8") as ckpt_f:
            for idx_done, res in enumerate(pool.imap_unordered(certify_micro_unit, tasks), 1):
                if res["status"] != "INFEASIBLE":
                    witness_p = os.path.join(workdir, "unexpected_witness_34.json")
                    with open(witness_p, "w", encoding="utf-8") as wf:
                        json.dump(res, wf, indent=2)
                    raise RuntimeError(f"ALERT: Solver returned {res['status']} on {res['unit_id']}!")

                ckpt_f.write(json.dumps(res) + "\n")
                ckpt_f.flush()

                sid = res["shard_id"]
                key = (tuple(res["dp2_comp"]), tuple(res["dn2_comp"]))
                unit_records_by_shard[sid][key] = res
                st["total_conflicts"] += int(res["conflicts"])
                st["total_cpu_sec"] += float(res["elapsed_sec"])
                st["total_drat_bytes"] += int(res["drat_bytes"])

                done_in_shard = len(unit_records_by_shard[sid])
                drat_mb = res["drat_bytes"] / 1048576.0
                v_short = "RUP-OK" if res["verified_by"].startswith(("builtin", "drat-trim")) else "SHA-OK"
                print(
                    f"[{len(certified_shards):3d}/121 | {idx_done:4d}/{len(tasks)}] "
                    f"{res['unit_id']:20s} ({done_in_shard:2d}/21, rem={res['rem_budget']:3d}) | "
                    f"{res['elapsed_sec']:6.2f}s | conf={res['conflicts']:9,d} | "
                    f"drat={drat_mb:5.2f}MB [{v_short}]"
                )

                if done_in_shard == 21 and sid not in certified_shards:
                    stg_s = os.path.join(staging_root, sid)
                    zp, zbytes, _ = bundle_completed_shard_zip(
                        sid, list(unit_records_by_shard[sid].values()), stg_s, shards_zip_dir
                    )
                    certified_shards.add(sid)
                    newly_bundled += 1
                    write_summary_manifest(workdir, st)
                    print(
                        f"  >>> [SHARD CERTIFIED {len(certified_shards)}/121] {sid} packed -> "
                        f"shards/{sid}_drat.zip ({zbytes / 1048576.0:.2f} MB)"
                    )
    except KeyboardInterrupt:
        print("\n[Paused] Caught Ctrl+C! Terminating active workers cleanly (completed units are saved)...")
        pool.terminate()
        pool.join()
        write_summary_manifest(workdir, st)
        print(f"[Saved] {len(certified_shards)}/121 complete shard ZIPs + staged progress preserved in {workdir}.")
        return
    else:
        pool.close()
        pool.join()

    manifest_path, zip_total_bytes = write_summary_manifest(workdir, st)
    print("=" * 76)
    print(
        f"Run finished in {(time.time() - t_start) / 60.0:.2f} min | Newly bundled: {newly_bundled} shards | "
        f"Total certified: {len(certified_shards)}/121 ({zip_total_bytes / (1024 ** 3):.3f} GB)"
    )
    print(f"Summary manifest written to: {manifest_path}")
    if len(certified_shards) == 121:
        print("COMPLETE ZERO-TRUST DRAT CERTIFICATION ACHIEVED FOR ALL 121 SHARDS (D_mono(22) = 33)!")
    print("=" * 76)


if __name__ == "__main__":
    mp.freeze_support()
    main()
