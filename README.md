# Proof Artifacts for $D_{\mathrm{mono}}(22) = 33$ on the Checkerboard Grid

**Author:** Xun Luo

**Manuscript:** *Exact Resolution of* $D_{\mathrm{mono}}(22) = 33$*, Symmetry Inversion at* $n = 24$*, and Hybrid Quadrature Dual Bounds for Checkerboard No-Three-in-Line Sets* (December 2026)

This repository contains the computational solvers, partition-coverage and exact-rational verification scripts, exhaustive 121-shard CDCL refutation log, and core Lean 4 formalization establishing the exact value of the smallest open order of the single-parity (checkerboard) no-three-in-line problem introduced by Prellberg (`arXiv:2605.09215`) and studied by Aujla, Prellberg, and Sandhu (`arXiv:2609.12340`):

$$
D_{\mathrm{mono}}(22) = D_{\mathrm{mono}}(22, 0) = D_{\mathrm{mono}}(22, 1) = 33.
$$

Building on Grisha Pochuev's July 2026 rational dual certificate ($L_{\mathrm{mono}}(22,0) = 6470/187 \implies D_{\mathrm{mono}}(22) \le 34$) and reduction of $\lvert S\rvert = 34$ modulo $180^\circ$ rotation to $121$ canonical main-diagonal pair cases (`Grisha-Pochuev/monochromatic-no-three-in-line-solver`), we close all $121$ cases via a symmetry-safe $21$-way $(DP_2, DN_2)$ folding (`sym21`) and bucketed GAC-MDD CaDiCaL encoding. Together with prior results for $2 \le n \le 21$ and $D_{\mathrm{mono}}(23) = 35$, this completes the contiguous exact prefix $2 \le n \le 23$ and advances the smallest open order to $n = 24$, for which we establish $36 \le D_{\mathrm{mono}}(24) \le 37$ and $D_{\mathrm{mono}}^{\rho_{180}}(24, 0) = 36$.

## Summary of Main Results & Verification Tiers

| Mathematical Claim | Exact / Bounded Value | Verification Tier & How to Reproduce |
| ----- | ----- | ----- |
| $n = 17$ | $D_{\mathrm{mono}}(17,0) = D_{\mathrm{mono}}(17,1) = 26$ | Exact rational duals ($1788/67$, $80/3$) + 26-pt witnesses (`CheckerboardNoThreeInLine.lean`) |
| $n = 22$ ($V_4$ strata & lower bound) | $D_{\mathrm{mono}}^{\sigma_{\mathrm{anti}}} = 32,\ D_{\mathrm{mono}}^{\rho_{180}} = 32,\ D_{\mathrm{mono}}^{\sigma_{\mathrm{main}}} = 33$ | Explicit 33-pt witness with anchor `(3, 3)` (`CheckerboardNoThreeInLine.lean`) |
| $n = 22$ (dual upper bound $\le 34$, Pochuev July 2026) | $L_{\mathrm{mono}}(22,0) = \frac{6470}{187} = 34 + \frac{112}{187}$ | Exact 61-line integer dual (`CheckerboardNoThreeInLine.lean`, `n22_proof_auditor.py`) |
| $n = 22$ (disproof of $\lvert S\rvert = 34$ across all $121$ cases) | $D_{\mathrm{mono}}(22) = 33$ | $121/121$ canonical $D_0$ shards proven `INFEASIBLE` in `Cadical195` (**3,474,920,910 conflicts**, **387.69 core-hours**) + leaf partition audit (`n22_proof_auditor.py`) + clean-room `--spot-check` / DIMACS `.cnf` & `.drat` export (`n22_endgame_solver.py` v3.3, `n22_drat_certifier.py`) |
| $n = 24$ | $36 \le D_{\mathrm{mono}}(24) \le 37$, $D_{\mathrm{mono}}^{\rho_{180}}(24,0) = 36$ | Exact rational dual $L_{\mathrm{mono}}(24,0) = 2682/71$ + 36-pt $180^\circ$-symmetric witness (`CheckerboardNoThreeInLine.lean`) |
| All even $n = 2m \ge 2$ | $D_{\mathrm{mono}}(2m) \le \frac{3324}{2107}(2m) \approx 1.57760\,(2m)$ | Exact `fractions.Fraction` check over all $1{,}653$ arrangement vertices & all $28$ residue classes $\bmod\ 28$ (`verify_even_bound_3324_2107.py`, $< 0.2\text{ s}$) |

## Trust Boundary Note on the 121-Shard SAT Refutation

Following standard formal-verification distinctions:

* **Algebraic & combinatorial completeness (independently checkable in $< 2$ seconds):** `CheckerboardNoThreeInLine.lean` formalizes weak LP duality, exact rational dual upper bounds, admissible witnesses, unconditional saturation $\lvert S \cap D_0\rvert = \lvert S \cap DP_2\rvert = \lvert S \cap DN_2\rvert = 2$ at $\lvert S\rvert = 34$, and the $231 \to 121$ ($\rho_{180}$, Pochuev July 2026) and $36 \to 21$ ($\sigma_{\mathrm{main}}$) foldings. `n22_proof_auditor.py` recomputes the 61-line dual from scratch and verifies that `n22_shards_checkpoint.jsonl` covers 100% of all $121 \times 36{,}100 = 4{,}368{,}100$ $(DP_2, DN_2)$ pair placements with zero missing subcases.
* **Individual leaf UNSAT certificates (clean-room spot-checking & Binary `.drat` / `.cnf` export):** `n22_proof_auditor.py` checks partition completeness of the logged solver output rather than replaying solver proof traces, because uncompressed DIMACS `.cnf` instances ($\approx 2.8\text{ GB}$ across all micro-shards) and `.drat` refutation traces across $3.475 \times 10^9$ conflicts occupy tens of gigabytes (exceeding GitHub's 100 MB file limit). Instead, `n22_endgame_solver.py` (v3.3) and `n22_drat_certifier.py` provide `--spot-check` to re-solve any shard from scratch without reading the checkpoint, `--cnf-dir` to emit standard DIMACS `.cnf` files for external solvers (`kissat`, `cadical`, `cake_lpr`), and Binary DRAT certificate generation + per-shard `.zip` bundling for external verification via `drat-trim`.

## Repository Contents

* `checkerboard_no_three_in_line_amsart.pdf` — Full preprint typeset in AMS `amsart` format.
* `CheckerboardNoThreeInLine.lean` — Pure Lean 4 (`Init`, zero Mathlib dependencies, zero `sorry`, zero `native_decide`) formalization comprising **62 definitions and 99 theorems** (`1,289` lines).
* `verify_even_bound_3324_2107.py` — Standalone exact rational (`fractions.Fraction`) verifier for Theorem 6.1 proving $D_{\mathrm{mono}}(2m) \le \frac{3324}{2107}(2m)$ for all $m \ge 1$ with zero additive constant.
* `n22_endgame_solver.py` (v3.3) — Multi-process C++ CaDiCaL (`python-sat`) / OR-Tools solver with Bucketed GAC-MDD compilation, 21-way `sym21` micro-sharding, clean-room `--spot-check`, pure-Python DIMACS `--cnf-dir` export, and `--drat-dir` proof logging.
* `n22_drat_certifier.py` — Low-memory, SSD-targeted Binary DRAT refutation certificate generator, per-shard `.zip` bundler, and standalone 2-Watched-Literal RUP/RAT verifier.
* `n22_proof_auditor.py` — Standalone partition-coverage and rational dual verifier (sharing no code with the solver).
* `n22_shards_checkpoint.jsonl` — Complete JSONL refutation log across all 121 canonical $D_0$ shards (`3,474,920,910` conflicts, `1,395,678.1s` CPU time, **SHA-256:** `173db31464c90feab41d42c0988b676a6a218e63101a48c4a6e22b95c7b682ea`).
* `n22_proof_manifest.json` — Archival summary manifest generated by `n22_proof_auditor.py`.

## Quick Verification Commands

1. **Verify the universal even-order bound $D_{\mathrm{mono}}(2m) \le \frac{3324}{2107}(2m)$ in exact rational arithmetic ($< 0.2\text{ s}$, Python 3 standard library only):**

   ```bash
   python verify_even_bound_3324_2107.py
   ```

2. **Verify rational dual & 100% leaf partition coverage across all 121 shards ($< 2\text{ s}$, standard library only):**

   ```bash
   python n22_proof_auditor.py --checkpoint n22_shards_checkpoint.jsonl --out n22_proof_manifest.json
   ```

3. **Clean-room spot-check fast shards from scratch and export standard DIMACS `.cnf` + Binary `.drat` certificates (`< 15\text{ s}`):**

   ```bash
   pip install python-sat ortools
   python n22_endgame_solver.py --self-test
   python n22_drat_certifier.py --self-test
   python n22_endgame_solver.py --spot-check fast3 --subsplit --cnf-dir cnf_out --drat-dir drat_out
   ```

4. **Check all 99 theorems in the Lean 4 kernel (`v4.7+`, zero external packages required):**

   ```bash
   lean CheckerboardNoThreeInLine.lean
   ```