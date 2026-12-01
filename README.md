# CornersDiamond — Formalized $\sqrt{2}$ Improvement for Corner-Free Sets in $[N]^2$

[![Verify CornersDiamond Lean 4 Proof](https://github.com/dhrstrijker/corners-diamond/actions/workflows/verify.yml/badge.svg)](https://github.com/dhrstrijker/corners-diamond/actions/workflows/verify.yml)

A minimal, self-contained proof and end-to-end **Lean 4 (v4.33.1 + Mathlib)** formalization of the sharp lower bound for corner-free subsets of $[N]^2 = \{0, 1, \dots, N-1\}^2$:

$$r_\angle(N) \ge \frac{1}{400000}\,\frac{N^2}{\log_2 N}\,2^{-2\sqrt{\log_2(4/3)}\sqrt{\log_2 N}} \qquad \bigl(2\sqrt{\log_2(4/3)} \approx 1.288468\bigr)$$

and, explicitly, $r_\angle(N) \ge N^2\,2^{-(12885/10000)\sqrt{\log_2 N}}$ for all sufficiently large $N$ — cutting Ben Green's (2021) / Zach Hunter's (2022) constant $2\sqrt{2\log_2(4/3)} \approx 1.822169$ by an exact factor of $\sqrt{2}$.

## Repository Layout

- `paper/main.tex` & `paper/main.pdf`: 5-page standalone manuscript containing both the 10-line continuous Siegel–Voronoi proof and the completely elementary isolated-point modulo-$p$ proof (zero Siegel theorem, zero Voronoi cells, zero gamma function).
- `lean/`: Standalone Lean 4 library (`CornersDiamond`, 5 modules) formalizing the entire elementary proof end-to-end on Mathlib's `Finset (ℕ × ℕ)`.
  - `CornersDiamond/Defs.lean`: `CornerFree` definition + equivalence `cornerFree_iff_int` with Green/Hunter's signed $\mathbb{Z}$-corner definition.
  - `CornersDiamond/LambdaA.lean`: purely finite isolated-point modulo-$p$ reduction (`exists_cornerFree_of_intBall`, zero measure theory).
  - `CornersDiamond/BallCount.lean`: even-dimension unit-cube bounds + 2D-slice cylinder bound (`card_intBall_le_vol`, `card_intBallPairs_ge`).
  - `CornersDiamond/Asymptotics.lean`: parameter selection, Bernoulli bounds, `const_exact_lt_explicit`, `const_sqrt2_ratio`.
  - `CornersDiamond/Main.lean`: `corners_main_asymptotic`, `corners_main_eps`, `corners_main_explicit`.
  - `Statements.lean`: hand-written root-qualified Mathlib type pins for all definitions and headline theorems.
  - `Audit.lean` & `axioms.expected`: `#print axioms` verification for every public declaration (`propext`, `Classical.choice`, `Quot.sound` only).
  - `check.sh`: 6-stage acceptance harness (layout, forbidden words, warning-free build, axioms, statement pins, `leanchecker` kernel replay).
  - `mutants.sh`: 12-mutant adversarial suite testing `check.sh` itself.
- `verify/audit_lambda_a.py`: stdlib-only Python verifier checking all analytic inequalities and exhaustively brute-force checking concrete corner-free sets on $[55]^2$, $[40]^2$, and $[400]^2$.
- `docs/REFEREE_AUDIT.md`: primary-source audit of Green (`2102.11702`), Hunter (`2209.10012`), and Hunter (`2507.05231`) plus full dependency graph.
- `docs/OUTREACH_NOTE.md`: concise verification summary for specialist review.
- `.github/workflows/verify.yml`: clean GitHub Actions CI workflow running `./check.sh` + `leanchecker` and `verify/audit_lambda_a.py`.

## Independent Verification

```bash
cd lean
lake exe cache get   # on a fresh machine without local Mathlib oleans
./check.sh           # runs all 6 stages including leanchecker kernel replay
./mutants.sh         # runs 12 adversarial mutants against check.sh
cd ..
python3 verify/audit_lambda_a.py
```
