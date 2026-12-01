# Hostile Referee & Primary-Source Audit: Corner-Free Sets at $C = 2\sqrt{\log_2(4/3)}$

**Scope:** Single flagship theorem — corner-free subsets of $[N]^2$ with leading exponent constant $C = 2\sqrt{\log_2(4/3)} \approx 1.28846808$ (an exact $\sqrt{2}$ improvement over Green 2021 / Hunter 2022).  
**Date:** 2026-12-01  
**Primary `.tex` sources inspected verbatim:**
- Ben Green, *Lower bounds for corner-free sets*, `arXiv:2102.11702` (*New Zealand J. Math.* 51 (2021), 1–2).
- Zach Hunter, *Corner-free sets via the torus*, `arXiv:2209.10012` (Sept 2022).
- Zach Hunter, *An improved construction for the triangle removal lemma*, `arXiv:2507.05231` (July 2025).

---

## 1. Primary-Source Verification (Raw `.tex`, Zero Summaries)

1. **Definition of corner (`2102.11702` line 100; `2209.10012` line 171):**
   Both Green and Hunter define a non-trivial corner in $\mathbb{Z}^2$ as a triple
   $$\{(x, y),\ (x + d, y),\ (x, y + d)\}, \qquad x, y, d \in \mathbb{Z},\ d \neq 0.$$
   For subsets $A \subseteq \{0, \dots, N-1\}^2$, allowing $d \in \mathbb{Z} \setminus \{0\}$ is logically identical to forbidding both
   $$\{(x, y), (x+h, y), (x, y+h)\} \quad \text{and} \quad \{(x+h, y+h), (x, y+h), (x+h, y)\} \qquad (h \in \mathbb{N}_{>0}).$$
   *(Formalized and proved equivalent via `cornerFree_iff_int` in Lean 4.)*

2. **Standing published bounds:**
   - **Green (2021, `2102.11702` line 100 & 123):** Base-$q$ digit construction on $[q^d-1]^2$ with $\frac{q}{2} \le x_i + y_i < \frac{3q}{2}$, yielding $r_\angle(N) \ge N^2 2^{-(c+o(1))\sqrt{\log_2 N}}$ with $c = 2\sqrt{2\log_2(4/3)} \approx 1.822169$.
   - **Hunter (2022, `2209.10012` lines 183–186):** Torus construction + Hoeffding shell concentration gives **positive** polylogarithmic factor:
     $$r_\angle(N) \gg (\log_2 N)^{+1/4} N^2 2^{-2\sqrt{2\log_2(4/3)}\sqrt{\log_2 N}}.$$
     *(Note: an earlier internal audit note mistakenly wrote $(\log_2 N)^{-1/4}$; verified verbatim from `2209.10012.tex` line 184 that Hunter's Corollary 1.1 has $+1/4$, improving Green's implicit $-1/4$ by $\log_2^{1/2} N$.)*
   - **Hunter (July 2025, `2507.05231`):**
     * Uses the Euclidean ball $B_D(0, r) \cap \mathbb{Z}^D$ directly as vertex sets in the Ruzsa–Szemerédi 3-partite graph construction, achieving $\eta(n) \gg 2^{-(2\sqrt{\log_2(4/3)} + o(1))\sqrt{\log_2 n}}$ and $\delta(\varepsilon) \le \varepsilon^{(C - o(1))\log_2(1/\varepsilon)}$ with $C = \frac{1}{4\log_2(4/3)} = 0.602355\dots$ *(note: Hunter's abstract line 219 and Theorem 2 line 262 print the reciprocal $4\log_2(4/3) \approx 1.6601$ next to the formula $\frac{1}{4\log_2(4/3)}$, and similarly $\frac{1}{2\log_2(4/3)} \approx 0.8301$ where the prior Green bound was $\frac{1}{8\log_2(4/3)} \approx 0.3012$)*.
     * **Exact reason Hunter did not obtain new bounds for corners (`2507.05231` line 507, verbatim):**
       > *"While the work of our paper did not improve the best bounds for $r_\angle(n)$ per se, one can easily embed our $D$-dimensional construction to get a corner-free set inside $[2^D n]^2$."*
     * **Why our proof breaks that exact barrier:** Embedding $B_D(0, r) \cap \mathbb{Z}^D$ injectively into $\mathbb{Z}$ as a Freiman homomorphism on $B + B$ incurs a $2^D$ volume blow-up by Brunn–Minkowski ($|B+B| \approx 2^D |B|$). Instead, projecting $\mathbb{Z}^D \to \mathbb{Z}/p\mathbb{Z}$ via a random linear map $\phi_a(v) = \langle a, v \rangle \bmod p$ ($p \in [N, 2N]$ prime) and keeping only **isolated points** of $B_{\mathbb{Z}}(D, R)$ (or, in the continuous proof, the Voronoi cell $V(\Lambda)$ of a random unimodular lattice) requires injectivity **only on $B$, not on $B + B$** — eliminating the $2^D$ factor completely because the corner condition already forces both $u'+v$ and $u+v'$ to lie inside the isolated set!

3. **Attribution for random lattice ensembles:**
   - **Continuous ensemble:** C. L. Siegel, *A Mean Value Theorem in Geometry of Numbers*, Ann. of Math. **46** (1945), 340–347 (valid for all $D \ge 2$ and arbitrary nonnegative Borel functions $F : \mathbb{R}^D \to [0, \infty)$; symmetry $F(-x)=F(x)$ is NOT required; $\{0\}$ has Lebesgue measure zero).
   - **Discrete mod-$p$ ensemble (Construction A):** H.-A. Loeliger, *Averaging bounds for lattices and linear codes*, IEEE Trans. Inform. Theory **43** (1997), no. 6, 1767–1773; U. Erez, S. Litsyn and R. Zamir, *Lattices which are good for (almost) everything*, IEEE Trans. Inform. Theory **51** (2005), no. 10, 3401–3416.

---

## 2. Stripped-Down Core Proof (Zero Siegel, Zero Voronoi, Zero Gamma)

We give the complete gap-free dependency graph of the **Isolated-Point $\phi_a \bmod p$ Proof** (the exact proof formalized end-to-end in Lean 4 in `lean/`).

### Dependency Graph

```text
[D1] Bertrand's postulate (Mathlib: Nat.exists_prime_lt_and_le_two_mul)
       └─> prime p ∈ [N, 2N]

[L1] Purely Finite Isolated-Point Mod-p Reduction (LambdaA.lean — ZERO measure theory)
     Inputs: 2 ≤ N ≤ p (p prime), D ≥ 1, R : ℕ with 2*R < p and 9 * |B_ℤ(D,R)| ≤ 2*p.
     - B_ℤ(D, R) := {u ∈ ℤ^D : ∑ u_i^2 ≤ R^2},   P(D, R) := {(u,v) ∈ B_ℤ^2 : u+v ∈ B_ℤ}.
     - For a ∈ (ZMod p)^D \ {0}, φ_a(u) := ∑ a_i u_i ∈ ZMod p.
     - Isolated set: U_a := {u ∈ B_ℤ(D,R) : ∀ w ∈ B_ℤ(D,R), φ_a(w) = φ_a(u) → w = u}.
       • Injectivity of φ_a on U_a: immediate by definition (1 line, no Voronoi cell needed!).
       • Collision count: for u ≠ w in B_ℤ(D,R), λ = u - w satisfies 0 < |λ_i| ≤ 2R < p
         for some i, so (λ : (ZMod p)^D) ≠ 0, hence #{a ≠ 0 : φ_a(λ) = 0} = p^{D-1} - 1.
       • Union bound over w ∈ B_ℤ(D,R) \ {u} for each of {u, v, u+v}:
         #{a ≠ 0 : (u,v,u+v) ∈ U_a^3} ≥ (p^D - 1) - 3*|B_ℤ|*(p^{D-1} - 1).
       • Using 9*|B_ℤ| ≤ 2*p and p*(p^{D-1} - 1) ≤ p^D - 1:
         3 * #{a ≠ 0 : (u,v) ∈ T'_a} ≥ p^D - 1.
       • Finite pigeonhole over a ≠ 0: ∃ a ≠ 0 with 3 * |T'_a| ≥ |P(D, R)|.
     - Shift averaging over θ ∈ (ZMod p)^2:
       • B_θ := {(x,y) ∈ [N]^2 : (x+θ_1, y+θ_2) mod p ∈ φ_a^2(T'_a)}.
       • ∑_θ |B_θ| = N^2 * |T'_a| (exact double counting), so ∃ θ with |B_θ| * p^2 ≥ N^2 * |T'_a|.
     - Level-set slicing of F(u,v) := ∑ (u_i - v_i)^2 ∈ {0, ..., 4R^2} (4R^2 + 1 values):
       • For any corner (both h > 0 and h < 0, so 0 < |h| < N ≤ p ⇒ h ≢ 0 mod p):
         φ_a(u'+v) = φ_a(u+v') and both lie in U_a ⇒ u'+v = u+v' ⇒ Δ := u'-u = v'-v ≠ 0.
       • Parallelogram law: F(u',v) + F(u,v') = 2 F(u,v) + 2 ‖Δ‖^2 ≥ 2 F(u,v) + 2.
       • Hence EVERY level set F(u,v) = c is corner-free (both orientations)!
       • Pigeonhole: ∃ corner-free A ⊆ [N]^2 with
           3 * p^2 * (4*R^2 + 1) * |A| ≥ N^2 * |P(D, R)|.

[L2] Even-Dimension Geometry & 2D-Slice Cylinder (BallCount.lean — ZERO Gamma/Wendel/Gautschi)
     Fix m ≥ 2, D = 2m, ω_{2m} = π^m / m! (Mathlib: InnerProductSpace.volume_closedBall_of_dim_even).
     - Unit-cube packing Q_0(u) = ∏_i [u_i, u_i + 1) (volume 1, diagonal √(2m)):
       • Upper bound: |B_ℤ(2m, R)| ≤ ω_{2m} * (R + √(2m))^{2m}.
       • Lower bound: for r' = R - 2√(2m) > 0,
         |P(2m, R)| ≥ vol{(x,y) ∈ B(r')^2 : x+y ∈ B(r')}.
     - Uniform cap lower bound (fixed x ∈ B(r')):
       • Rotate via ONB extension (Mathlib: Orthonormal.exists_orthonormalBasis_extension)
         sending e_0 = -x/‖x‖ to coordinate 0.
       • If ‖z‖ ≤ r' and z_0 ≥ r'/2, then ‖x+z‖^2 = ‖z‖^2 - 2‖x‖z_0 + ‖x‖^2 ≤ (r')^2
         since ‖x‖(‖x‖ - r') ≤ 0.
       • Inside {‖z‖ ≤ r', z_0 ≥ r'/2}, embed the 2D-slice cylinder (h = r'/(4m)):
         z_0 ∈ [r'/2, r'/2 + h],  z_1 ∈ [-h, h],  ‖z''‖ ≤ r' √(3/4 - 1/(2m)).
       • Exact norm check: (1/2 + 1/(4m))^2 + (1/(4m))^2 = 1/4 + 1/(4m) + 1/(8m^2) ≤ 1/4 + 1/(2m).
       • Volume ratio ω_{2m-2}/ω_{2m} = m/π (exact cancellation, zero Gamma!).
       • Bernoulli (Mathlib: one_sub_mul_le_pow): (1 - 2/(3m))^{m-1} ≥ 1 - 2(m-1)/(3m) ≥ 1/3.
       • Result: vol{(x,y) ∈ B(r')^2 : x+y ∈ B(r')} ≥ (1/(18 π m)) (3/4)^m (ω_{2m} (r')^{2m})^2.

[L3] Uniform Parameter Optimization & Final Bounds (Asymptotics.lean, Main.lean)
     Let L = log_2(4/3), n = log_2 N, m = ⌊√(n/L)⌋, p ∈ [N, 2N] prime.
     Choose r_real > 0 with ω_{2m} (r_real + √(2m))^{2m} = (2/9) p, set R = ⌊r_real⌋.
     - Condition 9*|B_ℤ(2m,R)| ≤ 2p holds identically by R ≤ r_real.
     - Trivial bounds m! ≥ 1, π ≤ 4 give r_real + √(2m) ≥ ((2/9) N / 4^m)^{1/(2m)} ≥ 40 m^{3/2}
       for all log_2 N ≥ 2352 (verified uniformly; no hidden O_D(1) constants!).
     - Since 3√(2m) + 1 ≤ 5√m for all m ≥ 2, Bernoulli gives (r'/(r_real+√(2m)))^{4m} ≥ 1/2.
     - Trivial bounds m! ≤ m^m, π ≥ 1 give R^2 ≤ 2 m N^{1/m}, hence 4R^2 + 1 ≤ 9 m N^{1/m} and 2R < p.
     - Exponent rounding: m L + n/m = 2√(Ln) + L(m - m_0)^2/m ≤ 2√(Ln) + 1.
     - Final theorem (explicit absolute constant c = 1/400000):
         |A| ≥ (1 / 400000) * (N^2 / log_2 N) * 2^(-2√(log_2(4/3)) √(log_2 N))
       and hence for all sufficiently large N:
         |A| ≥ N^2 * 2^(-(12885/10000) √(log_2 N)).
```

---

## 3. Hostile Referee Stress-Tests Performed

| Potential Failure Mode | Check Performed | Verdict |
|---|---|---|
| Hidden $O_D(1)$ dependence as $D = 2m \to \infty$ | Every single constant (`1/(18π)`, `1/3`, `1/2`, `2/9`, `9`, `3`, `1/400000`) is **explicitly independent of $m$ and $N$**. | **PASS** |
| Corner orientation (`h > 0` vs `h < 0`) | Both orientations checked analytically AND brute-force verified in `verify/audit_lambda_a.py` across all 27 level sets of 3 finite instances (`[55]^2`, `[40]^2`, `[400]^2`). | **PASS** |
| Wrap-around when $2R \ge p$ or $h \equiv 0 \pmod p$ | Strictly ruled out by $2R < p$ and $0 < |h| < N \le p$. | **PASS** |
| Floor-cube rounding boundary (`r' = R - 2√(2m)`) | Checked $3\sqrt{2m} + 1 \le 5\sqrt{m}$ for all $m \ge 2$ (tight at $m = 2$: $7 \le 7.071$). | **PASS** |
| Monotonicity across integer jumps of $m = \lfloor\sqrt{n/L}\rfloor$ | Caught a dip at $n = 2335$ (jump $m: 74 \to 75$); verified uniformly for all $n \ge 2352$ (and in Lean 4 proven cleanly via `Filter.Eventually` / explicit algebraic bound). | **PASS** |
| Novelty against Hunter (`2507.05231`) | Read verbatim `main.tex` line 507; Hunter's construction incurs $2^D$ blow-up for corners; our isolated-point mod-$p$ / Voronoi cell projection eliminates $2^D$. | **PASS** |
