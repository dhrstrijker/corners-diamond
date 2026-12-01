import CornersDiamond

/-!
# Statement pins for CornersDiamond

Every headline definition and theorem of `CornersDiamond` is restated here by hand with explicit
root-qualified Mathlib names and no open namespaces. Compiling `lake env lean Statements.lean`
with zero output confirms that the kernel-checked types in `CornersDiamond` are definitionally
equal to the exact mathematical statements below.
-/

/-! ## Part 1: definitions -/

example (A : Finset (ℕ × ℕ)) :
    CornersDiamond.CornerFree A ↔
      ∀ x y h : ℕ, 0 < h →
        ¬ ((x, y) ∈ A ∧ (x + h, y) ∈ A ∧ (x, y + h) ∈ A) ∧
        ¬ ((x + h, y + h) ∈ A ∧ (x, y + h) ∈ A ∧ (x + h, y) ∈ A) :=
  Iff.rfl

example {D : ℕ} (u : Fin D → ℤ) :
    CornersDiamond.sqNorm u = ∑ i : Fin D, (u i) ^ 2 :=
  rfl

example (D R : ℕ) :
    CornersDiamond.intBall D R =
      (Fintype.piFinset fun _ : Fin D => Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
        (fun u => CornersDiamond.sqNorm u ≤ (R : ℤ) ^ 2) :=
  rfl

example (D R : ℕ) :
    CornersDiamond.intBallPairs D R =
      (CornersDiamond.intBall D R ×ˢ CornersDiamond.intBall D R).filter
        (fun uv => uv.1 + uv.2 ∈ CornersDiamond.intBall D R) :=
  rfl

example {D p : ℕ} (a : Fin D → ZMod p) (u : Fin D → ℤ) :
    CornersDiamond.phi a u = ∑ i : Fin D, a i * (u i : ZMod p) :=
  rfl

/-! ## Part 2: headline theorems -/

/-- Equivalence between `CornerFree` on `ℕ × ℕ` and Green/Hunter's signed `ℤ`-corner definition. -/
example (A : Finset (ℕ × ℕ)) :
    CornersDiamond.CornerFree A ↔
      ∀ x y d : ℤ, d ≠ 0 →
        ¬ (∃ a ∈ A, ((a.1 : ℤ), (a.2 : ℤ)) = (x, y)) ∨
        ¬ (∃ b ∈ A, ((b.1 : ℤ), (b.2 : ℤ)) = (x + d, y)) ∨
        ¬ (∃ c ∈ A, ((c.1 : ℤ), (c.2 : ℤ)) = (x, y + d)) :=
  CornersDiamond.cornerFree_iff_int A

/-- Purely finite isolated-point modulo-`p` corner-free construction. -/
example :
    ∀ {D N p R : ℕ},
      Nat.Prime p → N ≤ p → 1 ≤ D → 2 * R < p →
      9 * (CornersDiamond.intBall D R).card ≤ 2 * p →
      ∃ A : Finset (ℕ × ℕ),
        A ⊆ Finset.range N ×ˢ Finset.range N ∧
        CornersDiamond.CornerFree A ∧
        N ^ 2 * (CornersDiamond.intBallPairs D R).card ≤ 3 * p ^ 2 * (4 * R ^ 2 + 1) * A.card :=
  @CornersDiamond.exists_cornerFree_of_intBall

/-- Upper bound on the integer ball cardinality in even dimension `2 * m`. -/
example :
    ∀ {m : ℕ}, 1 ≤ m → ∀ R : ℕ,
      ((CornersDiamond.intBall (2 * m) R).card : ℝ) ≤
        ((R : ℝ) + Real.sqrt (2 * (m : ℝ))) ^ (2 * m) * (Real.pi ^ m / (m.factorial : ℝ)) :=
  @CornersDiamond.card_intBall_le_vol

/-- Lower bound on the integer ball sum-pair count in even dimension `2 * m`. -/
example :
    ∀ {m : ℕ}, 2 ≤ m → ∀ R : ℕ, ∀ {r' : ℝ},
      0 < r' → r' + 2 * Real.sqrt (2 * (m : ℝ)) ≤ (R : ℝ) →
      (1 / (60 * (m : ℝ))) * (3 / 4 : ℝ) ^ m *
        (((r') ^ (2 * m) * (Real.pi ^ m / (m.factorial : ℝ))) ^ 2) ≤
        ((CornersDiamond.intBallPairs (2 * m) R).card : ℝ) :=
  @CornersDiamond.card_intBallPairs_ge

/-- The sharp constant `2 * √(log_2(4/3))` is strictly below `1.2885`. -/
example : 2 * Real.sqrt (Real.logb (2 : ℝ) (4 / 3 : ℝ)) < (12885 / 10000 : ℝ) :=
  @CornersDiamond.const_exact_lt_explicit

/-- Exact `√2` improvement factor over Ben Green (2021) / Zach Hunter (2022). -/
example :
    (2 * Real.sqrt (2 * Real.logb (2 : ℝ) (4 / 3 : ℝ))) /
      (2 * Real.sqrt (Real.logb (2 : ℝ) (4 / 3 : ℝ))) = Real.sqrt (2 : ℝ) :=
  @CornersDiamond.const_sqrt2_ratio

/-- Main theorem (sharp asymptotic constant `2 * √(log_2(4/3))` with explicit `1/(400000 log_2 N)`). -/
example :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset (ℕ × ℕ),
        A ⊆ Finset.range N ×ˢ Finset.range N ∧
        CornersDiamond.CornerFree A ∧
        (1 / 400000 : ℝ) * ((N : ℝ) ^ 2 / Real.logb (2 : ℝ) (N : ℝ)) *
          (2 : ℝ) ^ (-(2 * Real.sqrt (Real.logb (2 : ℝ) (4 / 3 : ℝ))) * Real.sqrt (Real.logb (2 : ℝ) (N : ℝ)))
          ≤ ((A.card : ℕ) : ℝ) :=
  @CornersDiamond.corners_main_asymptotic

/-- Main theorem (`∀ ε > 0` form). -/
example :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset (ℕ × ℕ),
        A ⊆ Finset.range N ×ˢ Finset.range N ∧
        CornersDiamond.CornerFree A ∧
        ((N : ℝ) ^ 2) *
          (2 : ℝ) ^ (-(2 * Real.sqrt (Real.logb (2 : ℝ) (4 / 3 : ℝ)) + ε) * Real.sqrt (Real.logb (2 : ℝ) (N : ℝ)))
          ≤ ((A.card : ℕ) : ℝ) :=
  @CornersDiamond.corners_main_eps

/-- Main theorem (explicit numerical form `12885 / 10000 < 1.822169`). -/
example :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset (ℕ × ℕ),
        A ⊆ Finset.range N ×ˢ Finset.range N ∧
        CornersDiamond.CornerFree A ∧
        ((N : ℝ) ^ 2) * (2 : ℝ) ^ (-(12885 / 10000 : ℝ) * Real.sqrt (Real.logb (2 : ℝ) (N : ℝ)))
          ≤ ((A.card : ℕ) : ℝ) :=
  @CornersDiamond.corners_main_explicit
