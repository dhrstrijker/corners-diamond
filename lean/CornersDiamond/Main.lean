import Mathlib
import CornersDiamond.Defs
import CornersDiamond.LambdaA
import CornersDiamond.BallCount
import CornersDiamond.Asymptotics

namespace CornersDiamond

/-- Main Theorem (sharp asymptotic form): for all sufficiently large `N`, there is a corner-free
subset `A ⊆ [N]^2` of size at least
`(1 / 400000) * (N^2 / log_2 N) * 2 ^ (-2 * √(log_2(4/3)) * √(log_2 N))`. -/
theorem corners_main_asymptotic :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset (ℕ × ℕ),
        A ⊆ Finset.range N ×ˢ Finset.range N ∧
        CornerFree A ∧
        (1 / 400000 : ℝ) * ((N : ℝ) ^ 2 / Real.logb 2 (N : ℝ)) *
          (2 : ℝ) ^ (-(2 * Real.sqrt (Real.logb 2 (4 / 3 : ℝ))) * Real.sqrt (Real.logb 2 (N : ℝ)))
          ≤ ((A.card : ℕ) : ℝ) := by
  refine ⟨Nat.ceil ((2 : ℝ) ^ (2560000 : ℝ)), fun N hN => ?_⟩
  have h2pow_le : (2 : ℝ) ^ (2560000 : ℝ) ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have h2_le_real : (2 : ℝ) ≤ (N : ℝ) := by
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (2560000 : ℝ) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ (2560000 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact le_trans h1 h2pow_le
  have hN2 : 2 ≤ N := by exact_mod_cast h2_le_real
  have hlogN : (2560000 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2pow_le
    rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hmono
  obtain ⟨p, m, R, r', hp, hNp, hm2, h2R, hM, hr'_pos, hr'_le, hbound⟩ :=
    params_and_bound hN2 hlogN
  have hD1 : 1 ≤ 2 * m := by omega
  obtain ⟨A, hAsub, hAcf, hAcard⟩ :=
    exists_cornerFree_of_intBall hp hNp hD1 h2R hM
  have hpairs := card_intBallPairs_ge hm2 R hr'_pos hr'_le
  have hAcard_real :
      (N : ℝ) ^ 2 * ((intBallPairs (2 * m) R).card : ℝ) ≤
        3 * (p : ℝ) ^ 2 * (4 * (R : ℝ) ^ 2 + 1) * ((A.card : ℕ) : ℝ) := by
    exact_mod_cast hAcard
  have hden_pos : (0 : ℝ) < 3 * (p : ℝ) ^ 2 * (4 * (R : ℝ) ^ 2 + 1) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    positivity
  have hcomb :
      (1 / 400000 : ℝ) * ((N : ℝ) ^ 2 / Real.logb 2 (N : ℝ)) *
        (2 : ℝ) ^ (-(2 * Real.sqrt (Real.logb 2 (4 / 3 : ℝ))) * Real.sqrt (Real.logb 2 (N : ℝ)))
        * (3 * (p : ℝ) ^ 2 * (4 * (R : ℝ) ^ 2 + 1)) ≤
      ((A.card : ℕ) : ℝ) * (3 * (p : ℝ) ^ 2 * (4 * (R : ℝ) ^ 2 + 1)) := by
    calc
      (1 / 400000 : ℝ) * ((N : ℝ) ^ 2 / Real.logb 2 (N : ℝ)) *
          (2 : ℝ) ^ (-(2 * Real.sqrt (Real.logb 2 (4 / 3 : ℝ))) * Real.sqrt (Real.logb 2 (N : ℝ)))
          * (3 * (p : ℝ) ^ 2 * (4 * (R : ℝ) ^ 2 + 1))
          ≤ (N : ℝ) ^ 2 *
              ((1 / (60 * (m : ℝ))) * (3 / 4 : ℝ) ^ m *
                (((r') ^ (2 * m) * (Real.pi ^ m / (m.factorial : ℝ))) ^ 2)) := hbound
      _ ≤ (N : ℝ) ^ 2 * ((intBallPairs (2 * m) R).card : ℝ) :=
            mul_le_mul_of_nonneg_left hpairs (by positivity)
      _ ≤ 3 * (p : ℝ) ^ 2 * (4 * (R : ℝ) ^ 2 + 1) * ((A.card : ℕ) : ℝ) := hAcard_real
      _ = ((A.card : ℕ) : ℝ) * (3 * (p : ℝ) ^ 2 * (4 * (R : ℝ) ^ 2 + 1)) := by ring
  exact ⟨A, hAsub, hAcf, le_of_mul_le_mul_right hcomb hden_pos⟩

/-- Main Theorem (`ε`-form): for every `ε > 0` and all sufficiently large `N`, there is a
corner-free subset `A ⊆ [N]^2` of size at least
`N^2 * 2 ^ (-(2 * √(log_2(4/3)) + ε) * √(log_2 N))`. -/
theorem corners_main_eps :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset (ℕ × ℕ),
        A ⊆ Finset.range N ×ˢ Finset.range N ∧
        CornerFree A ∧
        ((N : ℝ) ^ 2) *
          (2 : ℝ) ^ (-(2 * Real.sqrt (Real.logb 2 (4 / 3 : ℝ)) + ε) * Real.sqrt (Real.logb 2 (N : ℝ)))
          ≤ ((A.card : ℕ) : ℝ) := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := corners_main_asymptotic
  set K : ℕ := max 40 (Nat.ceil (27 / ε) + 1)
  refine ⟨max N₁ (Nat.ceil ((2 : ℝ) ^ ((K : ℝ) ^ 4))), fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNK : Nat.ceil ((2 : ℝ) ^ ((K : ℝ) ^ 4)) ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨A, hAsub, hAcf, hAcard⟩ := hN₁ N hN1
  refine ⟨A, hAsub, hAcf, le_trans ?_ hAcard⟩
  set n : ℝ := Real.logb 2 (N : ℝ)
  have hK4_ge : (K : ℝ) ^ 4 ≤ n := by
    have h2pow_le : (2 : ℝ) ^ ((K : ℝ) ^ 4) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hNK)
    have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2pow_le
    rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hmono
  have hK_ge40 : (40 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_max_left 40 _)
  have hK_gt_eps : 27 / ε < (K : ℝ) := by
    have h1 : (Nat.ceil (27 / ε) : ℝ) + 1 ≤ (K : ℝ) := by
      exact_mod_cast (le_max_right 40 (Nat.ceil (27 / ε) + 1))
    have h2 : 27 / ε ≤ (Nat.ceil (27 / ε) : ℝ) := Nat.le_ceil (27 / ε)
    linarith
  have hn_ge1 : (1 : ℝ) ≤ n :=
    le_trans (one_le_pow₀ (by linarith : (1 : ℝ) ≤ (K : ℝ))) hK4_ge
  have hn_pos : 0 < n := by linarith
  set u : ℝ := Real.sqrt (Real.sqrt n)
  have hu_ge_K : (K : ℝ) ≤ u := by
    have h1 : (K : ℝ) ^ 2 ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by positivity) (le_of_lt hn_pos)]
      calc ((K : ℝ) ^ 2) ^ 2 = (K : ℝ) ^ 4 := by ring
        _ ≤ n := hK4_ge
    rw [Real.le_sqrt (by positivity) (Real.sqrt_nonneg n)]
    exact h1
  have hu2_eq : u ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg n)
  have hu_ge1 : (1 : ℝ) ≤ u := by linarith
  have hlog_bound : Real.logb 2 (400000 * n) ≤ ε * Real.sqrt n := by
    have h400 : Real.logb 2 (400000 : ℝ) ≤ 19 := by
      have h1 : (400000 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) := by norm_num
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h1
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h2
      exact_mod_cast h2
    have hlog_mul : Real.logb 2 (400000 * n) = Real.logb 2 (400000 : ℝ) + Real.logb 2 n :=
      Real.logb_mul (by norm_num) (ne_of_gt hn_pos)
    have hlogn : Real.logb 2 n ≤ 8 * u := logb2_le_eight_mul_fourth_root hn_ge1
    have heps_u : 27 < ε * u := by
      have : 27 / ε < u := lt_of_lt_of_le hK_gt_eps hu_ge_K
      rw [div_lt_iff₀ hε] at this
      linarith
    rw [hlog_mul, ← hu2_eq]
    nlinarith
  have hpref : (2 : ℝ) ^ (-(ε * Real.sqrt n)) ≤ (1 / 400000 : ℝ) * (1 / n) := by
    have h1 : 400000 * n ≤ (2 : ℝ) ^ (ε * Real.sqrt n) := by
      have heq : 400000 * n = (2 : ℝ) ^ (Real.logb 2 (400000 * n)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_bound
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have hinv : ((2 : ℝ) ^ (ε * Real.sqrt n))⁻¹ ≤ (400000 * n)⁻¹ :=
      inv_anti₀ (by positivity) h1
    have hrhs : (400000 * n)⁻¹ = (1 / 400000 : ℝ) * (1 / n) := by field_simp
    rwa [hrhs] at hinv
  have hsplit_exp :
      (2 : ℝ) ^ (-(2 * Real.sqrt (Real.logb 2 (4 / 3 : ℝ)) + ε) * Real.sqrt n) =
        (2 : ℝ) ^ (-(ε * Real.sqrt n)) *
        (2 : ℝ) ^ (-(2 * Real.sqrt (Real.logb 2 (4 / 3 : ℝ))) * Real.sqrt n) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rw [hsplit_exp]
  calc
    ((N : ℝ) ^ 2) *
        ((2 : ℝ) ^ (-(ε * Real.sqrt n)) *
          (2 : ℝ) ^ (-(2 * Real.sqrt (Real.logb 2 (4 / 3 : ℝ))) * Real.sqrt n))
        ≤ ((N : ℝ) ^ 2) *
            (((1 / 400000 : ℝ) * (1 / n)) *
              (2 : ℝ) ^ (-(2 * Real.sqrt (Real.logb 2 (4 / 3 : ℝ))) * Real.sqrt n)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hpref (by positivity)
    _ = (1 / 400000 : ℝ) * ((N : ℝ) ^ 2 / n) *
          (2 : ℝ) ^ (-(2 * Real.sqrt (Real.logb 2 (4 / 3 : ℝ))) * Real.sqrt n) := by ring

/-- Main Theorem (explicit numerical form): for all sufficiently large `N`, there is a
corner-free subset `A ⊆ [N]^2` of size at least `N^2 * 2 ^ (-(12885/10000) * √(log_2 N))`. -/
theorem corners_main_explicit :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset (ℕ × ℕ),
        A ⊆ Finset.range N ×ˢ Finset.range N ∧
        CornerFree A ∧
        ((N : ℝ) ^ 2) * (2 : ℝ) ^ (-(12885 / 10000 : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ)))
          ≤ ((A.card : ℕ) : ℝ) := by
  set ε : ℝ := (12885 / 10000 : ℝ) - 2 * Real.sqrt (Real.logb 2 (4 / 3 : ℝ))
  have hε : 0 < ε := sub_pos.mpr const_exact_lt_explicit
  obtain ⟨N₀, hN₀⟩ := corners_main_eps ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨A, hAsub, hAcf, hAcard⟩ := hN₀ N hN
  have heq : 2 * Real.sqrt (Real.logb 2 (4 / 3 : ℝ)) + ε = (12885 / 10000 : ℝ) := by
    simp only [ε]; ring
  rw [heq] at hAcard
  exact ⟨A, hAsub, hAcf, hAcard⟩

end CornersDiamond
