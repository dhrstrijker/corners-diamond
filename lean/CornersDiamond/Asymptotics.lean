import Mathlib
import CornersDiamond.BallCount

namespace CornersDiamond

/-- `1 / 3 < log_2(4 / 3)` (since `2 < (4 / 3)^3 = 64 / 27`). -/
theorem one_third_lt_logb2_four_thirds : (1 / 3 : ℝ) < Real.logb 2 (4 / 3 : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, lt_div_iff₀ hlog2]
  have hpow : (2 : ℝ) < (4 / 3 : ℝ) ^ (3 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by norm_num) hpow
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- `1 / 4 < log_2(4 / 3)`. -/
theorem one_fourth_lt_logb2_four_thirds : (1 / 4 : ℝ) < Real.logb 2 (4 / 3 : ℝ) := by
  linarith [one_third_lt_logb2_four_thirds]

/-- `log_2(4 / 3) < 149 / 359` (from the exact integer inequality `2 ^ 569 < 3 ^ 359`). -/
theorem logb2_four_thirds_lt_rational : Real.logb 2 (4 / 3 : ℝ) < (149 / 359 : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, div_lt_iff₀ hlog2]
  have hnat : (2 : ℕ) ^ 569 < (3 : ℕ) ^ 359 := by
    have h1 : (2 : ℕ) ^ 569 = (2 ^ 64) ^ 8 * 2 ^ 57 := by rw [← pow_mul, ← pow_add]
    have h2 : (3 : ℕ) ^ 359 = (3 ^ 64) ^ 5 * 3 ^ 39 := by rw [← pow_mul, ← pow_add]
    rw [h1, h2]
    norm_num
  have hreal : (2 : ℝ) ^ (569 : ℕ) < (3 : ℝ) ^ (359 : ℕ) := by exact_mod_cast hnat
  have hpow : (4 / 3 : ℝ) ^ (359 : ℕ) < (2 : ℝ) ^ (149 : ℕ) := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    have h4 : (4 : ℝ) ^ (359 : ℕ) = (2 : ℝ) ^ (149 : ℕ) * (2 : ℝ) ^ (569 : ℕ) := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, ← pow_mul, ← pow_add]
    rw [h4]
    exact mul_lt_mul_of_pos_left hreal (by positivity)
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- `log_2(4 / 3) < 1 / 2`. -/
theorem logb2_four_thirds_lt_half : Real.logb 2 (4 / 3 : ℝ) < (1 / 2 : ℝ) := by
  linarith [logb2_four_thirds_lt_rational]

/-- The exact Voronoi / Euclidean-ball constant `2 * √(log_2(4/3))` is strictly below `1.2885`. -/
theorem const_exact_lt_explicit :
    2 * Real.sqrt (Real.logb 2 (4 / 3 : ℝ)) < (12885 / 10000 : ℝ) := by
  have h1 : Real.logb 2 (4 / 3 : ℝ) < (12885 / 20000 : ℝ) ^ 2 := by
    have hrat := logb2_four_thirds_lt_rational
    have hcmp : (149 / 359 : ℝ) < (12885 / 20000 : ℝ) ^ 2 := by norm_num
    linarith
  have hsqrt : Real.sqrt (Real.logb 2 (4 / 3 : ℝ)) < (12885 / 20000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    exact h1
  linarith

/-- Exact `√2` improvement factor over Ben Green (2021) / Zach Hunter (2022). -/
theorem const_sqrt2_ratio :
    (2 * Real.sqrt (2 * Real.logb 2 (4 / 3 : ℝ))) /
      (2 * Real.sqrt (Real.logb 2 (4 / 3 : ℝ))) = Real.sqrt 2 := by
  have hLpos : 0 < Real.logb 2 (4 / 3 : ℝ) := by linarith [one_fourth_lt_logb2_four_thirds]
  have hspos : 0 < Real.sqrt (Real.logb 2 (4 / 3 : ℝ)) := Real.sqrt_pos.mpr hLpos
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hne : 2 * Real.sqrt (Real.logb 2 (4 / 3 : ℝ)) ≠ 0 := by positivity
  field_simp [hne]

/-- Elementary upper bound `log_2(x) ≤ 8 * x^(1/4)` for `x ≥ 1` (zero `rpow`, zero calculus). -/
theorem logb2_le_eight_mul_fourth_root {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 x ≤ 8 * Real.sqrt (Real.sqrt x) := by
  set u : ℝ := Real.sqrt (Real.sqrt x)
  have hx0 : 0 ≤ x := by linarith
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hu4 : u ^ 4 = x := by
    have h1 : u ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
    calc
      u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [h1]
      _ = x := Real.sq_sqrt hx0
  have hlog_u : Real.log u ≤ u := by
    have := Real.log_le_sub_one_of_pos hu_pos
    linarith
  have hlog_x : Real.log x ≤ 4 * u := by
    rw [← hu4, Real.log_pow]
    push_cast
    linarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  rw [Real.logb, div_le_iff₀ hlog2_pos]
  nlinarith

private lemma sixteen_sq_lt_two_pow {x : ℝ} (hx : 1600 ≤ x) :
    16 * x < (2 : ℝ) ^ x := by
  have h2pow : ∀ k : ℕ, 2 * (k : ℝ) ^ 2 < (2 : ℝ) ^ k ∨ k ≤ 6 := by
    intro k
    induction k with
    | zero => right; omega
    | succ j ih =>
      by_cases hj : j ≤ 5
      · right; omega
      · left
        by_cases hj6 : j = 6
        · subst hj6; norm_num
        · have hj_ge7 : 7 ≤ j := by omega
          rcases ih with hlt | hle
          · have : (2 : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (2 * (j : ℝ) ^ 2) := by
              push_cast
              have : (7 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge7
              nlinarith
            rw [pow_succ (2 : ℝ) j]
            linarith
          · omega
  set K : ℕ := ⌊x⌋₊
  have hK_ge : 1600 ≤ K := Nat.le_floor hx
  have hK_le : (K : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (K : ℝ) + 1 := Nat.lt_floor_add_one x
  have hK_pow : 2 * (K : ℝ) ^ 2 < (2 : ℝ) ^ K := by
    rcases h2pow K with hlt | hle
    · exact hlt
    · omega
  have h2K_le : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ x := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hK_le
  have h16_lt : 16 * x ≤ 2 * (K : ℝ) ^ 2 := by
    have hK1600 : (1600 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge
    nlinarith
  linarith

private lemma rad_lower_bound {N p m : ℕ} {n u : ℝ}
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hn_eq : n = Real.logb 2 (N : ℝ))
    (hu_eq : u = Real.sqrt (Real.sqrt n)) (hu_ge : 40 ≤ u)
    (hNp : (N : ℝ) ≤ (p : ℝ)) (hm_ge2 : 2 ≤ m) (hm_le : (m : ℝ) ≤ 2 * u ^ 2) :
    40 * (m : ℝ) ^ 2 ≤
      ((2 / 9 : ℝ) * (p : ℝ) * (m.factorial : ℝ) / Real.pi ^ m) ^ ((1 : ℝ) / (2 * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn_ge : (2560000 : ℝ) ≤ n := by
    have hu4 : u ^ 4 = n := by
      rw [hu_eq]
      have hn_nn : 0 ≤ n := by
        rw [hn_eq]
        exact Real.logb_nonneg (by norm_num) (by
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by
            by_contra h
            have h0 : N = 0 := by omega
            subst h0; simp at hN_pos)
          exact this)
      calc
        Real.sqrt (Real.sqrt n) ^ 4 = (Real.sqrt (Real.sqrt n) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt n) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg n)]
        _ = n := Real.sq_sqrt hn_nn
    nlinarith [sq_nonneg (u - 40)]
  have hn_pos : 0 < n := by linarith
  have hu4_eq : u ^ 4 = n := by
    rw [hu_eq]
    calc
      Real.sqrt (Real.sqrt n) ^ 4 = (Real.sqrt (Real.sqrt n) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt n) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg n)]
      _ = n := Real.sq_sqrt (le_of_lt hn_pos)
  set target : ℝ := (2 / 9 : ℝ) * (p : ℝ) * (m.factorial : ℝ) / Real.pi ^ m
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le hN_pos hNp
  have htarget_pos : 0 < target := by
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have hpi : (0 : ℝ) < Real.pi ^ m := by positivity
    positivity
  set rad : ℝ := target ^ ((1 : ℝ) / (2 * (m : ℝ)))
  have hrad_pos : 0 < rad := Real.rpow_pos_of_pos htarget_pos _
  have hrad_pow : rad ^ (2 * m) = target := by
    rw [← Real.rpow_natCast rad (2 * m), ← Real.rpow_mul (le_of_lt htarget_pos)]
    have hexp : (1 : ℝ) / (2 * (m : ℝ)) * ((2 * m : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [hexp, Real.rpow_one]
  have hpow_le : (40 * (m : ℝ) ^ 2) ^ (2 * m) ≤ rad ^ (2 * m) := by
    rw [hrad_pow]
    have hfac1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hpi4 : Real.pi ^ m ≤ (4 : ℝ) ^ m := by
      apply pow_le_pow_left₀ (le_of_lt Real.pi_pos)
      linarith [Real.pi_lt_four]
    have hrhs_ge : (1 / 8 : ℝ) * (N : ℝ) / (4 : ℝ) ^ m ≤ target := by
      simp only [target]
      calc
        (1 / 8 : ℝ) * (N : ℝ) / (4 : ℝ) ^ m
            ≤ (2 / 9 : ℝ) * (p : ℝ) * 1 / (4 : ℝ) ^ m := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              nlinarith
        _ ≤ (2 / 9 : ℝ) * (p : ℝ) * (m.factorial : ℝ) / Real.pi ^ m := by
              apply div_le_div₀ (by positivity) _ (by positivity) hpi4
              exact mul_le_mul_of_nonneg_left hfac1 (by positivity)
    have hN_eq : (N : ℝ) = (2 : ℝ) ^ n := by
      rw [hn_eq]
      exact (Real.rpow_logb (by norm_num) (by norm_num) hN_pos).symm
    have hrhs_rpow : (2 : ℝ) ^ (n - 3 - 2 * (m : ℝ)) ≤ (1 / 8 : ℝ) * (N : ℝ) / (4 : ℝ) ^ m := by
      rw [hN_eq]
      have h4m : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * (m : ℝ)) := by
        rw [← Real.rpow_natCast (4 : ℝ) m, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h8 : (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) := by norm_num
      rw [h4m, h8, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith
    have hlhs_le : (40 * (m : ℝ) ^ 2) ^ (2 * m) ≤ (2 : ℝ) ^ (n - 3 - 2 * (m : ℝ)) := by
      have hbase : (40 * (m : ℝ) ^ 2) ^ 2 ≤ (2 : ℝ) ^ (15 + 16 * u) := by
        have h1 : (40 * (m : ℝ) ^ 2) ^ 2 = 1600 * (m : ℝ) ^ 4 := by ring
        have hm4 : (m : ℝ) ^ 4 ≤ (2 * u ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) hm_le 4
        have h2 : (2 * u ^ 2) ^ 4 = 16 * n ^ 2 := by
          calc (2 * u ^ 2) ^ 4 = 16 * (u ^ 4) ^ 2 := by ring
            _ = 16 * n ^ 2 := by rw [hu4_eq]
        have h3 : 1600 * (m : ℝ) ^ 4 ≤ 25600 * n ^ 2 := by linarith
        have h25600 : (25600 : ℝ) ≤ (2 : ℝ) ^ (15 : ℝ) := by norm_num
        have hn_rpow : n ^ 2 ≤ (2 : ℝ) ^ (16 * u) := by
          have hlogn : Real.logb 2 n ≤ 8 * u := by
            rw [hu_eq]
            exact logb2_le_eight_mul_fourth_root (by linarith)
          have hn_eq' : n = (2 : ℝ) ^ (Real.logb 2 n) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
          calc
            n ^ 2 = ((2 : ℝ) ^ (Real.logb 2 n)) ^ (2 : ℕ) := by rw [← hn_eq']
            _ = (2 : ℝ) ^ (Real.logb 2 n * (2 : ℝ)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                    Nat.cast_ofNat]
            _ ≤ (2 : ℝ) ^ (16 * u) := by
                  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  linarith
        calc
          (40 * (m : ℝ) ^ 2) ^ 2 = 1600 * (m : ℝ) ^ 4 := h1
          _ ≤ 25600 * n ^ 2 := h3
          _ ≤ (2 : ℝ) ^ (15 : ℝ) * (2 : ℝ) ^ (16 * u) :=
                mul_le_mul h25600 hn_rpow (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (15 + 16 * u) := (Real.rpow_add (by norm_num) _ _).symm
      calc
        (40 * (m : ℝ) ^ 2) ^ (2 * m) = ((40 * (m : ℝ) ^ 2) ^ 2) ^ m := by rw [pow_mul]
        _ ≤ ((2 : ℝ) ^ (15 + 16 * u)) ^ m := pow_le_pow_left₀ (by positivity) hbase m
        _ = (2 : ℝ) ^ ((15 + 16 * u) * (m : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ (2 : ℝ) ^ (n - 3 - 2 * (m : ℝ)) := by
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              have hprod : (15 + 16 * u) * (m : ℝ) ≤ (15 + 16 * u) * (2 * u ^ 2) :=
                mul_le_mul_of_nonneg_left hm_le (by positivity)
              have hpoly : 34 * u ^ 2 + 32 * u ^ 3 + 3 ≤ u ^ 4 := by
                nlinarith [sq_nonneg (u - 40)]
              linarith
    exact le_trans hlhs_le (le_trans hrhs_rpow hrhs_ge)
  by_contra hlt
  push Not at hlt
  have hstrict : rad ^ (2 * m) < (40 * (m : ℝ) ^ 2) ^ (2 * m) :=
    pow_lt_pow_left₀ hlt (le_of_lt hrad_pos) (by omega : 2 * m ≠ 0)
  linarith

private lemma exponent_rounding_bound {N m : ℕ} {L m₀ : ℝ}
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hL_pos : 0 < L) (hL_lt : L < 1 / 2)
    (hL_eq : L = Real.logb 2 (4 / 3 : ℝ))
    (hm_ge2 : 2 ≤ m) (hm₀_sq : m₀ ^ 2 = Real.logb 2 (N : ℝ) / L)
    (hm_le : (m : ℝ) ≤ m₀) (hm₀_lt : m₀ < (m : ℝ) + 1) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * Real.sqrt L) * Real.sqrt (Real.logb 2 (N : ℝ))) ≤
      (3 / 4 : ℝ) ^ m * ((N : ℝ) ^ ((1 : ℝ) / (m : ℝ)))⁻¹ := by
  set n : ℝ := Real.logb 2 (N : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge2_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
  have h34_eq : (3 / 4 : ℝ) ^ m = (2 : ℝ) ^ (-((m : ℝ) * L)) := by
    have h43 : (4 / 3 : ℝ) = (2 : ℝ) ^ L := by
      rw [hL_eq]
      exact (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 4 / 3)).symm
    have h34 : (3 / 4 : ℝ) = ((4 / 3 : ℝ))⁻¹ := by norm_num
    rw [h34, h43, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hNinv_eq : ((N : ℝ) ^ ((1 : ℝ) / (m : ℝ)))⁻¹ = (2 : ℝ) ^ (-(n / (m : ℝ))) := by
    have hN_eq : (N : ℝ) = (2 : ℝ) ^ n := (Real.rpow_logb (by norm_num) (by norm_num) hN_pos).symm
    rw [hN_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  rw [h34_eq, hNinv_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
  rw [hhalf, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hm₀_nn : 0 ≤ m₀ := by linarith
  have hsq_id : (m : ℝ) * L + n / (m : ℝ) - 2 * Real.sqrt L * Real.sqrt n =
      L * ((m : ℝ) - m₀) ^ 2 / (m : ℝ) := by
    have hn_eq : n = L * m₀ ^ 2 := by
      rw [hm₀_sq]
      field_simp
    have hprod_sqrt : Real.sqrt L * Real.sqrt n = L * m₀ := by
      rw [← Real.sqrt_mul (le_of_lt hL_pos), hn_eq]
      have : L * (L * m₀ ^ 2) = (L * m₀) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by positivity)]
    rw [mul_assoc (2 : ℝ), hprod_sqrt, hn_eq]
    field_simp
    ring
  have hdiff_le1 : ((m : ℝ) - m₀) ^ 2 ≤ 1 := by
    have h1 : 0 ≤ m₀ - (m : ℝ) := by linarith
    have h2 : m₀ - (m : ℝ) < 1 := by linarith
    nlinarith
  have herr : L * ((m : ℝ) - m₀) ^ 2 / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm_pos]
    nlinarith
  linarith

private lemma radius_sq_upper_bound {N p m R : ℕ} {rad : ℝ}
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hm_ge2 : 2 ≤ m) (hp_le : (p : ℝ) ≤ 2 * (N : ℝ))
    (hR_le : (R : ℝ) ≤ rad)
    (hrad_pow : rad ^ (2 * m) = (2 / 9 : ℝ) * (p : ℝ) * (m.factorial : ℝ) / Real.pi ^ m) :
    (R : ℝ) ^ 2 ≤ 2 * (m : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hp_pos : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hpow_m : ((R : ℝ) ^ 2) ^ m ≤ (2 * (m : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (m : ℝ))) ^ m := by
    rw [← pow_mul]
    have hR2m : (R : ℝ) ^ (2 * m) ≤ rad ^ (2 * m) :=
      pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le (2 * m)
    have hfac_le : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
      exact_mod_cast Nat.factorial_le_pow m
    have hpi_ge1 : (1 : ℝ) ≤ Real.pi ^ m := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have h2_le_2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ m)
      simpa using this
    have hrhs_expand :
        (2 * (m : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (m : ℝ))) ^ m =
          (2 : ℝ) ^ m * (m : ℝ) ^ m * (N : ℝ) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / (m : ℝ))) m,
        ← Real.rpow_mul (le_of_lt hN_pos)]
      have : (1 : ℝ) / (m : ℝ) * (m : ℝ) = 1 := by field_simp
      rw [this, Real.rpow_one]
    rw [hrhs_expand]
    have hfac_nn : (0 : ℝ) ≤ (m.factorial : ℝ) := Nat.cast_nonneg _
    have hm_pow_nn : (0 : ℝ) ≤ (m : ℝ) ^ m := pow_nonneg (le_of_lt hm_pos) m
    calc
      (R : ℝ) ^ (2 * m) ≤ rad ^ (2 * m) := hR2m
      _ = (2 / 9 : ℝ) * (p : ℝ) * (m.factorial : ℝ) / Real.pi ^ m := hrad_pow
      _ ≤ (2 / 9 : ℝ) * (p : ℝ) * (m.factorial : ℝ) :=
            div_le_self (mul_nonneg (mul_nonneg (by norm_num) hp_pos) hfac_nn) hpi_ge1
      _ ≤ (2 * (N : ℝ)) * (m : ℝ) ^ m := by
            have h1 : (2 / 9 : ℝ) * (p : ℝ) ≤ 2 * (N : ℝ) := by linarith
            exact mul_le_mul h1 hfac_le hfac_nn (by linarith)
      _ = 2 * (m : ℝ) ^ m * (N : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ m * (m : ℝ) ^ m * (N : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le_2m hm_pow_nn)
              (le_of_lt hN_pos)
  by_contra hlt
  push Not at hlt
  have hstrict : (2 * (m : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (m : ℝ))) ^ m < ((R : ℝ) ^ 2) ^ m :=
    pow_lt_pow_left₀ hlt (by positivity) (by omega : m ≠ 0)
  linarith

private lemma two_mul_radius_lt_prime {N p m R : ℕ} {n u : ℝ}
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hn_eq : n = Real.logb 2 (N : ℝ))
    (hu_ge : 40 ≤ u) (hu4 : u ^ 4 = n) (hNp : (N : ℝ) ≤ (p : ℝ))
    (hm_ge_u2 : u ^ 2 ≤ (m : ℝ)) (hm_le_2u2 : (m : ℝ) ≤ 2 * u ^ 2)
    (hR2_le : (R : ℝ) ^ 2 ≤ 2 * (m : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (m : ℝ))) :
    2 * R < p := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith
  have hN_eq : (N : ℝ) = (2 : ℝ) ^ n := by
    rw [hn_eq]
    exact (Real.rpow_logb (by norm_num) (by norm_num) hN_pos).symm
  have hN_pow_le : (N : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ (2 : ℝ) ^ (u ^ 2) := by
    rw [hN_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [mul_one_div, div_le_iff₀ hm_pos]
    have hmul : u ^ 2 * u ^ 2 ≤ u ^ 2 * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hm_ge_u2 (sq_nonneg u)
    have h4 : u ^ 2 * u ^ 2 = n := by rw [← hu4]; ring
    linarith
  have h16 : 16 * u ^ 2 < (2 : ℝ) ^ (u ^ 2) := sixteen_sq_lt_two_pow (by nlinarith)
  have h4R2 : 4 * (R : ℝ) ^ 2 < (N : ℝ) ^ 2 := by
    calc
      4 * (R : ℝ) ^ 2 ≤ 8 * (m : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by linarith
      _ ≤ 8 * (2 * u ^ 2) * (2 : ℝ) ^ (u ^ 2) := by
            apply mul_le_mul _ hN_pow_le (by positivity) (by positivity)
            linarith
      _ = (16 * u ^ 2) * (2 : ℝ) ^ (u ^ 2) := by ring
      _ < (2 : ℝ) ^ (u ^ 2) * (2 : ℝ) ^ (u ^ 2) :=
            mul_lt_mul_of_pos_right h16 (by positivity)
      _ = (2 : ℝ) ^ (2 * u ^ 2) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
      _ ≤ (2 : ℝ) ^ (2 * n) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have hu2 : 1 ≤ u ^ 2 := by nlinarith
            have hmul : u ^ 2 * 1 ≤ u ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_left hu2 (sq_nonneg u)
            have h4 : u ^ 2 * u ^ 2 = u ^ 4 := by ring
            linarith
      _ = (N : ℝ) ^ 2 := by
            rw [hN_eq, ← Real.rpow_natCast ((2 : ℝ) ^ n) 2,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_ofNat, mul_comm n 2]
  have h4R2_p : (2 * (R : ℝ)) ^ 2 < (p : ℝ) ^ 2 := by nlinarith
  have hreal : 2 * (R : ℝ) < (p : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) R]
  exact_mod_cast hreal

private lemma final_algebra_assembly {N p m R : ℕ} {n L r' rad : ℝ}
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hn_pos : 0 < n) (hp_pos : (0 : ℝ) < (p : ℝ))
    (hm_ge2 : 2 ≤ m) (hN1 : 1 ≤ N)
    (hR2_le : (R : ℝ) ^ 2 ≤ 2 * (m : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (m : ℝ)))
    (hm2_le : (m : ℝ) ^ 2 ≤ 3 * n)
    (hrad_pos : 0 < rad)
    (hrad_vol : rad ^ (2 * m) * (Real.pi ^ m / (m.factorial : ℝ)) = (2 / 9 : ℝ) * (p : ℝ))
    (hratio_pow : (1 / 2 : ℝ) ≤ (r' / rad) ^ (4 * m))
    (hexp_bound : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * Real.sqrt L) * Real.sqrt n) ≤
      (3 / 4 : ℝ) ^ m * ((N : ℝ) ^ ((1 : ℝ) / (m : ℝ)))⁻¹) :
    (1 / 400000 : ℝ) * ((N : ℝ) ^ 2 / n) *
      (2 : ℝ) ^ (-(2 * Real.sqrt L) * Real.sqrt n)
      * (3 * (p : ℝ) ^ 2 * (4 * (R : ℝ) ^ 2 + 1)) ≤
      (N : ℝ) ^ 2 *
        ((1 / (60 * (m : ℝ))) * (3 / 4 : ℝ) ^ m *
          (((r') ^ (2 * m) * (Real.pi ^ m / (m.factorial : ℝ))) ^ 2)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge2_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
  have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := Real.rpow_pos_of_pos hN_pos _
  have h4R2_1 : 4 * (R : ℝ) ^ 2 + 1 ≤ 9 * (m : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
    have hNpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (m : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hN1) (by positivity)
    nlinarith
  have hvol_sq : (2 / 81 : ℝ) * (p : ℝ) ^ 2 ≤
      ((r') ^ (2 * m) * (Real.pi ^ m / (m.factorial : ℝ))) ^ 2 := by
    have hrad_ne : rad ^ (4 * m) ≠ 0 := pow_ne_zero _ (ne_of_gt hrad_pos)
    have h4m : (r' / rad) ^ (4 * m) * (rad ^ (2 * m)) ^ 2 = ((r') ^ (2 * m)) ^ 2 := by
      rw [div_pow, ← pow_mul rad, show 2 * m * 2 = 4 * m by ring,
        div_mul_cancel₀ _ hrad_ne, ← pow_mul r', show 2 * m * 2 = 4 * m by ring]
    have hfac_eq :
        ((r') ^ (2 * m) * (Real.pi ^ m / (m.factorial : ℝ))) ^ 2 =
          (r' / rad) ^ (4 * m) * (rad ^ (2 * m) * (Real.pi ^ m / (m.factorial : ℝ))) ^ 2 := by
      calc
        ((r') ^ (2 * m) * (Real.pi ^ m / (m.factorial : ℝ))) ^ 2
            = ((r') ^ (2 * m)) ^ 2 * (Real.pi ^ m / (m.factorial : ℝ)) ^ 2 := by ring
        _ = ((r' / rad) ^ (4 * m) * (rad ^ (2 * m)) ^ 2) *
              (Real.pi ^ m / (m.factorial : ℝ)) ^ 2 := by rw [← h4m]
        _ = (r' / rad) ^ (4 * m) * (rad ^ (2 * m) * (Real.pi ^ m / (m.factorial : ℝ))) ^ 2 := by
              ring
    rw [hfac_eq, hrad_vol]
    have : (2 / 81 : ℝ) * (p : ℝ) ^ 2 = (1 / 2 : ℝ) * ((2 / 9 : ℝ) * (p : ℝ)) ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hratio_pow (sq_nonneg _)
  have hmul_Npow :
      (2 : ℝ) ^ (-(2 * Real.sqrt L) * Real.sqrt n) * (N : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤
        2 * (3 / 4 : ℝ) ^ m := by
    have h1 := mul_le_mul_of_nonneg_right hexp_bound (le_of_lt hNpow_pos)
    rw [mul_assoc ((3 / 4 : ℝ) ^ m), inv_mul_cancel₀ (ne_of_gt hNpow_pos), mul_one] at h1
    linarith
  have hm_over_n : (m : ℝ) / n ≤ 3 / (m : ℝ) := by
    rw [div_le_div_iff₀ hn_pos hm_pos]
    nlinarith
  have hconst_num : ((1 / 400000 : ℝ) * 27 * 3) * 2 ≤ ((1 / 60 : ℝ) * (2 / 81 : ℝ)) := by
    norm_num
  have hstep1 :
      (1 / 400000 : ℝ) * ((N : ℝ) ^ 2 / n) *
        (2 : ℝ) ^ (-(2 * Real.sqrt L) * Real.sqrt n) *
        (3 * (p : ℝ) ^ 2 * (4 * (R : ℝ) ^ 2 + 1))
      ≤ (1 / 400000 : ℝ) * ((N : ℝ) ^ 2 / n) *
          (2 : ℝ) ^ (-(2 * Real.sqrt L) * Real.sqrt n) *
          (3 * (p : ℝ) ^ 2 * (9 * (m : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (m : ℝ)))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left h4R2_1 (by positivity)
  have hstep2 :
      (1 / 400000 : ℝ) * ((N : ℝ) ^ 2 / n) *
        (2 : ℝ) ^ (-(2 * Real.sqrt L) * Real.sqrt n) *
        (3 * (p : ℝ) ^ 2 * (9 * (m : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (m : ℝ))))
      ≤ (N : ℝ) ^ 2 *
          ((1 / (60 * (m : ℝ))) * (3 / 4 : ℝ) ^ m * ((2 / 81 : ℝ) * (p : ℝ) ^ 2)) := by
    calc
      (1 / 400000 : ℝ) * ((N : ℝ) ^ 2 / n) *
          (2 : ℝ) ^ (-(2 * Real.sqrt L) * Real.sqrt n) *
          (3 * (p : ℝ) ^ 2 * (9 * (m : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (m : ℝ))))
          = (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((1 / 400000 : ℝ) * 27) * ((m : ℝ) / n) *
              ((2 : ℝ) ^ (-(2 * Real.sqrt L) * Real.sqrt n) * (N : ℝ) ^ ((1 : ℝ) / (m : ℝ))) := by
            ring
      _ ≤ (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((1 / 400000 : ℝ) * 27) * (3 / (m : ℝ)) *
            (2 * (3 / 4 : ℝ) ^ m) := by
            apply mul_le_mul _ hmul_Npow (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hm_over_n (by positivity)
      _ = (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * (1 / (m : ℝ)) * (3 / 4 : ℝ) ^ m *
            (((1 / 400000 : ℝ) * 27 * 3) * 2) := by ring
      _ ≤ (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * (1 / (m : ℝ)) * (3 / 4 : ℝ) ^ m *
            ((1 / 60 : ℝ) * (2 / 81 : ℝ)) :=
            mul_le_mul_of_nonneg_left hconst_num (by positivity)
      _ = (N : ℝ) ^ 2 *
            ((1 / (60 * (m : ℝ))) * (3 / 4 : ℝ) ^ m * ((2 / 81 : ℝ) * (p : ℝ) ^ 2)) := by
            ring
  have hstep3 :
      (N : ℝ) ^ 2 *
          ((1 / (60 * (m : ℝ))) * (3 / 4 : ℝ) ^ m * ((2 / 81 : ℝ) * (p : ℝ) ^ 2))
      ≤ (N : ℝ) ^ 2 *
          ((1 / (60 * (m : ℝ))) * (3 / 4 : ℝ) ^ m *
            (((r') ^ (2 * m) * (Real.pi ^ m / (m.factorial : ℝ))) ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hvol_sq (by positivity)
  exact le_trans hstep1 (le_trans hstep2 hstep3)

/-- For every `N ≥ 2` with `log_2 N ≥ 2560000`, there exist a prime `p`, even half-dimension
`m ≥ 2`, integer radius `R`, and inner radius `r'` satisfying all hypotheses of
`exists_cornerFree_of_intBall` and `card_intBallPairs_ge`, yielding the exact sharp exponent
`2√(log_2(4/3))` with prefactor `1 / (400000 * log_2 N)`. -/
theorem params_and_bound {N : ℕ} (hN2 : 2 ≤ N) (hlogN : (2560000 : ℝ) ≤ Real.logb 2 (N : ℝ)) :
    ∃ p m R : ℕ, ∃ r' : ℝ,
      p.Prime ∧ N ≤ p ∧ 2 ≤ m ∧ 2 * R < p ∧
      9 * (intBall (2 * m) R).card ≤ 2 * p ∧
      0 < r' ∧ r' + 2 * Real.sqrt (2 * (m : ℝ)) ≤ (R : ℝ) ∧
      (1 / 400000 : ℝ) * ((N : ℝ) ^ 2 / Real.logb 2 (N : ℝ)) *
        (2 : ℝ) ^ (-(2 * Real.sqrt (Real.logb 2 (4 / 3 : ℝ))) * Real.sqrt (Real.logb 2 (N : ℝ)))
        * (3 * (p : ℝ) ^ 2 * (4 * (R : ℝ) ^ 2 + 1)) ≤
        (N : ℝ) ^ 2 *
          ((1 / (60 * (m : ℝ))) * (3 / 4 : ℝ) ^ m *
            (((r') ^ (2 * m) * (Real.pi ^ m / (m.factorial : ℝ))) ^ 2)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set n : ℝ := Real.logb 2 (N : ℝ)
  have hn_pos : 0 < n := by linarith
  set u : ℝ := Real.sqrt (Real.sqrt n)
  have hu_ge : (40 : ℝ) ≤ u := by
    have h1 : (1600 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by norm_num) (le_of_lt hn_pos)]
      linarith
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg n)]
    linarith
  have hu2_eq : u ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg n)
  have hu4_eq : u ^ 4 = n := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt n) ^ 2 := by rw [hu2_eq]
      _ = n := Real.sq_sqrt (le_of_lt hn_pos)
  set L : ℝ := Real.logb 2 (4 / 3 : ℝ)
  have hL_gt : (1 / 4 : ℝ) < L := one_fourth_lt_logb2_four_thirds
  have hL_lt : L < (1 / 2 : ℝ) := logb2_four_thirds_lt_half
  have hL_pos : 0 < L := by linarith
  set m₀ : ℝ := Real.sqrt (n / L)
  have hm₀_sq : m₀ ^ 2 = n / L := Real.sq_sqrt (by positivity)
  have hm₀_gt : u ^ 2 * Real.sqrt 2 < m₀ := by
    have h1 : 2 * n < n / L := by
      rw [lt_div_iff₀ hL_pos]
      nlinarith
    have h2 : Real.sqrt (2 * n) < Real.sqrt (n / L) := Real.sqrt_lt_sqrt (by positivity) h1
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm, ← hu2_eq] at h2
    exact h2
  have hm₀_lt : m₀ < 2 * u ^ 2 := by
    have h1 : n / L < 4 * n := by
      rw [div_lt_iff₀ hL_pos]
      nlinarith
    have h2 : Real.sqrt (n / L) < Real.sqrt (4 * n) := Real.sqrt_lt_sqrt (by positivity) h1
    have h4 : Real.sqrt (4 * n) = 2 * u ^ 2 := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num, hu2_eq]
    linarith
  set m : ℕ := ⌊m₀⌋₊
  have hm_le : (m : ℝ) ≤ m₀ := Nat.floor_le (Real.sqrt_nonneg _)
  have hm₀_lt_succ : m₀ < (m : ℝ) + 1 := Nat.lt_floor_add_one m₀
  have hsqrt2_gt : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hm_ge_u2 : u ^ 2 ≤ (m : ℝ) := by
    have : u ^ 2 + 1 < m₀ := by nlinarith
    linarith
  have hm_ge2_real : (2 : ℝ) ≤ (m : ℝ) := by nlinarith
  have hm_ge2 : 2 ≤ m := by exact_mod_cast hm_ge2_real
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_le_2u2 : (m : ℝ) ≤ 2 * u ^ 2 := le_trans hm_le (le_of_lt hm₀_lt)
  obtain ⟨p, hp_prime, hN_lt_p, hp_le_2N⟩ :=
    Nat.exists_prime_lt_and_le_two_mul N (by omega)
  have hNp : N ≤ p := le_of_lt hN_lt_p
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hNp_real : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast hNp
  have hp_le_2N_real : (p : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hp_le_2N
  set target : ℝ := (2 / 9 : ℝ) * (p : ℝ) * (m.factorial : ℝ) / Real.pi ^ m
  have htarget_pos : 0 < target := by
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have hpi : (0 : ℝ) < Real.pi ^ m := by positivity
    positivity
  set rad : ℝ := target ^ ((1 : ℝ) / (2 * (m : ℝ)))
  have hrad_pos : 0 < rad := Real.rpow_pos_of_pos htarget_pos _
  have hrad_pow : rad ^ (2 * m) = target := by
    rw [← Real.rpow_natCast rad (2 * m), ← Real.rpow_mul (le_of_lt htarget_pos)]
    have hexp : (1 : ℝ) / (2 * (m : ℝ)) * ((2 * m : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [hexp, Real.rpow_one]
  have hrad_vol : rad ^ (2 * m) * (Real.pi ^ m / (m.factorial : ℝ)) = (2 / 9 : ℝ) * (p : ℝ) := by
    rw [hrad_pow]
    simp only [target]
    have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
    have hpi : Real.pi ^ m ≠ 0 := by positivity
    field_simp
  have hrad_ge : 40 * (m : ℝ) ^ 2 ≤ rad :=
    rad_lower_bound hN_pos rfl rfl hu_ge hNp_real hm_ge2 hm_le_2u2
  have hsqrt2m_le : Real.sqrt (2 * (m : ℝ)) ≤ (m : ℝ) := by
    rw [Real.sqrt_le_left (le_of_lt hm_pos)]
    nlinarith
  set r_real : ℝ := rad - Real.sqrt (2 * (m : ℝ))
  have hr_real_nn : 0 ≤ r_real := by
    simp only [r_real]; nlinarith
  set R : ℕ := ⌊r_real⌋₊
  have hR_le : (R : ℝ) ≤ r_real := Nat.floor_le hr_real_nn
  have hr_real_lt : r_real < (R : ℝ) + 1 := Nat.lt_floor_add_one r_real
  have hM_bound : 9 * (intBall (2 * m) R).card ≤ 2 * p := by
    have hcard := card_intBall_le_vol (by omega : 1 ≤ m) R
    have hrad_le : (R : ℝ) + Real.sqrt (2 * (m : ℝ)) ≤ rad := by
      simp only [r_real] at hR_le
      linarith
    have hle_real : ((intBall (2 * m) R).card : ℝ) ≤ (2 / 9 : ℝ) * (p : ℝ) := by
      calc
        ((intBall (2 * m) R).card : ℝ)
            ≤ ((R : ℝ) + Real.sqrt (2 * (m : ℝ))) ^ (2 * m) *
                (Real.pi ^ m / (m.factorial : ℝ)) := hcard
        _ ≤ rad ^ (2 * m) * (Real.pi ^ m / (m.factorial : ℝ)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact pow_le_pow_left₀ (by positivity) hrad_le (2 * m)
        _ = (2 / 9 : ℝ) * (p : ℝ) := hrad_vol
    have h9 : (9 : ℝ) * ((intBall (2 * m) R).card : ℝ) ≤ (2 : ℝ) * (p : ℝ) := by linarith
    exact_mod_cast h9
  set r' : ℝ := (R : ℝ) - 2 * Real.sqrt (2 * (m : ℝ))
  have h5m_bound : 3 * Real.sqrt (2 * (m : ℝ)) + 1 ≤ 5 * (m : ℝ) := by linarith
  have hr'_ge : rad - 5 * (m : ℝ) ≤ r' := by
    simp only [r', r_real] at hr_real_lt ⊢
    linarith
  have hr'_pos : 0 < r' := by nlinarith
  have hr'_le_R : r' + 2 * Real.sqrt (2 * (m : ℝ)) ≤ (R : ℝ) := by
    simp only [r']; linarith
  have hratio_pow : (1 / 2 : ℝ) ≤ (r' / rad) ^ (4 * m) := by
    have hdiv : 1 - 5 * (m : ℝ) / rad ≤ r' / rad := by
      rw [le_div_iff₀ hrad_pos]
      have : (1 - 5 * (m : ℝ) / rad) * rad = rad - 5 * (m : ℝ) := by field_simp
      linarith
    have hx1 : 5 * (m : ℝ) / rad ≤ 1 := by
      rw [div_le_one hrad_pos]
      nlinarith
    have hbern := bernoulli_sub hx1 (4 * m)
    have hlin : (1 / 2 : ℝ) ≤ 1 - ((4 * m : ℕ) : ℝ) * (5 * (m : ℝ) / rad) := by
      push_cast
      have h20 : 20 * (m : ℝ) ^ 2 / rad ≤ 1 / 2 := by
        rw [div_le_iff₀ hrad_pos]
        linarith
      have heq : (4 : ℝ) * (m : ℝ) * (5 * (m : ℝ) / rad) = 20 * (m : ℝ) ^ 2 / rad := by ring
      linarith
    have hnonneg : 0 ≤ 1 - 5 * (m : ℝ) / rad := by linarith
    calc
      (1 / 2 : ℝ) ≤ 1 - ((4 * m : ℕ) : ℝ) * (5 * (m : ℝ) / rad) := hlin
      _ ≤ (1 - 5 * (m : ℝ) / rad) ^ (4 * m) := hbern
      _ ≤ (r' / rad) ^ (4 * m) := pow_le_pow_left₀ hnonneg hdiv (4 * m)
  have hR_le_rad : (R : ℝ) ≤ rad := by
    simp only [r_real] at hR_le
    linarith [Real.sqrt_nonneg (2 * (m : ℝ))]
  have hR2_le : (R : ℝ) ^ 2 ≤ 2 * (m : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (m : ℝ)) :=
    radius_sq_upper_bound hN_pos hm_ge2 hp_le_2N_real hR_le_rad hrad_pow
  have h2R_lt_p : 2 * R < p :=
    two_mul_radius_lt_prime hN_pos rfl hu_ge hu4_eq hNp_real hm_ge_u2 hm_le_2u2 hR2_le
  have hexp_bound :
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * Real.sqrt L) * Real.sqrt n) ≤
        (3 / 4 : ℝ) ^ m * ((N : ℝ) ^ ((1 : ℝ) / (m : ℝ)))⁻¹ :=
    exponent_rounding_bound hN_pos hL_pos hL_lt rfl hm_ge2 hm₀_sq hm_le hm₀_lt_succ
  have hm2_le : (m : ℝ) ^ 2 ≤ 3 * n := by
    have hL3 : (1 / 3 : ℝ) < L := one_third_lt_logb2_four_thirds
    have h1 : (m : ℝ) ^ 2 ≤ m₀ ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
    rw [hm₀_sq] at h1
    have h2 : n / L < 3 * n := by
      rw [div_lt_iff₀ hL_pos]
      have hmul := mul_lt_mul_of_pos_left hL3 hn_pos
      linarith
    linarith
  exact ⟨p, m, R, r', hp_prime, hNp, hm_ge2, h2R_lt_p, hM_bound, hr'_pos, hr'_le_R,
    final_algebra_assembly hN_pos hn_pos hp_pos hm_ge2 (by omega) hR2_le hm2_le hrad_pos hrad_vol
      hratio_pow hexp_bound⟩

end CornersDiamond
