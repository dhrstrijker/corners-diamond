import Mathlib

namespace CornersDiamond

/-- A finite subset of `ℕ × ℕ` is `CornerFree` if it contains no axis-aligned corner of either
orientation: no `(x, y), (x + h, y), (x, y + h)` and no `(x + h, y + h), (x, y + h), (x + h, y)`
with `h > 0`. This matches Green (2021) and Hunter (2022) (`d ≠ 0` in `ℤ`). -/
def CornerFree (A : Finset (ℕ × ℕ)) : Prop :=
  ∀ x y h : ℕ, 0 < h →
    ¬ ((x, y) ∈ A ∧ (x + h, y) ∈ A ∧ (x, y + h) ∈ A) ∧
    ¬ ((x + h, y + h) ∈ A ∧ (x, y + h) ∈ A ∧ (x + h, y) ∈ A)

/-- `CornerFree` on `Finset (ℕ × ℕ)` is equivalent to forbidding all signed `ℤ`-corners
`(x, y), (x + d, y), (x, y + d)` with `d ≠ 0` in the image of `A` inside `ℤ × ℤ`. -/
theorem cornerFree_iff_int (A : Finset (ℕ × ℕ)) :
    CornerFree A ↔
      ∀ x y d : ℤ, d ≠ 0 →
        ¬ (∃ a ∈ A, ((a.1 : ℤ), (a.2 : ℤ)) = (x, y)) ∨
        ¬ (∃ b ∈ A, ((b.1 : ℤ), (b.2 : ℤ)) = (x + d, y)) ∨
        ¬ (∃ c ∈ A, ((c.1 : ℤ), (c.2 : ℤ)) = (x, y + d)) := by
  constructor
  · intro hA x y d hd
    by_contra h
    push Not at h
    rcases h with ⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩, ⟨c, hc, hce⟩⟩
    have ha1 : (a.1 : ℤ) = x := congrArg Prod.fst hae
    have ha2 : (a.2 : ℤ) = y := congrArg Prod.snd hae
    have hb1 : (b.1 : ℤ) = x + d := congrArg Prod.fst hbe
    have hb2 : (b.2 : ℤ) = y := congrArg Prod.snd hbe
    have hc1 : (c.1 : ℤ) = x := congrArg Prod.fst hce
    have hc2 : (c.2 : ℤ) = y + d := congrArg Prod.snd hce
    rcases lt_or_gt_of_ne hd with hdneg | hdpos
    · set h : ℕ := (-d).toNat
      have hhpos : 0 < h := by omega
      have hhz : (h : ℤ) = -d := by omega
      have hax : a.1 = b.1 + h := by omega
      have hay : a.2 = c.2 + h := by omega
      have hby : b.2 = c.2 + h := by omega
      have hcx : c.1 = b.1 + h := by omega
      have ha' : (b.1 + h, c.2 + h) ∈ A := by
        have : a = (b.1 + h, c.2 + h) := Prod.ext hax hay
        rwa [← this]
      have hb' : (b.1, c.2 + h) ∈ A := by
        have : b = (b.1, c.2 + h) := Prod.ext rfl hby
        rwa [← this]
      have hc' : (b.1 + h, c.2) ∈ A := by
        have : c = (b.1 + h, c.2) := Prod.ext hcx rfl
        rwa [← this]
      exact (hA b.1 c.2 h hhpos).2 ⟨ha', hb', hc'⟩
    · set h : ℕ := d.toNat
      have hhpos : 0 < h := by omega
      have hhz : (h : ℤ) = d := by omega
      have hbx : b.1 = a.1 + h := by omega
      have hby : b.2 = a.2 := by omega
      have hcx : c.1 = a.1 := by omega
      have hcy : c.2 = a.2 + h := by omega
      have ha' : (a.1, a.2) ∈ A := ha
      have hb' : (a.1 + h, a.2) ∈ A := by
        have : b = (a.1 + h, a.2) := Prod.ext hbx hby
        rwa [← this]
      have hc' : (a.1, a.2 + h) ∈ A := by
        have : c = (a.1, a.2 + h) := Prod.ext hcx hcy
        rwa [← this]
      exact (hA a.1 a.2 h hhpos).1 ⟨ha', hb', hc'⟩
  · intro hInt x y h hh
    constructor
    · rintro ⟨ha, hb, hc⟩
      have hne : (h : ℤ) ≠ 0 := by omega
      rcases hInt x y (h : ℤ) hne with h1 | h2 | h3
      · exact h1 ⟨(x, y), ha, rfl⟩
      · exact h2 ⟨(x + h, y), hb, by simp⟩
      · exact h3 ⟨(x, y + h), hc, by simp⟩
    · rintro ⟨ha, hb, hc⟩
      have hne : -(h : ℤ) ≠ 0 := by omega
      rcases hInt ((x : ℤ) + (h : ℤ)) ((y : ℤ) + (h : ℤ)) (-(h : ℤ)) hne with h1 | h2 | h3
      · exact h1 ⟨(x + h, y + h), ha, by simp⟩
      · exact h2 ⟨(x, y + h), hb, by simp⟩
      · exact h3 ⟨(x + h, y), hc, by simp⟩

/-- Exact integer squared Euclidean norm on `Fin D → ℤ`. -/
def sqNorm {D : ℕ} (u : Fin D → ℤ) : ℤ :=
  ∑ i : Fin D, (u i) ^ 2

/-- Finite set of lattice points in `ℤ^D` of Euclidean norm at most `R`. -/
noncomputable def intBall (D R : ℕ) : Finset (Fin D → ℤ) :=
  (Fintype.piFinset fun _ : Fin D => Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
    (fun u => sqNorm u ≤ (R : ℤ) ^ 2)

/-- Finite set of pairs `(u, v)` in `intBall D R` whose sum `u + v` also lies in `intBall D R`. -/
noncomputable def intBallPairs (D R : ℕ) : Finset ((Fin D → ℤ) × (Fin D → ℤ)) :=
  (intBall D R ×ˢ intBall D R).filter (fun uv => uv.1 + uv.2 ∈ intBall D R)

/-- Linear projection `ℤ^D → ZMod p` defined by `u ↦ ∑ i, a i * (u i : ZMod p)`. -/
def phi {D p : ℕ} (a : Fin D → ZMod p) (u : Fin D → ℤ) : ZMod p :=
  ∑ i : Fin D, a i * (u i : ZMod p)

theorem sqNorm_nonneg {D : ℕ} (u : Fin D → ℤ) : 0 ≤ sqNorm u := by
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (u i))

theorem sqNorm_eq_zero_iff {D : ℕ} (u : Fin D → ℤ) : sqNorm u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    have h0 : ∀ j ∈ (Finset.univ : Finset (Fin D)), (u j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u j))).mp h
    exact sq_eq_zero_iff.mp (h0 i (Finset.mem_univ i))
  · rintro rfl
    simp [sqNorm]

theorem sqNorm_pos_of_ne_zero {D : ℕ} {u : Fin D → ℤ} (hu : u ≠ 0) : 1 ≤ sqNorm u := by
  have hge : 0 ≤ sqNorm u := sqNorm_nonneg u
  have hne : sqNorm u ≠ 0 := mt (sqNorm_eq_zero_iff u).mp hu
  omega

theorem mem_intBall_iff {D R : ℕ} (u : Fin D → ℤ) :
    u ∈ intBall D R ↔ sqNorm u ≤ (R : ℤ) ^ 2 := by
  simp only [intBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hle i
  have hi : (u i) ^ 2 ≤ sqNorm u :=
    Finset.single_le_sum (f := fun j => (u j) ^ 2) (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
  have hsq : (u i) ^ 2 ≤ (R : ℤ) ^ 2 := le_trans hi hle
  have habs : |u i| ≤ (R : ℤ) := by
    have h1 : |u i| ^ 2 ≤ ((R : ℤ)) ^ 2 := by simpa [sq_abs] using hsq
    nlinarith [abs_nonneg (u i)]
  exact abs_le.mp habs

theorem sqNorm_sub_le_four_mul {D R : ℕ} {u v : Fin D → ℤ}
    (hu : u ∈ intBall D R) (hv : v ∈ intBall D R) :
    sqNorm (u - v) ≤ 4 * (R : ℤ) ^ 2 := by
  have hu' : sqNorm u ≤ (R : ℤ) ^ 2 := (mem_intBall_iff u).mp hu
  have hv' : sqNorm v ≤ (R : ℤ) ^ 2 := (mem_intBall_iff v).mp hv
  have hpara : sqNorm (u - v) + sqNorm (u + v) = 2 * sqNorm u + 2 * sqNorm v := by
    simp only [sqNorm, Pi.sub_apply, Pi.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hnn : 0 ≤ sqNorm (u + v) := sqNorm_nonneg (u + v)
  linarith

theorem sqNorm_parallelogram {D : ℕ} (w Δ : Fin D → ℤ) :
    sqNorm (w + Δ) + sqNorm (w - Δ) = 2 * sqNorm w + 2 * sqNorm Δ := by
  simp only [sqNorm, Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem phi_add {D p : ℕ} (a : Fin D → ZMod p) (u v : Fin D → ℤ) :
    phi a (u + v) = phi a u + phi a v := by
  simp only [phi, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

theorem phi_sub {D p : ℕ} (a : Fin D → ZMod p) (u v : Fin D → ℤ) :
    phi a (u - v) = phi a u - phi a v := by
  simp only [phi, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

end CornersDiamond
