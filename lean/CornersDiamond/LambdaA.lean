import Mathlib
import CornersDiamond.Defs

namespace CornersDiamond

private lemma zmod_cast_ne_zero_of_abs_lt {p : ℕ} {z : ℤ}
    (hz : z ≠ 0) (hlt : |z| < (p : ℤ)) : (z : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h0
  rcases hdvd with ⟨k, rfl⟩
  have hk : k ≠ 0 := by
    intro h
    exact hz (by simp [h])
  have hkabs : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
  have hp0 : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
  have habs : |(p : ℤ) * k| = (p : ℤ) * |k| := by
    rw [abs_mul, abs_of_nonneg hp0]
  rw [habs] at hlt
  nlinarith

private lemma nat_cast_zmod_ne_zero {p h : ℕ} (hpos : 0 < h) (hlt : h < p) :
    (h : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ h := (ZMod.natCast_eq_zero_iff h p).mp h0
  have hle : p ≤ h := Nat.le_of_dvd hpos hdvd
  omega

private lemma card_ker_phi_eq {D p : ℕ} [Fact p.Prime] (v : Fin D → ℤ)
    (i₀ : Fin D) (hi₀ : (v i₀ : ZMod p) ≠ 0) :
    ((Finset.univ : Finset (Fin D → ZMod p)).filter (fun a => phi a v = 0)).card =
      p ^ (D - 1) := by
  classical
  set c : ZMod p := (v i₀ : ZMod p)
  let rest := { j : Fin D // j ≠ i₀ }
  let build : (rest → ZMod p) → (Fin D → ZMod p) := fun b j =>
    if hj : j = i₀ then
      -(c⁻¹ * ∑ k : rest, b k * (v k.1 : ZMod p))
    else
      b ⟨j, hj⟩
  have hbij : ((Finset.univ : Finset (rest → ZMod p))).card =
      ((Finset.univ : Finset (Fin D → ZMod p)).filter (fun a => phi a v = 0)).card := by
    refine Finset.card_bij (fun b _ => build b) ?_ ?_ ?_
    · intro b _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold phi
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hterm0 : build b i₀ * (v i₀ : ZMod p) =
          -(∑ k : rest, b k * (v k.1 : ZMod p)) := by
        simp only [build, dite_true]
        change -(c⁻¹ * ∑ k : rest, b k * (v k.1 : ZMod p)) * c = _
        rw [neg_mul, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hi₀, mul_one]
      have hsum : ∑ j ∈ Finset.univ.erase i₀, build b j * (v j : ZMod p) =
          ∑ k : rest, b k * (v k.1 : ZMod p) := by
        refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
        · intro k _
          exact ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, by ext; rfl⟩
        · intro j hj
          have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          simp [build, hne]
      rw [hterm0, hsum, neg_add_cancel]
    · intro b₁ _ b₂ _ heq
      funext k
      have h1 := congrFun heq k.1
      simpa [build, k.2] using h1
    · intro a ha
      rw [Finset.mem_filter] at ha
      refine ⟨fun k => a k.1, Finset.mem_univ _, ?_⟩
      funext j
      by_cases hj : j = i₀
      · subst hj
        simp only [build, dite_true]
        have hphi : a j * c + ∑ k : rest, a k.1 * (v k.1 : ZMod p) = 0 := by
          have h0 := ha.2
          unfold phi at h0
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h0
          have hsum : ∑ l ∈ Finset.univ.erase j, a l * (v l : ZMod p) =
              ∑ k : rest, a k.1 * (v k.1 : ZMod p) := by
            refine Finset.sum_bij (fun l hl => ⟨l, (Finset.mem_erase.mp hl).1⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro l₁ _ l₂ _ h; exact congrArg Subtype.val h
            · intro k _
              exact ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, by ext; rfl⟩
            · intro _ _; rfl
          rw [hsum] at h0
          exact h0
        have h1 : a j * c = -(∑ k : rest, a k.1 * (v k.1 : ZMod p)) :=
          eq_neg_of_add_eq_zero_left hphi
        calc
          -(c⁻¹ * ∑ k : rest, a k.1 * (v k.1 : ZMod p))
              = c⁻¹ * (-(∑ k : rest, a k.1 * (v k.1 : ZMod p))) := by ring
          _ = c⁻¹ * (a j * c) := by rw [← h1]
          _ = a j * (c⁻¹ * c) := by ring
          _ = a j := by rw [inv_mul_cancel₀ hi₀, mul_one]
      · simp [build, hj]
  rw [← hbij]
  have hrest : Fintype.card rest = D - 1 := by
    simp [rest, Fintype.card_subtype_compl, Fintype.card_fin]
  simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, hrest]

private lemma card_ker_phi_erase_zero {D p : ℕ} [Fact p.Prime] (v : Fin D → ℤ)
    (i₀ : Fin D) (hi₀ : (v i₀ : ZMod p) ≠ 0) :
    (((Finset.univ : Finset (Fin D → ZMod p)).erase 0).filter (fun a => phi a v = 0)).card =
      p ^ (D - 1) - 1 := by
  classical
  have h0mem : (0 : Fin D → ZMod p) ∈
      (Finset.univ : Finset (Fin D → ZMod p)).filter (fun a => phi a v = 0) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp [phi]⟩
  have heq :
      ((Finset.univ : Finset (Fin D → ZMod p)).erase 0).filter (fun a => phi a v = 0) =
      ((Finset.univ : Finset (Fin D → ZMod p)).filter (fun a => phi a v = 0)).erase 0 := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
    tauto
  rw [heq, Finset.card_erase_of_mem h0mem, card_ker_phi_eq v i₀ hi₀]

/-- Isolated points of `intBall D R` under `phi a`: points with no distinct collision in
`intBall D R`. -/
noncomputable def isoPoints {D p : ℕ} (R : ℕ) (a : Fin D → ZMod p) : Finset (Fin D → ℤ) :=
  (intBall D R).filter (fun u => ∀ w ∈ intBall D R, phi a w = phi a u → w = u)

/-- Pairs `(u, v) ∈ intBallPairs D R` such that `u`, `v`, and `u + v` are all isolated under
`phi a`. -/
noncomputable def goodPairs {D p : ℕ} (R : ℕ) (a : Fin D → ZMod p) :
    Finset ((Fin D → ℤ) × (Fin D → ℤ)) :=
  (intBallPairs D R).filter
    (fun uv => uv.1 ∈ isoPoints R a ∧ uv.2 ∈ isoPoints R a ∧ uv.1 + uv.2 ∈ isoPoints R a)

private lemma phi_inj_on_isoPoints {D p R : ℕ} (a : Fin D → ZMod p)
    {u v : Fin D → ℤ} (hu : u ∈ isoPoints R a) (hv : v ∈ isoPoints R a)
    (heq : phi a u = phi a v) : u = v := by
  have hu' := (Finset.mem_filter.mp hu).2
  have hvB := (Finset.mem_filter.mp hv).1
  exact (hu' v hvB heq.symm).symm

private lemma card_bad_a_for_point {D p R : ℕ} [Fact p.Prime]
    (h2R : 2 * R < p) {u : Fin D → ℤ} (hu : u ∈ intBall D R) :
    (((Finset.univ : Finset (Fin D → ZMod p)).erase 0).filter
      (fun a => u ∉ isoPoints R a)).card ≤
        (intBall D R).card * (p ^ (D - 1) - 1) := by
  classical
  set nz : Finset (Fin D → ZMod p) := (Finset.univ : Finset (Fin D → ZMod p)).erase 0
  have hsub : nz.filter (fun a => u ∉ isoPoints R a) ⊆
      ((intBall D R).erase u).biUnion (fun w => nz.filter (fun a => phi a (u - w) = 0)) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have hnot : ¬ ∀ w ∈ intBall D R, phi a w = phi a u → w = u := by
      intro hall
      exact ha.2 (Finset.mem_filter.mpr ⟨hu, hall⟩)
    push Not at hnot
    rcases hnot with ⟨w, hwB, hphi, hne⟩
    rw [Finset.mem_biUnion]
    refine ⟨w, Finset.mem_erase.mpr ⟨hne, hwB⟩, Finset.mem_filter.mpr ⟨ha.1, ?_⟩⟩
    rw [phi_sub, hphi, sub_self]
  calc
    (nz.filter (fun a => u ∉ isoPoints R a)).card
        ≤ (((intBall D R).erase u).biUnion
            (fun w => nz.filter (fun a => phi a (u - w) = 0))).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ w ∈ (intBall D R).erase u, (nz.filter (fun a => phi a (u - w) = 0)).card :=
          Finset.card_biUnion_le
    _ = ∑ _w ∈ (intBall D R).erase u, (p ^ (D - 1) - 1) := by
          apply Finset.sum_congr rfl
          intro w hw
          have hne : w ≠ u := (Finset.mem_erase.mp hw).1
          have hwB : w ∈ intBall D R := (Finset.mem_erase.mp hw).2
          have hex : ∃ i : Fin D, u i ≠ w i := by
            by_contra hall
            push Not at hall
            exact hne (funext fun i => (hall i).symm)
          rcases hex with ⟨i₀, hi₀⟩
          have hu_bd : -(R : ℤ) ≤ u i₀ ∧ u i₀ ≤ (R : ℤ) := by
            have := (Finset.mem_filter.mp hu).1
            exact Finset.mem_Icc.mp (Fintype.mem_piFinset.mp this i₀)
          have hw_bd : -(R : ℤ) ≤ w i₀ ∧ w i₀ ≤ (R : ℤ) := by
            have := (Finset.mem_filter.mp hwB).1
            exact Finset.mem_Icc.mp (Fintype.mem_piFinset.mp this i₀)
          have hdiff_ne : (u - w) i₀ ≠ 0 := by
            simp only [Pi.sub_apply]
            omega
          have hdiff_abs : |(u - w) i₀| < (p : ℤ) := by
            simp only [Pi.sub_apply]
            have h1 : |u i₀ - w i₀| ≤ 2 * (R : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
            have h2 : 2 * (R : ℤ) < (p : ℤ) := by exact_mod_cast h2R
            omega
          have hzmod : ((u - w) i₀ : ZMod p) ≠ 0 :=
            zmod_cast_ne_zero_of_abs_lt hdiff_ne hdiff_abs
          exact card_ker_phi_erase_zero (u - w) i₀ hzmod
    _ = ((intBall D R).erase u).card * (p ^ (D - 1) - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (intBall D R).card * (p ^ (D - 1) - 1) :=
          Nat.mul_le_mul_right _ (Finset.card_erase_le)

private lemma exists_good_a {D p R : ℕ} [Fact p.Prime]
    (hD : 1 ≤ D) (h2R : 2 * R < p) (hM : 9 * (intBall D R).card ≤ 2 * p) :
    ∃ a : Fin D → ZMod p, (intBallPairs D R).card ≤ 3 * (goodPairs R a).card := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  set nz : Finset (Fin D → ZMod p) := (Finset.univ : Finset (Fin D → ZMod p)).erase 0
  have hnz_card : nz.card = p ^ D - 1 := by
    have h0 : (0 : Fin D → ZMod p) ∈ (Finset.univ : Finset (Fin D → ZMod p)) := Finset.mem_univ _
    rw [Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  have hpD_pos : 1 ≤ p ^ D := Nat.one_le_pow D p (by omega)
  have hnz_pos : 0 < nz.card := by
    rw [hnz_card]
    have : 2 ≤ p ^ D := by
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ D := Nat.pow_le_pow_right (by omega) hD
    omega
  have hmul_p : p * (p ^ (D - 1) - 1) ≤ p ^ D - 1 := by
    have hpow : p * p ^ (D - 1) = p ^ D := by
      conv_rhs => rw [← Nat.sub_add_cancel hD, pow_succ']
    have hge1 : 1 ≤ p ^ (D - 1) := Nat.one_le_pow (D - 1) p (by omega)
    rw [Nat.mul_sub_left_distrib, hpow, mul_one]
    omega
  have hpointwise : ∀ uv ∈ intBallPairs D R,
      nz.card ≤ 3 * (nz.filter (fun a => uv ∈ goodPairs R a)).card := by
    intro uv huv
    have huv' := Finset.mem_filter.mp huv
    have huB : uv.1 ∈ intBall D R := (Finset.mem_product.mp huv'.1).1
    have hvB : uv.2 ∈ intBall D R := (Finset.mem_product.mp huv'.1).2
    have hsB : uv.1 + uv.2 ∈ intBall D R := huv'.2
    have hbad_sub : nz.filter (fun a => uv ∉ goodPairs R a) ⊆
        (nz.filter (fun a => uv.1 ∉ isoPoints R a)) ∪
        ((nz.filter (fun a => uv.2 ∉ isoPoints R a)) ∪
         (nz.filter (fun a => uv.1 + uv.2 ∉ isoPoints R a))) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      have hnot : ¬ (uv.1 ∈ isoPoints R a ∧ uv.2 ∈ isoPoints R a ∧ uv.1 + uv.2 ∈ isoPoints R a) := by
        intro h
        exact ha.2 (Finset.mem_filter.mpr ⟨huv, h⟩)
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hbad_card : (nz.filter (fun a => uv ∉ goodPairs R a)).card ≤
        3 * (intBall D R).card * (p ^ (D - 1) - 1) := by
      have h1 := card_bad_a_for_point (p := p) h2R huB
      have h2 := card_bad_a_for_point (p := p) h2R hvB
      have h3 := card_bad_a_for_point (p := p) h2R hsB
      have hu1 := Finset.card_le_card hbad_sub
      have hu2 := Finset.card_union_le
        (nz.filter (fun a => uv.1 ∉ isoPoints R a))
        ((nz.filter (fun a => uv.2 ∉ isoPoints R a)) ∪
         (nz.filter (fun a => uv.1 + uv.2 ∉ isoPoints R a)))
      have hu3 := Finset.card_union_le
        (nz.filter (fun a => uv.2 ∉ isoPoints R a))
        (nz.filter (fun a => uv.1 + uv.2 ∉ isoPoints R a))
      linarith
    have hsplit : (nz.filter (fun a => uv ∈ goodPairs R a)).card +
        (nz.filter (fun a => uv ∉ goodPairs R a)).card = nz.card := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
      congr 1
      ext a
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have h3bad : 3 * (nz.filter (fun a => uv ∉ goodPairs R a)).card ≤ 2 * nz.card := by
      calc
        3 * (nz.filter (fun a => uv ∉ goodPairs R a)).card
            ≤ 3 * (3 * (intBall D R).card * (p ^ (D - 1) - 1)) := Nat.mul_le_mul_left 3 hbad_card
        _ = (9 * (intBall D R).card) * (p ^ (D - 1) - 1) := by ring
        _ ≤ (2 * p) * (p ^ (D - 1) - 1) := Nat.mul_le_mul_right _ hM
        _ = 2 * (p * (p ^ (D - 1) - 1)) := by ring
        _ ≤ 2 * (p ^ D - 1) := Nat.mul_le_mul_left 2 hmul_p
        _ = 2 * nz.card := by rw [hnz_card]
    omega
  have hsum : (intBallPairs D R).card * nz.card ≤
      3 * ∑ a ∈ nz, (goodPairs R a).card := by
    calc
      (intBallPairs D R).card * nz.card
          = ∑ _uv ∈ intBallPairs D R, nz.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ uv ∈ intBallPairs D R, 3 * (nz.filter (fun a => uv ∈ goodPairs R a)).card :=
            Finset.sum_le_sum hpointwise
      _ = 3 * ∑ uv ∈ intBallPairs D R, (nz.filter (fun a => uv ∈ goodPairs R a)).card := by
            rw [← Finset.mul_sum]
      _ = 3 * ∑ a ∈ nz, ((intBallPairs D R).filter (fun uv => uv ∈ goodPairs R a)).card := by
            congr 1
            simp only [Finset.card_filter]
            exact Finset.sum_comm
      _ = 3 * ∑ a ∈ nz, (goodPairs R a).card := by
            congr 1
            apply Finset.sum_congr rfl
            intro a _
            congr 1
            ext uv
            simp only [Finset.mem_filter, goodPairs, and_iff_right_iff_imp]
            intro h
            exact h.1
  have hne : nz.Nonempty := Finset.card_pos.mp hnz_pos
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image nz (fun a => (goodPairs R a).card) hne
  have hle : ∑ b ∈ nz, (goodPairs R b).card ≤ nz.card * (goodPairs R a).card := by
    calc
      ∑ b ∈ nz, (goodPairs R b).card
          ≤ ∑ _b ∈ nz, (goodPairs R a).card := Finset.sum_le_sum (fun b hb => hmax b hb)
      _ = nz.card * (goodPairs R a).card := by rw [Finset.sum_const, smul_eq_mul]
  have htot : (intBallPairs D R).card * nz.card ≤ (3 * (goodPairs R a).card) * nz.card := by
    calc
      (intBallPairs D R).card * nz.card
          ≤ 3 * ∑ b ∈ nz, (goodPairs R b).card := hsum
      _ ≤ 3 * (nz.card * (goodPairs R a).card) := Nat.mul_le_mul_left 3 hle
      _ = (3 * (goodPairs R a).card) * nz.card := by ring
  exact ⟨a, Nat.le_of_mul_le_mul_right htot hnz_pos⟩

private lemma exists_shift_for_image {N p : ℕ} [NeZero p]
    (U : Finset (ZMod p × ZMod p)) :
    ∃ θ : ZMod p × ZMod p,
      N ^ 2 * U.card ≤
        p ^ 2 *
          ((Finset.range N ×ˢ Finset.range N).filter
            (fun xy => ((xy.1 : ZMod p) + θ.1, (xy.2 : ZMod p) + θ.2) ∈ U)).card := by
  classical
  let G := (Finset.univ : Finset (ZMod p × ZMod p))
  have hGcard : G.card = p ^ 2 := by
    simp [G, ZMod.card, sq]
  have hGpos : 0 < G.card := by
    rw [hGcard]
    have hp : 0 < p := NeZero.pos p
    positivity
  have hsum : ∑ θ ∈ G,
      ((Finset.range N ×ˢ Finset.range N).filter
        (fun xy => ((xy.1 : ZMod p) + θ.1, (xy.2 : ZMod p) + θ.2) ∈ U)).card =
      N ^ 2 * U.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ xy ∈ Finset.range N ×ˢ Finset.range N,
        (∑ θ ∈ G, if ((xy.1 : ZMod p) + θ.1, (xy.2 : ZMod p) + θ.2) ∈ U then 1 else 0) =
          U.card := by
      intro xy _
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun θ _ => ((xy.1 : ZMod p) + θ.1, (xy.2 : ZMod p) + θ.2)) ?_ ?_ ?_
      · intro θ hθ; exact (Finset.mem_filter.mp hθ).2
      · intro θ₁ _ θ₂ _ heq
        ext
        · exact add_left_cancel (congrArg Prod.fst heq)
        · exact add_left_cancel (congrArg Prod.snd heq)
      · intro q hq
        refine ⟨(q.1 - (xy.1 : ZMod p), q.2 - (xy.2 : ZMod p)), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa [add_sub_cancel] using hq
        · ext <;> simp [add_sub_cancel]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.card_product,
      Finset.card_range, sq]
  obtain ⟨θ, _, hmax⟩ := Finset.exists_max_image G
    (fun θ => ((Finset.range N ×ˢ Finset.range N).filter
      (fun xy => ((xy.1 : ZMod p) + θ.1, (xy.2 : ZMod p) + θ.2) ∈ U)).card)
    (Finset.card_pos.mp hGpos)
  refine ⟨θ, ?_⟩
  calc
    N ^ 2 * U.card
        = ∑ η ∈ G, ((Finset.range N ×ˢ Finset.range N).filter
            (fun xy => ((xy.1 : ZMod p) + η.1, (xy.2 : ZMod p) + η.2) ∈ U)).card := hsum.symm
    _ ≤ ∑ _η ∈ G, ((Finset.range N ×ˢ Finset.range N).filter
            (fun xy => ((xy.1 : ZMod p) + θ.1, (xy.2 : ZMod p) + θ.2) ∈ U)).card :=
          Finset.sum_le_sum (fun η hη => hmax η hη)
    _ = p ^ 2 * ((Finset.range N ×ˢ Finset.range N).filter
            (fun xy => ((xy.1 : ZMod p) + θ.1, (xy.2 : ZMod p) + θ.2) ∈ U)).card := by
          rw [Finset.sum_const, smul_eq_mul, hGcard]

private lemma slice_cornerFree {D N p R : ℕ} (hNp : N ≤ p) (a : Fin D → ZMod p)
    (θ : ZMod p × ZMod p) (c : ℤ) :
    CornerFree
      ((Finset.range N ×ˢ Finset.range N).filter (fun xy =>
        ((xy.1 : ZMod p) + θ.1, (xy.2 : ZMod p) + θ.2) ∈
          ((goodPairs R a).filter (fun uv => sqNorm (uv.1 - uv.2) = c)).image
            (fun uv => (phi a uv.1, phi a uv.2)))) := by
  intro x y h hh
  set U_c := ((goodPairs R a).filter (fun uv => sqNorm (uv.1 - uv.2) = c)).image
    (fun uv => (phi a uv.1, phi a uv.2))
  set A := (Finset.range N ×ˢ Finset.range N).filter
    (fun xy => ((xy.1 : ZMod p) + θ.1, (xy.2 : ZMod p) + θ.2) ∈ U_c)
  have unpack : ∀ {a₁ a₂ : ℕ}, (a₁, a₂) ∈ A →
      a₁ < N ∧ a₂ < N ∧
      ∃ u v : Fin D → ℤ,
        u ∈ isoPoints R a ∧ v ∈ isoPoints R a ∧ u + v ∈ isoPoints R a ∧
        phi a u = (a₁ : ZMod p) + θ.1 ∧ phi a v = (a₂ : ZMod p) + θ.2 ∧
        sqNorm (u - v) = c := by
    intro a₁ a₂ hmem
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmem
    rcases hmem with ⟨⟨ha₁, ha₂⟩, hU⟩
    rw [Finset.mem_image] at hU
    rcases hU with ⟨⟨u, v⟩, huv, heq⟩
    rw [Finset.mem_filter] at huv
    have hgp := (Finset.mem_filter.mp huv.1).2
    refine ⟨ha₁, ha₂, u, v, hgp.1, hgp.2.1, hgp.2.2, congrArg Prod.fst heq,
      congrArg Prod.snd heq, huv.2⟩
  constructor
  · rintro ⟨h0, h1, h2⟩
    rcases unpack h0 with ⟨_, _, u, v, hu, hv, _, hpu, hpv, hcu⟩
    rcases unpack h1 with ⟨hxh, _, u', v₁, hu', hv₁, hus₁, hpu', hpv₁, hcu'⟩
    rcases unpack h2 with ⟨_, _, u₂, v', hu₂, hv', hus₂, hpu₂, hpv', hcv'⟩
    have hv1_eq : v₁ = v := phi_inj_on_isoPoints a hv₁ hv (hpv₁.trans hpv.symm)
    have hu2_eq : u₂ = u := phi_inj_on_isoPoints a hu₂ hu (hpu₂.trans hpu.symm)
    rw [hv1_eq] at hus₁ hcu'
    rw [hu2_eq] at hus₂ hcv'
    have hsum_phi : phi a (u' + v) = phi a (u + v') := by
      rw [phi_add, phi_add, hpu', hpv, hpu, hpv']
      push_cast
      ring
    have hsum_eq : u' + v = u + v' := phi_inj_on_isoPoints a hus₁ hus₂ hsum_phi
    set Δ : Fin D → ℤ := u' - u
    have hΔv : v' - v = Δ := by
      funext i
      have hi := congrFun hsum_eq i
      simp only [Pi.add_apply, Pi.sub_apply, Δ] at hi ⊢
      omega
    have hφΔ : phi a Δ = (h : ZMod p) := by
      rw [phi_sub, hpu', hpu]
      push_cast
      ring
    have hltp : h < p := lt_of_lt_of_le (by omega : h < N) hNp
    have hΔne : Δ ≠ 0 := by
      intro h0Δ
      have : (h : ZMod p) = 0 := by
        rw [← hφΔ, h0Δ]
        simp [phi]
      exact nat_cast_zmod_ne_zero hh hltp this
    have hΔpos : 1 ≤ sqNorm Δ := sqNorm_pos_of_ne_zero hΔne
    have h1' : u' - v = (u - v) + Δ := by
      funext i; simp only [Pi.sub_apply, Pi.add_apply, Δ]; ring
    have h2' : u - v' = (u - v) - Δ := by
      funext i
      have hi := congrFun hΔv i
      simp only [Pi.sub_apply, Δ] at hi ⊢
      omega
    have hpara := sqNorm_parallelogram (u - v) Δ
    rw [← h1', ← h2', hcu', hcv', hcu] at hpara
    linarith
  · rintro ⟨h0, h1, h2⟩
    rcases unpack h0 with ⟨hxh, _, u₀, v₀, hu₀, hv₀, _, hpu₀, hpv₀, hcu₀⟩
    rcases unpack h1 with ⟨_, _, u₁, v₁, hu₁, hv₁, hus₁, hpu₁, hpv₁, hcu₁⟩
    rcases unpack h2 with ⟨_, _, u₂, v₂, hu₂, hv₂, hus₂, hpu₂, hpv₂, hcu₂⟩
    have hv1_eq : v₁ = v₀ := phi_inj_on_isoPoints a hv₁ hv₀ (hpv₁.trans hpv₀.symm)
    have hu2_eq : u₂ = u₀ := phi_inj_on_isoPoints a hu₂ hu₀ (hpu₂.trans hpu₀.symm)
    rw [hv1_eq] at hus₁ hcu₁
    rw [hu2_eq] at hus₂ hcu₂
    have hsum_phi : phi a (u₁ + v₀) = phi a (u₀ + v₂) := by
      rw [phi_add, phi_add, hpu₁, hpv₀, hpu₀, hpv₂]
      push_cast
      ring
    have hsum_eq : u₁ + v₀ = u₀ + v₂ := phi_inj_on_isoPoints a hus₁ hus₂ hsum_phi
    set Δ : Fin D → ℤ := u₀ - u₁
    have hΔv : v₀ - v₂ = Δ := by
      funext i
      have hi := congrFun hsum_eq i
      simp only [Pi.add_apply, Pi.sub_apply, Δ] at hi ⊢
      omega
    have hφΔ : phi a Δ = (h : ZMod p) := by
      rw [phi_sub, hpu₀, hpu₁]
      push_cast
      ring
    have hltp : h < p := lt_of_lt_of_le (by omega : h < N) hNp
    have hΔne : Δ ≠ 0 := by
      intro h0Δ
      have : (h : ZMod p) = 0 := by
        rw [← hφΔ, h0Δ]
        simp [phi]
      exact nat_cast_zmod_ne_zero hh hltp this
    have hΔpos : 1 ≤ sqNorm Δ := sqNorm_pos_of_ne_zero hΔne
    have h1' : u₁ - v₀ = (u₀ - v₀) - Δ := by
      funext i; simp only [Pi.sub_apply, Δ]; ring
    have h2' : u₀ - v₂ = (u₀ - v₀) + Δ := by
      funext i
      have hi := congrFun hΔv i
      simp only [Pi.sub_apply, Pi.add_apply, Δ] at hi ⊢
      omega
    have hpara := sqNorm_parallelogram (u₀ - v₀) Δ
    rw [← h2', ← h1', hcu₂, hcu₁, hcu₀] at hpara
    linarith

/-- Purely finite isolated-point modulo-`p` construction of a corner-free subset of `[N]^2` from
integer ball sum-pairs. Uses zero measure theory and zero Voronoi cells. -/
theorem exists_cornerFree_of_intBall {D N p R : ℕ}
    (hp : p.Prime) (hNp : N ≤ p) (hD : 1 ≤ D)
    (h2R : 2 * R < p) (hM : 9 * (intBall D R).card ≤ 2 * p) :
    ∃ A : Finset (ℕ × ℕ),
      A ⊆ Finset.range N ×ˢ Finset.range N ∧
      CornerFree A ∧
      N ^ 2 * (intBallPairs D R).card ≤ 3 * p ^ 2 * (4 * R ^ 2 + 1) * A.card := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨a, ha⟩ := exists_good_a (p := p) hD h2R hM
  let Ψ : ((Fin D → ℤ) × (Fin D → ℤ)) → ZMod p × ZMod p := fun uv => (phi a uv.1, phi a uv.2)
  have hΨ_inj : Set.InjOn Ψ (goodPairs R a : Set ((Fin D → ℤ) × (Fin D → ℤ))) := by
    intro uv₁ h₁ uv₂ h₂ heq
    have h1' := (Finset.mem_filter.mp h₁).2
    have h2' := (Finset.mem_filter.mp h₂).2
    exact Prod.ext
      (phi_inj_on_isoPoints a h1'.1 h2'.1 (congrArg Prod.fst heq))
      (phi_inj_on_isoPoints a h1'.2.1 h2'.2.1 (congrArg Prod.snd heq))
  set U := (goodPairs R a).image Ψ
  have hUcard : U.card = (goodPairs R a).card := Finset.card_image_of_injOn hΨ_inj
  obtain ⟨θ, hθ⟩ := exists_shift_for_image (N := N) (p := p) U
  set Bset := (Finset.range N ×ˢ Finset.range N).filter
    (fun xy => ((xy.1 : ZMod p) + θ.1, (xy.2 : ZMod p) + θ.2) ∈ U)
  set Cset : Finset ℤ := Finset.Icc (0 : ℤ) (4 * (R : ℤ) ^ 2)
  have hCcard : Cset.card = 4 * R ^ 2 + 1 := by
    rw [Int.card_Icc]
    have hcast : (4 * (R : ℤ) ^ 2 + 1 - 0) = ((4 * R ^ 2 + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hcast, Int.toNat_natCast]
  let slice : ℤ → Finset (ℕ × ℕ) := fun c =>
    (Finset.range N ×ˢ Finset.range N).filter (fun xy =>
      ((xy.1 : ZMod p) + θ.1, (xy.2 : ZMod p) + θ.2) ∈
        ((goodPairs R a).filter (fun uv => sqNorm (uv.1 - uv.2) = c)).image Ψ)
  have hcover : Bset ⊆ Cset.biUnion slice := by
    intro xy hxy
    rw [Finset.mem_filter] at hxy
    rw [Finset.mem_image] at hxy
    rcases hxy.2 with ⟨uv, huv, hΨuv⟩
    have huvP := (Finset.mem_filter.mp huv).1
    have huB : uv.1 ∈ intBall D R := (Finset.mem_product.mp (Finset.mem_filter.mp huvP).1).1
    have hvB : uv.2 ∈ intBall D R := (Finset.mem_product.mp (Finset.mem_filter.mp huvP).1).2
    set c := sqNorm (uv.1 - uv.2)
    have hc_mem : c ∈ Cset := by
      rw [Finset.mem_Icc]
      exact ⟨sqNorm_nonneg (uv.1 - uv.2), sqNorm_sub_le_four_mul huB hvB⟩
    rw [Finset.mem_biUnion]
    refine ⟨c, hc_mem, Finset.mem_filter.mpr ⟨hxy.1, ?_⟩⟩
    rw [Finset.mem_image]
    exact ⟨uv, Finset.mem_filter.mpr ⟨huv, rfl⟩, hΨuv⟩
  have hCne : Cset.Nonempty := by
    refine ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by positivity⟩⟩
  obtain ⟨c, _, hcmax⟩ := Finset.exists_max_image Cset (fun c => (slice c).card) hCne
  have hB_le : Bset.card ≤ (4 * R ^ 2 + 1) * (slice c).card := by
    calc
      Bset.card ≤ (Cset.biUnion slice).card := Finset.card_le_card hcover
      _ ≤ ∑ c' ∈ Cset, (slice c').card := Finset.card_biUnion_le
      _ ≤ ∑ _c' ∈ Cset, (slice c).card := Finset.sum_le_sum (fun c' hc' => hcmax c' hc')
      _ = (4 * R ^ 2 + 1) * (slice c).card := by rw [Finset.sum_const, smul_eq_mul, hCcard]
  refine ⟨slice c, Finset.filter_subset _ _, slice_cornerFree hNp a θ c, ?_⟩
  calc
    N ^ 2 * (intBallPairs D R).card
        ≤ N ^ 2 * (3 * (goodPairs R a).card) := Nat.mul_le_mul_left _ ha
    _ = 3 * (N ^ 2 * U.card) := by rw [hUcard]; ring
    _ ≤ 3 * (p ^ 2 * Bset.card) := Nat.mul_le_mul_left 3 hθ
    _ ≤ 3 * (p ^ 2 * ((4 * R ^ 2 + 1) * (slice c).card)) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left (p ^ 2) hB_le)
    _ = 3 * p ^ 2 * (4 * R ^ 2 + 1) * (slice c).card := by ring

end CornersDiamond
