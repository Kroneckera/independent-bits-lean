/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.CandidateIntegral
public import Percolation.Giant.CrossingRate.CandidatePass
public import Percolation.Giant.CrossingRate.ChildBound
public import Percolation.Giant.CrossingRate.JensenBound
public import Percolation.Giant.CrossingRate.Moderate
public import Percolation.Giant.CrossingRate.WeightEntropy

/-!
# A uniform bound for the normalized crossing-rate tail

Fix a cap on the total rate and take the supremum over networks in two fixed universes.
Every common bound above `32` improves by a factor of `0.999`: the moderate rates rule out
low levels, while at high levels the candidate budget cannot pay for the second moment
forced by a near-maximizer. See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory

namespace Percolation.CrossingRate

universe u v

variable {V : Type u} {E : Type v} [Fintype E] {G : Network V E} {r : E → ℝ}

section Moments

variable [Finite V] [DecidableEq E]

private theorem normTailMoment_le_at_zero (G : Network V E) (hr : ∀ e, 0 ≤ r e) (n : ℝ) :
    normTailMoment G r n ≤ normTailMoment G r 0 := by
  unfold normTailMoment
  rw [ite_eq_left (le_refl (0 : ℝ))]
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · refine mul_le_mul_of_nonneg_left (bernExp_mono (isBias_rateBias hr) fun ω => ?_)
      (inv_nonneg.mpr (sum_nonneg fun e _ => hr e))
    refine sum_le_sum fun P _ => ?_
    split
    · exact le_rfl
    · exact sq_nonneg _

private theorem normTailMoment_zero_le_sum (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) :
    normTailMoment G r 0 ≤ ∑ e, r e := by
  rw [normTailMoment, ite_eq_left (le_refl (0 : ℝ))]
  split_ifs with hM
  · exact hM.ge
  have hpos := lt_of_le_of_ne (sum_nonneg (s := univ) fun e _ => hr e) (Ne.symm hM)
  rw [inv_mul_le_iff₀ hpos]
  refine le_trans ?_ (bernExp_const (rateBias r) _).le
  refine bernExp_mono (isBias_rateBias hr) fun ω => ?_
  rw [hG.sum_crossingRate_sq_eq, sum_mul]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (edgeCrossingRate_le_sum G hr _ e) (hr e)

/-- The full moment is covered by the moderate part and the tail, with a possible overlap
at the cutoff itself. -/
private theorem normTailMoment_zero_lt_add (hG : G.IsBond) (hG2 : ∀ e, #(G.members e) = 2)
    (hr : ∀ e, 0 < r e) (hM : 0 < ∑ e, r e) :
    normTailMoment G r 0 < 31.5 + normTailMoment G r 30000 := by
  refine lt_of_le_of_lt ?_ (add_lt_add_of_lt_of_le (moderate_crossingRate_sq_lt hG hG2 hr hM)
    le_rfl)
  simp only [normTailMoment, ite_eq_right hM.ne', ite_eq_left (le_refl (0 : ℝ)),
    ite_eq_right (by norm_num : ¬(30000 : ℝ) ≤ 0)]
  rw [← mul_add, ← bernExp_add]
  refine mul_le_mul_of_nonneg_left (bernExp_mono (isBias_rateBias fun e => (hr e).le) fun ω => ?_)
    (inv_nonneg.mpr hM.le)
  rw [← sum_add_distrib]
  refine sum_le_sum fun P _ => ?_
  rcases le_or_gt (G.crossingRate r (G.conn ω) P) (Real.exp 30000) with hp | hp
  · rw [ite_eq_left hp]
    exact le_add_of_nonneg_right (ite_nonneg (sq_nonneg _) le_rfl)
  · rw [ite_eq_right hp.not_ge, ite_eq_left hp.le, zero_add]

private theorem low_level_bound (hG : G.IsBond) (hG2 : ∀ e, #(G.members e) = 2)
    (hr : ∀ e, 0 < r e) (hM : 0 < ∑ e, r e) {n B : ℝ} (hn : 0 ≤ n) (hn' : n ≤ 9800)
    (hB : 32 < B) (ht : crossingTailPsi 30000 * normTailMoment G r 30000 ≤ B) :
    crossingTailPsi n * normTailMoment G r n ≤ 0.999 * B := by
  have ht' : normTailMoment G r 30000 ≤ 0.009 * B := by
    refine ((le_div_iff₀' (crossingTailPsi_pos _)).mpr ht).trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using inv_crossingTailPsi_30000_lt.le)
      (le_trans (by norm_num) hB.le)
  rw [crossingTailPsi_eq_one_of_le hn hn', one_mul]
  refine (normTailMoment_le_at_zero G (fun e => (hr e).le) n).trans ?_
  exact (normTailMoment_zero_lt_add hG hG2 hr hM).le.trans (by linarith only [hB, ht'])

end Moments

/-- The total rate bounds the moment and also bounds every level with a nonzero tail. -/
private theorem coarse_tail_bound (M : ℝ) : IsTailBound.{u, v} M (crossingTailPsi M * M) := by
  intro V E _ _ _ G r hG _ hr hM n hn
  have hr₀ := fun e => (hr e).le
  have hM₀ := (sum_nonneg fun e _ => hr₀ e).trans hM
  rcases le_or_gt n M with h | h
  · exact mul_le_mul_of_nonneg (crossingTailPsi_mono hn hM₀ h)
      ((normTailMoment_le_at_zero G hr₀ n).trans ((normTailMoment_zero_le_sum hG hr₀).trans hM))
      (crossingTailPsi_pos _).le hM₀
  have hcut : M < Real.exp n := h.trans_le
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp n))
  have hzero : (fun ω => ∑ P ∈ (G.conn ω).classPairs,
      if Real.exp n ≤ G.crossingRate r (G.conn ω) P then G.crossingRate r (G.conn ω) P ^ 2 else 0) =
      fun _ => 0 := funext fun ω => sum_eq_zero fun P _ =>
    ite_eq_right ((G.crossingRate_le_sum hr₀ _ P).trans_lt (hM.trans_lt hcut)).not_ge
  rw [normTailMoment, ite_eq_right (hM₀.trans_lt h).not_ge, hzero, bernExp_const, mul_zero,
    ite_self, mul_zero]
  exact mul_nonneg (crossingTailPsi_pos _).le hM₀

/-- The scale weight absorbs the change of tail factor, leaving the normalized candidate rate. -/
private theorem scaleWeight_mul_child_le {n L B M C Z : ℝ} (hn : 9800 ≤ n) (hL : 0 ≤ L)
    (hL' : L ≤ 0.44 * (9800 * (n / 9800) ^ (2 / 5 : ℝ))) (hB : 0 ≤ B) (hM : 0 < M)
    (hC : 0 ≤ C) (hZ : Z ≤ B * C / (Real.exp (-L) * crossingTailPsi (n - L - 10))) :
    scaleWeight (9800 * (n / 9800) ^ (2 / 5 : ℝ)) L * Z ≤
      B * M / crossingTailPsi n * (C / (Real.exp (-L) * M)) := by
  have hψ := crossingTailPsi_pos (n - L - 10)
  have hψ' := crossingTailPsi_pos n
  refine (mul_le_mul_of_nonneg (psi_ratio_ge hn hL hL') hZ (scaleWeight_nonneg _ _)
    (by positivity)).trans_eq ?_
  field_simp

/-- Integrate the child-network estimate over the thinning window. -/
private theorem integral_pairMoment_le [Fintype V] [DecidableEq V] {M B n a h : ℝ}
    (hub : IsTailBound.{u, v} M B)
    (hB : 0 ≤ B) (hG : G.IsBond) (hG2 : ∀ e, #(G.members e) = 2) (hr : ∀ e, 0 < r e)
    (hM : 0 < ∑ e, r e) (hcap : ∑ e, r e ≤ M) (hn : 9800 ≤ n) (ha : 0 < a)
    (hab : a ≤ 0.44 * (9800 * (n / 9800) ^ (2 / 5 : ℝ))) :
    let D := 9800 * (n / 9800) ^ (2 / 5 : ℝ)
    let b := 0.44 * D
    (∫ L in a..b, scaleWeight D L *
      poissonExp (1 - Real.exp (-L)) r (fun k₁ => poissonExp (Real.exp (-L)) r fun k₂ =>
        pairMoment G r n (h ^ 2 / Real.exp (-L) ^ 2) k₁ (k₁ + k₂))) ≤
      B * (∑ e, r e) / crossingTailPsi n *
        ∫ L in a..b, candidateRate G r (1 - Real.exp (-L)) (h ^ 2 / Real.exp (-L) ^ 2) /
          (Real.exp (-L) * ∑ e, r e) := by
  intro D b
  have hr₀ := fun e => (hr e).le
  have hD : D ≤ n := by
    unfold D
    rw [← le_div_iff₀' (by norm_num)]
    exact Real.rpow_le_self_of_one_le ((one_le_div (by norm_num)).mpr hn) (by norm_num)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab
    (intervalIntegrable_scaleWeight_pairMoment hG hr₀ ha.le hab)
    ((intervalIntegrable_candidateRate_div hG hr hM ha hab).const_mul _) ?_
  intro L hL
  have hL₀ := ha.trans_le hL.1
  have hu := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL₀.le))
  have hshift : 0 < n - L - 10 := by linarith only [hn, hD, show L ≤ 0.44 * D from hL.2]
  exact scaleWeight_mul_child_le hn hL₀.le hL.2 hB hM (candidateRate_nonneg G hr₀ hu _)
    (child_network_upper_bound hub hG hG2 hr hcap hL₀ hshift)

/-- The candidate budget is too small even for the lower bound on the designated mass. -/
private theorem scaled_budget_lt {q J A B R ψ : ℝ} (hq : 1 ≤ q) (hB : 0 < B) (hR : 0 < R)
    (hψ : 0 < ψ) (hA : 0.998 * B / ψ < A) (hJ : 0.2329 * (9800 * q) ≤ J) :
    B * R / ψ * (0.2 * (0.44 * (9800 * q) - (12 + Real.log q)) + 610 * q) <
      R * A * (0.812 ^ 2 - Real.exp (-20)) * J := by
  have hD : 0 < 9800 * q := mul_pos (by norm_num) (zero_lt_one.trans_le hq)
  have hc : 0 ≤ 0.812 ^ 2 - Real.exp (-20) := by linarith only [candidate_budget_lt]
  calc
    _ < B * R / ψ * (0.998 * (0.812 ^ 2 - Real.exp (-20)) * 0.2329 * (9800 * q)) := by
      refine mul_lt_mul_of_pos_left ?_ (div_pos (mul_pos hB hR) hψ)
      refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right candidate_budget_lt hD)
      linarith only [Real.log_nonneg hq]
    _ = R * (0.998 * B / ψ) * (0.812 ^ 2 - Real.exp (-20)) * (0.2329 * (9800 * q)) := by ring
    _ ≤ _ := by
      have hA₀ : 0 < A := lt_trans (by positivity) hA
      gcongr

private theorem high_level_bound [Finite V] [DecidableEq E] {M B n : ℝ}
    (hub : IsTailBound.{u, v} M B) (hB : 32 < B) (hG : G.IsBond) (hG2 : ∀ e, #(G.members e) = 2)
    (hr : ∀ e, 0 < r e) (hM : 0 < ∑ e, r e) (hcap : ∑ e, r e ≤ M) (hn : 9800 < n) :
    crossingTailPsi n * normTailMoment G r n ≤ 0.999 * B := by
  classical
  let := Fintype.ofFinite V
  apply le_of_not_gt
  intro hnear
  have hB₀ : 0 < B := lt_trans (by norm_num) hB
  obtain ⟨hA, hent⟩ := weight_and_entropy hG hG2 hr hM hB hn (hub G r hG hG2 hr hcap) hnear
  have hA₀ := (div_pos (mul_pos (by norm_num) hB₀) (crossingTailPsi_pos n)).trans hA
  have hpass := candidate_pass_gt hG hG2 hr hM hn hA₀ hent
  have hlower := jensen_lower_bound hG hr hM hn hA₀ hpass
  let q := (n / 9800) ^ (2 / 5 : ℝ)
  have hq : 1 ≤ q := Real.one_le_rpow ((one_le_div (by norm_num)).mpr hn.le) (by norm_num)
  obtain ⟨hab, hJ, -⟩ := scaleWeight_integrals hq
  have ha := add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 12) (Real.log_nonneg hq)
  have hchild := integral_pairMoment_le (h := q ^ (-(3 / 4 : ℝ)) / 40) hub hB₀.le hG hG2 hr
    hM hcap hn.le ha hab.le
  have hbudget := mul_le_mul_of_nonneg_left (candidate_integral_le hG hG2 hr hM hn.le)
    (div_pos (mul_pos hB₀ hM) (crossingTailPsi_pos n)).le
  exact (scaled_budget_lt hq hB₀ hM (crossingTailPsi_pos n) hA hJ).not_ge
    (hlower.trans (hchild.trans hbudget))

private theorem improve_tail_bound {M B : ℝ} (hub : IsTailBound.{u, v} M B) (hB : 32 < B) :
    IsTailBound.{u, v} M (0.999 * B) := by
  intro V E _ _ _ G r hG hG2 hr hcap n hn
  rcases (sum_nonneg (s := univ) fun e _ => (hr e).le).eq_or_lt with hzero | hM
  · rw [normTailMoment, ite_eq_left hzero.symm, mul_zero]
    exact mul_nonneg (by norm_num) (le_trans (by norm_num) hB.le)
  rcases le_or_gt n 9800 with h | h
  · exact low_level_bound hG hG2 hr hM hn h hB (hub G r hG hG2 hr hcap 30000 (by norm_num))
  · exact high_level_bound hub hB hG hG2 hr hM hcap h

/-- Values at a fixed total-rate cap. Contraction and restriction preserve both universes. -/
private def tailValues (M : ℝ) : Set ℝ :=
  {x : ℝ | ∃ (V : Type u) (E : Type v) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
    (G : Network V E) (r : E → ℝ) (n : ℝ), G.IsBond ∧ (∀ e, #(G.members e) = 2) ∧
      (∀ e, 0 < r e) ∧ ∑ e, r e ≤ M ∧ 0 ≤ n ∧ x = crossingTailPsi n * normTailMoment G r n}

private theorem isTailBound_iff {M B : ℝ} :
    IsTailBound.{u, v} M B ↔ B ∈ upperBounds (tailValues.{u, v} M) := by
  constructor
  · rintro hub _ ⟨V, E, _, _, _, G, r, n, hG, hG2, hr, hcap, hn, rfl⟩
    exact hub G r hG hG2 hr hcap n hn
  · intro hub V E _ _ _ G r hG hG2 hr hcap n hn
    exact hub ⟨V, E, inferInstance, inferInstance, inferInstance, G, r, n, hG, hG2, hr,
      hcap, hn, rfl⟩

/-- The normalized second moment of crossing rates in a finite loopless bond network is
at most `32 / crossingTailPsi n`, including the entire second moment at level zero. -/
theorem crossingTailPsi_mul_normTailMoment_le {V : Type u} {E : Type v} [Finite V] [Fintype E]
    [DecidableEq E] {G : Network V E} (hG : G.IsBond) (hG2 : ∀ e, #(G.members e) = 2)
    {r : E → ℝ} (hr : ∀ e, 0 < r e) {n : ℝ} (hn : 0 ≤ n) :
    crossingTailPsi n * normTailMoment G r n ≤ 32 := by
  let := Fintype.ofFinite V
  let M := ∑ e, r e
  have hx : crossingTailPsi n * normTailMoment G r n ∈ tailValues.{u, v} M :=
    ⟨V, E, inferInstance, inferInstance, inferInstance, G, r, n, hG, hG2, hr, le_rfl, hn, rfl⟩
  have hbdd : BddAbove (tailValues.{u, v} M) := ⟨_, isTailBound_iff.mp (coarse_tail_bound M)⟩
  have hsup := isLUB_csSup ⟨_, hx⟩ hbdd
  refine (hsup.1 hx).trans (le_of_not_gt fun hgt => ?_)
  have hbetter := isTailBound_iff.mp (improve_tail_bound (isTailBound_iff.mpr hsup.1) hgt)
  exact (mul_lt_of_lt_one_left (lt_trans (by norm_num) hgt) (by norm_num : (0.999 : ℝ) < 1)).not_ge
    (hsup.2 hbetter)

end Percolation.CrossingRate
