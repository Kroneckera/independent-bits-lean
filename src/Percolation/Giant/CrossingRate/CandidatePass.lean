/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.DesignatedRoad
public import Percolation.Giant.CrossingRate.DirectionalMixture
public import Percolation.Giant.CrossingRate.Scalar.TailNumbers
public import Percolation.Giant.CrossingRate.ScoreVariance
public import Percolation.Tools.Probability.GibbsMixture

/-!
# Passing the two-endpoint candidate test

The entropy bound controls a single tilt averaged across scales. For each orientation, the
exterior scan converts this tilt into a lower bound on the weight passing the near-endpoint
test. Inclusion-exclusion then gives the strict two-endpoint bound `candidate_pass_gt`.
See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace Percolation.CrossingRate

private structure PassScales (n D h a b J : ℝ) : Prop where
  n_nonneg : 0 ≤ n
  D_pos : 0 < D
  h_pos : 0 < h
  sq_le : h ^ 2 ≤ 1 / 1600
  balance : n * h ^ 2 = D / 1600
  left_pos : 0 < a
  ordered : a ≤ b
  right_le : b + b ≤ n
  small : ∀ L, a ≤ L → Real.exp (-L) ≤ 1 / 10000 ∧ Real.exp (-L) ^ 2 ≤ 0.00005 * h ^ 2
  mass : J = ∫ L in a..b, scaleWeight D L
  mass_le : 0.2329 * D ≤ J
  second : (∫ L in a..b, scaleWeight D L ^ 2) ≤ 0.148 * D

private theorem passScales {n : ℝ} (hn : 9800 < n) :
    let q := (n / 9800) ^ (2 / 5 : ℝ)
    let D := 9800 * q
    let h := q ^ (-(3 / 4 : ℝ)) / 40
    let a := 12 + Real.log q
    let b := 0.44 * D
    PassScales n D h a b (∫ L in a..b, scaleWeight D L) := by
  intro q D h a b
  have hn' : 1 ≤ n / 9800 := (one_le_div (by norm_num)).mpr hn.le
  have hq : 1 ≤ q := Real.one_le_rpow hn' (by norm_num)
  have hq₀ := zero_lt_one.trans_le hq
  have hD : 0 < D := mul_pos (by norm_num) hq₀
  have hqpow : q ^ (5 / 2 : ℝ) = n / 9800 := by
    unfold q
    rw [← Real.rpow_mul (zero_le_one.trans hn')]
    norm_num
  have hsq : h ^ 2 = q ^ (-(3 / 2 : ℝ)) / 1600 := by
    unfold h
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq₀.le]
    norm_num
  obtain ⟨hab, hJ, hJ₂⟩ := scaleWeight_integrals hq
  refine ⟨by linarith only [hn], hD, by unfold h; positivity, ?_, ?_, ?_, hab.le, ?_,
    fun _ hL => scale_thinning_bounds hq hL, rfl, hJ, hJ₂⟩
  · rw [hsq]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_one_of_one_le_of_nonpos hq (by norm_num)) (by norm_num)
  · have hprod : q ^ (5 / 2 : ℝ) * q ^ (-(3 / 2 : ℝ)) = q := by
      rw [← Real.rpow_add hq₀]
      norm_num
    rw [hqpow] at hprod
    unfold D
    rw [hsq]
    linear_combination (9800 / 1600 : ℝ) * hprod
  · exact add_pos_of_pos_of_nonneg (by norm_num) (Real.log_nonneg hq)
  · have hqn : q ≤ n / 9800 := hqpow ▸
      calc
        q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
        _ ≤ q ^ (5 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
    unfold b D
    linarith only [hqn, hq₀]

variable {n D h a b J : ℝ}

private theorem PassScales.mass_pos (s : PassScales n D h a b J) : 0 < J :=
  (mul_pos (by norm_num) s.D_pos).trans_le s.mass_le

private theorem PassScales.threshold (s : PassScales n D h a b J) {L : ℝ} (hL : L ≤ b) :
    h ^ 2 / Real.exp (-L) ^ 2 ≤ Real.exp n / 4 ∧
      ⌈h ^ 2 / Real.exp (-L) ^ 2⌉₊ ≤ ⌈h ^ 2 / Real.exp (-b) ^ 2⌉₊ := by
  refine ⟨?_, Nat.ceil_mono (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg hL)) 2))⟩
  rw [Real.exp_neg, inv_pow, div_inv_eq_mul, sq (Real.exp L), ← Real.exp_add,
    div_eq_inv_mul]
  exact mul_le_mul (s.sq_le.trans (by norm_num))
    (Real.exp_le_exp.mpr ((add_le_add hL hL).trans s.right_le)) (Real.exp_pos _).le
    (by norm_num)

private theorem continuous_weight (D : ℝ) : Continuous (scaleWeight D) :=
  (continuous_const.sub ((continuous_id.add continuous_const).div_const _)).pow 6

private theorem PassScales.penalty_le (s : PassScales n D h a b J) :
    (∫ L in a..b, scaleWeight D L * prefixPenalty h L) / J ≤ 0.51 / 1600 := by
  have hb (L) (hL : a ≤ L) : prefixPenalty h L ∈ Set.Icc 0 (0.51 / 1600) := by
    obtain ⟨ht, ht'⟩ := s.small L hL
    obtain ⟨hl, hu⟩ := (prefix_score_bounds ht ht').2
    exact ⟨hl, hu.trans (by linarith only [s.sq_le])⟩
  rw [div_le_iff₀ s.mass_pos, mul_comm, s.mass, ← intervalIntegral.integral_mul_const,
    intervalIntegral.integral_of_le s.ordered, intervalIntegral.integral_of_le s.ordered]
  have hm := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))
  refine integral_mono_of_nonneg ?_
    (((continuous_weight D).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mul_const _) ?_
  · filter_upwards [hm] with L hL using mul_nonneg (scaleWeight_nonneg D L) (hb L hL.1.le).1
  · filter_upwards [hm] with L hL using
      mul_le_mul_of_nonneg_left (hb L hL.1.le).2 (scaleWeight_nonneg D L)

private theorem PassScales.variance_le (s : PassScales n D h a b J) (N : ℕ) :
    2 * (1.381 * n) * ∑ k ∈ range N,
      ((∫ L in a..b, scaleWeight D L * prefixCoeff h L k) / J) ^ 2 ≤
        4.0002 * 1.381 * (1 / 1600) * 0.148 / 0.2329 ^ 2 := by
  have hn := s.n_nonneg
  have hD := s.D_pos
  have hsum := sum_sq_integral_prefixCoeff_le s.ordered (continuous_weight D)
    (scaleWeight_nonneg D) N h J
  have hround : 2 * (h ^ 2 + Real.exp (-a) ^ 2) ≤ 2.0001 * h ^ 2 := by
    linarith only [(s.small a le_rfl).2]
  have hnum := mul_le_mul hround s.second
    (intervalIntegral.integral_nonneg s.ordered fun _ _ => sq_nonneg _) (by positivity)
  have hratio := div_le_div₀ (by positivity) hnum (by positivity)
    (pow_le_pow_left₀ (by positivity) s.mass_le 2)
  have hh := mul_le_mul_of_nonneg_left (hsum.trans hratio) (by positivity : 0 ≤ 2 * (1.381 * n))
  refine hh.trans_eq ?_
  calc
    _ = 4.0002 * 1.381 * (n * h ^ 2) * (0.148 * D) / (0.2329 * D) ^ 2 := by ring
    _ = _ := by rw [s.balance]; field_simp

private theorem PassScales.cost_lt (s : PassScales n D h a b J) (N : ℕ) :
    (∫ L in a..b, scaleWeight D L * prefixPenalty h L) / J +
      Real.sqrt (2 * (1.381 * n) * ∑ k ∈ range N,
        ((∫ L in a..b, scaleWeight D L * prefixCoeff h L k) / J) ^ 2) < 0.098 := by
  have hs := Real.sqrt_le_sqrt (s.variance_le N)
  rw [Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)] at hs
  rw [add_comm]
  exact (add_le_add hs s.penalty_le).trans_lt pass_prob_bounds.1

/-- Extend the score to all scales by keeping it constant to the left of the interval. -/
private theorem weighted_integral_max (hab : a ≤ b) (w f : ℝ → ℝ) :
    (∫ L in a..b, w L * f (max a L)) = ∫ L in a..b, w L * f L := by
  apply intervalIntegral.integral_congr
  intro L hL
  rw [Set.uIcc_of_le hab] at hL
  simp only [max_eq_right hL.1]

private theorem prefix_mixture_lower {ι : Type*} [Countable ι] (s : PassScales n D h a b J)
    (N : ℕ) (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i) (hρ₁ : ∑' i, ρ i = 1)
    (Φ : ι → (ℕ → ℝ) → ℝ) (hm : ∀ i, Measurable (Φ i)) {C Z : ℝ}
    (hb : ∀ i W, Φ i W ∈ Set.Icc 0 C) (hZ : 0 < Z)
    (hz : ∑' i, ρ i * ∫ W, Φ i W ∂expSeqLaw 1 = Z)
    (hH : ∑' i, ρ i * ∫ W, Φ i W / Z * Real.log (Φ i W / Z) ∂expSeqLaw 1 ≤ 1.381 * n) :
    Real.exp (-0.098) * (Z * J) ≤
      ∫ L in a..b, scaleWeight D L * ∑' i, ρ i * ∫ W, Φ i W * Real.exp (-prefixPenalty h L -
        ∑ k ∈ range N, prefixCoeff h L k * (1 - W k)) ∂expSeqLaw 1 := by
  have hscore (L : ℝ) := prefix_score_bounds (s.small _ (le_max_left a L)).1
    (s.small _ (le_max_left a L)).2
  have hmax : Measurable fun L => max a L := measurable_const.max measurable_id
  have hg := ProbabilityTheory.gibbsMixture_lower_bound ρ hρ hρ₁ Φ hm
    (fun i W => (hb i W).1) (fun i W => (hb i W).2) hZ hz
    (mul_nonneg (by norm_num) s.n_nonneg) hH s.ordered (scaleWeight D)
    (continuous_weight D) (scaleWeight_nonneg D) N (fun k L => prefixCoeff h (max a L) k)
    (fun L => prefixPenalty h (max a L)) (fun k => (measurable_prefixCoeff h k).comp hmax)
    (fun k L => ((hscore L).1 k).1) (fun k L => ((hscore L).1 k).2)
    ((measurable_prefixPenalty h).comp hmax) (fun L => (hscore L).2.1)
    (fun L => (hscore L).2.2.trans (by linarith only [s.sq_le])) s.mass s.mass_pos
  have hc (k : ℕ) := weighted_integral_max s.ordered (scaleWeight D) (fun L => prefixCoeff h L k)
  simp only [weighted_integral_max s.ordered (scaleWeight D) (prefixPenalty h), hc] at hg
  refine le_trans ?_ (hg.trans_eq ?_)
  · rw [mul_left_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (s.cost_lt N).le)) hZ.le) s.mass_pos.le
  · apply intervalIntegral.integral_congr
    intro L hL
    rw [Set.uIcc_of_le s.ordered] at hL
    simp only [max_eq_right hL.1]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {G : Network V E} {r : E → ℝ}

private theorem seeded_entropy_eq (G : Network V E) (r : E → ℝ) (n Z : ℝ) :
    seededExp r (fun e k => desigWeight G r n e k / Z * Real.log (desigWeight G r n e k / Z)) =
      Z⁻¹ * seededExp r (fun e k => if 0 < desigWeight G r n e k then
        desigWeight G r n e k * Real.log (desigWeight G r n e k / Z) else 0) := by
  have he (e k) : desigWeight G r n e k / Z * Real.log (desigWeight G r n e k / Z) =
      Z⁻¹ * (if 0 < desigWeight G r n e k then
        desigWeight G r n e k * Real.log (desigWeight G r n e k / Z) else 0) := by
    split
    · rw [div_eq_inv_mul, mul_assoc]
    · next hn =>
      rw [le_antisymm (not_lt.mp hn) (desigWeight_nonneg G r n e k), zero_div, zero_mul, mul_zero]
  simp only [seededExp, he, poissonExp_const_mul]
  rw [mul_left_comm Z⁻¹]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun e _ => mul_left_comm (r e) Z⁻¹ _

private theorem endpoint_integral_lower (s : PassScales n D h a b J) (hG : G.IsBond)
    (hG₂ : ∀ e, (G.members e).card = 2) (hr : ∀ e, 0 < r e) (hM : 0 < ∑ e, r e)
    {Z : ℝ} (hZ : 0 < Z) (hz : seededExp r (desigWeight G r n) = Z)
    (hH : Z⁻¹ * seededExp r (fun e k => if 0 < desigWeight G r n e k then
      desigWeight G r n e k * Real.log (desigWeight G r n e k / Z) else 0) ≤ 1.381 * n)
    {σ τ : E → V} (hm : ∀ e, G.members e = {σ e, τ e}) (hne : ∀ e, σ e ≠ τ e) :
    Real.exp (-0.098) * (Z * J) ≤ ∫ L in a..b, scaleWeight D L *
      ((∑ e, r e)⁻¹ * ∑ e, r e * endpointExp G r n h L (σ e) e) := by
  classical
  obtain ⟨ρ, Φ, hρ, hρ₁, hmΦ, hb, hlaw, hscan⟩ := exists_endpoint_mixture hG hG₂ hr hM n hm hne
  have hent := (hlaw (fun x => x / Z * Real.log (x / Z))).trans (seeded_entropy_eq G r n Z)
  have hg := prefix_mixture_lower s ⌈h ^ 2 / Real.exp (-b) ^ 2⌉₊ ρ hρ hρ₁ Φ hmΦ hb hZ
    ((hlaw id).trans hz) (hent.trans_le hH)
  have hpos := (mul_pos (Real.exp_pos _) (mul_pos hZ s.mass_pos)).trans_le hg
  refine hg.trans (intervalIntegral.integral_mono_on s.ordered
    (intervalIntegral.intervalIntegrable_of_integral_ne_zero hpos.ne')
    (intervalIntegrable_endpointExp (G := G) (n := n) (h := h) (D := D)
      (fun e => (hr e).le) s.left_pos.le σ) ?_)
  intro L hL
  obtain ⟨hcut, hN⟩ := s.threshold hL.2
  exact mul_le_mul_of_nonneg_left (hscan s.h_pos (s.left_pos.trans_le hL.1) hcut hN)
    (scaleWeight_nonneg D L)

private theorem candidate_integral_lower (s : PassScales n D h a b J) (hr : ∀ e, 0 < r e)
    {σ τ : E → V} (hm : ∀ e, G.members e = {σ e, τ e}) :
    (∫ L in a..b, scaleWeight D L * ((∑ e, r e)⁻¹ * ∑ e, r e * endpointExp G r n h L (σ e) e)) +
      (∫ L in a..b, scaleWeight D L * ((∑ e, r e)⁻¹ * ∑ e, r e * endpointExp G r n h L (τ e) e)) -
      seededExp r (desigWeight G r n) * J ≤
      ∫ L in a..b, scaleWeight D L * ((∑ e, r e)⁻¹ * ∑ e, r e * candidateExp G r n h L e) := by
  classical
  have hr₀ := fun e => (hr e).le
  have hi := intervalIntegrable_endpointExp (G := G) (n := n) (h := h) (D := D) (L₁ := b)
    hr₀ s.left_pos.le
  have hz := ((continuous_weight D).intervalIntegrable (μ := volume) a b).mul_const
    (seededExp r (desigWeight G r n))
  rw [s.mass, mul_comm (seededExp _ _), ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add (hi σ) (hi τ),
    ← intervalIntegral.integral_sub ((hi σ).add (hi τ)) hz]
  refine intervalIntegral.integral_mono_on s.ordered (((hi σ).add (hi τ)).sub hz)
    (intervalIntegrable_candidateExp hr₀ s.left_pos.le) ?_
  intro L hL
  have ht := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (s.left_pos.le.trans hL.1))
  have hu (e) : endpointExp G r n h L (σ e) e + endpointExp G r n h L (τ e) e -
      poissonExp 1 r (desigWeight G r n e) ≤ candidateExp G r n h L e :=
    candidateExp_lower (n := n) (s := h ^ 2 / Real.exp (-L) ^ 2) hr (Real.exp_pos _).le ht (hm e)
  have hp := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun e _ => mul_le_mul_of_nonneg_left (hu e) (hr₀ e))
    (inv_nonneg.mpr (sum_nonneg (s := univ) fun e _ => hr₀ e))) (scaleWeight_nonneg D L)
  simpa only [seededExp, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] using hp

open Classical in
/-- Under the designated-weight tilt and independent scale averaging, the probability that
both endpoints pass their cluster-atom thresholds is strictly greater than `0.812`. -/
theorem candidate_pass_gt {G : Network V E} (hG : G.IsBond)
    (hG2 : ∀ e, (G.members e).card = 2) {r : E → ℝ} (hr : ∀ e, 0 < r e) (hM : 0 < ∑ e, r e)
    {n : ℝ} (hn : 9800 < n)
    (hA_pos : 0 < seededExp r (desigWeight G r n))
    (hH : (seededExp r (desigWeight G r n))⁻¹ * seededExp r (fun e k =>
        if 0 < desigWeight G r n e k then
          desigWeight G r n e k * Real.log (desigWeight G r n e k / seededExp r (desigWeight G r n))
        else 0) ≤ 1.381 * n) :
    let q := (n / 9800) ^ (2 / 5 : ℝ)
    let D := 9800 * q
    let h := q ^ (-(3 / 4 : ℝ)) / 40
    let L₀ := 12 + Real.log q
    let L₁ := 0.44 * D
    let J := ∫ L in L₀..L₁, scaleWeight D L
    0.812 * (seededExp r (desigWeight G r n) * J) <
      ∫ L in L₀..L₁, scaleWeight D L * ((∑ e, r e)⁻¹ * ∑ e, r e *
        poissonExp (1 - Real.exp (-L)) r fun k₁ => poissonExp (Real.exp (-L)) r fun k₂ =>
          if IsCandidate G (h ^ 2 / Real.exp (-L) ^ 2) e k₁ then
            desigWeight G r n e (k₁ + k₂)
          else 0) := by
  intro q D h L₀ L₁ J
  have s : PassScales n D h L₀ L₁ J := passScales hn
  choose σ τ hne hm using fun e => card_eq_two.mp (hG2 e)
  have hσ := endpoint_integral_lower s hG hG2 hr hM hA_pos rfl hH hm hne
  have hτ := endpoint_integral_lower s hG hG2 hr hM hA_pos rfl hH
    (σ := τ) (τ := σ) (fun e => (hm e).trans (pair_comm _ _)) (fun e => (hne e).symm)
  have hp := mul_lt_mul_of_pos_right pass_prob_bounds.2 (mul_pos hA_pos s.mass_pos)
  rw [sub_mul, one_mul, mul_assoc, two_mul] at hp
  exact hp.trans_le ((sub_le_sub_right (add_le_add hσ hτ) _).trans
    (candidate_integral_lower s hr hm))

end Percolation.CrossingRate
