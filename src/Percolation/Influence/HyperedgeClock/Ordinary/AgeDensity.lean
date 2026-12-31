/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.Charge
public import Percolation.Tools.Probability.MarkedPoisson.MarkAlgebra
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The age density and the uncensored bill

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- Closed-form derivative `p'(L)` of `ordDensity n L` on the three open pieces
`(12, 32)`, `(32, 12 + H)`, `(12 + H, 32 + H)` (and `0` at breakpoints/outside). -/
noncomputable def ordDensityDeriv (n L : ℝ) : ℝ :=
  if 12 < L ∧ L < 32 then
    (1 / 20 : ℝ) * hAlpha * Real.exp (-hAlpha * (L - 12))
  else if 32 < L ∧ L < 12 + stepCutoff n then
    (1 / 20 : ℝ) * hAlpha *
      (Real.exp (-hAlpha * (L - 12)) - Real.exp (-hAlpha * (L - 32)))
  else if 12 + stepCutoff n < L ∧ L < 32 + stepCutoff n then
    -(1 / 20 : ℝ) * hAlpha * Real.exp (-hAlpha * (L - 32))
  else 0

/-! The qualification test only uses a finite mask: which atoms exceed the observation
threshold and which possible integer masses exceed the age-dependent mass threshold. -/

variable (G : Network V E) (a b : V) (s : ClockState V E)

omit [Fintype E] in
private theorem measurableSet_qualified (eqv : Setoid V) (n : ℝ) (c : Bool) {m : ℕ}
    (π : Fin m → E) (e : E) :
    MeasurableSet {p : ℝ × (Fin m → ℝ) | isQualified G eqv a b π p.2
      (Real.exp (-p.1)) (stepThresh n p.1 c) e} := by
  classical
  let A : ℝ × (Fin m → ℝ) → Fin m → Bool :=
    fun p k => if Real.exp (-p.1) < p.2 k then true else false
  let B : ℝ × (Fin m → ℝ) → Fin (m + 1) → Bool := fun p i =>
    if stepThresh n p.1 c ≤ (i.val : ℝ) then true else false
  have ma : Measurable A := Measurable.of_eval fun k =>
    Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const measurable_const
  have mb : Measurable B := Measurable.of_eval fun i =>
    Measurable.ite (measurableSet_le (by unfold stepThresh; fun_prop) measurable_const)
      measurable_const measurable_const
  let code : ℝ × (Fin m → ℝ) → (Fin m → Bool) × (Fin (m + 1) → Bool) := fun p => (A p, B p)
  let Q : Set (ℝ × (Fin m → ℝ)) :=
    {p | isQualified G eqv a b π p.2 (Real.exp (-p.1)) (stepThresh n p.1 c) e}
  have heq : Q = code ⁻¹' (code '' Q) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image code Q) ?_
    rintro q ⟨p, hp, h⟩
    have hA (j : Fin m) : Real.exp (-p.1) < p.2 j ↔ Real.exp (-q.1) < q.2 j := by
      simpa [code, A] using congrFun (congrArg Prod.fst h) j
    have hB (y : ℕ) (hy : y ≤ m) : stepThresh n p.1 c ≤ (y : ℝ) ↔
        stepThresh n q.1 c ≤ (y : ℝ) := by
      simpa [code, B] using congrFun (congrArg Prod.snd h) ⟨y, Nat.lt_succ_of_le hy⟩
    have hd : discPart G eqv π p.2 (Real.exp (-p.1)) =
        discPart G eqv π q.2 (Real.exp (-q.1)) := by
      unfold discPart
      congr 2
      funext x
      exact Bool.eq_iff_iff.mpr (by simp only [discOpen_eq_true, hA])
    have hr (x y : V) : discPart G eqv π p.2 (Real.exp (-p.1)) x y ↔
        discPart G eqv π q.2 (Real.exp (-q.1)) x y := by rw [hd]
    have hm (v : V) : compMass G eqv π p.2 (Real.exp (-p.1)) v =
        compMass G eqv π q.2 (Real.exp (-q.1)) v := by
      simp only [compMass, hA, hr]
    have hs (v : V) := hB _ (compMass_le G eqv π q.2 (Real.exp (-q.1)) v)
    simpa only [Q, Set.mem_ofPred_eq, isQualified, compPasses, compHasTerm, hr, hm, hs] using hp
  change MeasurableSet Q
  rw [heq]
  exact (ma.prodMk mb) (Set.to_countable _).measurableSet

omit [Fintype E] in
/-- Joint measurability of the retention rule, including the censoring floor. -/
theorem measurable_retFrac (eqv : Setoid V) (n : ℝ) (c : Bool) {m : ℕ}
    (π : Fin m → E) (e : E) :
    Measurable fun p : ℝ × (Fin m → ℝ) => retFrac G a b eqv n p.1 c π p.2 e := by
  unfold retFrac
  refine Measurable.ite (measurableSet_qualified G a b eqv n c π e) (by fun_prop) ?_
  cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

/-- Cost of one marked placement before taking the Poisson expectation. -/
noncomputable def placementBill (n L : ℝ) (c : Bool) {m : ℕ} (π : Fin m → E)
    (u : Fin m → ℝ) : ℝ :=
  Real.exp (2 * L) * (nextState G a b s n L c π u).totalRate / s.totalRate

/-- Expectation form of the fixed-age bill. -/
theorem fixedAgeBill_eq (n L : ℝ) (c : Bool) : fixedAgeBill G a b s n L c =
    markedPoissonExp s.rate (fun _ π _ u => placementBill G a b s n L c π u) := rfl

/-- The placement bill is jointly measurable in age and the residual marks. -/
theorem measurable_placementBill (n : ℝ) (c : Bool) {m : ℕ} (π : Fin m → E) :
    Measurable fun p : ℝ × (Fin m → ℝ) => placementBill G a b s n p.1 c π p.2 := by
  simp only [placementBill, ClockState.totalRate_def, nextState_rate]
  exact Measurable.div (Measurable.mul (by fun_prop) (Finset.measurable_sum _ fun e _ =>
    (measurable_retFrac G a b s.eqv n c π e).mul measurable_const)) measurable_const

variable (hs : ∀ e, 0 ≤ s.rate e) (hM : 0 < s.totalRate)

include hs hM

/-- Pointwise cost is nonnegative. -/
theorem placementBill_nonneg (n L : ℝ) (c : Bool) {m : ℕ} (π : Fin m → E) (u : Fin m → ℝ) :
    0 ≤ placementBill G a b s n L c π u :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (sum_nonneg fun e _ =>
    mul_nonneg (retFrac_nonneg G a b s.eqv n L c π u e) (hs e))) hM.le

/-- Pointwise cost at nonnegative age is bounded by the reciprocal undisclosed fraction. -/
theorem placementBill_le_exp (n : ℝ) {L : ℝ} (hL : 0 ≤ L) (c : Bool) {m : ℕ}
    (π : Fin m → E) (u : Fin m → ℝ) : placementBill G a b s n L c π u ≤ Real.exp L := by
  refine (div_le_iff₀ hM).mpr ?_
  refine (mul_le_mul_of_nonneg_left (nextState_totalRate_le G a b s hs n hL c π u)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add, two_mul, add_neg_cancel_right]

private theorem placementBill_bound (n L : ℝ) (c : Bool) {m : ℕ}
    (π : Fin m → E) (u : Fin m → ℝ) : |placementBill G a b s n L c π u| ≤ Real.exp L + 1 := by
  rw [abs_of_nonneg (placementBill_nonneg G a b s hs hM n L c π u)]
  refine (div_le_iff₀ hM).mpr ?_
  simp only [ClockState.totalRate_def, nextState_rate, mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hs e)
  unfold retFrac
  split_ifs
  · rw [← Real.exp_add, two_mul, add_neg_cancel_right]; exact le_add_of_nonneg_right zero_le_one
  · rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  · rw [mul_zero]; positivity

/-- The ordinary bill is measurable in the age for either censoring mode. -/
theorem measurable_fixedAgeBill (n : ℝ) (cens : Bool) :
    Measurable (fun L : ℝ => fixedAgeBill G a b s n L cens) := by
  simp_rw [fixedAgeBill_eq, ← markedPoissonExp_swap_su]
  exact measurable_markedPoissonExp_param hs (F := fun L _ π => placementBill G a b s n L cens π)
    (fun _ π => measurable_placementBill G a b s n cens π)
    (fun L => ⟨Real.exp L + 1, fun _ π u => placementBill_bound G a b s hs hM n L cens π u⟩)

/-- Fixed-age cost lies in the same interval as the pointwise cost. -/
theorem fixedAgeBill_bounds (n : ℝ) {L : ℝ} (hL : 0 ≤ L) (c : Bool) :
    0 ≤ fixedAgeBill G a b s n L c ∧ fixedAgeBill G a b s n L c ≤ Real.exp L := by
  rw [fixedAgeBill_eq, ← markedPoissonExp_swap_su]
  refine ⟨markedPoissonExp_nonneg hs (fun _ π u _ =>
    placementBill_nonneg G a b s hs hM n L c π u), ?_⟩
  refine le_trans ?_ (markedPoissonExp_const s.rate (Real.exp L)).le
  exact markedPoissonExp_mono_s hs (f := fun _ π => placementBill G a b s n L c π)
    (g := fun _ _ _ => Real.exp L)
    (fun _ π u => placementBill_bound G a b s hs hM n L c π u)
    (C₂ := Real.exp L) (fun _ _ _ => (abs_of_pos (Real.exp_pos _)).le)
    (fun _ π => (measurable_placementBill G a b s n c π).comp
      (measurable_const.prodMk measurable_id)) (fun _ _ => measurable_const)
    (fun _ π u => placementBill_le_exp G a b s hs hM n hL c π u)

omit hs hM

/-! ### Bounds and differentiability of the offset average -/

private theorem alpha_pos : 0 < hAlpha := by norm_num [hAlpha]

/-- At the upper end of the offset range the exponential density equals the envelope. -/
private theorem dens_at_upper (L : ℝ) : hDens L = hAlpha * Real.exp (-hAlpha * (L - 32)) := by
  rw [hDens, mul_comm _ hAlpha, mul_assoc, ← Real.exp_add]
  congr 2
  unfold hAlpha
  ring

private theorem density_bounds (n L : ℝ) :
    (0 ≤ ordDensity n L ∧ ordDensity n L ≤ hDens L) ∧
      ordDensityDeriv n L ≤ (5 / 100 : ℝ) * hDens L := by
  have ha := alpha_pos
  have he : hAlpha * Real.exp (-hAlpha * (L - 12)) ≤ hDens L := by
    rw [dens_at_upper]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr ha.le))) ha.le
  have hden : 0 ≤ hDens L := (mul_nonneg ha.le (Real.exp_pos _).le).trans he
  constructor
  · let f := fun x : ℝ => if x < L ∧ L < x + stepCutoff n then
        hAlpha * Real.exp (-hAlpha * (L - x)) else 0
    have h0 : ∀ x, 0 ≤ f x := by intro x; unfold f; split_ifs <;> positivity
    have hle : (∫ x in Set.Ioo (12 : ℝ) 32, f x) ≤
        ∫ _ in Set.Ioo (12 : ℝ) 32, hDens L := by
      refine integral_mono_of_nonneg (ae_of_all _ h0) (integrable_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      change f x ≤ hDens L
      unfold f
      split_ifs
      · rw [dens_at_upper]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (sub_le_sub_left hx.2.le _) (neg_nonpos.mpr ha.le))) ha.le
      · exact hden
    refine ⟨mul_nonneg (by norm_num) (integral_nonneg h0),
      (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 1 / 20)).trans_eq ?_⟩
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo]
    norm_num
    ring
  · have h0 : 0 ≤ 5 / 100 * hDens L := by positivity
    have h1 : 1 / 20 * hAlpha * Real.exp (-hAlpha * (L - 12)) ≤ 5 / 100 * hDens L := by
      rw [mul_assoc, show (1 / 20 : ℝ) = 5 / 100 by norm_num]
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    unfold ordDensityDeriv
    split_ifs
    · exact h1
    · exact (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le)
        (by positivity)).trans h1
    · exact (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ha.le) (Real.exp_pos _).le).trans h0
    · exact h0

variable {n L : ℝ}

/-- Integrating over the intersection of the two offset windows gives a continuous
formula on the entire support, including the two internal breakpoints. -/
theorem ordDensity_eq (hH : 0 ≤ stepCutoff n) (hL : L ∈ Set.Icc (12 : ℝ) (32 + stepCutoff n)) :
    ordDensity n L = 1 / 20 * (Real.exp (-hAlpha * (L - min 32 L)) -
      Real.exp (-hAlpha * (L - max 12 (L - stepCutoff n)))) := by
  let g := fun x : ℝ => hAlpha * Real.exp (-hAlpha * (L - x))
  have mask : (fun x : ℝ => if x < L ∧ L < x + stepCutoff n then g x else 0) =
      (Set.Ioo (L - stepCutoff n) L).indicator g := by
    funext x
    simp only [Set.indicator_apply, Set.mem_Ioo, sub_lt_iff_lt_add, and_comm]
  have hle : max 12 (L - stepCutoff n) ≤ min 32 L :=
    max_le (le_min (by norm_num) hL.1) (le_min (sub_le_iff_le_add.mpr hL.2) (sub_le_self _ hH))
  unfold ordDensity
  rw [mask, setIntegral_indicator measurableSet_Ioo, Set.Ioo_inter_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  have hc : Continuous g := by unfold g; fun_prop
  congr 1
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => Real.exp (-hAlpha * (L - x))) (fun x _ => ?_)
    (hc.intervalIntegrable _ _)
  have hd := (((hasDerivAt_id' x).const_sub L).const_mul (-hAlpha)).exp
  simpa [g, mul_comm] using hd

private theorem density_deriv_aux (L b : ℝ) :
    HasDerivAt (fun z => Real.exp (-hAlpha * (z - b)))
      (-hAlpha * Real.exp (-hAlpha * (L - b))) L := by
  simpa [mul_comm] using (((hasDerivAt_id' L).sub_const b).const_mul (-hAlpha)).exp

private theorem density_deriv (hH : 20 < stepCutoff n)
    (hL : L ∈ Set.Ioo (12 : ℝ) (32 + stepCutoff n))
    (hl : L ≠ 32) (hr : L ≠ 12 + stepCutoff n) :
    HasDerivAt (ordDensity n) (ordDensityDeriv n L) L := by
  have h0 : 0 ≤ stepCutoff n := le_trans (by norm_num) hH.le
  rcases hl.lt_or_gt with h | h
  · rw [ordDensityDeriv, ite_eq_left ⟨hL.1, h⟩]
    have hd := ((density_deriv_aux L 12).const_sub 1).const_mul (1 / 20)
    rw [neg_mul hAlpha (Real.exp _), neg_neg, ← mul_assoc] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hL.1 h] with z hz
    have hz' : z < 12 + stepCutoff n := by linarith only [hH, hz.2]
    rw [ordDensity_eq h0 ⟨hz.1.le, by linarith only [hz']⟩, min_eq_right hz.2.le,
      max_eq_left (sub_le_iff_le_add.mpr hz'.le), sub_self, mul_zero, Real.exp_zero]
  rw [ordDensityDeriv, ite_eq_right (fun h' => h.not_gt h'.2)]
  rcases hr.lt_or_gt with h' | h'
  · rw [ite_eq_left ⟨h, h'⟩]
    have hd := ((density_deriv_aux L 32).sub (density_deriv_aux L 12)).const_mul (1 / 20)
    rw [show 1 / 20 * hAlpha * (Real.exp (-hAlpha * (L - 12)) - Real.exp (-hAlpha * (L - 32))) =
      1 / 20 * (-hAlpha * Real.exp (-hAlpha * (L - 32)) -
        -hAlpha * Real.exp (-hAlpha * (L - 12))) by ring]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h h'] with z hz
    rw [ordDensity_eq h0 ⟨by linarith only [hz.1], by linarith only [hz.2]⟩,
      min_eq_left hz.1.le, max_eq_left (sub_le_iff_le_add.mpr hz.2.le), Pi.sub_apply]
  · rw [ite_eq_right (fun h'' => h'.not_gt h''.2), ite_eq_left ⟨h', hL.2⟩]
    have hd := ((density_deriv_aux L 32).sub_const (Real.exp (-hAlpha * stepCutoff n))).const_mul
      (1 / 20)
    rw [show -(1 / 20 : ℝ) * hAlpha * Real.exp (-hAlpha * (L - 32)) =
      1 / 20 * (-hAlpha * Real.exp (-hAlpha * (L - 32))) by ring]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h' hL.2] with z hz
    have hz' : 32 ≤ z := by linarith only [hz.1, hH]
    rw [ordDensity_eq h0 ⟨by linarith only [hz'], hz.2.le⟩,
      min_eq_left hz', max_eq_right (le_sub_iff_add_le.mpr hz.1.le), sub_sub_cancel]

/-! ### Integrating the ordinary age -/

private noncomputable def ageKernel (n : ℝ) (F : ℝ → ℝ) (x L : ℝ) : ℝ :=
  if x < L ∧ L < x + stepCutoff n then hAlpha * Real.exp (-hAlpha * (L - x)) * F L else 0

private theorem age_translate (hH : 0 ≤ stepCutoff n) (F : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (12 : ℝ) 32) :
    (∫ v in Set.Ioo (0 : ℝ) (stepCutoff n), hAlpha * Real.exp (-hAlpha * v) * F (x + v)) =
      ∫ L in Set.Ioo (12 : ℝ) (32 + stepCutoff n), ageKernel n F x L := by
  let g := fun L : ℝ => hAlpha * Real.exp (-hAlpha * (L - x)) * F L
  have mask : ageKernel n F x = (Set.Ioo x (x + stepCutoff n)).indicator g := by
    funext L
    simp only [ageKernel, Set.indicator_apply, Set.mem_Ioo, g]
  have hsub : Set.Ioo x (x + stepCutoff n) ⊆ Set.Ioo (12 : ℝ) (32 + stepCutoff n) :=
    Set.Ioo_subset_Ioo hx.1.le (add_le_add_left hx.2.le _)
  rw [mask, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hH,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hH)]
  simpa only [g, add_sub_cancel_left, add_zero] using
    intervalIntegral.integral_comp_add_left g (a := 0) (b := stepCutoff n) x

private theorem integrable_ageKernel {F : ℝ → ℝ} (hF : Measurable F)
    (hb : ∀ L ∈ Set.Ioo (12 : ℝ) (32 + stepCutoff n), 0 ≤ F L ∧ F L ≤ Real.exp L) :
    Integrable (Function.uncurry (ageKernel n F))
      ((volume.restrict (Set.Ioo (12 : ℝ) 32)).prod
        (volume.restrict (Set.Ioo (12 : ℝ) (32 + stepCutoff n)))) := by
  have hm : Measurable (Function.uncurry (ageKernel n F)) := by
    unfold Function.uncurry ageKernel
    exact Measurable.ite ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.add_const _))) (by fun_prop) measurable_const
  refine (integrable_const (hAlpha * Real.exp (32 + stepCutoff n))).mono' hm.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  have ha := alpha_pos
  have h := hb p.2 hp.2
  change ‖ageKernel n F p.1 p.2‖ ≤ _
  rw [Real.norm_eq_abs, ageKernel]
  split_ifs with hx
  · have hx' := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sub_nonneg.mpr hx.1.le))
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg ha.le (Real.exp_pos _).le) h.1)]
    exact mul_le_mul (mul_le_of_le_one_right ha.le hx')
      (h.2.trans (Real.exp_le_exp.mpr hp.2.2.le)) h.1 ha.le
  · rw [abs_zero]; positivity

private theorem stepCutoff_gt (hn : 10 ^ 5 ≤ n) : 20 < stepCutoff n := by
  have he : Real.exp 1 ≤ n := Real.exp_one_lt_three.le.trans (le_trans (by norm_num) hn)
  have h := (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le he)).mpr he
  unfold stepCutoff
  linarith only [h]

private theorem age_tonelli (hH : 0 ≤ stepCutoff n) {F : ℝ → ℝ} (hF : Measurable F)
    (hb : ∀ L ∈ Set.Ioo (12 : ℝ) (32 + stepCutoff n), 0 ≤ F L ∧ F L ≤ Real.exp L) :
    (1 / 20 : ℝ) * (∫ x in Set.Ioo (12 : ℝ) 32, ∫ v in Set.Ioo (0 : ℝ) (stepCutoff n),
        hAlpha * Real.exp (-hAlpha * v) * F (x + v)) =
      ∫ L in Set.Ioo (12 : ℝ) (32 + stepCutoff n), ordDensity n L * F L := by
  rw [setIntegral_congr_fun measurableSet_Ioo (fun _ hx => age_translate hH F hx),
    integral_integral_swap (integrable_ageKernel hF hb), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun L _ => ?_
  rw [ordDensity, mul_assoc, ← integral_mul_const]
  simp only [ageKernel, ite_mul, zero_mul]

/-- The averaged uncensored density vanishes at the endpoints, is continuous and has
the stated derivative off the two breakpoints. Weighting by it recovers the uncensored bill. -/
theorem ordDensity_props_and_tonelli (hs : ∀ e, 0 ≤ s.rate e) {n : ℝ} (hn : 10 ^ 5 ≤ n)
    (hM : stopThreshold n ≤ s.totalRate) :
    20 < stepCutoff n ∧
    ordDensity n 12 = 0 ∧
    ordDensity n (32 + stepCutoff n) = 0 ∧
    ContinuousOn (ordDensity n) (Set.Icc (12 : ℝ) (32 + stepCutoff n)) ∧
    (∀ L ∈ Set.Ioo (12 : ℝ) (32 + stepCutoff n),
      0 ≤ ordDensity n L ∧ ordDensity n L ≤ hDens L ∧
      ordDensityDeriv n L ≤ (5 / 100 : ℝ) * hDens L) ∧
    (∀ L ∈ Set.Ioo (12 : ℝ) (32 + stepCutoff n),
      L ≠ 32 → L ≠ 12 + stepCutoff n →
      HasDerivAt (ordDensity n) (ordDensityDeriv n L) L) ∧
    uncensoredBill G a b s n =
      ∫ L in Set.Ioo (12 : ℝ) (32 + stepCutoff n),
        ordDensity n L * fixedAgeBill G a b s n L false := by
  have h := stepCutoff_gt hn
  have h0 : 0 ≤ stepCutoff n := by linarith only [h]
  have h1 : (12 : ℝ) ≤ 32 := by norm_num
  have h2 := le_add_of_nonneg_right (a := (32 : ℝ)) h0
  have hm := (stopThreshold_pos n).trans_le hM
  refine ⟨h, ?_, ?_, ?_, fun L _ => and_assoc.mp (density_bounds n L),
    fun _ hL => density_deriv h hL, ?_⟩
  · rw [ordDensity_eq h0 ⟨le_rfl, h1.trans h2⟩, min_eq_right h1,
      max_eq_left (sub_le_self _ h0), sub_self, mul_zero]
  · rw [ordDensity_eq h0 ⟨h1.trans h2, le_rfl⟩, min_eq_left h2, add_sub_cancel_right,
      max_eq_right h1, sub_self, mul_zero]
  · refine ContinuousOn.congr (f := fun x : ℝ => 1 / 20 *
      (Real.exp (-hAlpha * (x - min 32 x)) - Real.exp (-hAlpha * (x - max 12 (x - stepCutoff n)))))
      (by fun_prop) (fun _ hx => ordDensity_eq h0 hx)
  · exact age_tonelli h0 (measurable_fixedAgeBill G a b s hs hm n false)
      fun _ hL => fixedAgeBill_bounds G a b s hs hm n (by linarith only [hL.1]) false

/-- Decomposition into a continuous duration and the atom at the cutoff. -/
theorem ordStepExp_fixedAgeBill_eq (hs : ∀ e, 0 ≤ s.rate e) {n : ℝ} (hn : 10 ^ 5 ≤ n)
    (hM : stopThreshold n ≤ s.totalRate) :
    ordStepExp n (fixedAgeBill G a b s n) =
      uncensoredBill G a b s n + censoredBill G a b s n := by
  have h0 : 0 ≤ stepCutoff n := le_trans (by norm_num) (stepCutoff_gt hn).le
  have hm := (stopThreshold_pos n).trans_le hM
  have hmF := measurable_fixedAgeBill G a b s hs hm n
  have hi := integrable_ageKernel (n := n) (hmF false)
    (fun L hL => fixedAgeBill_bounds G a b s hs hm n (L := L) (by linarith only [hL.1]) false)
  unfold ordStepExp uncensoredBill censoredBill
  rw [← mul_add]
  congr 1
  refine integral_add ?_ ?_
  · refine hi.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (age_translate h0 (fun L => fixedAgeBill G a b s n L false) hx).symm
  · refine Integrable.const_mul (integrable_const (Real.exp (32 + stepCutoff n)) |>.mono'
      ((hmF true).comp (measurable_id.add_const _)).aestronglyMeasurable ?_) _
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h := fixedAgeBill_bounds G a b s hs hm n (L := x + stepCutoff n)
      (by linarith only [hx.1, h0]) true
    simp only [Function.comp_apply, id_eq, Real.norm_of_nonneg h.1]
    exact h.2.trans (Real.exp_le_exp.mpr (add_le_add_left hx.2.le _))

end Percolation.Influence.HyperedgeClock
