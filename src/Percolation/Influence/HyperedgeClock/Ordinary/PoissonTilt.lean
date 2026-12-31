/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.ChargeGain
public import Percolation.Tools.Probability.MarkedPoisson.MarkAlgebra
public import Percolation.Tools.Probability.MarkedPoisson.Scale

/-!
# Changing the intensity at a fixed charge threshold

The marked Poisson scale derivative pays for qualified insertions. A uniform majorant
also controls the charge when the threshold moves. See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype E]

/-! ### A summable majorant for the marked terms -/

private theorem norm_term_le {r R : E → ℝ} (hr : ∀ e, 0 ≤ r e) (hle : ∀ e, r e ≤ R e)
    {F : ∀ m : ℕ, (Fin m → E) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ m π, 0 ≤ F m π ∧ F m π ≤ m + C) (m : ℕ) :
    ‖poissonTerm r (fun n π _ _ => F n π) m‖ ≤
      (1 + C) * ((2 * ∑ e, R e) ^ m / (m.factorial : ℝ)) := by
  have hm : (m : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast @Nat.lt_two_pow_self m
  have hm' : (m : ℝ) + C ≤ (1 + C) * 2 ^ m := by
    rw [add_mul, one_mul]
    exact add_le_add ((le_add_of_nonneg_right zero_le_one).trans hm)
      (le_mul_of_one_le_right hC (one_le_pow₀ (by norm_num)))
  have hR : ∀ e, 0 ≤ R e := fun e => (hr e).trans (hle e)
  rw [split_poissonTerm_free]
  have hprod (π : Fin m → E) : 0 ≤ ∏ k, r (π k) := prod_nonneg fun _ _ => hr _
  have ha : 0 ≤ ∑ π : Fin m → E, (∏ k, r (π k)) * F m π :=
    sum_nonneg fun π _ => mul_nonneg (hprod π) (hf m π).1
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) ha)]
  calc
    _ ≤ 1 / (m.factorial : ℝ) * ∑ π : Fin m → E, (∏ k, R (π k)) * ((1 + C) * 2 ^ m) := by
      refine mul_le_mul (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
        (sum_le_sum fun π _ => ?_) ha (by positivity)
      · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun _ _ => hr _))
      · exact mul_le_mul (prod_le_prod₀ (fun _ _ => hr _) (fun _ _ => hle _))
          ((hf m π).2.trans hm') (hf m π).1 (prod_nonneg fun _ _ => hR _)
    _ = _ := by rw [← sum_mul, ← Fintype.sum_pow, mul_pow]; ring

private theorem summable_linear_term {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {F : ∀ m : ℕ, (Fin m → E) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ m π, 0 ≤ F m π ∧ F m π ≤ m + C) :
    Summable (poissonTerm r (fun n π _ _ => F n π)) :=
  .of_norm_bounded ((Real.summable_pow_div_factorial _).mul_left _)
    (norm_term_le hr (fun _ => le_rfl) hC hf)

variable [DecidableEq E] (G : Network V E) (a b : V) (s : ClockState V E)

private theorem charge_bounds {S : ℝ} (hS : 0 ≤ S) (m : ℕ) (π : Fin m → E) :
    0 ≤ totalCharge G s.eqv a b S π ∧ totalCharge G s.eqv a b S π ≤ m + S := by
  unfold totalCharge
  constructor
  · exact add_nonneg (sum_nonneg fun k _ => atomCharge_nonneg G s.eqv a b S π k)
      (by split <;> first | assumption | rfl)
  refine add_le_add ?_ (by split <;> first | assumption | rfl)
  simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
    sum_le_card_nsmul univ _ (1 : ℝ) (fun k _ => atomCharge_le_one G s.eqv a b hS π k)

/-- Each large component contributes at most its number of atoms. -/
theorem largeNonTermCount_bounds (S : ℝ) (m : ℕ) (π : Fin m → E) :
    0 ≤ largeNonTermCount G s.eqv a b S π ∧ largeNonTermCount G s.eqv a b S π ≤ m := by
  unfold largeNonTermCount
  refine ⟨sum_nonneg fun _ _ => by split <;> positivity, ?_⟩
  refine (sum_le_card_nsmul _ _ (1 : ℝ) ?_).trans_eq (by simp)
  intro k _
  split_ifs with h
  · exact one_div_le_one_div_of_le zero_lt_one (by
      exact_mod_cast one_le_edgeCompMass G s.eqv π k h.1) |>.trans_eq (one_div_one)
  · exact zero_le_one

/-- The charge series converges for every nonnegative rate and threshold. -/
theorem summable_poissonTerm_totalCharge {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {S : ℝ} (hS : 0 ≤ S) :
    Summable (poissonTerm r (fun _ π _ _ => totalCharge G s.eqv a b S π)) :=
  summable_linear_term hr hS (charge_bounds G a b s hS)

/-- The large-component count series is dominated by the atom count. -/
theorem summable_poissonTerm_largeNonTermCount {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (S : ℝ) :
    Summable (poissonTerm r (fun _ π _ _ => largeNonTermCount G s.eqv a b S π)) := by
  refine summable_linear_term hr (C := 0) le_rfl fun m π => ?_
  rw [add_zero]
  exact largeNonTermCount_bounds G a b s S m π

/-- The expected number of large nonterminal components is at most the original total rate. -/
theorem largeCountN_bounds (hs : ∀ e, 0 ≤ s.rate e) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (S : ℝ) : 0 ≤ largeCountN G a b s t S ∧ largeCountN G a b s t S ≤ s.totalRate := by
  let r := fun e => (1 - t) * s.rate e
  have hr : ∀ e, 0 ≤ r e := fun e => mul_nonneg (sub_nonneg.mpr ht.2) (hs e)
  refine ⟨markedPoissonExp_nonneg hr fun m π _ _ => (largeNonTermCount_bounds G a b s S m π).1,
    le_trans ?_ ((markedPoissonExp_atomCount r).le.trans (sum_le_sum fun e _ =>
      mul_le_of_le_one_left (hs e) (sub_le_self _ ht.1)))⟩
  have hsum := summable_linear_term hr (F := fun m _ => (m : ℝ)) (C := 0) le_rfl
    (fun m _ => ⟨Nat.cast_nonneg _, (add_zero _).ge⟩)
  refine Summable.tsum_le_tsum (fun m => ?_)
    (summable_poissonTerm_largeNonTermCount G a b s hr S) hsum
  rw [split_poissonTerm_free, split_poissonTerm_free]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun π _ =>
    mul_le_mul_of_nonneg_left (largeNonTermCount_bounds G a b s S m π).2
      (prod_nonneg fun _ _ => hr _))
    (by positivity)

private theorem continuous_charge (m : ℕ) (π : Fin m → E) :
    Continuous fun S => totalCharge G s.eqv a b S π := by
  unfold totalCharge
  refine Continuous.add (continuous_finsetSum _ fun k _ => ?_) ?_
  · unfold atomCharge
    split_ifs <;> fun_prop
  · split_ifs <;> fun_prop

/-- Continuity of normalized charge along a bounded threshold curve, including integer masses. -/
theorem continuousOn_chargeG (hs : ∀ e, 0 ≤ s.rate e) {I : Set ℝ} {t S : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (ht : ContinuousOn t I) (hS : ContinuousOn S I)
    (htb : ∀ x ∈ I, t x ∈ Set.Icc (0 : ℝ) 1) (hSb : ∀ x ∈ I, S x ∈ Set.Icc (0 : ℝ) C) :
    ContinuousOn (fun x => chargeG G a b s (t x) (S x)) I := by
  unfold chargeG markedPoissonExp
  refine continuousOn_const.mul (continuousOn_tsum (fun m => ?_)
    ((Real.summable_pow_div_factorial (2 * ∑ e, s.rate e)).mul_left (1 + C)) ?_)
  · simp_rw [split_poissonTerm_free]
    refine ContinuousOn.mul (by fun_prop) (continuousOn_finsetSum _ fun π _ => ?_)
    exact ContinuousOn.mul (by fun_prop) ((continuous_charge G a b s m π).comp_continuousOn hS)
  · intro m x hx
    refine norm_term_le (fun e => mul_nonneg (sub_nonneg.mpr (htb x hx).2) (hs e))
      (fun e => mul_le_of_le_one_left (hs e) (sub_le_self _ (htb x hx).1)) hC ?_ m
    intro n π
    have h := charge_bounds G a b s (hSb x hx).1 n π
    exact ⟨h.1, h.2.trans (by gcongr; exact (hSb x hx).2)⟩

/-! ### Differentiation in the undisclosed fraction -/

open scoped Classical in
private theorem insertion_expectation_le {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {S : ℝ} (hS : 0 ≤ S) (e : E) :
    S * markedPoissonExp r (fun _ π _ _ => if isQualOcc G s.eqv a b S π e then 1 else 0) ≤
      markedPoissonExp r (fun _ π _ _ => totalCharge G s.eqv a b S (Fin.cons e π) -
        totalCharge G s.eqv a b S π) := by
  let Q := fun m (π : Fin m → E) => if isQualOcc G s.eqv a b S π e then (1 : ℝ) else 0
  let D := fun m (π : Fin m → E) => totalCharge G s.eqv a b S (Fin.cons e π) -
    totalCharge G s.eqv a b S π
  have hd (m : ℕ) (π : Fin m → E) : 0 ≤ D m π ∧ D m π ≤ m + (1 + S) := by
    refine ⟨sub_nonneg.mpr (totalCharge_insert_gain G s.eqv a b hS π e).1, ?_⟩
    refine (sub_le_self _ (charge_bounds G a b s hS m π).1).trans ?_
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
      (charge_bounds G a b s hS _ (Fin.cons e π)).2
  have hq : ∀ m π, 0 ≤ S * Q m π ∧ S * Q m π ≤ S := by
    intro m π
    unfold Q
    split_ifs <;> simp [hS]
  rw [← markedPoissonExp_const_mul]
  refine Summable.tsum_le_tsum (fun m => ?_)
    (split_summable_poissonTerm hr hq) (summable_linear_term hr (by positivity) hd)
  rw [split_poissonTerm_free, split_poissonTerm_free]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun π _ =>
    mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => hr _)) (by positivity)
  obtain ⟨h, h'⟩ := totalCharge_insert_gain G s.eqv a b hS π e
  split_ifs with he
  · rw [mul_one, le_sub_iff_add_le']
    exact h' he
  · rw [mul_zero]; exact sub_nonneg.mpr h

open scoped Classical in
/-- At fixed threshold the negative rate derivative dominates the normalized qualified rate
multiplied by the threshold. Here `t` is the undisclosed fraction, not the intensity. -/
theorem exists_chargeG_deriv (hs : ∀ e, 0 ≤ s.rate e) (hM : 0 < s.totalRate)
    {t S : ℝ} (ht : t ≤ 1) (hS : 0 ≤ S) :
    ∃ d : ℝ, HasDerivAt (fun u => chargeG G a b s u S) (-d) t ∧ 0 ≤ d ∧
      1 / s.totalRate * (S * markedPoissonExp (fun e => (1 - t) * s.rate e)
        (fun _ π _ _ => ∑ e, if isQualOcc G s.eqv a b S π e then s.rate e else 0)) ≤ d := by
  let r := fun e => (1 - t) * s.rate e
  have hr : ∀ e, 0 ≤ r e := fun e => mul_nonneg (sub_nonneg.mpr ht) (hs e)
  let D := fun e => markedPoissonExp r (fun _ π _ _ =>
    totalCharge G s.eqv a b S (Fin.cons e π) - totalCharge G s.eqv a b S π)
  refine ⟨1 / s.totalRate * ∑ e, s.rate e * D e, ?_, ?_, ?_⟩
  · have hd := hasDerivAt_markedPoissonExp_scale hs
      (fun _ π => totalCharge G s.eqv a b S π) zero_le_one hS (fun m π => by
        obtain ⟨hp, hb⟩ := charge_bounds G a b s hS m π
        rwa [abs_of_nonneg hp, one_mul]) (1 - t)
    simpa only [chargeG, D, r, Function.comp_def, mul_neg, mul_one] using
      (hd.comp t ((hasDerivAt_id' t).const_sub 1)).const_mul (1 / s.totalRate)
  · exact mul_nonneg (by positivity) (sum_nonneg fun e _ => mul_nonneg (hs e)
      (markedPoissonExp_nonneg hr fun _ π _ _ =>
        sub_nonneg.mpr (totalCharge_insert_gain G s.eqv a b hS π e).1))
  · let f := fun e m (π : Fin m → E) (_ : Fin m → ℝ) =>
      if isQualOcc G s.eqv a b S π e then s.rate e else 0
    have hf : ∀ e ∈ univ, ∀ m π u, |f e m π u| ≤ s.totalRate := by
      intro e _ m π u
      unfold f
      split_ifs
      · rw [abs_of_nonneg (hs e)]
        exact single_le_sum (fun i _ => hs i) (mem_univ e)
      · rw [abs_zero]; exact hM.le
    rw [markedPoissonExp_sum_s hr univ hf (fun _ _ _ _ => measurable_const), mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => ?_) (by positivity)
    have h := mul_le_mul_of_nonneg_left (insertion_expectation_le G a b s hr hS e) (hs e)
    rw [mul_left_comm, ← markedPoissonExp_const_mul] at h
    simpa only [f, mul_ite, mul_one, mul_zero] using h

/-- Increasing the undisclosed fraction decreases the expected charge. -/
theorem antitoneOn_chargeG (hs : ∀ e, 0 ≤ s.rate e) (hM : 0 < s.totalRate)
    {S : ℝ} (hS : 0 ≤ S) : AntitoneOn (fun t => chargeG G a b s t S) (Set.Iic 1) := by
  have hd := fun t (ht : t ∈ Set.Iic (1 : ℝ)) => exists_chargeG_deriv G a b s hs hM ht hS
  refine antitoneOn_of_deriv_nonpos (convex_Iic _) (fun t ht =>
    (hd t ht).choose_spec.1.continuousAt.continuousWithinAt) (fun t ht =>
    (hd t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt) ?_
  intro t ht
  obtain ⟨d, h, h0, _⟩ := hd t (interior_subset ht)
  rw [h.deriv]
  exact neg_nonpos.mpr h0

end Percolation.Influence.HyperedgeClock
