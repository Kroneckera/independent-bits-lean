/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.ExcessLower
public import Percolation.Giant.CrossingRate.Scan
public import Percolation.Giant.CrossingRate.ScanBracket
public import Percolation.Giant.CrossingRate.SeededCluster
public import Percolation.Tools.Analysis.ExcessWeights
public import Percolation.Tools.Probability.ExpProductScore

/-!
# An upper bound for the derivative of the excess

Reaching `m` atoms takes only `m - 1` waits to decide. The score estimate for that prefix
bounds the derivative of the seeded tail. Multiplication by the intensity cancels the
singular factor in this estimate, so the square-root moment of the excess weights controls
the differentiated series on the whole positive half-line. See `GUIDE.md` §8.
-/

@[expose] public section

/-! ### Excess as a sum of seeded tail probabilities -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.CrossingRate

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private theorem mul_relativeExcess {s : ℝ} (hs : 0 ≤ s) (y : ℕ) :
    (y : ℝ) * Real.relativeExcess s y = max ((y : ℝ) - s) 0 := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · rw [Nat.cast_zero, zero_mul, zero_sub, max_eq_right (neg_nonpos.mpr hs)]
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hy.ne')

open Classical in
/-- The normalized excess is the intensity times the rate-weighted mean relative excess
of the cluster containing an extra atom. -/
theorem excessAtoms_eq_sum_seeded (G : Network V E) (hne : ∀ e, (G.members e).Nonempty)
    {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) {s v : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) :
    excessAtoms G r v s = (∑ e, r e)⁻¹ * (v * ∑ e, r e *
      poissonExp v r fun k => Real.relativeExcess s (seededAtoms G e k)) := by
  let g (e : E) (k : E → ℕ) := Real.relativeExcess s (clusterAtoms G k ⟦(hne e).choose⟧)
  have hg (e : E) : PolyGrowth (g e) := by
    refine polyGrowth_of_bdd zero_le_one fun k => ?_
    unfold g
    rw [abs_of_nonneg (Real.relativeExcess_nonneg hs _)]
    exact Real.relativeExcess_le_one hs _
  have heq (k : E → ℕ) :
      ∑ q : Quotient (G.conn (openOfCount k)), max ((clusterAtoms G k q : ℝ) - s) 0 =
        ∑ e, (k e : ℝ) * g e k := by
    refine Eq.trans ?_ (sum_clusterAtoms_mul G hne k fun q =>
      Real.relativeExcess s (clusterAtoms G k q))
    exact sum_congr rfl fun q _ => (mul_relativeExcess hs _).symm
  rw [excessAtoms, funext heq, poissonExp_palm hv hr hg]
  simp only [g, seededAtoms, dite_eq_left (hne _)]

/-- Probability at intensity `v` that the cluster seeded at `e` contains at least `m` atoms,
including the seed. -/
noncomputable def seededTailProb (G : Network V E) (r : E → ℝ) (e : E) (m : ℕ) (v : ℝ) : ℝ :=
  poissonExp v r fun k => if m ≤ seededAtoms G e k then 1 else 0

/-- The seeded threshold is measurable in the driving waits. -/
theorem measurableSet_seededAtoms_ge (G : Network V E) (r : E → ℝ) (e : E) (m : ℕ) :
    MeasurableSet {W : ℕ → ℝ | m ≤ seededAtoms G e (scanKOut G r e W)} :=
  measurableSet_le measurable_const
    ((measurable_of_countable (seededAtoms G e)).comp (measurable_scanKOut G r e))

/-- The completed scan realizes the seeded Poisson tail under the exponential wait law. -/
theorem seededTailProb_eq_measureReal (G : Network V E) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    (e : E) (m : ℕ) {v : ℝ} (hv : 0 < v) :
    seededTailProb G r e m v =
      (expSeqLaw v).real {W : ℕ → ℝ | m ≤ seededAtoms G e (scanKOut G r e W)} := by
  let Ψ (k : E → ℕ) : ℝ≥0∞ := if m ≤ seededAtoms G e k then 1 else 0
  have h : expSeqLaw v {W : ℕ → ℝ | m ≤ seededAtoms G e (scanKOut G r e W)} =
      ∑' k, ENNReal.ofReal (poissonWeight v r k) * Ψ k := by
    rw [← lintegral_indicator_one (measurableSet_seededAtoms_ge G r e m)]
    refine Eq.trans (lintegral_congr fun W => ?_) (lintegral_scanKOut hv G hr e Ψ)
    by_cases hW : m ≤ seededAtoms G e (scanKOut G r e W) <;> simp [Set.indicator, Ψ, hW]
  have hfin (k : E → ℕ) : ENNReal.ofReal (poissonWeight v r k) * Ψ k ≠ ∞ := by
    unfold Ψ
    split <;> simp
  rw [measureReal_def, h, ENNReal.tsum_toReal_eq hfin, seededTailProb, poissonExp_def]
  refine tsum_congr fun k => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (poissonWeight_nonneg hv.le hr k)]
  unfold Ψ
  split <;> simp

/-- Seeded tails are probabilities for every positive intensity. -/
theorem seededTailProb_mem (G : Network V E) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (e : E) (m : ℕ)
    {v : ℝ} (hv : 0 < v) : seededTailProb G r e m v ∈ Set.Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_expSeqLaw hv
  rw [seededTailProb_eq_measureReal G hr e m hv]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- The relative excess of a seeded cluster is a mixture of its tail indicators. The product
of the Poisson weights and the excess weights dominates the double series. -/
theorem poissonExp_relativeExcess_seededAtoms_eq_tsum (G : Network V E) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (e : E) {s v : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) :
    poissonExp v r (fun k => Real.relativeExcess s (seededAtoms G e k)) =
      ∑' m, Real.excessWeight s m * seededTailProb G r e m v := by
  let F (k : E → ℕ) (m : ℕ) := poissonWeight v r k *
    (Real.excessWeight s m * (if m ≤ seededAtoms G e k then (1 : ℝ) else 0))
  have hprod := (hasSum_poissonWeight v r).summable.mul_of_nonneg
    (Real.summable_excessWeight hs) (poissonWeight_nonneg hv hr) (Real.excessWeight_nonneg hs)
  have hF : Summable (Function.uncurry F) := by
    refine Summable.of_norm_bounded hprod ?_
    rintro ⟨k, m⟩
    have hnn := mul_nonneg (poissonWeight_nonneg hv hr k) (Real.excessWeight_nonneg hs m)
    simp only [Function.uncurry_apply_pair, F, Real.norm_eq_abs]
    split <;> simp [abs_of_nonneg hnn, hnn]
  calc
    _ = ∑' k, ∑' m, F k m := by
      rw [poissonExp_def]
      refine tsum_congr fun k => ?_
      rw [Real.relativeExcess_eq_tsum, ← tsum_mul_left]
    _ = ∑' m, ∑' k, F k m := hF.tsum_comm.symm
    _ = _ := by
      refine tsum_congr fun m => ?_
      rw [seededTailProb, poissonExp_def, ← tsum_mul_left]
      exact tsum_congr fun k => mul_left_comm _ _ _

/-- Expansion of the normalized excess as a rate-weighted sum of seeded tails, with the
intensity inside the series so each summand admits a uniform derivative bound. -/
theorem excessAtoms_eq_sum_tsum_seededTailProb (G : Network V E)
    (hne : ∀ e, (G.members e).Nonempty) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {s v : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) :
    excessAtoms G r v s = (∑ e, r e)⁻¹ * ∑ e, r e *
      ∑' m, Real.excessWeight s m * (v * seededTailProb G r e m v) := by
  rw [excessAtoms_eq_sum_seeded G hne hr hs hv, mul_sum]
  refine congrArg ((∑ e, r e)⁻¹ * ·) (sum_congr rfl fun e _ => ?_)
  rw [mul_left_comm v, poissonExp_relativeExcess_seededAtoms_eq_tsum G hr e hs hv,
    ← tsum_mul_left]
  exact congrArg (r e * ·) (tsum_congr fun m => mul_left_comm _ _ _)

end Percolation.CrossingRate

/-! ### Derivative bounds for the normalized excess -/

open Finset ProbabilityTheory

namespace Percolation.CrossingRate

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The score of the first `m - 1` exponential waits controls the derivative of the
probability of reaching `m` atoms, including the seed. -/
theorem hasDerivAt_seededTailProb (G : Network V E) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    (e : E) (hne : (G.members e).Nonempty) {m : ℕ} (hm : 2 ≤ m) {v : ℝ} (hv : 0 < v) :
    ∃ d : ℝ, HasDerivAt (seededTailProb G r e m) d v ∧ |d| ≤ √((m - 1 : ℕ) : ℝ) / (2 * v) := by
  obtain ⟨d, hd, hbound⟩ := expSeqLaw_prob_deriv_le (m := m - 1) (Nat.sub_le_sub_right hm 1)
    (measurableSet_seededAtoms_ge G r e m)
    (fun _ _ h₁ h₂ hag => seededAtoms_ge_iff_of_prefix G hr e hne hm h₁ h₂ hag) hv
  refine ⟨d, hd.congr_of_eventuallyEq ?_, hbound⟩
  filter_upwards [Ioi_mem_nhds hv] with u hu
  exact seededTailProb_eq_measureReal G hr e m hu

/-- The derivative of a single weighted tail has an intensity-independent majorant. At
indices zero and one the weight vanishes, so no score estimate is needed there. -/
private theorem hasDerivAt_weighted_tail (G : Network V E) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    (e : E) (hne : (G.members e).Nonempty) {s : ℝ} (hs : 1 ≤ s) (m : ℕ) {v : ℝ} (hv : 0 < v) :
    let f := fun u => Real.excessWeight s m * (u * seededTailProb G r e m u)
    HasDerivAt f (deriv f v) v ∧
      ‖deriv f v‖ ≤ Real.excessWeight s m * (1 + √((m - 1 : ℕ) : ℝ) / 2) := by
  intro f
  rcases le_or_gt m 1 with hm | hm
  · simp only [f, Real.excessWeight_eq_zero hs hm, zero_mul, deriv_const, norm_zero]
    exact ⟨hasDerivAt_const v 0, le_rfl⟩
  obtain ⟨d, hd, hbound⟩ := hasDerivAt_seededTailProb G hr e hne hm hv
  have hprod := (hasDerivAt_id' v).fun_mul hd
  rw [one_mul] at hprod
  have hf : HasDerivAt f (Real.excessWeight s m * (seededTailProb G r e m v + v * d)) v :=
    hprod.const_mul _
  rw [hf.deriv]
  refine ⟨hf, ?_⟩
  have ha := Real.excessWeight_nonneg (zero_le_one.trans hs) m
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ha
  · obtain ⟨h₀, h₁⟩ := seededTailProb_mem G hr e m hv
    rwa [abs_of_nonneg h₀]
  · rw [abs_mul, abs_of_pos hv]
    rwa [div_mul_eq_div_div, le_div_iff₀' hv] at hbound

/-- The summable majorant permits termwise differentiation of the series for one seed
and bounds the resulting derivative in absolute value by `1 + √s`. -/
private theorem hasDerivAt_tsum_weighted_tail (G : Network V E) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (e : E) (hne : (G.members e).Nonempty) {s v : ℝ}
    (hs : 1 ≤ s) (hv : 0 < v) :
    ∃ d : ℝ, HasDerivAt (fun u => ∑' m, Real.excessWeight s m * (u * seededTailProb G r e m u))
      d v ∧ |d| ≤ 1 + √s := by
  let f (m : ℕ) (u : ℝ) := Real.excessWeight s m * (u * seededTailProb G r e m u)
  have hs₀ := zero_le_one.trans hs
  have hsum : Summable (fun m => f m v) := by
    refine Summable.of_nonneg_of_le ?_ ?_ ((Real.summable_excessWeight hs₀).mul_right v)
    · exact fun m => mul_nonneg (Real.excessWeight_nonneg hs₀ m)
        (mul_nonneg hv.le (seededTailProb_mem G hr e m hv).1)
    · exact fun m => mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right hv.le (seededTailProb_mem G hr e m hv).2)
        (Real.excessWeight_nonneg hs₀ m)
  obtain ⟨hmajor, htotal⟩ := Real.tsum_excessWeight_mul_sqrt_le hs
  have hterm (m : ℕ) (u : ℝ) (hu : u ∈ Set.Ioi (0 : ℝ)) :=
    hasDerivAt_weighted_tail G hr e hne hs m hu
  have hd := hasDerivAt_tsum_of_isPreconnected (g := f) (g' := fun m => deriv (f m))
    hmajor isOpen_Ioi isPreconnected_Ioi (fun m u hu => (hterm m u hu).1)
    (fun m u hu => (hterm m u hu).2) (Set.mem_Ioi.mpr hv) hsum (Set.mem_Ioi.mpr hv)
  refine ⟨_, hd, ?_⟩
  rw [← Real.norm_eq_abs]
  exact (tsum_of_norm_bounded hmajor.hasSum fun m => (hterm m v hv).2).trans htotal

omit [DecidableEq E] in
/-- The upper derivative bound needs only nonempty edges, nonnegative rates of positive
sum and positive intensity; the edges need not be bonds. -/
theorem hasDerivAt_excessAtoms_upper (G : Network V E) (hne : ∀ e, (G.members e).Nonempty)
    {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (hM : 0 < ∑ e, r e) {s v : ℝ} (hs : 1 ≤ s) (hv : 0 < v) :
    ∃ d : ℝ, HasDerivAt (fun u => excessAtoms G r u s) d v ∧ |d| ≤ 1 + √s := by
  classical
  choose d hd hbound using fun e => hasDerivAt_tsum_weighted_tail G hr e (hne e) hs hv
  have hsum : HasDerivAt (fun u => ∑ e, r e *
      ∑' m, Real.excessWeight s m * (u * seededTailProb G r e m u)) (∑ e, r e * d e) v :=
    HasDerivAt.fun_sum fun e _ => (hd e).const_mul (r e)
  refine ⟨_, (hsum.const_mul (∑ e, r e)⁻¹).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [Ioi_mem_nhds hv] with u hu
    exact excessAtoms_eq_sum_tsum_seededTailProb G hne hr (zero_le_one.trans hs) (le_of_lt hu)
  · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hM.le)]
    calc
      _ ≤ (∑ e, r e)⁻¹ * ∑ e, r e * (1 + √s) := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (inv_nonneg.mpr hM.le)
        refine sum_le_sum fun e _ => ?_
        rw [abs_mul, abs_of_nonneg (hr e)]
        exact mul_le_mul_of_nonneg_left (hbound e) (hr e)
      _ = 1 + √s := by rw [← sum_mul, inv_mul_cancel_left₀ hM.ne']

omit [DecidableEq E] in
/-- On a loopless bond network the intensity derivative of the normalized excess lies
between the normalized candidate cost and `1 + √s`. -/
theorem hasDerivAt_excessAtoms_bounds (G : Network V E) (hG : G.IsBond)
    (hG2 : ∀ e, (G.members e).card = 2) {r : E → ℝ} (hr : ∀ e, 0 < r e) (hM : 0 < ∑ e, r e)
    {s v : ℝ} (hs : 1 ≤ s) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    ∃ d : ℝ, HasDerivAt (fun u => excessAtoms G r u s) d v ∧
      s * candidateRate G r v s / (∑ e, r e) ≤ d ∧ d ≤ 1 + √s := by
  classical
  have hv : v ∈ Set.Ioc (0 : ℝ) 1 := ⟨hv0, hv1⟩
  obtain ⟨hd, hlo⟩ := hasDerivAt_excessAtoms_lower G hG hG2 hr hM hs hv.1
  have hne (e : E) : (G.members e).Nonempty := card_pos.mp ((hG2 e).symm ▸ Nat.zero_lt_two)
  obtain ⟨d, hd', hhi⟩ := hasDerivAt_excessAtoms_upper G hne (fun e => (hr e).le) hM hs hv.1
  exact ⟨d, hd', (hd.unique hd') ▸ hlo, (le_abs_self d).trans hhi⟩

end Percolation.CrossingRate
