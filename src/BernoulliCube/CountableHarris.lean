/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.CountableMeasure
public import BernoulliCube.Covariance
public import BernoulliCube.LowerBias
public import BernoulliCube.Reimer
public import BernoulliCube.Tools.MeasureTheory.UpperSet
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Probability.Moments.Covariance

/-!
# Correlation inequalities on countable products

See `GUIDE.md`, section 21.

Harris' inequality, monotonicity in the biases and the van den Berg–Kesten–Reimer inequality for
countably many independent bits.

An open set of configurations consists of the points with a finite certificate
(`isOpen_iff_exists_certifies`), so an inequality between probabilities of open increasing events
is a limit of inequalities on finite cubes. An increasing measurable event is approximated from
outside by open increasing events (`IsUpperSet.exists_isOpen_measure_sdiff_lt`).

* `bernMeasure_mono_bias`: an increasing event has a larger probability at larger biases.
* `mul_le_bernMeasure_inter`: **Harris' inequality** for two increasing events, with the versions
  for decreasing events, for one event of each kind, and for finitely many events.
* `integral_mul_integral_le_bernMeasure`: Harris' inequality for two increasing measurable
  functions; `covariance_bernMeasure_nonneg` states it as a covariance. An increasing function on
  the cube is bounded by its values at `⊥` and `⊤`, so no integrability is assumed.
* `bernMeasure_boxAll_le_prod`, `bernMeasure_box_le_mul`, `bernMeasure_boxPow_le_pow`: the
  inequalities of `BernoulliCube.Reimer` for `bernMeasure`, with real values.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace BernoulliCube

variable {ι : Type*}

/-! ### Open increasing events -/

/-- A set of configurations is open exactly when each of its points has a finite certificate. -/
theorem isOpen_iff_exists_certifies {A : Set (ι → Bool)} :
    IsOpen A ↔ ∀ x ∈ A, ∃ K : Finset ι, Certifies A K x := by
  rw [isOpen_pi_iff]
  refine forall₂_congr fun x hx => ⟨fun ⟨K, u, hu, h⟩ => ⟨K, fun y hy => h fun i hi => ?_⟩,
    fun ⟨K, h⟩ => ⟨K, fun i => {x i}, fun i _ => ⟨isOpen_discrete _, rfl⟩, fun y hy => h y hy⟩⟩
  exact hy i hi ▸ (hu i hi).2

variable [Countable ι] {p q : ι → unitInterval} {A B : Set (ι → Bool)}

/-- An increasing measurable event is approximated from outside by open increasing events. -/
theorem _root_.IsUpperSet.exists_isOpen_bernMeasure_sdiff_lt (hA : IsUpperSet A)
    (hm : MeasurableSet A) (p : ι → unitInterval) {ε : ℝ} (hε : 0 < ε) :
    ∃ U, A ⊆ U ∧ IsOpen U ∧ IsUpperSet U ∧ (bernMeasure p).real (U \ A) < ε := by
  have : OrderClosedTopology Bool := ⟨isClosed_discrete _⟩
  obtain ⟨U, hAU, hU, hU', hlt⟩ :=
    hA.exists_isOpen_measure_sdiff_lt (μ := bernMeasure p) hm (ENNReal.ofReal_pos.2 hε).ne'
  exact ⟨U, hAU, hU, hU', ENNReal.toReal_lt_of_lt_ofReal hlt⟩

/-- **Monotonicity in the biases**: an increasing event has a larger probability at larger
biases. -/
theorem bernMeasure_mono_bias (hpq : p ≤ q) (hA : IsUpperSet A) (hm : MeasurableSet A) :
    (bernMeasure p).real A ≤ (bernMeasure q).real A := by
  classical
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨U, hAU, hU, hU', hlt⟩ := hA.exists_isOpen_bernMeasure_sdiff_lt hm q hε
  have hcert := isOpen_iff_exists_certifies.1 hU
  have hUpq : (bernMeasure p).real U ≤ (bernMeasure q).real U :=
    le_of_tendsto_of_tendsto' (tendsto_bernProb_certifying p hcert)
      (tendsto_bernProb_certifying q hcert) fun F => bernProb_mono_bias
        (p' := fun i : F => (p i : ℝ)) (p := fun i : F => (q i : ℝ)) (fun i => (p i).property)
          (fun i => (q i).property) (fun i => hpq i) (hU'.certifying F)
  calc (bernMeasure p).real A ≤ (bernMeasure p).real U := measureReal_mono hAU
    _ ≤ (bernMeasure q).real U := hUpq
    _ ≤ (bernMeasure q).real A + ε := by
      rw [← Set.union_sdiff_cancel hAU]
      exact (measureReal_union_le _ _).trans (by gcongr)

/-! ### Harris' inequality for events -/

/-- Harris' inequality for open increasing events. -/
private theorem mul_le_bernMeasure_inter_of_isOpen (p : ι → unitInterval) (hA : IsUpperSet A)
    (hB : IsUpperSet B) (hA' : IsOpen A) (hB' : IsOpen B) :
    (bernMeasure p).real A * (bernMeasure p).real B ≤ (bernMeasure p).real (A ∩ B) := by
  classical
  refine le_of_tendsto_of_tendsto'
    ((tendsto_bernProb_certifying p (isOpen_iff_exists_certifies.1 hA')).mul
      (tendsto_bernProb_certifying p (isOpen_iff_exists_certifies.1 hB')))
    (tendsto_bernProb_certifying p (isOpen_iff_exists_certifies.1 (hA'.inter hB'))) fun F => ?_
  have h := bernCov_nonneg (p := fun i : F => (p i : ℝ)) (fun i => (p i).property)
    (hA.certifying F).monotone_indicator_one (hB.certifying F).monotone_indicator_one
  rw [bernCov_indicator_one, sub_nonneg] at h
  exact h.trans (bernProb_mono (p := fun i : F => (p i : ℝ)) (fun i => (p i).property)
    fun x hx y hy => ⟨hx.1 y hy, hx.2 y hy⟩)

/-- **Harris' inequality** for countably many independent bits: increasing events are positively
correlated. -/
theorem mul_le_bernMeasure_inter (p : ι → unitInterval) (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    (bernMeasure p).real A * (bernMeasure p).real B ≤ (bernMeasure p).real (A ∩ B) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨U, hAU, hU, hU', hltU⟩ := hA.exists_isOpen_bernMeasure_sdiff_lt hmA p (half_pos hε)
  obtain ⟨V, hBV, hV, hV', hltV⟩ := hB.exists_isOpen_bernMeasure_sdiff_lt hmB p (half_pos hε)
  calc (bernMeasure p).real A * (bernMeasure p).real B
      ≤ (bernMeasure p).real U * (bernMeasure p).real V :=
        mul_le_mul (measureReal_mono hAU) (measureReal_mono hBV) measureReal_nonneg
          measureReal_nonneg
    _ ≤ (bernMeasure p).real (U ∩ V) := mul_le_bernMeasure_inter_of_isOpen p hU' hV' hU hV
    _ ≤ (bernMeasure p).real (A ∩ B ∪ (U \ A ∪ V \ B)) := measureReal_mono fun x hx => by
        by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB, hx.1, hx.2]
    _ ≤ (bernMeasure p).real (A ∩ B) + ((bernMeasure p).real (U \ A) +
          (bernMeasure p).real (V \ B)) :=
        (measureReal_union_le _ _).trans (by gcongr; exact measureReal_union_le _ _)
    _ ≤ (bernMeasure p).real (A ∩ B) + ε := by linarith

/-- **Harris' inequality** for an increasing and a decreasing event: they are negatively
correlated. -/
theorem bernMeasure_inter_le_mul (p : ι → unitInterval) (hA : IsUpperSet A) (hB : IsLowerSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    (bernMeasure p).real (A ∩ B) ≤ (bernMeasure p).real A * (bernMeasure p).real B := by
  have h := mul_le_bernMeasure_inter p hA hB.compl hmA hmB.compl
  rw [probReal_compl_eq_one_sub hmB, ← Set.sdiff_eq] at h
  have h' := measureReal_inter_add_sdiff (μ := bernMeasure p) (s := A) hmB
  linarith

/-- **Harris' inequality** for two decreasing events: they are positively correlated. -/
theorem mul_le_bernMeasure_inter_of_isLowerSet (p : ι → unitInterval) (hA : IsLowerSet A)
    (hB : IsLowerSet B) (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    (bernMeasure p).real A * (bernMeasure p).real B ≤ (bernMeasure p).real (A ∩ B) := by
  have h := bernMeasure_inter_le_mul p hA.compl hB hmA.compl hmB
  rw [probReal_compl_eq_one_sub hmA, Set.inter_comm, ← Set.sdiff_eq] at h
  have h' := measureReal_inter_add_sdiff (μ := bernMeasure p) (s := B) hmA
  rw [Set.inter_comm]
  linarith

/-- **Harris' inequality** for finitely many increasing events: the probability that all of them
occur is at least the product of their probabilities. -/
theorem prod_le_bernMeasure_biInter (p : ι → unitInterval) {J : Type*} (s : Finset J)
    {A : J → Set (ι → Bool)} (hA : ∀ j ∈ s, IsUpperSet (A j)) (hm : ∀ j ∈ s, MeasurableSet (A j)) :
    ∏ j ∈ s, (bernMeasure p).real (A j) ≤ (bernMeasure p).real (⋂ j ∈ s, A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.set_biInter_insert]
    have hA' := fun j hj => hA j (Finset.mem_insert_of_mem hj)
    have hm' := fun j hj => hm j (Finset.mem_insert_of_mem hj)
    exact (mul_le_mul_of_nonneg_left (ih hA' hm') measureReal_nonneg).trans
      (mul_le_bernMeasure_inter p (hA a (Finset.mem_insert_self a s)) (isUpperSet_iInter₂ hA')
        (hm a (Finset.mem_insert_self a s)) (s.measurableSet_biInter hm'))

/-- **Harris' inequality** for finitely many decreasing events. -/
theorem prod_le_bernMeasure_biInter_of_isLowerSet (p : ι → unitInterval) {J : Type*} (s : Finset J)
    {A : J → Set (ι → Bool)} (hA : ∀ j ∈ s, IsLowerSet (A j)) (hm : ∀ j ∈ s, MeasurableSet (A j)) :
    ∏ j ∈ s, (bernMeasure p).real (A j) ≤ (bernMeasure p).real (⋂ j ∈ s, A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.set_biInter_insert]
    have hA' := fun j hj => hA j (Finset.mem_insert_of_mem hj)
    have hm' := fun j hj => hm j (Finset.mem_insert_of_mem hj)
    exact (mul_le_mul_of_nonneg_left (ih hA' hm') measureReal_nonneg).trans
      (mul_le_bernMeasure_inter_of_isLowerSet p (hA a (Finset.mem_insert_self a s))
        (isLowerSet_iInter₂ hA') (hm a (Finset.mem_insert_self a s)) (s.measurableSet_biInter hm'))

/-! ### Harris' inequality for functions -/

variable {f g : (ι → Bool) → ℝ}

/-- Harris' inequality for an increasing event and a nonnegative increasing function. -/
private theorem mul_lintegral_le_setLIntegral (p : ι → unitInterval) (hA : IsUpperSet A)
    (hmA : MeasurableSet A) (hg : Monotone g) (hmg : Measurable g) (h0 : 0 ≤ g) :
    bernMeasure p A * ∫⁻ x, ENNReal.ofReal (g x) ∂bernMeasure p ≤
      ∫⁻ x in A, ENNReal.ofReal (g x) ∂bernMeasure p := by
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ h0) hmg.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ h0) hmg.aemeasurable,
    ← lintegral_const_mul' _ _ (measure_ne_top _ _)]
  refine lintegral_mono fun t => ?_
  have hm : MeasurableSet {x | t < g x} := measurableSet_lt measurable_const hmg
  have hu : IsUpperSet {x | t < g x} := fun x y hxy hx => lt_of_lt_of_le hx (hg hxy)
  rw [Measure.restrict_apply hm, Set.inter_comm]
  have := mul_le_bernMeasure_inter p hA hu hmA hm
  rwa [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul,
    ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (measure_ne_top _ _)] at this

/-- Harris' inequality for two nonnegative increasing functions. -/
private theorem lintegral_mul_lintegral_le (p : ι → unitInterval) (hf : Monotone f)
    (hg : Monotone g) (hmf : Measurable f) (hmg : Measurable g) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂bernMeasure p) * ∫⁻ x, ENNReal.ofReal (g x) ∂bernMeasure p ≤
      ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ∂bernMeasure p := by
  have key : ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ∂bernMeasure p =
      ∫⁻ x, ENNReal.ofReal (f x) ∂(bernMeasure p).withDensity fun x => ENNReal.ofReal (g x) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hmg.ennreal_ofReal hmf.ennreal_ofReal]
    simp only [Pi.mul_apply, mul_comm]
  rw [key, lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hf0) hmf.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hf0) hmf.aemeasurable]
  refine (lintegral_mul_const_le _ _).trans (lintegral_mono fun t => ?_)
  have hm : MeasurableSet {x | t < f x} := measurableSet_lt measurable_const hmf
  rw [withDensity_apply _ hm]
  exact mul_lintegral_le_setLIntegral p (fun x y hxy hx => lt_of_lt_of_le hx (hf hxy)) hm hg hmg hg0

omit [Countable ι] in
/-- An increasing measurable function on the cube is bounded, hence integrable. -/
theorem _root_.Monotone.memLp_bernMeasure (hf : Monotone f) (hmf : Measurable f)
    (p : ι → unitInterval) (r : ℝ≥0∞) : MemLp f r (bernMeasure p) :=
  memLp_of_bounded (ae_of_all _ fun _ => ⟨hf bot_le, hf le_top⟩) hmf.aestronglyMeasurable r

/-- **Harris' inequality** for countably many independent bits: the mean of the product of two
increasing measurable functions is at least the product of the means. -/
theorem integral_mul_integral_le_bernMeasure (p : ι → unitInterval) (hf : Monotone f)
    (hg : Monotone g) (hmf : Measurable f) (hmg : Measurable g) :
    (∫ x, f x ∂bernMeasure p) * ∫ x, g x ∂bernMeasure p ≤ ∫ x, f x * g x ∂bernMeasure p := by
  -- shift both functions by their minima, the values at `⊥`
  set μ := bernMeasure p
  have hf0 : 0 ≤ fun x => f x - f ⊥ := fun x => sub_nonneg.2 (hf bot_le)
  have hg0 : 0 ≤ fun x => g x - g ⊥ := fun x => sub_nonneg.2 (hg bot_le)
  have hfi : Integrable f μ := memLp_one_iff_integrable.1 (hf.memLp_bernMeasure hmf p 1)
  have hgi : Integrable g μ := memLp_one_iff_integrable.1 (hg.memLp_bernMeasure hmg p 1)
  have hfg : Integrable (fun x => f x * g x) μ :=
    (hf.memLp_bernMeasure hmf p 2).integrable_mul (hg.memLp_bernMeasure hmg p 2)
  have hfgi : Integrable (fun x => (f x - f ⊥) * (g x - g ⊥)) μ :=
    ((hf.memLp_bernMeasure hmf p 2).sub (memLp_const _)).integrable_mul
      ((hg.memLp_bernMeasure hmg p 2).sub (memLp_const _))
  have key : (∫ x, (f x - f ⊥) ∂μ) * ∫ x, (g x - g ⊥) ∂μ ≤ ∫ x, (f x - f ⊥) * (g x - g ⊥) ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) (by fun_prop),
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) (by fun_prop),
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => mul_nonneg (hf0 x) (hg0 x))
        (by fun_prop), ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono hfgi.lintegral_lt_top.ne ?_
    simp only [fun x => ENNReal.ofReal_mul (q := g x - g ⊥) (hf0 x)]
    exact lintegral_mul_lintegral_le p (fun x y h => sub_le_sub_right (hf h) _)
      (fun x y h => sub_le_sub_right (hg h) _) (by fun_prop) (by fun_prop) hf0 hg0
  have h1 : ∫ x, (f x - f ⊥) ∂μ = (∫ x, f x ∂μ) - f ⊥ := by
    rw [integral_sub hfi (integrable_const _)]
    simp
  have h2 : ∫ x, (g x - g ⊥) ∂μ = (∫ x, g x ∂μ) - g ⊥ := by
    rw [integral_sub hgi (integrable_const _)]
    simp
  have h3 : ∫ x, (f x - f ⊥) * (g x - g ⊥) ∂μ =
      (∫ x, f x * g x ∂μ) - g ⊥ * (∫ x, f x ∂μ) - f ⊥ * (∫ x, g x ∂μ) + f ⊥ * g ⊥ := by
    have : ∀ x, (f x - f ⊥) * (g x - g ⊥) = f x * g x - g ⊥ * f x - f ⊥ * g x + f ⊥ * g ⊥ :=
      fun x => by ring
    simp only [this]
    have hf' : Integrable (fun x => g ⊥ * f x) μ := hfi.const_mul _
    have hg' : Integrable (fun x => f ⊥ * g x) μ := hgi.const_mul _
    have h' : Integrable (fun x => f x * g x - g ⊥ * f x) μ := hfg.sub hf'
    have h'' : Integrable (fun x => f x * g x - g ⊥ * f x - f ⊥ * g x) μ := h'.sub hg'
    rw [integral_add h'' (integrable_const _), integral_sub h' hg', integral_sub hfg hf',
      integral_const_mul, integral_const_mul]
    simp
  rw [h1, h2, h3] at key
  linarith

/-- **Harris' inequality** as a covariance: increasing measurable functions of countably many
independent bits are positively correlated. -/
theorem covariance_bernMeasure_nonneg (p : ι → unitInterval) (hf : Monotone f) (hg : Monotone g)
    (hmf : Measurable f) (hmg : Measurable g) : 0 ≤ cov[f, g; bernMeasure p] := by
  rw [covariance_eq_sub (hf.memLp_bernMeasure hmf p 2) (hg.memLp_bernMeasure hmg p 2), sub_nonneg]
  exact integral_mul_integral_le_bernMeasure p hf hg hmf hmg

/-! ### The van den Berg–Kesten–Reimer inequality -/

/-- **The van den Berg–Kesten–Reimer inequality** for finitely many arbitrary events and countably
many independent bits. -/
theorem bernMeasure_boxAll_le_prod (p : ι → unitInterval) {J : Type*} [Fintype J]
    (A : J → Set (ι → Bool)) :
    (bernMeasure p).real (boxAll A) ≤ ∏ j, (bernMeasure p).real (A j) := by
  simp only [measureReal_def, ← ENNReal.toReal_prod]
  exact ENNReal.toReal_mono (ENNReal.prod_ne_top fun j _ => measure_ne_top _ _)
    (infinitePi_boxAll_le_prod _ A)

/-- **The van den Berg–Kesten–Reimer inequality** for two arbitrary events and countably many
independent bits. -/
theorem bernMeasure_box_le_mul (p : ι → unitInterval) (A B : Set (ι → Bool)) :
    (bernMeasure p).real (box A B) ≤ (bernMeasure p).real A * (bernMeasure p).real B := by
  rw [box_eq_boxAll]
  exact (bernMeasure_boxAll_le_prod p _).trans_eq (Fin.prod_univ_two _)

/-- **The van den Berg–Kesten–Reimer inequality** for `k` copies of an arbitrary event and countably
many independent bits. -/
theorem bernMeasure_boxPow_le_pow (p : ι → unitInterval) (A : Set (ι → Bool)) (k : ℕ) :
    (bernMeasure p).real (boxPow A k) ≤ (bernMeasure p).real A ^ k :=
  (bernMeasure_boxAll_le_prod p _).trans_eq (Fin.prod_const k _)

end BernoulliCube
