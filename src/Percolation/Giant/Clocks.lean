/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.PoissonOccupancy
public import BernoulliCube.Product
public import BernoulliCube.Tools.Probability.TailMoment
public import BernoulliCube.Variance
public import Percolation.Giant.Defs

/-!
# Exponential clocks

Outline: `GUIDE.md` §8.6.

The hyperedge `e` opens at the time `ξ e`, and under `clockLaw rate` these times are independent
and exponential with the rates `rate e`. The configuration at the time `t` is `openBy ξ t`.

* At a time `t ≥ 0` the configuration is a Bernoulli product with the biases
  `1 - exp (-(rate e * t))` (`integral_comp_openBy`, `measureReal_openBy`).
* The configuration is right-continuous in time (`exists_openBy_eq`), so the first time at which
  it enters a set of configurations is attained (`sInf_openBy_mem`); this time is at most
  `∑ e, |ξ e|` and is a measurable function of the clocks.
* The hitting time `Network.hittingTime` satisfies `T ≤ t ↔ s ≤ L₁(t)`
  (`Network.hittingTime_le_iff`) and has moments of all orders (`Network.memLp_hittingTime`),
  because exponential times have them (`ProbabilityTheory.memLp_id_expMeasure` in
  `BernoulliCube/Tools/Probability/TailMoment`).
* The mean `t ↦ E f(openBy ξ t)` of an increasing function `f` of the configuration is
  nondecreasing, continuous on `[0, ∞)`, and tends to the value of `f` at the full configuration.
* The configuration at the time `t + u` has the law of the union of independent configurations at
  the times `t` and `u` (`integral_comp_openBy_add`), because closed probabilities multiply
  (`BernoulliCube.bernExp_sup`). No memorylessness is used.
* The variance of a function of the configuration at a fixed time is its Bernoulli variance
  (`variance_comp_openBy`). At the time `0` nothing is random (`integral_comp_openBy_zero`,
  `variance_comp_openBy_zero`).
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace Percolation

variable {V E : Type*}

/-! ### The configuration at a fixed time -/

section OpenBy

/-- The configuration at a fixed time is a measurable function of the opening times. -/
@[fun_prop]
theorem measurable_openBy (t : ℝ) : Measurable fun ξ : E → ℝ => openBy ξ t :=
  Measurable.of_eval fun e => measurable_to_bool <| by
    have : (fun ξ : E → ℝ => openBy ξ t e) ⁻¹' {true} = {ξ | ξ e ≤ t} := by
      ext
      simp
    rw [this]
    exact measurableSet_le (measurable_pi_apply e) measurable_const

/-- A function of the configuration at a fixed time is integrable for every finite measure. -/
theorem integrable_comp_openBy [Finite E] {μ : Measure (E → ℝ)} [IsFiniteMeasure μ]
    (f : (E → Bool) → ℝ) (t : ℝ) : Integrable (fun ξ => f (openBy ξ t)) μ :=
  Integrable.of_finite.comp_measurable (measurable_openBy t)

/-- After the time `∑ e, |ξ e|` every hyperedge is open. -/
theorem openBy_of_sum_abs_le [Fintype E] {ξ : E → ℝ} {t : ℝ} (h : ∑ e, |ξ e| ≤ t) :
    openBy ξ t = fun _ => true :=
  funext fun e => by
    simpa [openBy] using ((le_abs_self (ξ e)).trans
      (single_le_sum (fun e _ => abs_nonneg (ξ e)) (mem_univ e))).trans h

/-- **Right-continuity**: the configuration is constant on a time interval `[t, t + ε)`. -/
theorem exists_openBy_eq [Finite E] (ξ : E → ℝ) (t : ℝ) :
    ∃ ε > 0, ∀ u, t ≤ u → u < t + ε → openBy ξ u = openBy ξ t := by
  have h : ∀ᶠ u in 𝓝 t, ∀ e, t < ξ e → u < ξ e := eventually_all.2 fun e => by
    by_cases he : t < ξ e
    · exact (eventually_lt_nhds he).mono fun u hu _ => hu
    · exact Eventually.of_forall fun u h => absurd h he
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ε, hε, fun u htu hu => funext fun e => ?_⟩
  have hd : dist u t < ε := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 htu)]
    linarith
  simp only [openBy, decide_eq_decide]
  exact ⟨fun he => not_lt.1 fun h' => absurd he (not_le.2 (h hd e h')), fun he => he.trans htu⟩

/-- Between a time `t` and a later time there is a rational time with the configuration of the
time `t`. -/
theorem exists_rat_openBy_eq [Finite E] (ξ : E → ℝ) {t b : ℝ} (h : t < b) :
    ∃ q : ℚ, t < q ∧ (q : ℝ) < b ∧ openBy ξ q = openBy ξ t := by
  obtain ⟨ε, hε, hξ⟩ := exists_openBy_eq ξ t
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (lt_min h (lt_add_of_pos_right t hε))
  exact ⟨q, hq₁, hq₂.trans_le (min_le_left _ _), hξ q hq₁.le (hq₂.trans_le (min_le_right _ _))⟩

end OpenBy

/-! ### The first time at which the configuration enters a set -/

section FirstTime

variable {S : Set (E → Bool)}

/-- The first time at which the configuration lies in `S` is attained. -/
theorem sInf_openBy_mem [Finite E] {ξ : E → ℝ} (h : ∃ t, 0 ≤ t ∧ openBy ξ t ∈ S) :
    sInf {t | 0 ≤ t ∧ openBy ξ t ∈ S} ∈ {t | 0 ≤ t ∧ openBy ξ t ∈ S} := by
  set A := {t | 0 ≤ t ∧ openBy ξ t ∈ S}
  obtain ⟨ε, hε, hξ⟩ := exists_openBy_eq ξ (sInf A)
  obtain ⟨u, hu, hu'⟩ := Real.lt_sInf_add_pos (s := A) h hε
  refine ⟨le_csInf h fun t ht => ht.1, ?_⟩
  rw [← hξ u (csInf_le ⟨0, fun t ht => ht.1⟩ hu) hu']
  exact hu.2

/-- The first time at which the configuration lies in `S` is at most `∑ e, |ξ e|`, and it is `0`
if this never happens. -/
theorem sInf_openBy_le_sum_abs [Fintype E] (ξ : E → ℝ) (S : Set (E → Bool)) :
    sInf {t | 0 ≤ t ∧ openBy ξ t ∈ S} ≤ ∑ e, |ξ e| := by
  have h0 : 0 ≤ ∑ e, |ξ e| := sum_nonneg fun e _ => abs_nonneg _
  by_cases h : ∃ t, 0 ≤ t ∧ openBy ξ t ∈ S
  · obtain ⟨t, ht0, ht⟩ := h
    have hb : BddBelow {t | 0 ≤ t ∧ openBy ξ t ∈ S} := ⟨0, fun t ht => ht.1⟩
    by_cases htle : t ≤ ∑ e, |ξ e|
    · exact (csInf_le hb ⟨ht0, ht⟩).trans htle
    · refine csInf_le hb ⟨h0, ?_⟩
      rwa [openBy_of_sum_abs_le le_rfl, ← openBy_of_sum_abs_le (le_of_not_ge htle)]
  · rw [show {t | 0 ≤ t ∧ openBy ξ t ∈ S} = ∅ from
      Set.eq_empty_of_forall_notMem fun t ht => h ⟨t, ht⟩, Real.sInf_empty]
    exact h0

/-- The first time at which the configuration lies in `S` is a measurable function of the
clocks. -/
theorem measurable_sInf_openBy [Finite E] (S : Set (E → Bool)) :
    Measurable fun ξ : E → ℝ => sInf {t | 0 ≤ t ∧ openBy ξ t ∈ S} := by
  have hS (t : ℝ) : MeasurableSet {ξ : E → ℝ | openBy ξ t ∈ S} :=
    measurable_openBy t S.toFinite.measurableSet
  have hb (ξ : E → ℝ) : BddBelow {t | 0 ≤ t ∧ openBy ξ t ∈ S} := ⟨0, fun t ht => ht.1⟩
  refine measurable_of_Iic fun x => ?_
  by_cases hx : x < 0
  · convert MeasurableSet.empty
    refine Set.eq_empty_of_forall_notMem fun ξ (hξ : _ ≤ x) => ?_
    exact (hx.trans_le (Real.sInf_nonneg (s := {t | 0 ≤ t ∧ openBy ξ t ∈ S})
      fun t ht => ht.1)).not_ge hξ
  push Not at hx
  have : (fun ξ : E → ℝ => sInf {t | 0 ≤ t ∧ openBy ξ t ∈ S}) ⁻¹' Set.Iic x =
      {ξ | openBy ξ x ∈ S} ∪ (⋃ (q : ℚ) (_ : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ x), {ξ | openBy ξ q ∈ S}) ∪
        (⋃ (q : ℚ) (_ : 0 ≤ (q : ℝ)), {ξ | openBy ξ q ∈ S})ᶜ := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_iUnion, Set.mem_compl_iff,
      Set.mem_ofPred_eq, exists_prop, not_exists, not_and]
    constructor
    · intro hT
      by_cases hA : ∃ t, 0 ≤ t ∧ openBy ξ t ∈ S
      · obtain ⟨hT0, hTS⟩ := sInf_openBy_mem hA
        rcases hT.eq_or_lt with h | h
        · exact Or.inl (Or.inl (h ▸ hTS))
        · obtain ⟨q, hq₁, hq₂, hq⟩ := exists_rat_openBy_eq ξ h
          exact Or.inl (Or.inr ⟨q, ⟨hT0.trans hq₁.le, hq₂.le⟩, by rwa [hq]⟩)
      · exact Or.inr fun q hq hqS => hA ⟨q, hq, hqS⟩
    · rintro ((h | ⟨q, ⟨hq0, hqx⟩, hq⟩) | h)
      · exact csInf_le (hb ξ) ⟨hx, h⟩
      · exact (csInf_le (hb ξ) ⟨hq0, hq⟩).trans hqx
      · rw [show {t | 0 ≤ t ∧ openBy ξ t ∈ S} = ∅ from
          Set.eq_empty_of_forall_notMem fun t ht => ?_, Real.sInf_empty]
        · exact hx
        obtain ⟨q, hq₁, -, hq⟩ := exists_rat_openBy_eq ξ (lt_add_one t)
        exact h q (ht.1.trans hq₁.le) (by rw [hq]; exact ht.2)
  rw [this]
  exact ((hS x).union (.iUnion fun q : ℚ => .iUnion fun _ => hS q)).union
    (MeasurableSet.iUnion fun q : ℚ => .iUnion fun _ => hS q).compl

end FirstTime

/-! ### The law of the configuration at a fixed time -/

section Law

variable [Fintype E] {rate : E → ℝ}

/-- The clock law is a probability measure. -/
theorem isProbabilityMeasure_clockLaw (hr : ∀ e, 0 < rate e) :
    IsProbabilityMeasure (clockLaw rate) := by
  have := fun e => isProbabilityMeasure_expMeasure (hr e)
  rw [clockLaw]
  infer_instance

/-- The probability of a configuration at the time `t ≥ 0` is its Bernoulli weight. -/
theorem measureReal_openBy_eq (hr : ∀ e, 0 < rate e) {t : ℝ} (ht : 0 ≤ t)
    (ω : E → Bool) :
    (clockLaw rate).real {ξ | openBy ξ t = ω} =
      bernWeight (fun e => 1 - Real.exp (-(rate e * t))) ω := by
  have := fun e => isProbabilityMeasure_expMeasure (hr e)
  have h : {ξ : E → ℝ | openBy ξ t = ω} =
      Set.univ.pi fun e => if ω e then Set.Iic t else Set.Ioi t := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, funext_iff, openBy]
    refine forall_congr' fun e => ?_
    cases ω e <;> simp
  rw [h, clockLaw, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, bernWeight]
  refine prod_congr rfl fun e _ => ?_
  split_ifs
  · rw [← measureReal_def, expMeasure_real_Iic (hr e) ht]
  · rw [← measureReal_def, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
      expMeasure_real_Iic (hr e) ht]

/-- **At the time `t ≥ 0` the configuration is a Bernoulli product** with the biases
`1 - exp (-(rate e * t))`. -/
theorem integral_comp_openBy [DecidableEq E] (hr : ∀ e, 0 < rate e) {t : ℝ} (ht : 0 ≤ t)
    (f : (E → Bool) → ℝ) :
    ∫ ξ, f (openBy ξ t) ∂clockLaw rate = bernExp (fun e => 1 - Real.exp (-(rate e * t))) f := by
  have := isProbabilityMeasure_clockLaw hr
  have hm (ω : E → Bool) : MeasurableSet {ξ : E → ℝ | openBy ξ t = ω} :=
    measurable_openBy t (measurableSet_singleton ω)
  have h (ξ : E → ℝ) :
      f (openBy ξ t) = ∑ ω, {ξ | openBy ξ t = ω}.indicator (fun _ => f ω) ξ := by
    simp [Set.indicator_apply]
  simp_rw [h]
  rw [integral_finsetSum _ fun ω _ => (integrable_const (f ω)).indicator (hm ω)]
  refine sum_congr rfl fun ω _ => ?_
  rw [integral_indicator_const _ (hm ω), smul_eq_mul, measureReal_openBy_eq hr ht]

/-- The probability of an event of the configuration at the time `t ≥ 0`. -/
theorem measureReal_openBy [DecidableEq E] (hr : ∀ e, 0 < rate e) {t : ℝ} (ht : 0 ≤ t)
    (S : Set (E → Bool)) :
    (clockLaw rate).real {ξ | openBy ξ t ∈ S} =
      bernProb (fun e => 1 - Real.exp (-(rate e * t))) S := by
  rw [bernProb, ← integral_comp_openBy hr ht]
  exact (integral_indicator_one (measurable_openBy t S.toFinite.measurableSet)).symm

/-- The variance of a function of the configuration at the time `t ≥ 0` is its Bernoulli
variance. -/
theorem variance_comp_openBy [DecidableEq E] (hr : ∀ e, 0 < rate e) {t : ℝ} (ht : 0 ≤ t)
    (f : (E → Bool) → ℝ) :
    Var[fun ξ => f (openBy ξ t); clockLaw rate] =
      bernCov (fun e => 1 - Real.exp (-(rate e * t))) f f := by
  set p : E → ℝ := fun e => 1 - Real.exp (-(rate e * t))
  have hm : Measurable fun ξ => f (openBy ξ t) := Measurable.of_discrete.comp (measurable_openBy t)
  rw [variance_eq_integral hm.aemeasurable, integral_comp_openBy hr ht f,
    integral_comp_openBy hr ht fun ω => (f ω - bernExp p f) ^ 2, bernCov_self_eq_bernExp_sub_sq]

/-- At the time `0` all hyperedges are closed: `E f = f(all closed)`. -/
theorem integral_comp_openBy_zero (hr : ∀ e, 0 < rate e) (f : (E → Bool) → ℝ) :
    ∫ ξ, f (openBy ξ 0) ∂clockLaw rate = f fun _ => false := by
  classical
  rw [integral_comp_openBy hr le_rfl]
  simp only [mul_zero, neg_zero, Real.exp_zero, sub_self]
  simpa using bernExp_ite_word f fun _ => false

/-- At the time `0` a function of the configuration has variance `0`. -/
theorem variance_comp_openBy_zero (hr : ∀ e, 0 < rate e) (f : (E → Bool) → ℝ) :
    Var[fun ξ => f (openBy ξ 0); clockLaw rate] = 0 := by
  have := isProbabilityMeasure_clockLaw hr
  have hm : Measurable fun ξ : E → ℝ => f (openBy ξ 0) :=
    Measurable.of_discrete.comp (measurable_openBy 0)
  rw [variance_eq_integral hm.aemeasurable, integral_comp_openBy_zero hr f,
    integral_comp_openBy_zero hr fun ω => (f ω - f fun _ => false) ^ 2, sub_self,
    zero_pow two_ne_zero]

/-- **The configuration at the time `t + u`** is the union of independent configurations at the
times `t` and `u`. -/
theorem integral_comp_openBy_add [DecidableEq E] (hr : ∀ e, 0 < rate e) {t u : ℝ} (ht : 0 ≤ t)
    (hu : 0 ≤ u) (f : (E → Bool) → ℝ) :
    ∫ ξ, f (openBy ξ (t + u)) ∂clockLaw rate =
      bernExp (fun e => 1 - Real.exp (-(rate e * t))) fun x =>
        bernExp (fun e => 1 - Real.exp (-(rate e * u))) fun y => f (x ⊔ y) := by
  rw [integral_comp_openBy hr (add_nonneg ht hu), ← bernExp_sup]
  congr 1
  funext e
  rw [sub_sub_cancel, sub_sub_cancel, ← Real.exp_add, mul_add, neg_add]

end Law

/-! ### The mean curve -/

section Mean

variable [Fintype E] {rate : E → ℝ}

/-- The mean of an increasing function of the configuration grows with the time. -/
theorem monotone_integral_comp_openBy (hr : ∀ e, 0 < rate e) {f : (E → Bool) → ℝ}
    (hf : Monotone f) : Monotone fun t => ∫ ξ, f (openBy ξ t) ∂clockLaw rate := fun t u htu => by
  have := isProbabilityMeasure_clockLaw hr
  exact integral_mono (integrable_comp_openBy f t) (integrable_comp_openBy f u)
    fun ξ => hf (openBy_mono ξ htu)

/-- The mean of an increasing function of the configuration is at most its value at the full
configuration. -/
theorem integral_comp_openBy_le (hr : ∀ e, 0 < rate e) {f : (E → Bool) → ℝ} (hf : Monotone f)
    (t : ℝ) : ∫ ξ, f (openBy ξ t) ∂clockLaw rate ≤ f fun _ => true := by
  have := isProbabilityMeasure_clockLaw hr
  calc ∫ ξ, f (openBy ξ t) ∂clockLaw rate ≤ ∫ _, f (fun _ => true) ∂clockLaw rate :=
        integral_mono (integrable_comp_openBy f t) (integrable_const _) fun ξ =>
          hf fun e => Bool.le_true _
    _ = f fun _ => true := by simp

/-- The mean of a function of the configuration is continuous in the time `t ≥ 0`. -/
theorem continuousOn_integral_comp_openBy (hr : ∀ e, 0 < rate e) (f : (E → Bool) → ℝ) :
    ContinuousOn (fun t => ∫ ξ, f (openBy ξ t) ∂clockLaw rate) (Set.Ici 0) := by
  classical
  refine ((continuous_bernExp f).comp (continuous_pi fun e => ?_)).continuousOn.congr
    fun t ht => integral_comp_openBy hr ht f
  fun_prop

/-- At large times the mean of a function of the configuration tends to its value at the full
configuration. -/
theorem tendsto_integral_comp_openBy (hr : ∀ e, 0 < rate e) (f : (E → Bool) → ℝ) :
    Tendsto (fun t => ∫ ξ, f (openBy ξ t) ∂clockLaw rate) atTop (𝓝 (f fun _ => true)) := by
  classical
  have h : Tendsto (fun t : ℝ => fun e => 1 - Real.exp (-(rate e * t))) atTop
      (𝓝 fun _ => 1) := tendsto_pi_nhds.2 fun e => by
    simpa using tendsto_const_nhds.sub
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (hr e)))
  rw [← bernExp_one f]
  exact (((continuous_bernExp f).tendsto _).comp h).congr'
    ((eventually_ge_atTop 0).mono fun t ht => (integral_comp_openBy hr ht f).symm)

end Mean

/-! ### The hitting time -/

section HittingTime

variable [Fintype V] (G : Network V E) {w : V → ℝ} {ξ : E → ℝ} {s t : ℝ}

/-- The hitting time is nonnegative. -/
theorem Network.hittingTime_nonneg (w : V → ℝ) (ξ : E → ℝ) (s : ℝ) : 0 ≤ G.hittingTime w ξ s :=
  Real.sInf_nonneg fun _ ht => ht.1

/-- The hitting time is at most `∑ e, |ξ e|`. -/
theorem Network.hittingTime_le_sum_abs [Fintype E] (w : V → ℝ) (ξ : E → ℝ) (s : ℝ) :
    G.hittingTime w ξ s ≤ ∑ e, |ξ e| :=
  sInf_openBy_le_sum_abs ξ {ω | s ≤ (G.conn ω).topMass w 1}

/-- The hitting time is a measurable function of the clocks. -/
theorem Network.measurable_hittingTime [Finite E] (w : V → ℝ) (s : ℝ) :
    Measurable fun ξ => G.hittingTime w ξ s :=
  measurable_sInf_openBy {ω | s ≤ (G.conn ω).topMass w 1}

/-- If the full configuration has a cluster of mass at least `s`, then at the hitting time some
cluster has mass at least `s`. -/
theorem Network.le_topMass_hittingTime [Finite E] (hs : s ≤ (G.conn fun _ => true).topMass w 1)
    (ξ : E → ℝ) : s ≤ (G.conn (openBy ξ (G.hittingTime w ξ s))).topMass w 1 := by
  have := Fintype.ofFinite E
  refine (sInf_openBy_mem (S := {ω | s ≤ (G.conn ω).topMass w 1}) ⟨∑ e, |ξ e|,
    sum_nonneg fun e _ => abs_nonneg (ξ e), ?_⟩).2
  rwa [Set.mem_ofPred_eq, openBy_of_sum_abs_le le_rfl]

/-- **The infimum in the hitting time is attained**: the hitting time is at most `t ≥ 0` exactly
when some cluster has mass at least `s` at the time `t`. -/
theorem Network.hittingTime_le_iff [Finite E] (hw : ∀ v, 0 ≤ w v)
    (hs : s ≤ (G.conn fun _ => true).topMass w 1) (ht : 0 ≤ t) :
    G.hittingTime w ξ s ≤ t ↔ s ≤ (G.conn (openBy ξ t)).topMass w 1 :=
  ⟨fun h => (G.le_topMass_hittingTime hs ξ).trans
      (Setoid.topMass_mono hw (G.conn_mono (openBy_mono ξ h)) le_rfl),
    fun h => csInf_le ⟨0, fun _ ht => ht.1⟩ ⟨ht, h⟩⟩

/-- **The hitting time has moments of all orders.** -/
theorem Network.memLp_hittingTime [Fintype E] {rate : E → ℝ} (hr : ∀ e, 0 < rate e)
    (w : V → ℝ) (s : ℝ) (p : ℝ≥0) : MemLp (fun ξ => G.hittingTime w ξ s) p (clockLaw rate) := by
  have := fun e => isProbabilityMeasure_expMeasure (hr e)
  have hsum : MemLp (fun ξ : E → ℝ => ∑ e, |ξ e|) p (clockLaw rate) :=
    memLp_finsetSum _ fun e _ =>
      (memLp_id_expMeasure (hr e) p).norm.comp_measurePreserving (measurePreserving_eval _ e)
  refine hsum.of_le (G.measurable_hittingTime w s).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_of_nonneg (G.hittingTime_nonneg w ξ s),
    Real.norm_of_nonneg (sum_nonneg fun e _ => abs_nonneg (ξ e))]
  exact G.hittingTime_le_sum_abs w ξ s

end HittingTime

/-! ### Graphs with clocks -/

namespace ClockGraph

variable (A : ClockGraph)

/-- The equal weights of the vertices are nonnegative. -/
theorem weight_nonneg (v : Fin A.numVertices) :
    0 ≤ (fun _ : Fin A.numVertices => (A.numVertices : ℝ)⁻¹) v :=
  inv_nonneg.2 (Nat.cast_nonneg _)

/-- The equal weights of a graph with vertices form a probability weight. -/
theorem isProbWeight (h : A.numVertices ≠ 0) :
    IsProbWeight fun _ : Fin A.numVertices => (A.numVertices : ℝ)⁻¹ :=
  ⟨A.weight_nonneg, by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 h)⟩

/-- The fraction of the vertices in a cluster is at most `1`. -/
theorem fraction_le_one (k : ℕ) (t : ℝ) (ξ : Fin A.numEdges → ℝ) : A.fraction k t ξ ≤ 1 := by
  have h := Setoid.topMass_le_sum (r := A.graph.conn (openBy ξ t)) A.weight_nonneg k
  have hs : ∑ _v : Fin A.numVertices, (A.numVertices : ℝ)⁻¹ ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases eq_or_ne A.numVertices 0 with h0 | h0
    · simp [h0]
    · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 h0)]
  have h1 := Setoid.topMass_nonneg (r := A.graph.conn (openBy ξ t))
    (w := fun _ : Fin A.numVertices => (A.numVertices : ℝ)⁻¹) (k - 1)
  rw [fraction, Setoid.nthMass]
  linarith

/-- The mean fraction of the largest cluster is nonnegative. -/
theorem meanFraction_nonneg (t : ℝ) : 0 ≤ A.meanFraction t :=
  integral_nonneg fun _ => Setoid.nthMass_nonneg A.weight_nonneg 1

/-- The mean fraction of the largest cluster is at most one. -/
theorem meanFraction_le_one (t : ℝ) : A.meanFraction t ≤ 1 := by
  have : IsProbabilityMeasure A.law := isProbabilityMeasure_clockLaw A.rate_pos
  calc A.meanFraction t ≤ ∫ _, (1 : ℝ) ∂A.law :=
        integral_mono_of_nonneg (.of_forall fun _ => Setoid.nthMass_nonneg A.weight_nonneg 1)
          (integrable_const 1) (.of_forall (A.fraction_le_one 1 t))
    _ = 1 := by simp

/-- A graph with a positive mean fraction has vertices. -/
theorem numVertices_ne_zero {t : ℝ} (h : 0 < A.meanFraction t) : A.numVertices ≠ 0 := by
  intro h0
  have hw : (A.numVertices : ℝ)⁻¹ = 0 := by rw [h0, Nat.cast_zero, inv_zero]
  have hf (ξ : Fin A.numEdges → ℝ) : A.fraction 1 t ξ ≤ 0 := by
    have := Setoid.topMass_le_sum (r := A.graph.conn (openBy ξ t)) A.weight_nonneg 1
    rw [fraction, Setoid.nthMass_one]
    simpa [hw] using this
  exact (integral_nonpos hf).not_gt h

/-- The hitting time is at most every time `t ≥ 0` at which the level is reached. -/
theorem hittingTime_le {s t : ℝ} {ξ : Fin A.numEdges → ℝ} (ht : 0 ≤ t)
    (h : s ≤ A.fraction 1 t ξ) : A.hittingTime s ξ ≤ t :=
  csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨ht, h⟩

end ClockGraph

end Percolation
