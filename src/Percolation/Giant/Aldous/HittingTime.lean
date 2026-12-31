/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.Aldous.Curve
public import Percolation.Tools.Probability.WaitingTime

/-!
# The hitting time of a level: tails, window, variance

Outline: `GUIDE.md` §8.6. Source: *Monotone Functions of Independent Bits*, the chapter on Aldous's
conjecture; `docs/05-giant-component-concentration-and-aldous.md`, Theorem 5.6, part 2 (finite
form).

Let the hyperedges of a network open at independent exponential times, let `w` be a probability
weight, and let `T` be the first time at which the largest cluster has mass at least `s < 1`. Write
`m(t) = E L₁(t)`.

* **Submultiplicative tail** (`Network.measureReal_lt_hittingTime_add_le`):
  `P(T > t + u) ≤ P(T > t) P(T > u)`. The configuration at the time `t + u` is the union of
  independent configurations at the times `t` and `u`, and `{T > t}` is the decreasing event
  `{L₁(t) < s}`. No memorylessness and no coupling of exponentials is used.
* **Geometric tail.** If `m(t₀) ≥ (1 + s) / 2`, then `P(T > t₀) ≤ 1 / 2` by Markov's inequality for
  `1 - L₁(t₀)` (`Network.measureReal_lt_hittingTime_le_half`), hence `P(T > j t₀) ≤ 2⁻ʲ` and
  `E T² ≤ 6 t₀²` (`Network.integral_hittingTime_sq_le`).
* **Window** (`Network.measureReal_window_hittingTime_ge`). If `Var L₁ ≤ f` at the times `t₁` and
  `t₂`, `m(t₁) ≤ s - δ` and `m(t₂) ≥ s + δ`, then `t₁ < T ≤ t₂` with probability at least
  `1 - 2 f / δ²`, by Chebyshev's inequality.
* **Variance** (`Network.variance_hittingTime_le_window`). If moreover `Var L₁(t) ≤ f` at all times,
  `t₁ ≤ t₂ ≤ t₀` and `m(t₀) ≥ (1 + s) / 2`, then `Var T ≤ (t₂ - t₁)² + 7 (f / δ²) t₀²`. The proof
  compares `T` with `t₂`: after the time `t₂` the time that is still missing is not longer than a
  new waiting time, so the event `T > t₂` contributes at most `P(T > t₂) E T²`.

For a multigraph with `E L₂(t) ≤ κ` for all `t` one may take `f = 24 √κ`
(`variance_nthMass_one_le_sqrt`) or `f = 800 κ` (`variance_nthMass_one_le`). The latter
gives `Network.IsBond.variance_hittingTime_le_window`.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Filter Topology

namespace Percolation

namespace Network

variable {V E : Type*} [Fintype V] (G : Network V E) {rate : E → ℝ} {w : V → ℝ} {s : ℝ}

/-! ### Tails of the hitting time -/

/-- If no cluster of the full configuration has mass `s`, the hitting time is zero. -/
theorem hittingTime_eq_zero (hw : ∀ v, 0 ≤ w v)
    (hs : (G.conn fun _ => true).topMass w 1 < s) (ξ : E → ℝ) : G.hittingTime w ξ s = 0 := by
  rw [Network.hittingTime_def, show {t | 0 ≤ t ∧ s ≤ (G.conn (openBy ξ t)).topMass w 1} = ∅ from
    Set.eq_empty_of_forall_notMem fun t ht => ?_, Real.sInf_empty]
  exact (ht.2.trans (Setoid.topMass_mono hw (G.conn_mono fun e => Bool.le_true _) le_rfl)).not_gt
    hs

/-- The hitting time exceeds the time `t ≥ 0` exactly when no cluster has mass `s` at the time
`t`. -/
theorem lt_hittingTime_iff [Finite E] (hw : ∀ v, 0 ≤ w v)
    (hs : s ≤ (G.conn fun _ => true).topMass w 1) {t : ℝ} (ht : 0 ≤ t) {ξ : E → ℝ} :
    t < G.hittingTime w ξ s ↔ (G.conn (openBy ξ t)).topMass w 1 < s := by
  rw [← not_le, G.hittingTime_le_iff hw hs ht, not_le]

variable [Fintype E]

/-- **Submultiplicative tail of the hitting time**: `P(T > t + u) ≤ P(T > t) P(T > u)`. -/
theorem measureReal_lt_hittingTime_add_le (hr : ∀ e, 0 < rate e)
    (hw : ∀ v, 0 ≤ w v) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (clockLaw rate).real {ξ | t + u < G.hittingTime w ξ s} ≤
      (clockLaw rate).real {ξ | t < G.hittingTime w ξ s} *
        (clockLaw rate).real {ξ | u < G.hittingTime w ξ s} := by
  classical
  have := isProbabilityMeasure_clockLaw hr
  by_cases hs : s ≤ (G.conn fun _ => true).topMass w 1
  · set D : Set (E → Bool) := {ω | (G.conn ω).topMass w 1 < s}
    have hD : IsLowerSet D := fun a b hba ha =>
      (Setoid.topMass_mono hw (G.conn_mono hba) le_rfl).trans_lt ha
    have hT (t : ℝ) (ht : 0 ≤ t) :
        {ξ | t < G.hittingTime w ξ s} = {ξ | openBy ξ t ∈ D} := by
      ext ξ
      exact G.lt_hittingTime_iff hw hs ht
    rw [hT _ (add_nonneg ht hu), hT t ht, hT u hu, measureReal_openBy hr (add_nonneg ht hu),
      measureReal_openBy hr ht, measureReal_openBy hr hu]
    have hp {v : ℝ} (hv : 0 ≤ v) : IsBias fun e => 1 - Real.exp (-(rate e * v)) :=
      isBias_rateBias fun e => mul_nonneg (hr e).le hv
    convert bernProb_sup_le (hp ht) (hp hu) hD using 2
    funext e
    rw [sub_sub_cancel, sub_sub_cancel, ← Real.exp_add, mul_add, neg_add]
  · push Not at hs
    rw [show {ξ | t + u < G.hittingTime w ξ s} = ∅ from Set.eq_empty_of_forall_notMem
      fun ξ (h : _ < _) => by rw [G.hittingTime_eq_zero hw hs] at h; linarith, measureReal_empty]
    exact mul_nonneg measureReal_nonneg measureReal_nonneg

/-- If the mean of `L₁(t₀)` is at least `(1 + s) / 2` with `s < 1`, then `P(T > t₀) ≤ 1 / 2`, by
Markov's inequality for `1 - L₁(t₀)`. -/
theorem measureReal_lt_hittingTime_le_half (hr : ∀ e, 0 < rate e) (hw : IsProbWeight w)
    (hs1 : s < 1) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hm : (1 + s) / 2 ≤ ∫ ξ, (G.conn (openBy ξ t₀)).nthMass w 1 ∂clockLaw rate) :
    (clockLaw rate).real {ξ | t₀ < G.hittingTime w ξ s} ≤ 1 / 2 := by
  classical
  have := isProbabilityMeasure_clockLaw hr
  by_cases hs : s ≤ (G.conn fun _ => true).topMass w 1
  · set X : (E → Bool) → ℝ := fun ω => (G.conn ω).nthMass w 1
    have hp : IsBias fun e => 1 - Real.exp (-(rate e * t₀)) :=
      isBias_rateBias fun e => mul_nonneg (hr e).le ht₀
    calc (clockLaw rate).real {ξ | t₀ < G.hittingTime w ξ s}
        ≤ (clockLaw rate).real {ξ | openBy ξ t₀ ∈ {ω | 1 - s ≤ 1 - X ω}} := by
          refine measureReal_mono (fun ξ (h : t₀ < _) => ?_) (measure_ne_top _ _)
          have := (G.lt_hittingTime_iff hw.nonneg hs ht₀).1 h
          change 1 - s ≤ 1 - (G.conn (openBy ξ t₀)).nthMass w 1
          rw [Setoid.nthMass_one]
          linarith
      _ = bernProb _ {ω | 1 - s ≤ 1 - X ω} := measureReal_openBy hr ht₀ _
      _ ≤ bernExp (fun e => 1 - Real.exp (-(rate e * t₀))) (fun ω => 1 - X ω) / (1 - s) :=
          bernProb_le_bernExp_div hp (fun ω => sub_nonneg.2 (nthMass_one_le_one _ hw))
            (sub_pos.2 hs1)
      _ ≤ 1 / 2 := by
          rw [bernExp_sub, bernExp_const, ← integral_comp_openBy hr ht₀,
            div_le_iff₀ (sub_pos.2 hs1)]
          linarith
  · push Not at hs
    rw [show {ξ | t₀ < G.hittingTime w ξ s} = ∅ from Set.eq_empty_of_forall_notMem
      fun ξ (h : _ < _) => by rw [G.hittingTime_eq_zero hw.nonneg hs] at h; linarith,
      measureReal_empty]
    norm_num

/-- **Geometric tail of the hitting time**: `P(T > j t₀) ≤ 2⁻ʲ` if `m(t₀) ≥ (1 + s) / 2`. -/
theorem measureReal_lt_hittingTime_le_pow (hr : ∀ e, 0 < rate e) (hw : IsProbWeight w)
    (hs1 : s < 1) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hm : (1 + s) / 2 ≤ ∫ ξ, (G.conn (openBy ξ t₀)).nthMass w 1 ∂clockLaw rate) (j : ℕ) :
    (clockLaw rate).real {ξ | j * t₀ < G.hittingTime w ξ s} ≤ (1 / 2) ^ j := by
  have := isProbabilityMeasure_clockLaw hr
  induction j with
  | zero => simp
  | succ j ih =>
    calc (clockLaw rate).real {ξ | ((j + 1 : ℕ) : ℝ) * t₀ < G.hittingTime w ξ s}
        = (clockLaw rate).real {ξ | j * t₀ + t₀ < G.hittingTime w ξ s} := by
          simp only [Nat.cast_succ, add_mul, one_mul]
      _ ≤ (clockLaw rate).real {ξ | j * t₀ < G.hittingTime w ξ s} *
            (clockLaw rate).real {ξ | t₀ < G.hittingTime w ξ s} :=
          G.measureReal_lt_hittingTime_add_le hr hw.nonneg (by positivity) ht₀
      _ ≤ (1 / 2) ^ j * (1 / 2) :=
          mul_le_mul ih (G.measureReal_lt_hittingTime_le_half hr hw hs1 ht₀ hm)
            measureReal_nonneg (by positivity)
      _ = (1 / 2) ^ (j + 1) := (pow_succ _ _).symm

/-- **Second moment of the hitting time**: `E T² ≤ 6 t₀²` if `m(t₀) ≥ (1 + s) / 2`. -/
theorem integral_hittingTime_sq_le (hr : ∀ e, 0 < rate e) (hw : IsProbWeight w) (hs1 : s < 1)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hm : (1 + s) / 2 ≤ ∫ ξ, (G.conn (openBy ξ t₀)).nthMass w 1 ∂clockLaw rate) :
    ∫ ξ, G.hittingTime w ξ s ^ 2 ∂clockLaw rate ≤ 6 * t₀ ^ 2 := by
  have := isProbabilityMeasure_clockLaw hr
  have key (t : ℝ) (ht : 0 < t)
      (hmt : (1 + s) / 2 ≤ ∫ ξ, (G.conn (openBy ξ t)).nthMass w 1 ∂clockLaw rate) :
      ∫ ξ, G.hittingTime w ξ s ^ 2 ∂clockLaw rate ≤ 6 * t ^ 2 :=
    integral_sq_le_of_geometric_tail (G.measurable_hittingTime w s) (G.hittingTime_nonneg w · s)
      ht (G.measureReal_lt_hittingTime_le_pow hr hw hs1 ht.le hmt)
  rcases ht₀.eq_or_lt with rfl | h
  · have hlim : Tendsto (fun ε : ℝ => 6 * ε ^ 2) (𝓝[>] 0) (𝓝 (6 * 0 ^ 2)) :=
      ((continuous_const.mul (continuous_pow 2)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => key ε hε
      (hm.trans (monotone_integral_comp_openBy hr (monotone_nthMass_one G hw.nonneg) hε.le)))
  · exact key t₀ h hm

/-! ### The window of the arrival time -/

variable {f δ t₀ t₁ t₂ : ℝ}

/-- **The giant does not arrive too early**: if `Var L₁(t) ≤ f` and `m(t) ≤ s - δ`, then
`P(T ≤ t) ≤ f / δ²`. -/
theorem measureReal_hittingTime_le_le (hr : ∀ e, 0 < rate e) (hw : ∀ v, 0 ≤ w v)
    (hs : s ≤ (G.conn fun _ => true).topMass w 1) (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t)
    (hf : Var[fun ξ => (G.conn (openBy ξ t)).nthMass w 1; clockLaw rate] ≤ f)
    (hm : ∫ ξ, (G.conn (openBy ξ t)).nthMass w 1 ∂clockLaw rate + δ ≤ s) :
    (clockLaw rate).real {ξ | G.hittingTime w ξ s ≤ t} ≤ f / δ ^ 2 := by
  have := isProbabilityMeasure_clockLaw hr
  refine (measureReal_mono (fun ξ hξ => ?_) (measure_ne_top _ _)).trans
    ((measureReal_le_abs_sub_integral_le hr ht (fun ω => (G.conn ω).nthMass w 1) hδ).trans
      (by gcongr))
  have h := (G.hittingTime_le_iff hw hs ht).1 hξ
  rw [← Setoid.nthMass_one] at h
  rw [Set.mem_ofPred_eq, le_abs]
  exact Or.inl (by linarith)

/-- **The giant does not arrive too late**: if `Var L₁(t) ≤ f` and `m(t) ≥ s + δ`, then
`P(T > t) ≤ f / δ²`. -/
theorem measureReal_lt_hittingTime_le (hr : ∀ e, 0 < rate e) (hw : ∀ v, 0 ≤ w v) (hδ : 0 < δ)
    {t : ℝ} (ht : 0 ≤ t)
    (hf : Var[fun ξ => (G.conn (openBy ξ t)).nthMass w 1; clockLaw rate] ≤ f)
    (hm : s + δ ≤ ∫ ξ, (G.conn (openBy ξ t)).nthMass w 1 ∂clockLaw rate) :
    (clockLaw rate).real {ξ | t < G.hittingTime w ξ s} ≤ f / δ ^ 2 := by
  have := isProbabilityMeasure_clockLaw hr
  have hs : s ≤ (G.conn fun _ => true).topMass w 1 := by
    linarith [integral_nthMass_one_le_topMass G hr hw t]
  refine (measureReal_mono (fun ξ hξ => ?_) (measure_ne_top _ _)).trans
    ((measureReal_le_abs_sub_integral_le hr ht (fun ω => (G.conn ω).nthMass w 1) hδ).trans
      (by gcongr))
  have h := (G.lt_hittingTime_iff hw hs ht).1 hξ
  rw [← Setoid.nthMass_one] at h
  rw [Set.mem_ofPred_eq, le_abs]
  exact Or.inr (by linarith)

/-- **The window of the arrival time**: if `Var L₁ ≤ f` at the times `t₁` and `t₂`,
`m(t₁) ≤ s - δ`, and `m(t₂) ≥ s + δ`, then `t₁ < T ≤ t₂` with probability at least
`1 - 2 f / δ²`. -/
theorem measureReal_window_hittingTime_ge (hr : ∀ e, 0 < rate e) (hw : ∀ v, 0 ≤ w v)
    (hδ : 0 < δ) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hf₁ : Var[fun ξ => (G.conn (openBy ξ t₁)).nthMass w 1; clockLaw rate] ≤ f)
    (hf₂ : Var[fun ξ => (G.conn (openBy ξ t₂)).nthMass w 1; clockLaw rate] ≤ f)
    (hm₁ : ∫ ξ, (G.conn (openBy ξ t₁)).nthMass w 1 ∂clockLaw rate + δ ≤ s)
    (hm₂ : s + δ ≤ ∫ ξ, (G.conn (openBy ξ t₂)).nthMass w 1 ∂clockLaw rate) :
    1 - 2 * f / δ ^ 2 ≤
      (clockLaw rate).real {ξ | t₁ < G.hittingTime w ξ s ∧ G.hittingTime w ξ s ≤ t₂} := by
  have := isProbabilityMeasure_clockLaw hr
  have hT := G.measurable_hittingTime w s
  have hs : s ≤ (G.conn fun _ => true).topMass w 1 := by
    linarith [integral_nthMass_one_le_topMass G hr hw t₂]
  have hA : MeasurableSet {ξ | t₁ < G.hittingTime w ξ s ∧ G.hittingTime w ξ s ≤ t₂} :=
    (measurableSet_lt measurable_const hT).inter (measurableSet_le hT measurable_const)
  have hc : {ξ | t₁ < G.hittingTime w ξ s ∧ G.hittingTime w ξ s ≤ t₂}ᶜ =
      {ξ | G.hittingTime w ξ s ≤ t₁} ∪ {ξ | t₂ < G.hittingTime w ξ s} := by
    ext ξ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, not_and_or, not_lt, not_le]
  have h := (probReal_compl_eq_one_sub (μ := clockLaw rate) hA).symm.trans_le
    ((congrArg _ hc).le.trans (measureReal_union_le _ _))
  have h₁ := G.measureReal_hittingTime_le_le hr hw hs hδ ht₁ hf₁ hm₁
  have h₂ := G.measureReal_lt_hittingTime_le hr hw hδ ht₂ hf₂ hm₂
  rw [two_mul, add_div]
  linarith

/-- **Variance of the arrival time**: let `Var L₁(t) ≤ f` for all `t ≥ 0`, let `t₁ ≤ t₂ ≤ t₀`,
`m(t₂) ≥ s + δ`, `m(t₀) ≥ (1 + s) / 2`, and `m(t₁) ≤ s - δ` or `t₁ = 0`. Then
`Var T ≤ (t₂ - t₁)² + 7 (f / δ²) t₀²`. -/
theorem variance_hittingTime_le_window (hr : ∀ e, 0 < rate e) (hw : IsProbWeight w)
    (hf : ∀ t, 0 ≤ t → Var[fun ξ => (G.conn (openBy ξ t)).nthMass w 1; clockLaw rate] ≤ f)
    (hs1 : s < 1) (hδ : 0 < δ) (ht₁ : 0 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (h₂₀ : t₂ ≤ t₀)
    (hm₁ : t₁ = 0 ∨ ∫ ξ, (G.conn (openBy ξ t₁)).nthMass w 1 ∂clockLaw rate + δ ≤ s)
    (hm₂ : s + δ ≤ ∫ ξ, (G.conn (openBy ξ t₂)).nthMass w 1 ∂clockLaw rate)
    (hm₀ : (1 + s) / 2 ≤ ∫ ξ, (G.conn (openBy ξ t₀)).nthMass w 1 ∂clockLaw rate) :
    Var[fun ξ => G.hittingTime w ξ s; clockLaw rate] ≤
      (t₂ - t₁) ^ 2 + 7 * (f / δ ^ 2) * t₀ ^ 2 := by
  have := isProbabilityMeasure_clockLaw hr
  have ht₂ : 0 ≤ t₂ := ht₁.trans h₁₂
  have hs : s ≤ (G.conn fun _ => true).topMass w 1 := by
    linarith [integral_nthMass_one_le_topMass G hr hw.nonneg t₂]
  have hf0 : 0 ≤ f := (variance_nonneg _ _).trans (hf 0 le_rfl)
  set μ := clockLaw rate
  set T : (E → ℝ) → ℝ := fun ξ => G.hittingTime w ξ s with hT_def
  have hTm : Measurable T := G.measurable_hittingTime w s
  have hT0 (ξ : E → ℝ) : 0 ≤ T ξ := G.hittingTime_nonneg w ξ s
  have hL2 : MemLp T 2 μ := G.memLp_hittingTime hr w s 2
  -- the event that the giant is early
  set A : Set (E → ℝ) := {ξ | T ξ < t₁}
  have hA : MeasurableSet A := measurableSet_lt hTm measurable_const
  have hPA : μ.real A ≤ f / δ ^ 2 := by
    rcases hm₁ with h | h
    · rw [show A = ∅ from Set.eq_empty_of_forall_notMem fun ξ (hξ : T ξ < t₁) => by
        linarith [hT0 ξ], measureReal_empty]
      positivity
    · exact (measureReal_mono (show A ⊆ {ξ | T ξ ≤ t₁} from
        fun ξ (hξ : T ξ < t₁) => hξ.le)
        (measure_ne_top _ _)).trans
        (G.measureReal_hittingTime_le_le hr hw.nonneg hs hδ ht₁ (hf t₁ ht₁) h)
  -- the rest of the waiting time after the time `t₂`
  have hrest : ∫ ξ, max (T ξ - t₂) 0 ^ 2 ∂μ ≤ f / δ ^ 2 * (6 * t₀ ^ 2) :=
    (integral_max_sub_pow_le hTm hT0 two_ne_zero hL2.integrable_sq fun u hu =>
      G.measureReal_lt_hittingTime_add_le hr hw.nonneg ht₂ hu).trans
      (mul_le_mul (G.measureReal_lt_hittingTime_le hr hw.nonneg hδ ht₂ (hf t₂ ht₂) hm₂)
        (G.integral_hittingTime_sq_le hr hw hs1 (ht₂.trans h₂₀) hm₀)
        (integral_nonneg fun ξ => sq_nonneg _) (by positivity))
  have hi1 : Integrable (fun ξ => (t₂ - t₁) ^ 2 + A.indicator (fun _ => t₀ ^ 2) ξ) μ :=
    (integrable_const _).add ((integrable_const _).indicator hA)
  have hi2 : Integrable (fun ξ => max (T ξ - t₂) 0 ^ 2) μ := by
    refine (hL2.integrable_sq).mono' (((hTm.sub_const t₂).max measurable_const).pow_const
      2).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_right _ _)
      (max_le (sub_le_self _ ht₂) (hT0 ξ)) 2
  have hpt (ξ : E → ℝ) : (T ξ - t₂) ^ 2 ≤
      (t₂ - t₁) ^ 2 + A.indicator (fun _ => t₀ ^ 2) ξ + max (T ξ - t₂) 0 ^ 2 := by
    rcases le_total t₂ (T ξ) with h | h
    · rw [max_eq_left (sub_nonneg.2 h)]
      exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _)
        (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))
    rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero, add_zero, ← neg_sq, neg_sub]
    by_cases hξ : T ξ < t₁
    · rw [Set.indicator_of_mem (show ξ ∈ A from hξ)]
      exact le_add_of_nonneg_of_le (sq_nonneg _)
        (pow_le_pow_left₀ (sub_nonneg.2 h) ((sub_le_self _ (hT0 ξ)).trans h₂₀) 2)
    · rw [Set.indicator_of_notMem (show ξ ∉ A from hξ), add_zero]
      exact pow_le_pow_left₀ (sub_nonneg.2 h) (sub_le_sub_left (not_lt.1 hξ) _) 2
  calc Var[T; μ] ≤ ∫ ξ, (T ξ - t₂) ^ 2 ∂μ := by
        rw [← variance_sub_const hTm.aestronglyMeasurable t₂]
        exact variance_le_expectation_sq (hTm.sub measurable_const).aestronglyMeasurable
    _ ≤ ∫ ξ, ((t₂ - t₁) ^ 2 + A.indicator (fun _ => t₀ ^ 2) ξ + max (T ξ - t₂) 0 ^ 2) ∂μ :=
        integral_mono (hL2.sub (memLp_const t₂)).integrable_sq
          (hi1.add hi2) hpt
    _ = (t₂ - t₁) ^ 2 + μ.real A * t₀ ^ 2 + ∫ ξ, max (T ξ - t₂) 0 ^ 2 ∂μ := by
        rw [integral_add hi1 hi2,
          integral_add (integrable_const _) ((integrable_const _).indicator hA), integral_const,
          probReal_univ, one_smul, integral_indicator_const _ hA, smul_eq_mul]
    _ ≤ (t₂ - t₁) ^ 2 + f / δ ^ 2 * t₀ ^ 2 + f / δ ^ 2 * (6 * t₀ ^ 2) := by gcongr
    _ = (t₂ - t₁) ^ 2 + 7 * (f / δ ^ 2) * t₀ ^ 2 := by ring

/-- The hitting-time window estimate for bonds with mean second mass bounded by `κ`. -/
theorem IsBond.variance_hittingTime_le_window {G : Network V E} (hG : G.IsBond)
    (hr : ∀ e, 0 < rate e) (hw : IsProbWeight w) {κ : ℝ}
    (h2 : ∀ t, 0 ≤ t → ∫ ξ, (G.conn (openBy ξ t)).nthMass w 2 ∂clockLaw rate ≤ κ)
    (hs1 : s < 1) (hδ : 0 < δ) (ht₁ : 0 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (h₂₀ : t₂ ≤ t₀)
    (hm₁ : t₁ = 0 ∨ (∫ ξ, (G.conn (openBy ξ t₁)).nthMass w 1 ∂clockLaw rate) + δ ≤ s)
    (hm₂ : s + δ ≤ ∫ ξ, (G.conn (openBy ξ t₂)).nthMass w 1 ∂clockLaw rate)
    (hm₀ : (1 + s) / 2 ≤ ∫ ξ, (G.conn (openBy ξ t₀)).nthMass w 1 ∂clockLaw rate) :
    Var[fun ξ => G.hittingTime w ξ s; clockLaw rate] ≤
      (t₂ - t₁) ^ 2 + 7 * (800 * κ / δ ^ 2) * t₀ ^ 2 :=
  G.variance_hittingTime_le_window hr hw
    (fun t ht => variance_nthMass_one_le hG hr hw ht (h2 t ht))
    hs1 hδ ht₁ h₁₂ h₂₀ hm₁ hm₂ hm₀

end Network

end Percolation
