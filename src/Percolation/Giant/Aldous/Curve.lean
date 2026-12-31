/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.Clocks
public import Percolation.Giant.FirstBound
public import Percolation.Tools.Analysis.MonotoneLimits

/-!
# The curve of the giant concentrates uniformly in time

Outline: `GUIDE.md` §8.6. Source: *Monotone Functions of Independent Bits*, the chapter on Aldous's
conjecture.

Let the hyperedges of a network open at independent exponential times, and let `L_k(t)` be the mass
of the `k`-th largest cluster at the time `t`, for a probability weight.

* **One time.** In a multigraph `Var L₁(t) ≤ 24 √κ` if `E L₂(t) ≤ κ`
  (`variance_nthMass_one_le_sqrt`), and `Var L₁(t) ≤ 800 κ` (`variance_nthMass_one_le`).
* **All times** (`measureReal_exists_lt_abs_sub_le_div`). If `F` is an increasing function of the
  configuration with values in `[0, 1]`, such as `L₁`, and `Var F(t) ≤ f` for all `t ≥ 0`, then

    `P(sup_t |F(t) - E F(t)| > 2 δ) ≤ f / δ³`  for every `δ > 0`.

  The mean curve `m(t) = E F(t)` is continuous and nondecreasing; take the first times at which it
  reaches the levels `i δ`, `i ≤ ⌊1 / δ⌋`. If `F` is within `δ` of `m` at these times, it is within
  `2 δ` at all times (the grid lemma `abs_sub_le_two_mul_of_grid` of
  `Tools/Analysis/MonotoneLimits`); after the last level that `m` reaches, use
  `F(t) ≤ F(all open)`, the limit of `m`. At the time `0` the configuration is not random, so
  Chebyshev's inequality at the at most `1 / δ` levels with `i ≥ 1` gives the bound. No connectivity
  is assumed.
* Together they give the concentration of the whole curve of the giant
  (`measureReal_exists_lt_abs_nthMass_one_sub_le`), a step towards the corrected form of Aldous's
  conjecture.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Filter Topology

namespace Percolation

/-! ### Uniform concentration -/

variable {V E : Type*} [Fintype E] {rate : E → ℝ}

/-- **Chebyshev's inequality at a fixed time** `t ≥ 0` for a function `F` of the configuration. -/
theorem measureReal_le_abs_sub_integral_le (hr : ∀ e, 0 < rate e) {t : ℝ} (ht : 0 ≤ t)
    (F : (E → Bool) → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (clockLaw rate).real {ξ | δ ≤ |F (openBy ξ t) - ∫ ξ, F (openBy ξ t) ∂clockLaw rate|} ≤
      Var[fun ξ => F (openBy ξ t); clockLaw rate] / δ ^ 2 := by
  classical
  rw [integral_comp_openBy hr ht F, variance_comp_openBy hr ht F]
  exact (measureReal_openBy hr ht _).trans_le <| bernProb_le_bernCov_div_sq
    (isBias_rateBias fun e => mul_nonneg (hr e).le ht) F hδ

/-- **The curve of an increasing function of the configuration is predictable at all times**: if `F`
takes values in `[0, 1]` and `Var F(t) ≤ f` for all `t ≥ 0`, then
`P(sup_t |F(t) - E F(t)| > 2 δ) ≤ f / δ³` for every `δ > 0`. -/
theorem measureReal_exists_lt_abs_sub_le_div (hr : ∀ e, 0 < rate e) {F : (E → Bool) → ℝ}
    (hF : Monotone F) (hF0 : ∀ ω, 0 ≤ F ω) (hF1 : ∀ ω, F ω ≤ 1) {f : ℝ}
    (hf : ∀ t, 0 ≤ t → Var[fun ξ => F (openBy ξ t); clockLaw rate] ≤ f) {δ : ℝ} (hδ : 0 < δ) :
    (clockLaw rate).real {ξ | ∃ t, 0 ≤ t ∧
        2 * δ < |F (openBy ξ t) - ∫ ξ, F (openBy ξ t) ∂clockLaw rate|} ≤ f / δ ^ 3 := by
  have := isProbabilityMeasure_clockLaw hr
  set m : ℝ → ℝ := fun t => ∫ ξ, F (openBy ξ t) ∂clockLaw rate with hm_def
  set K := ⌊1 / δ⌋₊
  -- the time at which the mean curve reaches the level `i δ`
  set τ : ℕ → ℝ := fun i => sInf {t | 0 ≤ t ∧ i * δ ≤ m t} with hτ_def
  set B : ℕ → Set (E → ℝ) := fun i => {ξ | δ ≤ |F (openBy ξ (τ i)) - m (τ i)|} with hB_def
  have hτ0 (i : ℕ) : 0 ≤ τ i := Real.sInf_nonneg fun t ht => ht.1
  have hsub : {ξ | ∃ t, 0 ≤ t ∧ 2 * δ < |F (openBy ξ t) - m t|} ⊆ ⋃ i ∈ range (K + 1), B i := by
    rintro ξ ⟨t, ht, hlt⟩
    by_contra hξ
    simp only [hB_def, Set.mem_iUnion, mem_range, Set.mem_ofPred_eq, exists_prop, not_exists,
      not_and, not_le] at hξ
    exact (abs_sub_le_two_mul_of_grid hδ (continuousOn_integral_comp_openBy hr F)
      ((monotone_integral_comp_openBy hr hF).monotoneOn _) (integral_nonneg fun ξ => hF0 _)
      (fun t _ => integral_comp_openBy_le hr hF t)
      (hF1 _) (tendsto_integral_comp_openBy hr F) (fun a _ b _ hab => hF (openBy_mono ξ hab))
      (fun t _ => hF fun e => Bool.le_true _) (fun i hi => (hξ i (Nat.lt_succ_of_le hi)).le)
      ht).not_gt hlt
  have hterm (i : ℕ) : (clockLaw rate).real (B i) ≤ f / δ ^ 2 :=
    (measureReal_le_abs_sub_integral_le hr (hτ0 i) F hδ).trans (by gcongr; exact hf _ (hτ0 i))
  -- the level `0` is reached at the time `0`, when nothing is random
  have hzero : (clockLaw rate).real (B 0) ≤ 0 := by
    have h0 : τ 0 = 0 := le_antisymm
      (csInf_le ⟨0, fun t ht => ht.1⟩ ⟨le_rfl, by
        rw [Nat.cast_zero, zero_mul]
        exact integral_nonneg fun ξ => hF0 _⟩) (hτ0 0)
    calc (clockLaw rate).real (B 0) ≤ Var[fun ξ => F (openBy ξ (τ 0)); clockLaw rate] / δ ^ 2 :=
          measureReal_le_abs_sub_integral_le hr (hτ0 0) F hδ
      _ = 0 := by rw [h0, variance_comp_openBy_zero hr F, zero_div]
  have hf0 : 0 ≤ f := (variance_nonneg _ _).trans (hf 0 le_rfl)
  calc _ ≤ (clockLaw rate).real (⋃ i ∈ range (K + 1), B i) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i ∈ range (K + 1), (clockLaw rate).real (B i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ range K, f / δ ^ 2 + 0 := by
        rw [sum_range_succ']
        exact add_le_add (sum_le_sum fun i _ => hterm _) hzero
    _ = K * (f / δ ^ 2) := by rw [add_zero, sum_const, card_range, nsmul_eq_mul]
    _ ≤ 1 / δ * (f / δ ^ 2) := by gcongr; exact Nat.floor_le (by positivity)
    _ = f / δ ^ 3 := by rw [div_mul_div_comm, one_mul, ← pow_succ']

/-- At any fixed time the variance of the largest cluster is at most `800 κ` if the
second cluster has expected mass at most `κ`. -/
theorem variance_nthMass_one_le [Fintype V] {G : Network V E} (hG : G.IsBond)
    (hr : ∀ e, 0 < rate e) {w : V → ℝ} (hw : IsProbWeight w) {κ t : ℝ} (ht : 0 ≤ t)
    (h2 : ∫ ξ, (G.conn (openBy ξ t)).nthMass w 2 ∂clockLaw rate ≤ κ) :
    Var[fun ξ => (G.conn (openBy ξ t)).nthMass w 1; clockLaw rate] ≤ 800 * κ := by
  classical
  rw [variance_comp_openBy hr ht fun ω => (G.conn ω).nthMass w 1]
  rw [integral_comp_openBy hr ht fun ω => (G.conn ω).nthMass w 2] at h2
  exact (hG.bernCov_nthMass_one_le (isBias_rateBias fun e => mul_nonneg (hr e).le ht) hw).trans
    (mul_le_mul_of_nonneg_left h2 (by norm_num))

/-- **The largest cluster at a fixed time**: in a multigraph with exponential clocks and vertex
weights of sum `1`, if `E L₂(t) ≤ κ`, then `Var L₁(t) ≤ 24 √κ`. -/
theorem variance_nthMass_one_le_sqrt [Fintype V] {G : Network V E} (hG : G.IsBond)
    (hr : ∀ e, 0 < rate e) {w : V → ℝ} (hw : IsProbWeight w) {κ t : ℝ} (ht : 0 ≤ t)
    (h2 : ∫ ξ, (G.conn (openBy ξ t)).nthMass w 2 ∂clockLaw rate ≤ κ) :
    Var[fun ξ => (G.conn (openBy ξ t)).nthMass w 1; clockLaw rate] ≤ 24 * √κ := by
  classical
  rw [variance_comp_openBy hr ht fun ω => (G.conn ω).nthMass w 1]
  rw [integral_comp_openBy hr ht fun ω => (G.conn ω).nthMass w 2] at h2
  have hp : IsBias fun e => 1 - Real.exp (-(rate e * t)) :=
    isBias_rateBias fun e => mul_nonneg (hr e).le ht
  refine (hG.bernCov_nthMass_one_le_sqrt hp hw).trans ?_
  gcongr

/-- The mass of the largest cluster is an increasing function of the configuration. -/
theorem monotone_nthMass_one {V E : Type*} [Fintype V] (G : Network V E) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) : Monotone fun ω : E → Bool => (G.conn ω).nthMass w 1 := fun ω ω' h => by
  simp only [Setoid.nthMass_one]
  exact Setoid.topMass_mono hw (G.conn_mono h) le_rfl

/-- The mean mass of the largest cluster at any time is at most its mass when everything is open. -/
theorem integral_nthMass_one_le_topMass {V E : Type*} [Fintype V] [Fintype E] (G : Network V E)
    {rate : E → ℝ} (hr : ∀ e, 0 < rate e) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (t : ℝ) :
    ∫ ξ, (G.conn (openBy ξ t)).nthMass w 1 ∂clockLaw rate ≤
      (G.conn fun _ => true).topMass w 1 := by
  rw [← Setoid.nthMass_one]
  exact integral_comp_openBy_le hr (monotone_nthMass_one G hw) t

/-- The mass of the largest cluster for a probability weight is at most `1`. -/
theorem nthMass_one_le_one {V : Type*} [Fintype V] (r : Setoid V) {w : V → ℝ}
    (hw : IsProbWeight w) : r.nthMass w 1 ≤ 1 := by
  rw [Setoid.nthMass_one, ← hw.sum_eq_one]
  exact Setoid.topMass_le_sum hw.nonneg 1

/-- **The curve of the giant concentrates uniformly in time**: if the edges of a multigraph open at
independent exponential times and `E L₂(t) ≤ κ` for all `t`, then
`P(sup_t |L₁(t) - E L₁(t)| > 2 δ) ≤ 800 κ / δ³` for every `δ > 0`. -/
theorem measureReal_exists_lt_abs_nthMass_one_sub_le {V E : Type*} [Fintype V] [Fintype E]
    {G : Network V E} (hG : G.IsBond) {rate : E → ℝ} (hr : ∀ e, 0 < rate e) {w : V → ℝ}
    (hw : IsProbWeight w) {κ : ℝ}
    (h2 : ∀ t, 0 ≤ t → ∫ ξ, (G.conn (openBy ξ t)).nthMass w 2 ∂clockLaw rate ≤ κ) {δ : ℝ}
    (hδ : 0 < δ) :
    (clockLaw rate).real {ξ | ∃ t, 0 ≤ t ∧ 2 * δ < |(G.conn (openBy ξ t)).nthMass w 1 -
        ∫ ξ, (G.conn (openBy ξ t)).nthMass w 1 ∂clockLaw rate|} ≤
      800 * κ / δ ^ 3 :=
  measureReal_exists_lt_abs_sub_le_div hr (monotone_nthMass_one G hw.nonneg)
    (fun _ => Setoid.nthMass_nonneg hw.nonneg 1) (fun _ => nthMass_one_le_one _ hw)
    (fun t ht => variance_nthMass_one_le hG hr hw ht (h2 t ht)) hδ

end Percolation
