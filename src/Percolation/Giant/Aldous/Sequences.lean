/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.Aldous.HittingTime

/-!
# Aldous's Conjecture 3.2: the corrected form and subsequences

Outline: `GUIDE.md` §8.7. Source: *Monotone Functions of Independent Bits*, the chapter on Aldous's
conjecture; `docs/05-giant-component-concentration-and-aldous.md`, Theorem 5.6, part 2 (sequences).

For a sequence of graphs `A n` with exponential clocks, write `L_k(t)` for the fraction of the
vertices in the `k`-th largest cluster at the time `t`, `m_n(t) = E L₁(t)`, and `T_n(s)` for the
first time at which `L₁` reaches `s`.

* `tendsto_iSup_variance_fraction_one`, `tendsto_numVertices_of_tendsto_iSup`: if the largest mean
  fraction `sup_t E L₂(t)` tends to `0` along a sequence of graphs with at least two vertices, then
  `sup_t Var L₁(t)` tends to `0` and the number of vertices tends to infinity.
* `tendsto_variance_hittingTime`: if `sup_t E L₂(t) ≤ κ_n → 0`, `m_n(t₀) ≥ (1 + s) / 2`
  eventually, and for every `η > 0` there are fixed times `t₁ ≤ t₂ ≤ t₁ + η` and `δ > 0` with
  `m_n(t₁) ≤ s - δ` (or `t₁ = 0`) and `m_n(t₂) ≥ s + δ` eventually, then `Var T_n(s) → 0`. This is
  `Network.variance_hittingTime_le_window` with the bound `24 √κ_n` for the variance of `L₁`.
* `tendsto_variance_hittingTime_of_tendsto_meanFraction`: the corrected form of Aldous's
  Conjecture 3.2 (`AldousCorrected`); the windows come from the limit
  curve `m`, which crosses `s` in arbitrarily short windows (`exists_window` of
  `Tools/Analysis/MonotoneLimits`).
* `IsAldousSequence.exists_subseq_tendsto_variance_hittingTime`: the conjecture holds along a
  subsequence for all levels outside a countable set. A diagonal extraction gives a
  subsequence along which the mean curves converge at every rational time
  (`exists_strictMono_tendsto_of_bounded`); the exceptional levels are the values of the limit at
  the rational times, a countable set. `IsAldousSequence` gives `sup_t E L₂(t) → 0` because
  `L₂ ≤ 1` (`IsAldousSequence.tendsto_iSup_integral_fraction_two`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Topology

namespace Percolation

/-! ### Graphs with clocks -/

namespace ClockGraph

variable (A : ClockGraph)

/-- The mean fraction of the vertices in the largest cluster grows with the time. -/
theorem meanFraction_mono : Monotone A.meanFraction :=
  monotone_integral_comp_openBy A.rate_pos (monotone_nthMass_one A.graph A.weight_nonneg)

/-- The mean fractions of the vertices in the `k`-th largest cluster are bounded in time. -/
theorem bddAbove_integral_fraction (k : ℕ) :
    BddAbove (Set.range fun t : Set.Ici (0 : ℝ) => ∫ ξ, A.fraction k t ξ ∂A.law) := by
  have : IsProbabilityMeasure A.law := isProbabilityMeasure_clockLaw A.rate_pos
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  calc ∫ ξ, A.fraction k t ξ ∂A.law ≤ ∫ _ : Fin A.numEdges → ℝ, (1 : ℝ) ∂A.law :=
        integral_mono (integrable_comp_openBy
          (fun ω => (A.graph.conn ω).nthMass (fun _ => (A.numVertices : ℝ)⁻¹) k) t)
          (integrable_const 1) fun ξ => A.fraction_le_one k t ξ
    _ = 1 := by simp

/-- The mean fraction at a time `t ≥ 0` is at most its supremum over the times. -/
theorem integral_fraction_le_iSup (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ξ, A.fraction k t ξ ∂A.law ≤ ⨆ u : Set.Ici (0 : ℝ), ∫ ξ, A.fraction k u ξ ∂A.law :=
  le_ciSup (f := fun u : Set.Ici (0 : ℝ) => ∫ ξ, A.fraction k u ξ ∂A.law)
    (A.bddAbove_integral_fraction k) ⟨t, ht⟩

/-- Since the fractions are at most `1`, `E L_k(t) ≤ ε + P(L_k(u) ≥ ε for some u ≥ 0)`. -/
theorem integral_fraction_le_add (k : ℕ) {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ ξ, A.fraction k t ξ ∂A.law ≤ ε + A.law.real {ξ | ∃ u, 0 ≤ u ∧ ε ≤ A.fraction k u ξ} := by
  have : IsProbabilityMeasure A.law := isProbabilityMeasure_clockLaw A.rate_pos
  set S := {ξ | ε ≤ A.fraction k t ξ}
  have hS : MeasurableSet S := measurable_openBy t (Set.toFinite {ω : Fin A.numEdges → Bool |
    ε ≤ (A.graph.conn ω).nthMass (fun _ => (A.numVertices : ℝ)⁻¹) k}).measurableSet
  have hpt (ξ : Fin A.numEdges → ℝ) : A.fraction k t ξ ≤ ε + S.indicator 1 ξ := by
    by_cases hξ : ξ ∈ S
    · rw [Set.indicator_of_mem hξ, Pi.one_apply]
      linarith [A.fraction_le_one k t ξ]
    · rw [Set.indicator_of_notMem hξ]
      simp only [S, Set.mem_ofPred_eq, not_le] at hξ
      linarith
  have hI : Integrable (S.indicator (1 : (Fin A.numEdges → ℝ) → ℝ)) A.law :=
    (integrable_const 1).indicator hS
  have hsub : S ⊆ {ξ | ∃ u, 0 ≤ u ∧ ε ≤ A.fraction k u ξ} := fun ξ hξ => ⟨t, ht, hξ⟩
  calc ∫ ξ, A.fraction k t ξ ∂A.law ≤ ∫ ξ, (ε + S.indicator 1 ξ) ∂A.law :=
        integral_mono (integrable_comp_openBy
          (fun ω => (A.graph.conn ω).nthMass (fun _ => (A.numVertices : ℝ)⁻¹) k) t)
          ((integrable_const _).add hI) hpt
    _ = ε + A.law.real S := by
        rw [integral_add (integrable_const _) hI, integral_indicator_one hS]
        simp
    _ ≤ ε + A.law.real {ξ | ∃ u, 0 ≤ u ∧ ε ≤ A.fraction k u ξ} := by
        linarith [measureReal_mono (μ := A.law) hsub (measure_ne_top _ _)]

/-- **The largest fraction at a fixed time**: `Var L₁(t) ≤ 24 √(sup_u E L₂(u))`. -/
theorem variance_fraction_one_le {t : ℝ} (ht : 0 ≤ t) :
    Var[fun ξ => A.fraction 1 t ξ; A.law] ≤
      24 * √(⨆ u : Set.Ici (0 : ℝ), ∫ ξ, A.fraction 2 u ξ ∂A.law) := by
  rcases eq_or_ne A.numVertices 0 with h0 | h0
  · have : IsEmpty (Fin A.numVertices) := by rw [h0]; infer_instance
    have hz (ξ : Fin A.numEdges → ℝ) : A.fraction 1 t ξ = 0 := le_antisymm
      (by
        rw [fraction, Setoid.nthMass_one]
        simpa using Setoid.topMass_le_sum (r := A.graph.conn (openBy ξ t)) A.weight_nonneg 1)
      (Setoid.nthMass_nonneg A.weight_nonneg 1)
    have hv : Var[fun ξ => A.fraction 1 t ξ; A.law] = 0 := by
      rw [show (fun ξ => A.fraction 1 t ξ) = 0 from funext hz, variance_zero]
    rw [hv]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  · exact variance_nthMass_one_le_sqrt A.isBond A.rate_pos (A.isProbWeight h0) ht
      (A.integral_fraction_le_iSup 2 ht)

/-- At the time `0` every vertex is alone, and the second largest cluster is a single vertex if
there are at least two. So `1 / N ≤ sup_t E L₂(t)`. -/
theorem inv_numVertices_le_iSup (h : 2 ≤ A.numVertices) :
    (A.numVertices : ℝ)⁻¹ ≤ ⨆ u : Set.Ici (0 : ℝ), ∫ ξ, A.fraction 2 u ξ ∂A.law := by
  refine le_trans ?_ (A.integral_fraction_le_iSup 2 le_rfl)
  have h0 := integral_comp_openBy_zero A.rate_pos fun ω =>
    (A.graph.conn ω).nthMass (fun _ => (A.numVertices : ℝ)⁻¹) 2
  refine le_trans ?_ h0.symm.le
  have hc : (0 : ℝ) ≤ (A.numVertices : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hne : (⟨0, by omega⟩ : Fin A.numVertices) ≠ ⟨1, by omega⟩ := by simp
  have : Nonempty (Fin A.numVertices) := ⟨⟨0, by omega⟩⟩
  have h1 := Setoid.mass_le_topMass (r := (⊥ : Setoid (Fin A.numVertices)))
    (w := fun _ => (A.numVertices : ℝ)⁻¹) (card_pair hne).le
  rw [Setoid.mass_bot, sum_const, card_pair hne, nsmul_eq_mul, Nat.cast_ofNat] at h1
  rw [Network.conn_false, Setoid.nthMass, Setoid.topMass_bot_one hc]
  linarith

end ClockGraph

/-- Under the hypotheses of Aldous's conjecture, `sup_{t ≥ 0} E L₂(t) → 0`, because `L₂ ≤ 1`. -/
theorem IsAldousSequence.tendsto_iSup_integral_fraction_two {A : ℕ → ClockGraph}
    (hA : IsAldousSequence A) :
    Tendsto (fun n => ⨆ t : Set.Ici (0 : ℝ), ∫ ξ, (A n).fraction 2 t ξ ∂(A n).law) atTop
      (𝓝 0) := by
  have : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le
    ((integral_nonneg fun ξ => Setoid.nthMass_nonneg (A n).weight_nonneg 2).trans
      ((A n).integral_fraction_le_iSup 2 le_rfl)), fun ε hε => ?_⟩
  filter_upwards [(hA.tendsto_second (ε / 2) (half_pos hε)).eventually
    (gt_mem_nhds (half_pos hε))] with n hn
  calc ⨆ t : Set.Ici (0 : ℝ), ∫ ξ, (A n).fraction 2 t ξ ∂(A n).law
      ≤ ε / 2 + (A n).law.real {ξ | ∃ u, 0 ≤ u ∧ ε / 2 ≤ (A n).fraction 2 u ξ} :=
        ciSup_le fun t => (A n).integral_fraction_le_add 2 t.property (half_pos hε).le
    _ < ε := by linarith

/-! ### Sequences of graphs -/

variable {A : ℕ → ClockGraph}

/-- **If the giant is unique, `L₁` is nearly constant at every fixed time**: if `sup_t E L₂(t) → 0`
along a sequence of graphs with clocks, then `sup_t Var L₁(t) → 0`. -/
theorem tendsto_iSup_variance_fraction_one
    (hA : Tendsto (fun n => ⨆ t : Set.Ici (0 : ℝ), ∫ ξ, (A n).fraction 2 t ξ ∂(A n).law) atTop
      (𝓝 0)) :
    Tendsto (fun n => ⨆ t : Set.Ici (0 : ℝ), Var[fun ξ => (A n).fraction 1 t ξ; (A n).law]) atTop
      (𝓝 0) := by
  have : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
  have h : Tendsto (fun n => 24 * √(⨆ t : Set.Ici (0 : ℝ), ∫ ξ, (A n).fraction 2 t ξ ∂(A n).law))
      atTop (𝓝 0) := by
    simpa using (hA.sqrt).const_mul 24
  exact squeeze_zero (fun n => Real.iSup_nonneg fun t => variance_nonneg _ _)
    (fun n => ciSup_le fun t => (A n).variance_fraction_one_le t.property) h

/-- **If the giant is unique, the graphs grow**: if `sup_t E L₂(t) → 0` along a sequence of graphs
with clocks and at least two vertices, then the number of vertices tends to infinity. -/
theorem tendsto_numVertices_of_tendsto_iSup (h2 : ∀ᶠ n in atTop, 2 ≤ (A n).numVertices)
    (hA : Tendsto (fun n => ⨆ t : Set.Ici (0 : ℝ), ∫ ξ, (A n).fraction 2 t ξ ∂(A n).law) atTop
      (𝓝 0)) : Tendsto (fun n => (A n).numVertices) atTop atTop := by
  have hinv : Tendsto (fun n => ((A n).numVertices : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨squeeze_zero' (Eventually.of_forall fun n => by positivity)
      (h2.mono fun n hn => (A n).inv_numVertices_le_iSup hn) hA,
      h2.mono fun n hn => inv_pos.2 (Nat.cast_pos.2 (by omega))⟩
  refine tendsto_natCast_atTop_iff.1 ((tendsto_inv_nhdsGT_zero.comp hinv).congr fun n => ?_)
  exact inv_inv _

/-- **The variance of the hitting time tends to zero along a sequence with fixed windows.** -/
theorem tendsto_variance_hittingTime {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0))
    (h2 : ∀ n t, 0 ≤ t → ∫ ξ, (A n).fraction 2 t ξ ∂(A n).law ≤ κ n) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 1) {t₀ : ℝ}
    (hm₀ : ∀ᶠ n in atTop, (1 + s) / 2 ≤ (A n).meanFraction t₀)
    (hwin : ∀ η > 0, ∃ t₁ t₂ δ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ - t₁ ≤ η ∧ 0 < δ ∧
      ∀ᶠ n in atTop, (t₁ = 0 ∨ (A n).meanFraction t₁ + δ ≤ s) ∧ s + δ ≤ (A n).meanFraction t₂) :
    Tendsto (fun n => Var[(A n).hittingTime s; (A n).law]) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (variance_nonneg _ _), fun ε hε => ?_⟩
  obtain ⟨t₁, t₂, δ, ht₁, h₁₂, hη, hδ, hev⟩ := hwin (√(ε / 2)) (Real.sqrt_pos.2 (half_pos hε))
  have hg : Tendsto (fun n => 7 * (24 * √(κ n) / δ ^ 2) * max t₀ t₂ ^ 2) atTop (𝓝 0) := by
    simpa using (((hκ.sqrt.const_mul 24).div_const (δ ^ 2)).const_mul 7).mul_const (max t₀ t₂ ^ 2)
  have hsq : (t₂ - t₁) ^ 2 ≤ ε / 2 :=
    calc (t₂ - t₁) ^ 2 ≤ √(ε / 2) ^ 2 := pow_le_pow_left₀ (sub_nonneg.2 h₁₂) hη 2
      _ = ε / 2 := Real.sq_sqrt (by positivity)
  filter_upwards [hev, hm₀, hg.eventually (gt_mem_nhds (half_pos hε))] with n ⟨hm₁, hm₂⟩ hm₀n hgn
  have hN : (A n).numVertices ≠ 0 :=
    (A n).numVertices_ne_zero ((by linarith [hs.1] : (0 : ℝ) < (1 + s) / 2).trans_le hm₀n)
  have hw := (A n).isProbWeight hN
  rw [show (A n).hittingTime s = fun ξ =>
    (A n).graph.hittingTime (fun _ => ((A n).numVertices : ℝ)⁻¹) ξ s from
      funext ((A n).hittingTime_eq s)]
  calc Var[fun ξ => (A n).graph.hittingTime (fun _ => ((A n).numVertices : ℝ)⁻¹) ξ s; (A n).law]
      ≤ (t₂ - t₁) ^ 2 + 7 * (24 * √(κ n) / δ ^ 2) * max t₀ t₂ ^ 2 :=
        (A n).graph.variance_hittingTime_le_window (A n).rate_pos hw
          (fun t ht => variance_nthMass_one_le_sqrt (A n).isBond (A n).rate_pos hw ht (h2 n t ht))
          hs.2 hδ ht₁ h₁₂ (le_max_right _ _) hm₁ hm₂
          (hm₀n.trans ((A n).meanFraction_mono (le_max_left _ _)))
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hsq hgn
    _ = ε := add_halves ε

/-- **Corrected form of Aldous's Conjecture 3.2**: if the mean curves converge to a function `m`
with limit `1` that takes the value `s` at most once, and `sup_t E L₂(t) → 0`, then the variance
of the hitting time of `s` tends to `0`. -/
theorem tendsto_variance_hittingTime_of_tendsto_meanFraction {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop (𝓝 0))
    (h2 : ∀ n t, 0 ≤ t → ∫ ξ, (A n).fraction 2 t ξ ∂(A n).law ≤ κ n) {m : ℝ → ℝ}
    (hm : ∀ t, 0 ≤ t → Tendsto (fun n => (A n).meanFraction t) atTop (𝓝 (m t)))
    (hm1 : Tendsto m atTop (𝓝 1)) {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (hsub : {t | 0 ≤ t ∧ m t = s}.Subsingleton) :
    Tendsto (fun n => Var[(A n).hittingTime s; (A n).law]) atTop (𝓝 0) := by
  have hmono : MonotoneOn m (Set.Ici 0) := fun a ha b hb hab =>
    le_of_tendsto_of_tendsto' (hm a ha) (hm b hb) fun n => (A n).meanFraction_mono hab
  obtain ⟨t₀, ht₀, hmt₀⟩ : ∃ t₀, 0 ≤ t₀ ∧ (1 + s) / 2 < m t₀ :=
    ((eventually_ge_atTop 0).and (hm1.eventually (lt_mem_nhds (by linarith [hs.2])))).exists
  refine tendsto_variance_hittingTime hκ h2 hs
    (((hm t₀ ht₀).eventually (lt_mem_nhds hmt₀)).mono fun n hn => hn.le) fun η hη => ?_
  exact exists_window (Q := Set.Ici 0) (fun q hq => hq)
    (fun a b ha hab => ⟨(a + b) / 2, Set.mem_Ici.2 (by linarith), by linarith, by linarith⟩) hm
    hmono hsub ⟨t₀, ht₀, by linarith [hs.2]⟩ hη

/-- **Aldous's Conjecture 3.2 holds along subsequences for almost all levels**: a sequence that
satisfies the hypotheses of the conjecture has a subsequence, on which the mean curves converge at
the rational times, along which the variance of the hitting time of `s` tends to `0` for every level
`s ∈ (0, 1)` outside a countable set (the values of the limit at the rational times). It also
follows from the corrected form `tendsto_variance_hittingTime_of_tendsto_meanFraction` through
Helly's selection theorem. -/
theorem IsAldousSequence.exists_subseq_tendsto_variance_hittingTime (hA : IsAldousSequence A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : Set ℝ, F.Countable ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) 1 \ F,
        Tendsto (fun n => Var[(A (φ n)).hittingTime s; (A (φ n)).law]) atTop (𝓝 0) := by
  set κ : ℕ → ℝ := fun n => ⨆ t : Set.Ici (0 : ℝ), ∫ ξ, (A n).fraction 2 t ξ ∂(A n).law
  have h2 (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : ∫ ξ, (A n).fraction 2 t ξ ∂(A n).law ≤ κ n :=
    (A n).integral_fraction_le_iSup 2 ht
  have hκ : Tendsto κ atTop (𝓝 0) := hA.tendsto_iSup_integral_fraction_two
  -- extraction of a subsequence converging at the rational times
  obtain ⟨φ, hφ, a, hlim⟩ := exists_strictMono_tendsto_of_bounded
    (x := fun n (q : ℚ) => (A n).meanFraction q) (C := 1)
    fun n q => abs_le.2 ⟨(neg_nonpos.2 zero_le_one).trans ((A n).meanFraction_nonneg q),
      (A n).meanFraction_le_one q⟩
  set μ : ℝ → ℝ := fun t => limUnder atTop fun n => (A (φ n)).meanFraction t
  set Q : Set ℝ := {t | 0 ≤ t ∧ ∃ q : ℚ, (q : ℝ) = t}
  have hconv : ∀ t ∈ Q, Tendsto (fun n => (A (φ n)).meanFraction t) atTop (𝓝 (μ t)) := by
    rintro t ⟨-, q, rfl⟩
    exact tendsto_nhds_limUnder ⟨a q, hlim q⟩
  have hQc : Q.Countable := by
    refine (Set.countable_range ((↑) : ℚ → ℝ)).mono ?_
    rintro t ⟨-, q, hq⟩
    exact ⟨q, hq⟩
  refine ⟨φ, hφ, μ '' Q, hQc.image μ, fun s hs => ?_⟩
  obtain ⟨hs01, hsF⟩ := hs
  obtain ⟨t₀, ht₀, hlt⟩ : ∃ t₀, 0 ≤ t₀ ∧ (1 + s) / 2 < liminf (fun n => (A n).meanFraction t₀)
      atTop := ((eventually_ge_atTop 0).and
        (hA.tendsto_liminf.eventually (lt_mem_nhds (by linarith [hs01.2])))).exists
  have hm₀ : ∀ᶠ n in atTop, (1 + s) / 2 < (A n).meanFraction t₀ :=
    eventually_lt_of_lt_liminf hlt
      (isBoundedUnder_of ⟨0, fun n => (A n).meanFraction_nonneg t₀⟩)
  have hm₀φ : ∀ᶠ n in atTop, (1 + s) / 2 ≤ (A (φ n)).meanFraction t₀ :=
    (hφ.tendsto_atTop.eventually hm₀).mono fun n hn => hn.le
  have hmono : MonotoneOn μ Q := fun a ha b hb hab =>
    le_of_tendsto_of_tendsto' (hconv a ha) (hconv b hb) fun n => (A (φ n)).meanFraction_mono hab
  have hup : ∃ t ∈ Q, s < μ t := by
    obtain ⟨q, hq⟩ := exists_rat_gt t₀
    have hqQ : (q : ℝ) ∈ Q := ⟨ht₀.trans hq.le, q, rfl⟩
    refine ⟨q, hqQ, ?_⟩
    have : (1 + s) / 2 ≤ μ q := ge_of_tendsto (hconv q hqQ)
      (hm₀φ.mono fun n hn => hn.trans ((A (φ n)).meanFraction_mono hq.le))
    linarith [hs01.2]
  have hsub : {t ∈ Q | μ t = s}.Subsingleton := by
    intro x hx
    exact absurd ⟨x, hx.1, hx.2⟩ hsF
  refine tendsto_variance_hittingTime (A := fun n => A (φ n)) (κ := fun n => κ (φ n))
    (hκ.comp hφ.tendsto_atTop) (fun n => h2 (φ n)) hs01 hm₀φ fun η hη => ?_
  refine exists_window (Q := Q) (fun q hq => hq.1) (fun a b ha hab => ?_) hconv hmono hsub hup hη
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hab
  exact ⟨q, ⟨ha.trans hq₁.le, q, rfl⟩, hq₁, hq₂⟩

end Percolation
