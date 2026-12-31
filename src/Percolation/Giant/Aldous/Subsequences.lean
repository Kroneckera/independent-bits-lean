/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.Aldous.Sequences
public import Percolation.Tools.Analysis.Helly

/-!
# Limits of mean curves along subsequences

Let a sequence of graphs with clocks satisfy `sup_t E L₂(t) → 0`, and let the lower limits of the
mean curves `m_n(t) = E L₁(t)` tend to `1` as `t → ∞`. No condition at small times is needed.

* `exists_subseq_tendsto_meanFraction`: by Helly's selection theorem every subsequence has a further
  subsequence along which the mean curves converge at every time `t ≥ 0`. The limit curve `m` is
  nondecreasing with limit `1`, and along this subsequence the variance of the hitting time of the
  level `s` tends to `0` for all `s ∈ (0, 1)` with at most countably many exceptions: the levels
  that `m` takes at more than one time.
* `tendsto_variance_hittingTime_of_forall_subseq`: if no limit curve that arises in this way takes
  the value `s` at more than one time, then the variance of the hitting time of `s` tends to `0`
  along the whole sequence.

Source: the chapter on Aldous's conjecture of the book *Monotone Functions of Independent Bits*.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace Percolation

variable {A : ℕ → ClockGraph}

/-- A limit of the mean curves along a subsequence tends to `1` if their lower limits do. -/
theorem tendsto_limit_meanFraction
    (h1 : Tendsto (fun t => liminf (fun n => (A n).meanFraction t) atTop) atTop (𝓝 1))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {m : ℝ → ℝ}
    (hm : ∀ t, 0 ≤ t → Tendsto (fun n => (A (φ n)).meanFraction t) atTop (𝓝 (m t))) :
    Tendsto m atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
    ((eventually_ge_atTop 0).mono fun t ht => ?_)
    ((eventually_ge_atTop 0).mono fun t ht => le_of_tendsto' (hm t ht) fun n =>
      (A (φ n)).meanFraction_le_one t)
  -- along a subsequence the lower limit does not decrease
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨c', hcc', hc'⟩ := exists_between hc
  have hev : ∀ᶠ n in atTop, c' < (A n).meanFraction t := eventually_lt_of_lt_liminf hc'
    (isBoundedUnder_of ⟨0, fun n => (A n).meanFraction_nonneg t⟩)
  exact hcc'.trans_le (ge_of_tendsto (hm t ht) ((hφ.eventually hev).mono fun n hn => hn.le))

/-- **Convergent mean curves along subsequences.** Let `sup_t E L₂(t) → 0`, and let the lower limits
of the mean curves tend to `1` as `t → ∞`. Then every subsequence `φ` has a further subsequence
`φ ∘ ψ` along which the mean curves converge at every time `t ≥ 0`, to a nondecreasing function `m`
with limit `1`; and along it the variance of the hitting time of `s` tends to `0` for all
`s ∈ (0, 1)` outside a countable set. -/
theorem exists_subseq_tendsto_meanFraction
    (hκ : Tendsto (fun n => ⨆ t : Set.Ici (0 : ℝ), ∫ ξ, (A n).fraction 2 t ξ ∂(A n).law) atTop
      (𝓝 0))
    (h1 : Tendsto (fun t => liminf (fun n => (A n).meanFraction t) atTop) atTop (𝓝 1))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ m : ℝ → ℝ, MonotoneOn m (Set.Ici 0) ∧ Tendsto m atTop (𝓝 1) ∧
      (∀ t, 0 ≤ t → Tendsto (fun n => (A (φ (ψ n))).meanFraction t) atTop (𝓝 (m t))) ∧
      ∃ F : Set ℝ, F.Countable ∧ ∀ s ∈ Set.Ioo (0 : ℝ) 1 \ F,
        Tendsto (fun n => Var[(A (φ (ψ n))).hittingTime s; (A (φ (ψ n))).law]) atTop (𝓝 0) := by
  obtain ⟨ψ, hψ, m, hmono, hm⟩ := exists_strictMono_tendsto_of_monotoneOn (s := Set.Ici 0) (C := 1)
    (f := fun n t => (A (φ n)).meanFraction t) (fun n => (A (φ n)).meanFraction_mono.monotoneOn _)
    fun n t _ => abs_le.2 ⟨(neg_nonpos.2 zero_le_one).trans ((A (φ n)).meanFraction_nonneg t),
      (A (φ n)).meanFraction_le_one t⟩
  have hφψ := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hm1 := tendsto_limit_meanFraction h1 hφψ hm
  refine ⟨ψ, hψ, m, hmono, hm1, hm, _, hmono.countable_setOfPred_two_preimages, fun s hs => ?_⟩
  refine tendsto_variance_hittingTime_of_tendsto_meanFraction (A := fun n => A (φ (ψ n)))
    (hκ.comp hφψ) (fun n t ht => (A (φ (ψ n))).integral_fraction_le_iSup 2 ht) hm hm1 hs.1 ?_
  by_contra h
  obtain ⟨x, hx, y, hy, hxy⟩ := (Set.not_subsingleton_iff.1 h).exists_lt
  exact hs.2 ⟨x, y, hx.1, hy.1, hxy, hx.2, hy.2⟩

/-- **Levels that are not flat for any limit curve.** Let `sup_t E L₂(t) → 0`, and let the lower
limits of the mean curves tend to `1` as `t → ∞`. Suppose that every pointwise limit `m` of the mean
curves along a subsequence takes the value `s ∈ (0, 1)` at most once on `[0, ∞)`. Then the variance
of the hitting time of `s` tends to `0` along the whole sequence. -/
theorem tendsto_variance_hittingTime_of_forall_subseq
    (hκ : Tendsto (fun n => ⨆ t : Set.Ici (0 : ℝ), ∫ ξ, (A n).fraction 2 t ξ ∂(A n).law) atTop
      (𝓝 0))
    (h1 : Tendsto (fun t => liminf (fun n => (A n).meanFraction t) atTop) atTop (𝓝 1)) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 1)
    (hflat : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ m : ℝ → ℝ,
      (∀ t, 0 ≤ t → Tendsto (fun n => (A (φ n)).meanFraction t) atTop (𝓝 (m t))) →
        {t | 0 ≤ t ∧ m t = s}.Subsingleton) :
    Tendsto (fun n => Var[(A n).hittingTime s; (A n).law]) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨χ, hχ, hφ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ψ, hψ, m, -, hm1, hm, -⟩ := exists_subseq_tendsto_meanFraction hκ h1 hφ
  have hφψ := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  exact ⟨χ ∘ ψ, tendsto_variance_hittingTime_of_tendsto_meanFraction
    (A := fun n => A ((ns ∘ χ) (ψ n))) (hκ.comp hφψ)
    (fun n t ht => (A ((ns ∘ χ) (ψ n))).integral_fraction_le_iSup 2 ht) hm hm1 hs
    (hflat _ (hφ.comp hψ) m hm)⟩

end Percolation
