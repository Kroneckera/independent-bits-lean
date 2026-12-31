/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.PrefixExtension

/-!
# Promotion with a wait statistic

Keep the observed waits fixed while recombining the high and low marks on the unscanned
lengths. This identifies the promoted comparison integral even for a nonconstant weight
on the waits. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.Clock.Search

variable {V E : Type*} [Fintype E] (s : Search V E)

/-- Promoting the marks and inserting an independent low word preserves the test class. -/
theorem Test.restore (u : ℝ) {H : List (E × ℝ) → ℝ≥0∞} (hH : Test H) :
    Test (s.restore u H) where
  perm _ _ h := congrArg (poissonLIntegral (fun e => u * s.rate e))
    (funext fun _ => hH.perm _ _ ((h.map _).append_right _))
  meas n π := measurable_poissonLIntegral measurable_const fun m ρ =>
    measurable_mark_blocks hH.meas u n m π ρ

variable [Fintype V] [DecidableEq V] [DecidableEq E]

/-- Without a wait weight, restoration gives the original law, including on excluded edges. -/
theorem mean_restore_one {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (hr : ∀ i, 0 ≤ s.rate i)
    (k : ℕ) {H : List (E × ℝ) → ℝ≥0∞} (hH : Test H) :
    s.mean (1 - u) k (s.restore u H) (fun _ => 1) = poissonLIntegral s.rate H := by
  rw [s.mean_one (sub_pos.mpr hu') hr k (hH.restore s u)]
  exact (poissonLIntegral_split_marks (t := fun _ => u) hr (fun _ => hu) (fun _ => hu'.le)
    hH.perm hH.meas).symm

/-- Restoration can instead insert low marks only on the lengths already examined, then
complete the remaining lengths at unit rate. The weight on the waits is arbitrary. -/
theorem mean_restore_eq {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (hr : ∀ i, 0 ≤ s.rate i)
    (k : ℕ) {H : List (E × ℝ) → ℝ≥0∞} (hH : Test H) (f : (ℕ → ℝ) → ℝ≥0∞) :
    s.mean (1 - u) k (s.restore u H) f =
      ∫⁻ W, f W * (∫⁻ M,
        let p := s.run k W M
        poissonLIntegral (fun i => u * (s.rate i - p.2.1 i)) (fun lo =>
          poissonLIntegral p.2.1 (fun rem => H (p.1.map (fun x => (x.1, u + (1 - u) * x.2)) ++
            lo.map (fun x => (x.1, u * x.2)) ++ rem)))
        ∂unitSeqLaw) ∂expSeqLaw (1 - u) := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_expSeqLaw_pos (sub_pos.mpr hu')] with W hW
  refine congrArg (f W * ·) (lintegral_congr fun M => ?_)
  have hq := scanPrefix_r_rem_bounds s.network s.partition s.chooseNext s.allAtoms s.fuel k
    s.rate s.initial s.done W M hr (fun i => (hW i).le)
  exact poissonLIntegral_promote_append hu hu'.le hq (s.run k W M).1 hH.perm hH.meas

/-- A pointwise comparison under promotion transfers with the same statistic of the first
`k` waits on both sides. Only the unit-rate side acquires the prefix likelihood. -/
theorem mean_restore_transfer {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (hr : ∀ i, 0 ≤ s.rate i)
    (k : ℕ) {F H : List (E × ℝ) → ℝ≥0∞} (hF : Test F) (hH : Test H)
    {f : (ℕ → ℝ) → ℝ≥0∞} (hf : Measurable f) (hfin : ∀ W, f W ≠ ⊤)
    (hdep : ∀ W W' : ℕ → ℝ, (∀ i < k, W i = W' i) → f W = f W')
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hpt : ∀ W M : ℕ → ℝ, (∀ i, 0 ≤ W i) → (∀ i, M i ∈ Set.Ioo (0 : ℝ) 1) →
      let p := s.run k W M
      ∀ lo rem : List (E × ℝ),
        (∀ x ∈ lo, 0 < u * (s.rate x.1 - p.2.1 x.1) ∧ x.2 ∈ Set.Ioo (0 : ℝ) 1) →
        (∀ x ∈ rem, 0 < p.2.1 x.1 ∧ x.2 ∈ Set.Ioo (0 : ℝ) 1) →
        F (p.1 ++ rem) ≤ C * H (p.1.map (fun x => (x.1, u + (1 - u) * x.2)) ++
          lo.map (fun x => (x.1, u * x.2)) ++ rem)) :
    s.mean 1 k F (fun W => ENNReal.ofReal (prefixLikelihood u (waitSum k W) k) * f W) ≤
      C * s.mean (1 - u) k (s.restore u H) f := by
  have hm := s.measurable_kernel 1 k hF.meas
  have hp := fun W (r : E → ℝ) => poissonLIntegral_const_mul r (hfin W)
  have hl := fun W (g : (ℕ → ℝ) → ℝ≥0∞) => lintegral_const_mul' (μ := unitSeqLaw) _ g (hfin W)
  have h := scanPrefix_transfer_on_support s.network s.partition s.chooseNext s.allAtoms s.fuel k
    hu hu' hr s.initial s.done hC (Ψ := fun W w => f W * F w) (Φ := fun W w => f W * H w)
    (by simpa only [hp, hl, kernel, run, one_mul] using hf.fun_mul hm)
    (fun W W' hW w => congrArg (· * H w) (hdep W W' hW))
    fun W M hW hM lo rem hlo hrem => by
      rw [mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (hpt W M hW hM lo rem hlo hrem) bot_le
  rw [s.mean_restore_eq hu hu' hr k hH]
  simpa only [hp, hl, mean, kernel, run, one_mul, mul_assoc] using h

end Percolation.Influence.Clock.Search
