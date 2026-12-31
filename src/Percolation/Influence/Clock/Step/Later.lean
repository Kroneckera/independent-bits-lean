/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ConditionalScan
public import Percolation.Influence.Clock.Step.DelayPrice
public import Percolation.Influence.Clock.Step.ObservedMeasurable

/-!
# Integrating a comparison on a completed scan

The completion at a fixed prefix can be used for all later endpoints. A comparison on
supported words suffices: restricting a test to those words leaves its conditional mean
unchanged almost surely. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {V E X : Type*} [MeasurableSpace X]

namespace ArmTest.Regular

variable {A : ArmTest E} {b : ℝ} (h : A.Regular b)

include h

/-- Selection at any fixed tick is a symmetric measurable completion test. -/
theorem test_selected (x : Tick) : Search.Test (A.selected x) where
  perm w z hw := by
    simp only [selected, endpointWeight, survival, spent, h.test.perm w z hw, h.perm w z hw]
  meas := Placement.measurable_iff.mp
    ((A.measurable_selected h.test.measurable h.measurable).comp
      ((measurable_const (a := x)).prodMk measurable_id))

/-- The survival-weighted event is a scan test at any two ages. -/
theorem test_alive (a l : ℝ) : Search.Test (A.alive a l) where
  perm w z hw := by
    simp only [alive, survival, spent, h.test.perm w z hw, h.perm w z hw]
  meas := Placement.measurable_iff.mp (A.measurable_alive h.test.measurable h.measurable
    (measurable_const (a := a)) (measurable_const (a := l)) measurable_id)

end ArmTest.Regular

namespace Search

-- Lift measurability on pairs of mark cubes to the concatenation of two placements.
private theorem measurable_join [Countable E] :
    Measurable fun z : Placement E × Placement E => Placement.ofWord (z.1.word ++ z.2.word) := by
  refine Placement.measurable_prod_iff.mpr fun n π => ?_
  suffices Measurable fun z : (Fin n → ℝ) × Placement E =>
      Placement.ofWord (z.2.word ++ (Placement.word ⟨n, π, z.1⟩)) from this.comp measurable_swap
  refine Placement.measurable_prod_iff.mpr fun m ρ => ?_
  intro D hD
  apply (measurable_indicator_const_iff (1 : ℝ≥0∞)).mp
  let T := fun w => D.indicator (fun _ => (1 : ℝ≥0∞)) (Placement.ofWord w)
  have hT : Measurable fun p : Placement E => T p.word := by
    simp only [T, Placement.ofWord_word]
    exact measurable_const.indicator hD
  exact measurable_marks_append (F := T) (Placement.measurable_iff.mp hT) ρ π
    measurable_snd measurable_fst

variable {F : X → List (E × ℝ) → ℝ≥0∞}

private theorem measurable_join_test [Countable E] {Y : Type*} [MeasurableSpace Y]
    (hF : Measurable fun z : X × Placement E => F z.1 z.2.word)
    {x : Y → X} {p q : Y → Placement E} (hx : Measurable x) (hp : Measurable p)
    (hq : Measurable q) : Measurable fun y => F (x y) ((p y).word ++ (q y).word) := by
  simpa only [Function.comp_def, Placement.word_ofWord] using
    hF.comp (hx.prodMk (measurable_join.comp (hp.prodMk hq)))

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (s : Search V E)
  {μ : Measure X} [SFinite μ] {v : ℝ} {G : List (E × ℝ) → ℝ≥0∞}

-- The marks and the independent completion are integrated separately. At fixed waits
-- neither the emitted word nor the remaining lengths depend on the external parameter.
private theorem kernel_lintegral (hv : 0 < v) (hr : ∀ e, 0 ≤ s.rate e) (k : ℕ)
    {W : ℕ → ℝ} (hW : ∀ i, 0 ≤ W i)
    (hF : Measurable fun z : X × Placement E => F z.1 z.2.word) :
    s.kernel v k (fun w => ∫⁻ x, F x w ∂μ) W = ∫⁻ x, s.kernel v k (F x) W ∂μ := by
  let g (x : X) (M : ℕ → ℝ) :=
    let a := s.run k W M
    poissonLIntegral (fun e => v * a.2.1 e) (fun w => F x (a.1 ++ w))
  have hm : Measurable (Function.uncurry g) := by
    refine measurable_scanPrefixWithFuel s.network s.partition s.chooseNext s.allAtoms s.fuel
      (α := X × (ℕ → ℝ)) k s.fuel s.initial s.done (measurable_const (a := s.rate))
      (measurable_const (a := W)) measurable_snd
      (fun z a q => poissonLIntegral (fun e => v * q e) (fun w => F z.1 (a ++ w))) ?_
    intro n π u q hu hq
    refine measurable_poissonLIntegral (Measurable.of_eval fun e =>
      measurable_const.mul ((measurable_pi_apply e).comp hq)) ?_
    intro m ρ
    exact measurable_join_test hF measurable_fst.fst
      ((Placement.measurableEmbedding_mk n π).measurable.comp (hu.comp measurable_fst))
      ((Placement.measurableEmbedding_mk m ρ).measurable.comp measurable_snd)
  refine Eq.trans ?_ (lintegral_lintegral_swap (μ := μ) (ν := unitSeqLaw) hm.aemeasurable).symm
  refine lintegral_congr fun M => ?_
  let a := s.run k W M
  have hq : ∀ e, 0 ≤ v * a.2.1 e := fun e => mul_nonneg hv.le
    (scanPrefix_r_rem_bounds s.network s.partition s.chooseNext s.allAtoms s.fuel k s.rate
      s.initial s.done W M hr hW e).1
  have := isProbabilityMeasure_placementLaw hq
  have ha : Measurable fun z : X × Placement E => F z.1 (a.1 ++ z.2.word) := by
    simpa only [Placement.word_ofWord] using measurable_join_test hF
      (measurable_fst (β := Placement E)) (measurable_const (a := Placement.ofWord a.1))
      measurable_snd
  simp only [g, ← lintegral_placementLaw_word]
  exact (lintegral_lintegral_swap (f := fun x (p : Placement E) => F x (a.1 ++ p.word))
    ha.aemeasurable).symm

private theorem kernel_const_mul (v : ℝ) (k : ℕ) (W : ℕ → ℝ) (G : List (E × ℝ) → ℝ≥0∞)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    s.kernel v k (fun w => c * G w) W = c * s.kernel v k G W := by
  simp only [kernel, poissonLIntegral_const_mul _ hc, lintegral_const_mul' _ _ hc]

private theorem kernel_mono (v : ℝ) (k : ℕ) (W : ℕ → ℝ) {H : List (E × ℝ) → ℝ≥0∞}
    (hle : ∀ w, G w ≤ H w) : s.kernel v k G W ≤ s.kernel v k H W :=
  lintegral_mono fun _ => poissonLIntegral_mono fun _ => hle _

private def supported (r : E → ℝ) : Set (List (E × ℝ)) :=
  {w | ∀ z ∈ w, z.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < r z.1}

omit [Fintype E] [DecidableEq E] in
private theorem test_supported (r : E → ℝ) (hG : Test G) : Test ((supported r).indicator G) := by
  classical
  refine ⟨fun w z hwz => ?_, fun n π => ?_⟩
  · have he : w ∈ supported r ↔ z ∈ supported r := by
      simp only [supported, Set.mem_ofPred_eq, hwz.mem_iff]
    simp only [Set.indicator_apply, he, hG.perm w z hwz]
  · have hs : MeasurableSet {u : Fin n → ℝ |
        (List.ofFn fun i => (π i, u i)) ∈ supported r} := by
      change MeasurableSet {u : Fin n → ℝ | ∀ z ∈ List.ofFn (fun i => (π i, u i)),
        z.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < r z.1}
      simp only [List.forall_mem_ofFn_iff, Set.ofPred_forall]
      refine MeasurableSet.iInter fun i => ?_
      change MeasurableSet ((fun u : Fin n → ℝ => u i) ⁻¹' Set.Ioo (0 : ℝ) 1 ∩
        {_u : Fin n → ℝ | 0 < r (π i)})
      exact ((measurable_pi_apply i) measurableSet_Ioo).inter
        (measurableSet_lt measurable_const measurable_const)
    exact (hG.meas n π).indicator hs

/-- Transfer a comparison valid on supported words to a family of scan means. All terms
use the same scan budget, but the weight on the waits may depend on the parameter. -/
theorem mean_le_lintegral_mean (hv : 0 < v) (hr : ∀ e, 0 ≤ s.rate e) (k : ℕ)
    (hG : Test G) (hF : Measurable fun z : X × Placement E => F z.1 z.2.word)
    {f : (ℕ → ℝ) → ℝ≥0∞} {g : X → (ℕ → ℝ) → ℝ≥0∞}
    (hf : ∀ W, f W ≠ ⊤) (hg : Measurable (Function.uncurry g)) (hfin : ∀ x W, g x W ≠ ⊤)
    (hle : ∀ W w, (∀ z ∈ w, z.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < s.rate z.1) →
      f W * G w ≤ ∫⁻ x, g x W * F x w ∂μ) :
    s.mean v k G f ≤ ∫⁻ x, s.mean v k (F x) (g x) ∂μ := by
  have hclip := s.kernel_congr_ae hv hr k hG (test_supported s.rate hG) (by
    filter_upwards [ae_placementLaw_word (fun e => mul_nonneg hv.le (hr e))] with p hp
    exact (Set.indicator_of_mem (s := supported s.rate) (a := p.word)
      (fun z hz => ⟨(hp z hz).1, pos_of_mul_pos_right (hp z hz).2 hv.le⟩) G).symm)
  have hm := s.measurable_kernel_param (F := F) (measurable_const (a := v))
    (measurable_const (a := k)) (Placement.measurable_prod_iff.mp hF)
  have := isProbabilityMeasure_expSeqLaw hv
  unfold mean
  rw [lintegral_lintegral_swap (f := fun x W => g x W * s.kernel v k (F x) W)
    (hg.mul hm).aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [hclip, ae_expSeqLaw_pos hv] with W he hW
  rw [he, ← s.kernel_const_mul v k W _ (hf W)]
  have heq := s.kernel_lintegral (μ := μ) hv hr k (fun i => (hW i).le)
    (F := fun x w => g x W * F x w) ((hg.of_uncurry_right.comp measurable_fst).mul hF)
  simp_rw [s.kernel_const_mul v k W _ (hfin _ W)] at heq
  refine (s.kernel_mono v k W ?_).trans_eq heq
  intro w
  by_cases hw : w ∈ supported s.rate
  · rw [Set.indicator_of_mem hw]
    exact hle W w hw
  · rw [Set.indicator_of_notMem hw, mul_zero]
    exact bot_le

end Search
end Percolation.Influence.Clock
