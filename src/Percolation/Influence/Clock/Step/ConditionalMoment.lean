/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ConditionalScan
public import Percolation.Influence.Clock.Step.InteriorScan
public import Percolation.Influence.Clock.Step.ObservedMeasurable
public import Percolation.Influence.Clock.Step.ScoreBound

/-!
# Conditional comparisons on a restored scan

A comparison on almost every completed placement can be integrated against the same scan
at every wait statistic. For a hidden interior, freshness then reduces a conditional
exponential moment to the constant interior kernel. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Real (exp exp_pos)
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {V E L : Type*} [Fintype E]

namespace Search

variable (s : Search V E) {F H : List (E × ℝ) → ℝ≥0∞}

private theorem restore_add (u : ℝ) (hF : Test F) (H : List (E × ℝ) → ℝ≥0∞) :
    s.restore u (fun w => F w + H w) = fun w => s.restore u F w + s.restore u H w := by
  funext w
  obtain ⟨⟨m, π, x⟩, rfl⟩ : ∃ p : Placement E, p.word = w :=
    ⟨Placement.ofWord w, Placement.word_ofWord w⟩
  simp only [restore, ← lintegral_placementLaw_word]
  refine lintegral_add_left (Placement.measurable_iff.mpr fun n ρ => ?_) _
  exact (measurable_mark_blocks hF.meas u m n π ρ).comp (measurable_const.prodMk measurable_id)

variable [Fintype V] [DecidableEq V] [DecidableEq E]

private theorem kernel_add (v : ℝ) (k : ℕ) (hF : Test F) (H : List (E × ℝ) → ℝ≥0∞)
    (W : ℕ → ℝ) : s.kernel v k (fun w => F w + H w) W =
      s.kernel v k F W + s.kernel v k H W := by
  have hm : Measurable fun M : ℕ → ℝ =>
      let p := s.run k W M
      poissonLIntegral (fun i => v * p.2.1 i) (fun w => F (p.1 ++ w)) := by
    have ht := measurable_scanTest s.network s.partition s.chooseNext s.allAtoms s.fuel k s.fuel
      v s.rate (fun _ => 0) s.initial s.done hF.meas
    simpa only [Function.comp_def, Function.uncurry_apply_pair, scanTest, run, scanPrefix,
      id_eq, add_zero] using ht.comp ((measurable_const (a := W)).prodMk measurable_id)
  unfold kernel
  rw [← lintegral_add_left hm]
  refine lintegral_congr fun M => ?_
  generalize s.run k W M = p
  obtain ⟨⟨m, π, x⟩, he⟩ : ∃ q : Placement E, q.word = p.1 :=
    ⟨Placement.ofWord p.1, Placement.word_ofWord p.1⟩
  simp only [← he, ← lintegral_placementLaw_word]
  refine lintegral_add_left (Placement.measurable_iff.mpr fun n ρ => ?_) _
  exact measurable_marks_append hF.meas π ρ measurable_const measurable_id

private theorem kernel_restore_const_mul (u : ℝ) (k : ℕ) (W : ℕ → ℝ)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (F : List (E × ℝ) → ℝ≥0∞) :
    s.kernel (1 - u) k (s.restore u (fun w => c * F w)) W =
      c * s.kernel (1 - u) k (s.restore u F) W := by
  simp only [kernel, restore, poissonLIntegral_const_mul _ hc, lintegral_const_mul' _ _ hc]

private theorem kernel_restore_mono (u : ℝ) (k : ℕ) (W : ℕ → ℝ) (h : ∀ w, F w ≤ H w) :
    s.kernel (1 - u) k (s.restore u F) W ≤ s.kernel (1 - u) k (s.restore u H) W :=
  lintegral_mono fun _ => poissonLIntegral_mono fun _ => poissonLIntegral_mono fun _ => h _

omit [Fintype E] [DecidableEq E] in
private theorem Test.const_mul (hF : Test F) (c : ℝ≥0∞) : Test (fun w => c * F w) where
  perm _ _ hw := congrArg (c * ·) (hF.perm _ _ hw)
  meas n π := (hF.meas n π).const_mul _

private theorem kernel_restore_comparison (u : ℝ) (k : ℕ) (W : ℕ → ℝ)
    {J S I D : List (E × ℝ) → ℝ≥0∞} (hJ : Test J) (hI : Test I)
    {X C Y : ℝ≥0∞} (hX : X ≠ ⊤) (hC : C ≠ ⊤) (hY : Y ≠ ⊤)
    (hD : s.kernel (1 - u) k (s.restore u D) W = 0)
    (hp : ∀ w, X * J w + (J w + S w) ≤ C * J w + (Y * I w + D w)) :
    let K := fun F => s.kernel (1 - u) k (s.restore u F) W
    X * K J + (K J + K S) ≤ C * K J + Y * K I := by
  have hadd {A : List (E × ℝ) → ℝ≥0∞} (hA : Test A) (B : List (E × ℝ) → ℝ≥0∞) :
      s.kernel (1 - u) k (s.restore u (fun w => A w + B w)) W =
        s.kernel (1 - u) k (s.restore u A) W + s.kernel (1 - u) k (s.restore u B) W := by
    rw [s.restore_add u hA B, s.kernel_add _ _ (hA.restore s u)]
  have h := s.kernel_restore_mono u k W hp
  rw [hadd (hJ.const_mul X), hadd hJ, hadd (hJ.const_mul C), hadd (hI.const_mul Y),
    s.kernel_restore_const_mul u k W hX, s.kernel_restore_const_mul u k W hC,
    s.kernel_restore_const_mul u k W hY, hD, add_zero] at h
  exact h

/-- Integrate a comparison of a wait payment and a placement payment. The good event must
hold almost surely under the original word law, not on arbitrary words output by the scan. -/
theorem mean_restore_comparison {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (hr : ∀ e, 0 ≤ s.rate e)
    (k : ℕ) {J S I : List (E × ℝ) → ℝ≥0∞} (hJ : Test J) (hS : Test S) (hI : Test I)
    {X Y : (ℕ → ℝ) → ℝ≥0∞} {C : ℝ≥0∞} (hX : ∀ W, X W ≠ ⊤) (hC : C ≠ ⊤)
    (hY : ∀ W, Y W ≠ ⊤) {P : List (E × ℝ) → Prop}
    (hm : MeasurableSet {p : Placement E | P p.word})
    (hperm : ∀ w z, List.Perm w z → (P w ↔ P z)) (ha : ∀ᵐ p ∂placementLaw s.rate, P p.word)
    (hp : ∀ W w, P w → X W * J w + S w + J w ≤ C * J w + Y W * I w) :
    s.mean (1 - u) k (s.restore u J) X + poissonLIntegral s.rate S + poissonLIntegral s.rate J ≤
      C * poissonLIntegral s.rate J + s.mean (1 - u) k (s.restore u I) Y := by
  classical
  let D (w) : ℝ≥0∞ := if P w then 0 else ⊤
  have hd : Test D := by
    refine ⟨fun w z hw => by simp only [D, hperm w z hw], ?_⟩
    exact (Placement.measurable_iff (f := fun p => D p.word)).mp
      (Measurable.ite hm measurable_const measurable_const)
  have hz := s.mean_restore_one hu hu' hr k hd
  rw [← lintegral_placementLaw_word, lintegral_eq_zero_of_ae_eq_zero
    (show (fun p : Placement E => D p.word) =ᵐ[placementLaw s.rate] 0 from
      ha.mono fun _ h => ite_eq_left h)] at hz
  simp only [mean, one_mul] at hz
  have hzero := (lintegral_eq_zero_iff (s.measurable_kernel _ _ (hd.restore s u).meas)).mp hz
  have hj := s.measurable_kernel (1 - u) k (hJ.restore s u).meas
  rw [← s.mean_restore_one hu hu' hr k hJ, ← s.mean_restore_one hu hu' hr k hS,
    add_assoc, add_comm (s.mean _ _ _ (fun _ => 1))]
  simp only [mean, one_mul]
  rw [← lintegral_const_mul' _ _ hC, ← lintegral_add_left (hj.const_mul _),
    ← lintegral_add_left hj]
  refine (le_lintegral_add _ _).trans (lintegral_mono_ae ?_)
  filter_upwards [hzero] with W hW
  refine s.kernel_restore_comparison u k W hJ hI (hX W) hC (hY W) (D := D) hW ?_
  intro w
  by_cases hw : P w
  · simpa only [D, hw, ite_true, add_zero, add_assoc, add_comm (S w) (J w)] using hp W w hw
  · simp only [D, hw, ite_false, add_top, le_top]

/-- A uniform factor in a completion bound passes through restoration and the scan. -/
private theorem mean_restore_le_const_mul (u : ℝ) (k : ℕ) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ w, F w ≤ c * H w) (f : (ℕ → ℝ) → ℝ≥0∞) :
    s.mean (1 - u) k (s.restore u F) f ≤ c * s.mean (1 - u) k (s.restore u H) f := by
  unfold mean
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun W => ?_
  rw [mul_left_comm c, ← s.kernel_restore_const_mul u k W hc]
  exact mul_le_mul_of_nonneg_left (s.kernel_restore_mono u k W h) bot_le

end Search

namespace Selection

variable [DecidableEq E] {t : Timing} {M : Model L V E} {U : L → Speed E}
  {state : ClockState V E} (h : Selection t M state U)

include h

/-- At fixed time only the censoring flag is needed to bound the selection weight. -/
theorem endpointWeight_mem_Icc (j : L) (x : Tick) (w : List (E × ℝ)) :
    endpointWeight t (U j) x w ∈ Set.Icc (0 : ℝ) (if x.2.2 then 1 else 1 / t.budget) := by
  have hb := zero_le_one.trans h.budget
  have hn : 0 ≤ spent (U j) w x.1 x.age := integral_nonneg fun l => (h.bounds j w l).1
  have hs : survival t (U j) w x.1 x.age ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) hb)
  have hp : 0 ≤ survival t (U j) w x.1 x.age := (exp_pos _).le
  unfold endpointWeight
  split
  · exact ⟨hp, hs⟩
  · exact ⟨div_nonneg (mul_nonneg (h.bounds j w _).1 hp) hb,
      div_le_div_of_nonneg_right ((mul_le_of_le_one_left hp (h.bounds j w _).2).trans hs) hb⟩

/-- A conditional probability multiplied by the clock density is a completion test. -/
theorem test_weighted_conditional (j : L) (x : Tick) (P : (E → Bool) → Prop) :
    Search.Test (fun w => ENNReal.ofReal (endpointWeight t (U j) x w *
      conditionalTest state (M.exposure state (x.age, x.2.2, w)) P)) where
  perm w z hw := by
    simp only [endpointWeight, survival, spent, h.perm j w z hw, h.exposure_perm _ _ w z hw]
  meas := by
    have hm := (measurable_endpointWeight_of_measurable_speed t (h.measurable j)).mul
      (measurable_conditionalTest state h.opened h.keep P)
    exact Placement.measurable_iff.mp (hm.ennreal_ofReal.comp
      ((measurable_const (a := x)).prodMk measurable_id))

variable [Fintype V] [DecidableEq V]

open scoped Classical in
/-- Replace an indicator by its conditional test at fixed clock density. -/
theorem mean_restore_conditional (s : Search V E) (hs : s.rate = state.rate)
    (hr : ∀ e, 0 ≤ state.rate e) (k : ℕ) (j : L) {x : Tick} (hx : 0 < x.age)
    (hf : FreshAt state (fun w => M.exposure state (x.age, x.2.2, w)) (exp (-x.age))
      (endpointWeight t (U j) x)) (P : (E → Bool) → Prop) (f : (ℕ → ℝ) → ℝ≥0∞) :
    let u := exp (-x.age)
    let g := endpointWeight t (U j) x
    s.mean (1 - u) k (s.restore u (fun w => ENNReal.ofReal
        (g w * conditionalTest state (M.exposure state (x.age, x.2.2, w)) P))) f =
      s.mean (1 - u) k (s.restore u (fun w =>
        (if P (wordOccupied w) then 1 else 0) * ENNReal.ofReal (g w))) f := by
  have ht : Search.Test (fun w => (if P (wordOccupied w) then 1 else 0) *
      ENNReal.ofReal (endpointWeight t (U j) x w)) := by
    refine ⟨fun w z hw => ?_, fun n π => ?_⟩
    · simp only [wordOccupied_perm hw, endpointWeight, survival, spent, h.perm j w z hw]
    · simp only [wordOccupied_ofFn]
      have hm := (measurable_endpointWeight_of_measurable_speed t (h.measurable j)).comp
        ((measurable_const (a := x)).prodMk measurable_id)
      exact measurable_const.mul (Placement.measurable_iff.mp hm.ennreal_ofReal n π)
  refine (hf.mean_restore_eq s hs (hs.symm ▸ hr) (exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)) P ht (h.test_weighted_conditional j x P)
    ?_ (fun _ => rfl) k f).symm
  intro w
  split <;> simp

/-- The conditional interior pays only its prior probability times the endpoint density
bound and the factor six from the exponential score estimate. -/
theorem mean_restore_conditional_exp_le (γ : ArmState L V E) (G : Network V E) (all : Bool)
    (hr : ∀ e, 0 ≤ state.rate e) (hc : γ.closed ⊆ γ.revealed) (ho : γ.mustOpen ⊆ γ.revealed)
    (k : ℕ) {x : Tick} (hx : 0 < x.1) (hxl : x.1 ≤ x.age)
    (hf : FreshAt state (fun w => M.exposure state (x.age, x.2.2, w)) (exp (-x.age))
      (endpointWeight t (U γ.label) x)) {h₀ : ℝ} (hh : 0 < h₀)
    (hk : 6 * 10 ^ 6 ≤ threshIdx h₀ x.1) :
    let u := exp (-x.age)
    let s := γ.search G state all
    s.mean (1 - u) k (s.restore u (fun w => ENNReal.ofReal (endpointWeight t (U γ.label) x w *
        conditionalTest state (M.exposure state (x.age, x.2.2, w)) γ.Interior)))
        (fun W => ENNReal.ofReal (exp (scoreIntegral h₀ x W - 1052 / 1000 * x.2.1))) ≤
      ENNReal.ofReal (if x.2.2 then 1 else 1 / t.budget) *
        ENNReal.ofReal (6 * γ.interiorProb state) := by
  classical
  intro u s
  have hu := (exp_pos (-x.age)).le
  have hu' : u < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hx.trans_le hxl))
  have hK := γ.kernel_restore_interiorTest_ae G state all k hr hc ho hu hu'
  have he := s.mean_restore_interiorTest_exp_scoreIntegral_le hu hu' hh hxl hk hK
  rw [h.mean_restore_conditional s (γ.search_rate G state all) hr k γ.label (hx.trans_le hxl)
    hf γ.Interior]
  refine (s.mean_restore_le_const_mul u k ENNReal.ofReal_ne_top ?_ _).trans
    (mul_le_mul_of_nonneg_left he bot_le)
  intro w
  rw [mul_comm (if γ.Interior (wordOccupied w) then 1 else 0)]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (h.endpointWeight_mem_Icc γ.label x w).2) bot_le

end Selection

end Percolation.Influence.Clock
