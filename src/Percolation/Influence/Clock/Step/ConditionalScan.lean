/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Percolation.Influence.Clock.Step.HighWord
public import Percolation.Influence.Clock.Step.Selection

/-!
# Conditional completion in an observed scan

Freshness tests the high word only up to permutation. Apply it to the pair of restored
functionals, which is itself invariant under permutation. Equality on this pair's law gives
almost sure equality on the high word. The scan preserves the null discrepancy event, so the
wait statistic need not be measurable or restricted to a prefix. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {V E : Type*} [Fintype E] {A B : List (E × ℝ) → ℝ≥0∞}

-- The joint law is finite even when neither coordinate has finite integral.
private theorem ae_eq_of_pair_tests {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {a b : X → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b)
    (h : ∀ D : Set (ℝ≥0∞ × ℝ≥0∞), MeasurableSet D →
      (∫⁻ x, ENNReal.ofReal (D.indicator 1 (a x, b x)) * a x ∂μ) =
        ∫⁻ x, ENNReal.ofReal (D.indicator 1 (a x, b x)) * b x ∂μ) :
    a =ᵐ[μ] b := by
  have hm := ha.prodMk hb
  refine ae_of_ae_map (p := fun z => z.1 = z.2) hm.aemeasurable ?_
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite measurable_fst measurable_snd ?_
  intro D hD _
  rw [← lintegral_indicator hD, ← lintegral_indicator hD,
    lintegral_map (measurable_fst.indicator hD) hm, lintegral_map (measurable_snd.indicator hD) hm]
  have hi (f : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞) (z) :
      D.indicator f z = ENNReal.ofReal (D.indicator 1 z) * f z := by
    by_cases hz : z ∈ D <;> simp [hz]
  simp_rw [hi]
  exact h D hD

section Freshness

variable [DecidableEq E] {state : ClockState V E} {d : List (E × ℝ) → Exposure E}
  {u : ℝ} {g : List (E × ℝ) → ℝ}

open scoped Classical in
/-- After conditioning on the rescaled high word, the weighted event and its conditional
completion have the same integral over the independent low marks, almost surely. -/
theorem FreshAt.restore_ae_eq (h : FreshAt state d u g) (s : Search V E)
    (hs : s.rate = state.rate) (hr : ∀ i, 0 ≤ s.rate i) (hu : 0 ≤ u) (hu' : u < 1)
    (P : (E → Bool) → Prop) (hA : Search.Test A) (hB : Search.Test B)
    (ha : ∀ w, A w = ENNReal.ofReal (g w * (if P (wordOccupied w) then 1 else 0)))
    (hb : ∀ w, B w = ENNReal.ofReal (g w * conditionalTest state (d w) P)) :
    ∀ᵐ p ∂placementLaw (fun i => (1 - u) * s.rate i),
      s.restore u A p.word = s.restore u B p.word := by
  have h₁ := hA.restore s u
  have h₂ := hB.restore s u
  have := isProbabilityMeasure_placementLaw (fun i => mul_nonneg (sub_pos.mpr hu').le (hr i))
  refine ae_eq_of_pair_tests (Placement.measurable_iff.mpr h₁.meas)
    (Placement.measurable_iff.mpr h₂.meas) ?_
  intro D hD
  let H (w : List (E × ℝ)) : ℝ := D.indicator 1 (s.restore u A w, s.restore u B w)
  have hH (w) : H w ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hw : (s.restore u A w, s.restore u B w) ∈ D <;> simp [H, hw]
  have hp (w z) (hwz : List.Perm w z) : H w = H z := by
    simp only [H, h₁.perm w z hwz, h₂.perm w z hwz]
  have hm (n : ℕ) (π : Fin n → E) : Measurable fun x : Fin n → ℝ =>
      H (List.ofFn fun i => (π i, x i)) :=
    (measurable_const.indicator hD).comp ((h₁.meas n π).prodMk (h₂.meas n π))
  rw [s.lintegral_mul_restore hu hu' hr hA hp hm, s.lintegral_mul_restore hu hu' hr hB hp hm]
  have he := h P (fun w => H (highWord u w)) (fun _ => hH _)
    (fun _ _ hwz => hp _ _ (highWord_perm u hwz)) (measurable_highWord hm u)
    (fun w z hz => congrArg H (highWord_append_of_le w z hz))
  rw [← hs] at he
  simpa only [ha, hb, mul_assoc, ENNReal.ofReal_mul (hH _).1] using he.symm

end Freshness

namespace Search

omit [Fintype E] in
private theorem Test.measurable_append_placement (hA : Test A) (w : List (E × ℝ)) :
    Measurable fun p : Placement E => A (w ++ p.word) := by
  refine Placement.measurable_iff.mpr fun n π => ?_
  let q := Placement.ofWord w
  have h := measurable_marks_append hA.meas q.2.1 π (measurable_const (a := q.2.2)) measurable_id
  change Measurable fun x : Fin n → ℝ => A (q.word ++ List.ofFn fun i => (π i, x i)) at h
  simpa only [q, Placement.word_ofWord, Placement.word_mk] using h

variable [Fintype V] [DecidableEq V] [DecidableEq E] (s : Search V E)

/-- A null set of completed words remains null conditionally on almost every wait sequence.
In particular, changing a test there does not change its conditional mean. -/
theorem kernel_congr_ae {v : ℝ} (hv : 0 < v) (hr : ∀ i, 0 ≤ s.rate i) (k : ℕ)
    (hA : Test A) (hB : Test B)
    (h : ∀ᵐ p ∂placementLaw (fun i => v * s.rate i), A p.word = B p.word) :
    s.kernel v k A =ᵐ[expSeqLaw v] s.kernel v k B := by
  let D (w) : ℝ≥0∞ := if A w = B w then 0 else 1
  have hD : Test D := by
    refine ⟨fun w z hwz => ?_, fun n π => ?_⟩
    · simp only [D, hA.perm w z hwz, hB.perm w z hwz]
    · exact Measurable.ite (measurableSet_eq_fun (hA.meas n π) (hB.meas n π))
        measurable_const measurable_const
  have hz : s.mean v k D (fun _ => 1) = 0 := by
    rw [s.mean_one hv hr k hD, ← lintegral_placementLaw_word]
    exact lintegral_eq_zero_of_ae_eq_zero (h.mono fun _ hp => ite_eq_left hp)
  simp only [mean, one_mul] at hz
  filter_upwards [(lintegral_eq_zero_iff (s.measurable_kernel v k hD.meas)).mp hz] with W hW
  have hm : Measurable fun U : ℕ → ℝ =>
      let p := s.run k W U
      poissonLIntegral (fun i => v * p.2.1 i) (fun w => D (p.1 ++ w)) := by
    have ht := measurable_scanTest s.network s.partition s.chooseNext s.allAtoms s.fuel k s.fuel
      v s.rate (fun _ => 0) s.initial s.done hD.meas
    simpa only [Function.comp_def, Function.uncurry_apply_pair, scanTest, run, scanPrefix,
      id_eq, add_zero] using ht.comp ((measurable_const (a := W)).prodMk measurable_id)
  refine lintegral_congr_ae ?_
  filter_upwards [(lintegral_eq_zero_iff hm).mp hW] with U hU
  let p := s.run k W U
  have hzero : (∫⁻ q, D (p.1 ++ q.word) ∂placementLaw (fun i => v * p.2.1 i)) = 0 :=
    (lintegral_placementLaw_word _ (fun w => D (p.1 ++ w))).trans hU
  rw [← lintegral_placementLaw_word, ← lintegral_placementLaw_word]
  refine lintegral_congr_ae ?_
  filter_upwards [(lintegral_eq_zero_iff (hD.measurable_append_placement p.1)).mp hzero]
    with q hq
  by_contra hn
  exact one_ne_zero ((ite_eq_right hn).symm.trans hq)

end Search

open scoped Classical in
/-- Replace the weighted event by the weighted conditional probability under any statistic
of the waits. No finiteness, measurability or prefix dependence is required of `f`. -/
theorem FreshAt.mean_restore_eq [Fintype V] [DecidableEq V] [DecidableEq E]
    {state : ClockState V E} {d : List (E × ℝ) → Exposure E} {u : ℝ}
    {g : List (E × ℝ) → ℝ} (h : FreshAt state d u g) (s : Search V E)
    (hs : s.rate = state.rate) (hr : ∀ i, 0 ≤ s.rate i) (hu : 0 ≤ u) (hu' : u < 1)
    (P : (E → Bool) → Prop) (hA : Search.Test A) (hB : Search.Test B)
    (ha : ∀ w, A w = ENNReal.ofReal (g w * (if P (wordOccupied w) then 1 else 0)))
    (hb : ∀ w, B w = ENNReal.ofReal (g w * conditionalTest state (d w) P))
    (k : ℕ) (f : (ℕ → ℝ) → ℝ≥0∞) :
    s.mean (1 - u) k (s.restore u A) f = s.mean (1 - u) k (s.restore u B) f := by
  have hEq := s.kernel_congr_ae (sub_pos.mpr hu') hr k (hA.restore s u) (hB.restore s u)
    (h.restore_ae_eq s hs hr hu hu' P hA hB ha hb)
  exact lintegral_congr_ae (hEq.mono fun W hW => congrArg (f W * ·) hW)

end Percolation.Influence.Clock
