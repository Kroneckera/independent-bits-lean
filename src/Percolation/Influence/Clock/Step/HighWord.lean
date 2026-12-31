/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Promotion

/-!
# Recovering the high word

Keep the marks strictly above the cutoff and rescale them to the unit interval. Splitting the
Poisson law then expresses integration against a test of this subword by first restoring the
low marks, with the high word fixed. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {V E : Type*} {u : ℝ}

/-- The subword strictly above `u`, in the coordinates used by the slowed scan. -/
noncomputable def highWord (u : ℝ) (w : List (E × ℝ)) : List (E × ℝ) :=
  (w.filter fun p => decide (u < p.2)).map fun p => (p.1, (p.2 - u) / (1 - u))

/-- The empty word has no high marks. -/
@[simp] theorem highWord_nil (u : ℝ) : highWord (E := E) u [] = [] := rfl

/-- Permuting the input only permutes the high word. -/
theorem highWord_perm (u : ℝ) {w z : List (E × ℝ)} (h : w.Perm z) :
    (highWord u w).Perm (highWord u z) := (h.filter _).map _

/-- Marks at the cutoff are hidden, just like marks below it. -/
theorem highWord_append_of_le (w z : List (E × ℝ)) (hz : ∀ p ∈ z, p.2 ≤ u) :
    highWord u (w ++ z) = highWord u w := by
  have h : (z.filter fun p => decide (u < p.2)) = [] :=
    List.filter_eq_nil_iff.mpr fun p hp => mt decide_eq_true_eq.mp (hz p hp).not_gt
  rw [highWord, List.filter_append, h, List.append_nil, highWord]

/-- Extracting the high word undoes promotion on positive marks. -/
theorem highWord_map_promote (hu : u < 1) (w : List (E × ℝ)) (hw : ∀ p ∈ w, 0 < p.2) :
    highWord u (w.map fun p => (p.1, u + (1 - u) * p.2)) = w := by
  rw [highWord, List.filter_map, List.filter_eq_self.mpr, List.map_map]
  · refine List.map_id'' (fun p => ?_) w
    simp only [Function.comp_apply, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (sub_pos.mpr hu).ne']
  · exact fun p hp => decide_eq_true (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hu) (hw p hp)))

/-- A measurable functional on each finite mark cube remains measurable after extracting
and rescaling the high word. No symmetry of the functional is needed. -/
theorem measurable_highWord {Y : Type*} [MeasurableSpace Y] {H : List (E × ℝ) → Y}
    (hm : ∀ (n : ℕ) (π : Fin n → E),
      Measurable fun x : Fin n → ℝ => H (List.ofFn fun i => (π i, x i)))
    (u : ℝ) (n : ℕ) (π : Fin n → E) :
    Measurable fun x : Fin n → ℝ => H (highWord u (List.ofFn fun i => (π i, x i))) := by
  let mask (x : Fin n → ℝ) (i : Fin n) := decide (u < x i)
  have hmask : Measurable mask := Measurable.of_eval fun i => by
    apply measurable_to_bool
    simp only [Set.preimage, Set.mem_singleton_iff, mask, decide_eq_true_eq]
    exact measurableSet_lt measurable_const (measurable_pi_apply i)
  let eval (p : (Fin n → ℝ) × (Fin n → Bool)) :=
    H (((List.finRange n).filter p.2).map fun i => (π i, (p.1 i - u) / (1 - u)))
  have heval : Measurable eval := by
    refine measurable_from_prod_countable_left fun b => ?_
    let l := (List.finRange n).filter b
    change Measurable fun x : Fin n → ℝ => H (l.map fun i => (π i, (x i - u) / (1 - u)))
    rw [← List.ofFn_get l]
    simp only [List.map_ofFn, Function.comp_def]
    exact (hm l.length (fun i => π (l.get i))).comp (show Measurable
      (fun x : Fin n → ℝ => fun i : Fin l.length => (x (l.get i) - u) / (1 - u)) by fun_prop)
  simp only [highWord, List.ofFn_eq_map, List.filter_map, List.map_map]
  exact heval.comp (measurable_id.prodMk hmask)

namespace Search

variable [Fintype E] (s : Search V E)

/-- A weight on the high subword can be evaluated before inserting the low word.
The full-word test can be unbounded. -/
theorem lintegral_mul_restore (hu : 0 ≤ u) (hu' : u < 1) (hr : ∀ i, 0 ≤ s.rate i)
    {F : List (E × ℝ) → ℝ≥0∞} (hF : Test F) {H : List (E × ℝ) → ℝ}
    (hp : ∀ w z, List.Perm w z → H w = H z)
    (hm : ∀ (n : ℕ) (π : Fin n → E),
      Measurable fun x : Fin n → ℝ => H (List.ofFn fun i => (π i, x i))) :
    (∫⁻ p, ENNReal.ofReal (H p.word) * s.restore u F p.word
      ∂placementLaw (fun i => (1 - u) * s.rate i)) =
      poissonLIntegral s.rate fun w => ENNReal.ofReal (H (highWord u w)) * F w := by
  have ht : Test (fun w => ENNReal.ofReal (H (highWord u w)) * F w) :=
    ⟨fun w z h => by rw [hp _ _ (highWord_perm u h), hF.perm w z h],
      fun n π => (measurable_highWord hm u n π).ennreal_ofReal.mul (hF.meas n π)⟩
  rw [poissonLIntegral_split_marks (t := fun _ => u) hr (fun _ => hu) (fun _ => hu'.le)
    ht.perm ht.meas, ← lintegral_placementLaw_word]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_placementLaw_word (fun i => mul_nonneg (sub_pos.mpr hu').le (hr i))]
    with p hp'
  rw [restore, ← poissonLIntegral_const_mul _ ENNReal.ofReal_ne_top]
  rw [← lintegral_placementLaw_word, ← lintegral_placementLaw_word]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_placementLaw_word (fun i => mul_nonneg hu (hr i))] with q hq
  have hlo : ∀ a ∈ q.word.map (fun x => (x.1, u * x.2)), a.2 ≤ u := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact mul_le_of_le_one_right hu (hq x hx).1.2.le
  rw [highWord_append_of_le _ _ hlo, highWord_map_promote hu' _ (fun x hx => (hp' x hx).1.1)]

end Search
end Percolation.Influence.Clock
