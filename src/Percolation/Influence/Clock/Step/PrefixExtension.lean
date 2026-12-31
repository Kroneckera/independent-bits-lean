/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Endpoint

/-!
# Extending a completed scan

A test of the first `k` waits has the same joint mean with a test of the completed word
whether the scan stops after `k` arrivals or continues to a larger budget. On a miss the
scan retries with a shorter wait, but the test still reads the original wait.

See `GUIDE.md` §11.6.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.Clock.Search

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (s : Search V E) {F : List (E × ℝ) → ℝ≥0∞}

/-- Measurability of the conditional mean in the wait sequence. Symmetry is not needed. -/
theorem measurable_kernel (v : ℝ) (k : ℕ)
    (hm : ∀ (n : ℕ) (π : Fin n → E),
      Measurable fun u : Fin n → ℝ => F (List.ofFn fun i => (π i, u i))) :
    Measurable (s.kernel v k F) := by
  have h := measurable_scanTest s.network s.partition s.chooseNext s.allAtoms s.fuel k s.fuel
    v s.rate (fun _ => 0) s.initial s.done hm
  unfold kernel run scanPrefix
  simpa only [scanTest, Function.uncurry_apply_pair, add_zero] using
    h.lintegral_prod_right' (ν := unitSeqLaw)

/-- A uniform bound on the completion test also bounds its conditional mean almost surely. -/
theorem kernel_le_ae {v : ℝ} (hv : 0 < v) (hr : ∀ i, 0 ≤ s.rate i) (k : ℕ)
    {C : ℝ≥0∞} (hF : ∀ w, F w ≤ C) :
    ∀ᵐ W ∂expSeqLaw v, s.kernel v k F W ≤ C := by
  filter_upwards [ae_expSeqLaw_pos hv] with W hW
  refine (lintegral_mono (g := fun _ => C) fun M => ?_).trans_eq (by simp)
  have hq (i : E) : 0 ≤ v * (s.run k W M).2.1 i :=
    mul_nonneg hv.le (scanPrefix_r_rem_bounds s.network s.partition s.chooseNext s.allAtoms
      s.fuel k s.rate s.initial s.done W M hr (fun j => (hW j).le) i).1
  exact (poissonLIntegral_mono fun w => hF ((s.run k W M).1 ++ w)).trans_eq
    (poissonLIntegral_const hq C)

section Extension

variable (G : Network V E) (π : Setoid V) (ch : Finset V → Finset E → Option E)
  (allAtoms : Bool) (N : ℕ) {v : ℝ} {r x : E → ℝ}

private theorem weighted_scanTest_const (hv : 0 < v) (hr : ∀ e, 0 ≤ r e) (hx : ∀ e, 0 ≤ x e)
    (S : Finset V) (D : Finset E) (hF : Test F) (k : ℕ) (c : ℝ≥0∞) :
    (∫⁻ W, ∫⁻ M, c * scanTest G π ch allAtoms N k N v r x S D F W M
      ∂unitSeqLaw ∂expSeqLaw v) = c * poissonLIntegral (fun e => v * (r e + x e)) F := by
  have hm := measurable_scanTest G π ch allAtoms N k N v r x S D hF.meas
  rw [scanTest_law G π ch allAtoms N hv k N hr hx S D hF.perm hF.meas]
  refine Eq.trans ?_ (lintegral_const_mul c (hm.lintegral_prod_right' (ν := unitSeqLaw)))
  exact lintegral_congr fun _ => lintegral_const_mul c hm.of_uncurry_left

-- Keep the head given to the statistic fixed throughout the retry induction. The scan's
-- head `a` may then decrease without changing the function of the remaining waits.
private theorem weighted_scanTest_eq_of_le (hv : 0 < v) {k K : ℕ} (hk : k ≤ K)
    (hr : ∀ e, 0 ≤ r e) (hx : ∀ e, 0 ≤ x e) (S : Finset V) (D : Finset E) (hF : Test F)
    {f : (ℕ → ℝ) → ℝ≥0∞} (hf : Measurable f)
    (hdep : ∀ A B : ℕ → ℝ, (∀ i < k, A i = B i) → f A = f B) :
    (∫⁻ W, ∫⁻ M, f W * scanTest G π ch allAtoms N k N v r x S D F W M
      ∂unitSeqLaw ∂expSeqLaw v) =
      ∫⁻ W, ∫⁻ M, f W * scanTest G π ch allAtoms N K N v r x S D F W M
        ∂unitSeqLaw ∂expSeqLaw v := by
  induction k generalizing K r x S D F f with
  | zero =>
    have hc : f = fun _ => f 0 := funext fun W => hdep W 0 fun i hi => (Nat.not_lt_zero i hi).elim
    rw [hc, weighted_scanTest_const G π ch allAtoms N hv hr hx S D hF,
      weighted_scanTest_const G π ch allAtoms N hv hr hx S D hF]
  | succ k ih =>
    obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hk))
    have hm (j : ℕ) : Measurable (Function.uncurry fun W M =>
        f W * scanTest G π ch allAtoms N j N v r x S D F W M) :=
      (hf.comp measurable_fst).mul (measurable_scanTest G π ch allAtoms N j N v r x S D hF.meas)
    rw [lintegral_heads hv (hm (k + 1)), lintegral_heads hv (hm (K + 1))]
    refine lintegral_congr fun w => lintegral_congr fun m => ?_
    let g := fun W => f (consSeq w W)
    have hg : Measurable g :=
      hf.comp (measurable_consSeq.comp (measurable_const.prodMk measurable_id))
    have hdep' : ∀ A B : ℕ → ℝ, (∀ i < k, A i = B i) → g A = g B := by
      intro A B h
      refine hdep _ _ ?_
      rintro (_ | i) hi
      · simp only [consSeq_zero]
      · simpa only [consSeq_succ] using h i (Nat.lt_of_succ_lt_succ hi)
    have go (n : ℕ) (q : E → ℝ) (d : Finset E) (a : ℝ) (hq : ∀ e, 0 ≤ q e) :
        (∫⁻ W, ∫⁻ M, g W * scanTest G π ch allAtoms N (k + 1) n v q x S d F
          (consSeq a W) (consSeq (m 0) M) ∂unitSeqLaw ∂expSeqLaw v) =
        ∫⁻ W, ∫⁻ M, g W * scanTest G π ch allAtoms N (K + 1) n v q x S d F
          (consSeq a W) (consSeq (m 0) M) ∂unitSeqLaw ∂expSeqLaw v := by
      induction n generalizing q d a with
      | zero => rfl
      | succ n retry =>
        cases hd : ch S d with
        | none => simp only [scanTest, scanPrefixWithFuel_step, hd]
        | some e =>
          by_cases hit : a < q e
          · let b := if allAtoms then q e - a else 0
            let y := fun i => (if allAtoms then 0 else if i = e then q e - a else 0) + x i
            have hsub := sub_nonneg.mpr hit.le
            have hb : ∀ i, 0 ≤ Function.update q e b i := by
              intro i
              rw [Function.update_apply]
              unfold b
              split_ifs <;> first | exact hq _ | exact le_rfl | exact hsub
            have hy : ∀ i, 0 ≤ y i := by
              intro i
              refine add_nonneg ?_ (hx i)
              split_ifs <;> first | exact le_rfl | exact hsub
            have ht : Test (fun l => F ((e, m 0) :: l)) :=
              ⟨fun _ _ h => hF.perm _ _ (h.cons _), measurable_marks_cons hF.meas e (m 0)⟩
            have h := ih (Nat.le_of_succ_le_succ hk) hb hy (scanExpand G π S e)
              (if allAtoms then d else insert e d) ht hg hdep'
            simpa only [scanTest, scanPrefixWithFuel_step, hd, consSeq_zero, hit, ↓reduceIte,
              consSeq_succ, b, y, List.cons_append, add_assoc] using h
          · have he (W : ℕ → ℝ) : Function.update (consSeq a W) 0 (a - q e) =
                consSeq (a - q e) W := by
              funext i
              cases i <;> simp
            have hq' : ∀ i, 0 ≤ Function.update q e 0 i := by
              intro i
              rw [Function.update_apply]
              split <;> [exact le_rfl; exact hq _]
            simpa only [scanTest, scanPrefixWithFuel_step, hd, consSeq_zero, hit, ↓reduceIte, he]
              using retry _ (insert e d) (a - q e) hq'
    exact go N r D w hr

end Extension

private theorem mean_eq_weighted_scanTest (v : ℝ) (k : ℕ) (hF : Test F)
    (f : (ℕ → ℝ) → ℝ≥0∞) :
    s.mean v k F f = ∫⁻ W, ∫⁻ M, f W * scanTest s.network s.partition s.chooseNext s.allAtoms
      s.fuel k s.fuel v s.rate (fun _ => 0) s.initial s.done F W M ∂unitSeqLaw ∂expSeqLaw v := by
  have hm := measurable_scanTest s.network s.partition s.chooseNext s.allAtoms s.fuel k s.fuel
    v s.rate (fun _ => 0) s.initial s.done hF.meas
  refine lintegral_congr fun W => ?_
  rw [lintegral_const_mul (f W) hm.of_uncurry_left]
  simp only [kernel, run, scanPrefix, scanTest, add_zero]

/-- Extending the scan budget preserves the joint mean of any completion test and any
measurable statistic of the original prefix of waits. Neither test need be bounded. -/
theorem mean_eq_of_le {v : ℝ} (hv : 0 < v) (hr : ∀ i, 0 ≤ s.rate i) {k K : ℕ} (hk : k ≤ K)
    (hF : Test F) {f : (ℕ → ℝ) → ℝ≥0∞} (hf : Measurable f)
    (hdep : ∀ A B : ℕ → ℝ, (∀ i < k, A i = B i) → f A = f B) :
    s.mean v k F f = s.mean v K F f := by
  rw [s.mean_eq_weighted_scanTest v k hF, s.mean_eq_weighted_scanTest v K hF]
  exact weighted_scanTest_eq_of_le s.network s.partition s.chooseNext s.allAtoms s.fuel hv hk
    hr (fun _ => le_rfl) s.initial s.done hF hf hdep

end Percolation.Influence.Clock.Search
