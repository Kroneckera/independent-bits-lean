/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.QuadValidity.ConverseRounding

/-!
# The size of the display residuals

The size of a list of terms is the sum of the absolute values of its coefficients (`termSize`).
Every display residual of a quadratic system `S` has size at most `2⁵⁸ (K + 1)`, where `K` is the
sum of the absolute values of all coefficients of `S` (`termSize_le_of_mem_dispRes`): the residuals
that do not depend on `S` have size at most `2⁵⁸`, by the bound `2⁴²` for the coefficients of the
comparison law (`combCoeffMass_le`), and the residual of an equation has the size of the equation.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset

/-- The sum of the absolute values of the coefficients of a list of terms. -/
noncomputable def termSize (r : List Term) : ℝ :=
  (r.map fun t => |(t.2.2 : ℝ)|).sum

@[simp]
theorem termSize_nil : termSize [] = 0 := rfl

@[simp]
theorem termSize_cons (t : Term) (r : List Term) :
    termSize (t :: r) = |(t.2.2 : ℝ)| + termSize r := by
  simp [termSize]

@[simp]
theorem termSize_append (r r' : List Term) :
    termSize (r ++ r') = termSize r + termSize r' := by
  simp [termSize]

@[simp]
theorem termSize_negR (r : List Term) : termSize (negR r) = termSize r := by
  simp [termSize, negR, Function.comp_def]

@[simp]
theorem termSize_smulR (c : ℤ) (r : List Term) :
    termSize (smulR c r) = |(c : ℝ)| * termSize r := by
  simp [termSize, smulR, Function.comp_def, abs_mul, List.sum_map_mul_left]

/-- Every list of terms in `L` has size at most `C`. -/
private def SizeLE (C : ℝ) (L : List (List Term)) : Prop := ∀ r ∈ L, termSize r ≤ C

private theorem SizeLE.mono {C C' : ℝ} {L : List (List Term)} (h : SizeLE C L) (hC : C ≤ C') :
    SizeLE C' L := fun r hr => (h r hr).trans hC

private theorem SizeLE.append {C : ℝ} {L L' : List (List Term)} (h : SizeLE C L)
    (h' : SizeLE C L') : SizeLE C (L ++ L') :=
  fun r hr => (List.mem_append.1 hr).elim (h r) (h' r)

private theorem SizeLE.flatMap {C : ℝ} {α : Type*} {l : List α} {f : α → List (List Term)}
    (h : ∀ a ∈ l, SizeLE C (f a)) : SizeLE C (l.flatMap f) := fun r hr => by
  obtain ⟨a, ha, hr⟩ := List.mem_flatMap.1 hr
  exact h a ha r hr

/-- The residuals of a gate with inputs of size at most `9`. -/
private theorem sizeLE_gateRes (γ : ℕ) {a b : List Term} {β : ℤ} (ha : termSize a ≤ 9)
    (hb : termSize b ≤ 9) (hβ : |(β : ℝ)| ≤ 9) : SizeLE 18 (gateRes γ a b β) := by
  simp only [SizeLE, gateRes, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, termSize_cons, termSize_negR, termSize_nil]
  norm_num
  exact ⟨by linarith, by linarith, by linarith⟩

@[simp]
private theorem termSize_chainR (k : ℕ) : termSize (chainR k) = 1 := by
  cases k <;> simp [chainR, xR, outR]

/-- The comparison residuals. -/
private theorem sizeLE_cmpRes : SizeLE (2 ^ 58) cmpRes := by
  refine SizeLE.flatMap fun i _ => List.forall_mem_map.2 fun y _ => ?_
  have hr (n : ℕ) (f : ℕ → ℝ) : ((List.range n).map f).sum = ∑ b ∈ range n, f b := by
    rw [Finset.sum, range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]
  have hsum : termSize ((List.range 6).flatMap fun a => (List.range 10).map fun j =>
      (tabDisp i, monoEv a j, -(combCoeff y a j * 8 ^ (5 - a)))) ≤ 2 ^ 42 * 8 ^ 5 := by
    have hflat : termSize ((List.range 6).flatMap fun a => (List.range 10).map fun j =>
        (tabDisp i, monoEv a j, -(combCoeff y a j * 8 ^ (5 - a)))) =
        ∑ a ∈ range 6, ∑ j ∈ range 10, |(combCoeff y a j : ℝ)| * 8 ^ (5 - a) := by
      simp only [termSize, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map,
        Function.comp_def, hr]
      refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
      push_cast
      rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 ^ (5 - a))]
    rw [hflat]
    calc ∑ a ∈ range 6, ∑ j ∈ range 10, |(combCoeff y a j : ℝ)| * 8 ^ (5 - a)
        ≤ ∑ a ∈ range 6, ∑ j ∈ range 10, |(combCoeff y a j : ℝ)| * 8 ^ 5 := by
          gcongr
          · norm_num
          · exact Nat.sub_le _ _
      _ = (∑ a ∈ range 6, ∑ j ∈ range 10, |(combCoeff y a j : ℝ)|) * 8 ^ 5 := by
          simp only [sum_mul]
      _ ≤ 2 ^ 42 * 8 ^ 5 := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ combCoeffMass_le) (by norm_num)
          exact single_le_sum (f := fun y => ∑ a ∈ range 6, ∑ j ∈ range 10,
            |(combCoeff y a j : ℝ)|) (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
              abs_nonneg _) (mem_univ y)
  rw [termSize_cons]
  push_cast
  rw [abs_of_nonneg (by norm_num)]
  linarith

/-- The residuals that do not depend on the system. -/
private theorem sizeLE_fixedRes : SizeLE (2 ^ 58) fixedRes := by
  have h18 : (18 : ℝ) ≤ 2 ^ 58 := by norm_num
  have h3 : (3 : ℝ) ≤ 2 ^ 58 := by norm_num
  rw [fixedRes]
  refine SizeLE.append (SizeLE.append (SizeLE.append (SizeLE.append (SizeLE.append
    (SizeLE.append (SizeLE.mono ?_ h3) (SizeLE.mono ?_ h18)) (SizeLE.mono ?_ h18))
    (SizeLE.mono ?_ h18)) (SizeLE.mono ?_ h18)) (SizeLE.mono ?_ h3)) sizeLE_cmpRes
  · simp only [SizeLE, regRes, List.forall_mem_append, List.forall_mem_flatMap,
      List.forall_mem_map, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, termSize_cons, termSize_nil]
    norm_num
  · exact SizeLE.flatMap fun k _ => sizeLE_gateRes _ (by simp) (by simp) (by norm_num)
  · exact SizeLE.flatMap fun p _ => sizeLE_gateRes _ (by simp [scaleR, outR])
      (by simp [scaleR, outR]) (by norm_num)
  · exact SizeLE.append (sizeLE_gateRes _ (by simp [xR]) (by simp [outR]) (by norm_num))
      (by simp [SizeLE, outR])
  · exact SizeLE.flatMap fun i _ => SizeLE.append (sizeLE_gateRes _ (by simp [aR])
      (by simp [vR, xR]; norm_num) (by norm_num)) (by simp [SizeLE, outR, xR]; norm_num)
  · refine SizeLE.flatMap fun i _ => ?_
    simp only [SizeLE, tabResOf, scaleR, outR, List.forall_mem_append, List.forall_mem_flatMap,
      List.forall_mem_map, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, termSize_cons, termSize_negR, termSize_nil]
    norm_num

/-- **The size of the display residuals** of a system: at most `2⁵⁸ (K + 1)`, with `K` the sum of
the absolute values of its coefficients. -/
theorem termSize_le_of_mem_dispRes {S : QuadSystem} {r : List Term} (hr : r ∈ dispRes S) :
    termSize r ≤ 2 ^ 58 * (S.coeffSize + 1) := by
  have hK : (0 : ℝ) ≤ S.coeffSize := Nat.cast_nonneg _
  refine SizeLE.append (SizeLE.append (sizeLE_fixedRes.mono (by linarith)) ?_) ?_ r hr
  · refine SizeLE.flatMap fun o _ => (sizeLE_gateRes _ (by simp [vR]) (by simp [vR])
      (by norm_num)).mono (by linarith)
  · refine List.forall_mem_map.2 fun p hp => ?_
    rw [List.mem_range] at hp
    have h : termSize (eqResOf S p) = S[p].coeffSum + |(S[p].2.2 : ℝ)| := by
      simp only [eqResOf, List.getD_eq_getElem _ _ hp, termSize_append, QuadEq.coeffSum]
      simp only [termSize, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
        List.sum_singleton]
      rw [List.map_range_getD S[p].1 (0, 0, 0) fun t => |(t.1 : ℝ)|]
    rw [h]
    have := coeffSum_le_coeffBound (List.getElem_mem hp)
    rw [coeffBound_eq] at this
    linarith

end PosetLaws.Undecidability
