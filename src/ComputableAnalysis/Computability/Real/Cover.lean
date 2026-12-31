/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Real.Open
public import ComputableAnalysis.Computability.Rat.Arith
public import ComputableAnalysis.Order.Interval.Set.IccCover

/-!
# Deciding covers of rational intervals

A rational closed interval `[a, b]` lies in a finite union of rational open intervals iff `a` is
covered and so is every right end of a listed interval that lies in `[a, b]`
(`Set.Icc_subset_biUnion_Ioo_iff`). Written in rational arithmetic, this criterion makes the
inclusion primitive recursive in the interval and the list.

## Main statements

* `Icc_subset_biUnion_ratIoo_iff`: the criterion in rational arithmetic.
* `primrecPred_Icc_subset_biUnion_ratIoo`: the inclusion is primitive recursive.
-/

@[expose] public section

open Set

/-- The cover criterion for rational data, in rational arithmetic. -/
theorem Icc_subset_biUnion_ratIoo_iff {a b : ℚ} (hab : a ≤ b) {L : List (ℚ × ℚ)} :
    Icc (a : ℝ) b ⊆ ⋃ I ∈ L, ratIoo I ↔
      (∃ I ∈ L, I.1 < a ∧ a < I.2) ∧
        ∀ I ∈ L, a ≤ I.2 → I.2 ≤ b → ∃ I' ∈ L, I'.1 < I.2 ∧ I.2 < I'.2 := by
  have hU : (⋃ I ∈ L.map (fun I : ℚ × ℚ => ((I.1 : ℝ), (I.2 : ℝ))), Ioo I.1 I.2) =
      ⋃ I ∈ L, ratIoo I := by
    ext x
    simp [ratIoo]
  have key := Set.Icc_subset_biUnion_Ioo_iff (α := ℝ) (a := (a : ℝ)) (b := (b : ℝ))
    (L := L.map fun I : ℚ × ℚ => ((I.1 : ℝ), (I.2 : ℝ))) (Rat.cast_le.2 hab)
  rw [hU] at key
  rw [key]
  simp only [List.forall_mem_map, mem_iUnion₂, exists_prop, mem_ratIoo, Set.mem_Icc,
    Rat.cast_lt, Rat.cast_le, and_imp]

/-- Inclusion of a rational closed interval in a finite union of rational open intervals is
primitive recursive. -/
theorem primrecPred_Icc_subset_biUnion_ratIoo :
    PrimrecPred fun x : (ℚ × ℚ) × List (ℚ × ℚ) => Icc (x.1.1 : ℝ) x.1.2 ⊆ ⋃ I ∈ x.2, ratIoo I := by
  -- `∃ I ∈ L, I.1 < t ∧ t < I.2`, with the parameter `t` after the list
  have h3 : PrimrecPred fun p : (ℚ × ℚ) × ℚ => p.1.1 < p.2 ∧ p.2 < p.1.2 :=
    PrimrecPred.and (Primrec.rat_lt.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.rat_lt.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
  have hEx0 : PrimrecRel fun (L : List (ℚ × ℚ)) (t : ℚ) => ∃ I ∈ L, I.1 < t ∧ t < I.2 :=
    PrimrecRel.exists_mem_list (R := fun (I : ℚ × ℚ) (t : ℚ) => I.1 < t ∧ t < I.2) h3
  -- `∃ I ∈ L, I.1 < a ∧ a < I.2` on `x = ((a, b), L)`
  have hA : PrimrecPred fun x : (ℚ × ℚ) × List (ℚ × ℚ) => ∃ I ∈ x.2, I.1 < x.1.1 ∧ x.1.1 < I.2 :=
    hEx0.comp Primrec.snd (Primrec.fst.comp Primrec.fst)
  -- `∃ I' ∈ L, I'.1 < I.2 ∧ I.2 < I'.2` on `p = (I, x)`
  have hE : PrimrecPred fun p : (ℚ × ℚ) × ((ℚ × ℚ) × List (ℚ × ℚ)) =>
      ∃ I' ∈ p.2.2, I'.1 < p.1.2 ∧ p.1.2 < I'.2 :=
    hEx0.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
  -- the implication `a ≤ I.2 → I.2 ≤ b → ∃ I' ∈ L, ...` on `p = (I, x)`
  have hImp : PrimrecPred fun p : (ℚ × ℚ) × ((ℚ × ℚ) × List (ℚ × ℚ)) =>
      (p.2.1.1 ≤ p.1.2 → p.1.2 ≤ p.2.1.2 → ∃ I' ∈ p.2.2, I'.1 < p.1.2 ∧ p.1.2 < I'.2) := by
    have n1 : PrimrecPred fun p : (ℚ × ℚ) × ((ℚ × ℚ) × List (ℚ × ℚ)) => p.2.1.1 ≤ p.1.2 :=
      Primrec.rat_le.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst)
    have n2 : PrimrecPred fun p : (ℚ × ℚ) × ((ℚ × ℚ) × List (ℚ × ℚ)) => p.1.2 ≤ p.2.1.2 :=
      Primrec.rat_le.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    exact ((n1.not).or ((n2.not).or hE)).of_eq fun _ => by simp only [imp_iff_not_or]
  have hB : PrimrecPred fun x : (ℚ × ℚ) × List (ℚ × ℚ) => ∀ I ∈ x.2,
      (x.1.1 ≤ I.2 → I.2 ≤ x.1.2 → ∃ I' ∈ x.2, I'.1 < I.2 ∧ I.2 < I'.2) :=
    (PrimrecRel.forall_mem_list
      (R := fun (I : ℚ × ℚ) (x : (ℚ × ℚ) × List (ℚ × ℚ)) =>
        (x.1.1 ≤ I.2 → I.2 ≤ x.1.2 → ∃ I' ∈ x.2, I'.1 < I.2 ∧ I.2 < I'.2)) hImp).comp
      Primrec.snd Primrec.id
  have hbad : PrimrecPred fun x : (ℚ × ℚ) × List (ℚ × ℚ) => x.1.2 < x.1.1 :=
    Primrec.rat_lt.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst)
  refine (hbad.or (hA.and hB)).of_eq fun x => ?_
  obtain ⟨⟨a, b⟩, L⟩ := x
  dsimp only
  rcases lt_or_ge b a with h | h
  · rw [Set.Icc_eq_empty_of_lt (α := ℝ) (Rat.cast_lt.2 h)]
    exact iff_of_true (Or.inl h) (empty_subset _)
  · rw [Icc_subset_biUnion_ratIoo_iff h]
    exact ⟨fun hc => hc.elim (fun h' => absurd h' (not_lt.2 h)) id, Or.inr⟩
