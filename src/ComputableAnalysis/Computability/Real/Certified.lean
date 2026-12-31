/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Order.Compact
public import ComputableAnalysis.Computability.Real.Cover
public import ComputableAnalysis.Computability.Primrec.List

/-!
# Certified intervals

Let `c` be a name of `O ⊆ [0, 1]`, listing the rational open intervals `Iₙ` (the decoding of
`c.eval n`, when it halts). A *certified interval* for `c` is a rational closed interval
`J = [a, b] ⊆ [0, 1]` together with a finite list `F` of indices, at each of which `c` halts,
such that `J ⊆ ⋃_{n ∈ F} Iₙ`. The list `F` certifies that `J ⊆ O`, and certified intervals are
what an algorithm computing a function on `O` is given.

This is the cover representation of compact subsets of `O` (a compact set together with a finite
subcover witness), specialised to rational closed intervals.

## Main definitions

* `IsCertifiedInterval c J F`: `(J, F)` is a certified interval for the name `c`.

## Main statements

* `IsCertifiedInterval.subset`: a certified interval lies in the set named.
* `IsCertifiedInterval.mono`, `IsCertifiedInterval.singleton`: closed subintervals, and intervals
  inside one listed interval, are certified.
* `IsUnitOpenName.exists_isCertifiedInterval_iff`: a rational closed subinterval of `[0, 1]` has
  a certificate iff it lies in the set named (compactness).
* `IsUnitOpenName.exists_isCertifiedInterval_mem_nhdsWithin`: every point of the set is interior,
  relative to `[0, 1]`, to a certified interval.
* `rePred_isCertifiedInterval`, `rePred_exists_isCertifiedInterval`: certified intervals, and the
  rational intervals that have a certificate, are computably enumerable, uniformly in the code.

## References

* K. Weihrauch, *Computable Analysis*, Springer, 2000 (representations of compact sets by finite
  covers).
-/

@[expose] public section

open Set Filter Topology

/-- `(J, F)` is a certified interval for the code `c`: `J = [J.1, J.2]` is a rational closed
interval with `0 ≤ J.1 ≤ J.2 ≤ 1`, the code `c` halts at every index `n ∈ F`, and `J` is covered
by the open intervals `c` lists at the indices in `F`. -/
def IsCertifiedInterval (c : Nat.Partrec.Code) (J : ℚ × ℚ) (F : List ℕ) : Prop :=
  0 ≤ J.1 ∧ J.1 ≤ J.2 ∧ J.2 ≤ 1 ∧ (∀ n ∈ F, (c.eval n).Dom) ∧
    Icc (J.1 : ℝ) J.2 ⊆ ⋃ n ∈ F, ⋃ I ∈ c.evalDecode (β := ℚ × ℚ) n, ratIoo I

open Nat.Partrec (Code)

namespace IsCertifiedInterval

variable {c : Code} {J J' : ℚ × ℚ} {F : List ℕ} {O : Set ℝ}

/-- A certified interval for a name of `O` lies in `O`. -/
theorem subset (hc : IsUnitOpenName c O) (h : IsCertifiedInterval c J F) :
    Icc (J.1 : ℝ) J.2 ⊆ O := by
  intro x hx
  obtain ⟨h₀, -, h₁, -, hsub⟩ := h
  obtain ⟨n, -, hn⟩ := mem_iUnion₂.1 (hsub hx)
  obtain ⟨I, hI, hxI⟩ := mem_iUnion₂.1 hn
  have h₀' : (0 : ℝ) ≤ (J.1 : ℝ) := by exact_mod_cast h₀
  have h₁' : (J.2 : ℝ) ≤ 1 := by exact_mod_cast h₁
  rw [hc.mem_iff]
  exact ⟨⟨by linarith [(Set.mem_Icc.1 hx).1], by linarith [(Set.mem_Icc.1 hx).2]⟩,
    n, I, hI, hxI⟩

/-- A closed subinterval of a certified interval is certified by the same indices. -/
theorem mono (h : IsCertifiedInterval c J F) (h₁ : J.1 ≤ J'.1) (h₁₂ : J'.1 ≤ J'.2)
    (h₂ : J'.2 ≤ J.2) : IsCertifiedInterval c J' F := by
  obtain ⟨h₀, -, h₁', hF, hsub⟩ := h
  refine ⟨le_trans h₀ h₁, h₁₂, le_trans h₂ h₁', hF, ?_⟩
  exact Set.Subset.trans (Set.Icc_subset_Icc (Rat.cast_le.2 h₁) (Rat.cast_le.2 h₂)) hsub

/-- A rational closed subinterval of `[0, 1]` inside one listed interval is certified by its
index. -/
theorem singleton {n : ℕ} {I : ℚ × ℚ} (hI : I ∈ c.evalDecode n) (h₀ : 0 ≤ J.1)
    (h₁₂ : J.1 ≤ J.2) (h₁ : J.2 ≤ 1) (hJ : Icc (J.1 : ℝ) J.2 ⊆ ratIoo I) :
    IsCertifiedInterval c J [n] := by
  refine ⟨h₀, h₁₂, h₁, ?_, ?_⟩
  · intro m hm
    rw [List.mem_singleton] at hm
    subst hm
    exact Nat.Partrec.Code.dom_of_mem_evalDecode hI
  · intro x hx
    exact mem_iUnion₂.2 ⟨n, List.mem_singleton_self n, mem_iUnion₂.2 ⟨I, hI, hJ hx⟩⟩

end IsCertifiedInterval

/-- The order conditions `0 ≤ J.1 ≤ J.2 ≤ 1` on the rational interval `J` are primitive
recursive. -/
private theorem primrecPred_certified_order :
    PrimrecPred fun x : Code × (ℚ × ℚ) × List ℕ =>
      0 ≤ x.2.1.1 ∧ x.2.1.1 ≤ x.2.1.2 ∧ x.2.1.2 ≤ 1 := by
  have hJ1 : Primrec fun x : Code × (ℚ × ℚ) × List ℕ => x.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hJ2 : Primrec fun x : Code × (ℚ × ℚ) × List ℕ => x.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  exact PrimrecPred.and (Primrec.rat_le.comp (Primrec.const 0) hJ1)
    (PrimrecPred.and (Primrec.rat_le.comp hJ1 hJ2) (Primrec.rat_le.comp hJ2 (Primrec.const 1)))

/-- The domain condition `∀ n ∈ F, (c.eval n).Dom` is computably enumerable. -/
private theorem rePred_forall_mem_dom_eval :
    REPred fun x : Code × (ℚ × ℚ) × List ℕ => ∀ n ∈ x.2.2, (x.1.eval n).Dom := by
  have hp : Partrec fun z : (Code × (ℚ × ℚ) × List ℕ) × ℕ => z.1.1.eval z.2 :=
    Nat.Partrec.Code.eval_part.comp (Computable.fst.comp Computable.fst) Computable.snd
  exact REPred.forall_mem_list (L := fun x : Code × (ℚ × ℚ) × List ℕ => x.2.2)
    (Computable.snd.comp Computable.snd)
    (p := fun (x : Code × (ℚ × ℚ) × List ℕ) (n : ℕ) => (x.1.eval n).Dom)
    (Partrec.dom_re hp)

/-- For a code `c` and a list `F`, the statement `∃ n ∈ F, I ∈ c.evalDecode n` is
computably enumerable, uniformly in the code, the list and the interval `I`. -/
private theorem rePred_exists_mem_list_evalDecode :
    REPred fun y : (Code × List ℕ) × (ℚ × ℚ) =>
      ∃ n ∈ y.1.2, y.2 ∈ y.1.1.evalDecode (β := ℚ × ℚ) n := by
  have hc : Computable fun z : ((Code × List ℕ) × (ℚ × ℚ)) × ℕ => z.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hn : Computable fun z : ((Code × List ℕ) × (ℚ × ℚ)) × ℕ => z.2 := Computable.snd
  have hI : Computable fun z : ((Code × List ℕ) × (ℚ × ℚ)) × ℕ => z.1.2 :=
    Computable.snd.comp Computable.fst
  have hn' : Primrec fun z : ((Code × List ℕ) × (ℚ × ℚ)) × ℕ => z.2 := Primrec.snd
  have hF : Primrec fun z : ((Code × List ℕ) × (ℚ × ℚ)) × ℕ => z.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hf := hc.pair (hn.pair hI)
  have hA0 := (PrimrecRel.list_mem.comp hn' hF).computablePred.to_re
  have hB0 := (Nat.Partrec.Code.rePred_mem_evalDecode (α := ℕ) (β := ℚ × ℚ)).preimage hf
  have h1 := (REPred.and hA0 hB0).of_eq fun _ => Iff.rfl
  exact (REPred.exists (p := fun (y : (Code × List ℕ) × (ℚ × ℚ)) (n : ℕ) =>
    n ∈ y.1.2 ∧ y.2 ∈ y.1.1.evalDecode (β := ℚ × ℚ) n) h1).of_eq fun _ => Iff.rfl

/-- For a code `c` and a rational interval, the universal statement `∀ I ∈ M, ∃ n ∈ F,
I ∈ c.evalDecode n` together with the cover of `J` by `M` is computably enumerable. -/
private theorem rePred_forall_mem_cover_list :
    REPred fun y : (Code × (ℚ × ℚ) × List ℕ) × List (ℚ × ℚ) =>
      (∀ I ∈ y.2, ∃ n ∈ y.1.2.2, I ∈ y.1.1.evalDecode (β := ℚ × ℚ) n) ∧
        Icc (y.1.2.1.1 : ℝ) y.1.2.1.2 ⊆ ⋃ I ∈ y.2, ratIoo I := by
  have hc : Computable fun z : ((Code × (ℚ × ℚ) × List ℕ) × List (ℚ × ℚ)) × (ℚ × ℚ) =>
      z.1.1.1 := Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hF : Computable fun z : ((Code × (ℚ × ℚ) × List ℕ) × List (ℚ × ℚ)) × (ℚ × ℚ) =>
      z.1.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hI : Computable fun z : ((Code × (ℚ × ℚ) × List ℕ) × List (ℚ × ℚ)) × (ℚ × ℚ) => z.2 :=
    Computable.snd
  have hB := rePred_exists_mem_list_evalDecode.preimage ((hc.pair hF).pair hI)
  have hM : Computable fun y : (Code × (ℚ × ℚ) × List ℕ) × List (ℚ × ℚ) => y.2 := Computable.snd
  have hA := REPred.forall_mem_list hM
    (p := fun (y : (Code × (ℚ × ℚ) × List ℕ) × List (ℚ × ℚ)) (I : ℚ × ℚ) =>
      ∃ n ∈ y.1.2.2, I ∈ y.1.1.evalDecode (β := ℚ × ℚ) n) (hB.of_eq fun _ => Iff.rfl)
  have hJ : Primrec fun y : (Code × (ℚ × ℚ) × List ℕ) × List (ℚ × ℚ) => y.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hL : Primrec fun y : (Code × (ℚ × ℚ) × List ℕ) × List (ℚ × ℚ) => y.2 := Primrec.snd
  have hC := (primrecPred_Icc_subset_biUnion_ratIoo.comp (hJ.pair hL)).computablePred.to_re
  exact (REPred.and hA hC).of_eq fun _ => Iff.rfl

/-- The existence of a finite list `M` of rational intervals, each listed at an index of `F`,
covering `J`, is computably enumerable, uniformly in the code. -/
private theorem rePred_exists_cover_list :
    REPred fun x : Code × (ℚ × ℚ) × List ℕ => ∃ M : List (ℚ × ℚ),
      (∀ I ∈ M, ∃ n ∈ x.2.2, I ∈ x.1.evalDecode (β := ℚ × ℚ) n) ∧
        Icc (x.2.1.1 : ℝ) x.2.1.2 ⊆ ⋃ I ∈ M, ratIoo I :=
  REPred.exists (p := fun (x : Code × (ℚ × ℚ) × List ℕ) (M : List (ℚ × ℚ)) =>
    (∀ I ∈ M, ∃ n ∈ x.2.2, I ∈ x.1.evalDecode (β := ℚ × ℚ) n) ∧
      Icc (x.2.1.1 : ℝ) x.2.1.2 ⊆ ⋃ I ∈ M, ratIoo I) rePred_forall_mem_cover_list

/-- A covering by the indices of `F` is the same as a covering by a finite list of intervals,
each listed at an index of `F`. (Each index lists at most one interval.) -/
private theorem icc_subset_biUnion_evalDecode_iff_list (c : Code) (J : ℚ × ℚ)
    (F : List ℕ) :
    Icc (J.1 : ℝ) J.2 ⊆ ⋃ n ∈ F, ⋃ I ∈ c.evalDecode (β := ℚ × ℚ) n, ratIoo I ↔
      ∃ M : List (ℚ × ℚ), (∀ I ∈ M, ∃ n ∈ F, I ∈ c.evalDecode (β := ℚ × ℚ) n) ∧
        Icc (J.1 : ℝ) J.2 ⊆ ⋃ I ∈ M, ratIoo I := by
  classical
  constructor
  · intro h
    refine ⟨F.filterMap fun n => (c.evalDecode (β := ℚ × ℚ) n).toOption, ?_, ?_⟩
    · intro I hI
      obtain ⟨n, hn, hn'⟩ := List.mem_filterMap.1 hI
      exact ⟨n, hn, Part.toOption_eq_some_iff.1 hn'⟩
    · intro x hx
      obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 (h hx)
      obtain ⟨I, hI, hxI⟩ := mem_iUnion₂.1 hxn
      exact mem_iUnion₂.2 ⟨I, List.mem_filterMap.2 ⟨n, hn, Part.toOption_eq_some_iff.2 hI⟩, hxI⟩
  · rintro ⟨M, hM, hcov⟩ x hx
    obtain ⟨I, hI, hxI⟩ := mem_iUnion₂.1 (hcov hx)
    obtain ⟨n, hn, hnI⟩ := hM I hI
    exact mem_iUnion₂.2 ⟨n, hn, mem_iUnion₂.2 ⟨I, hnI, hxI⟩⟩

/-- Unfolding `IsCertifiedInterval`: the order conditions, the domain condition, and the
cover by a finite list of intervals each listed at an index of `F`. -/
private theorem isCertifiedInterval_iff_list (c : Code) (J : ℚ × ℚ) (F : List ℕ) :
    IsCertifiedInterval c J F ↔ (0 ≤ J.1 ∧ J.1 ≤ J.2 ∧ J.2 ≤ 1) ∧
      ((∀ n ∈ F, (c.eval n).Dom) ∧
        ∃ M : List (ℚ × ℚ), (∀ I ∈ M, ∃ n ∈ F, I ∈ c.evalDecode (β := ℚ × ℚ) n) ∧
          Icc (J.1 : ℝ) J.2 ⊆ ⋃ I ∈ M, ratIoo I) := by
  unfold IsCertifiedInterval
  rw [← icc_subset_biUnion_evalDecode_iff_list c J F]
  constructor
  · rintro ⟨h₀, h₁₂, h₁, hD, hcov⟩
    exact ⟨⟨h₀, h₁₂, h₁⟩, hD, hcov⟩
  · rintro ⟨⟨h₀, h₁₂, h₁⟩, hD, hcov⟩
    exact ⟨h₀, h₁₂, h₁, hD, hcov⟩

/-- Certified intervals form a computably enumerable relation, uniformly in the code. -/
theorem rePred_isCertifiedInterval :
    REPred fun x : Code × (ℚ × ℚ) × List ℕ => IsCertifiedInterval x.1 x.2.1 x.2.2 := by
  refine REPred.of_eq (REPred.and primrecPred_certified_order.computablePred.to_re
    (REPred.and rePred_forall_mem_dom_eval rePred_exists_cover_list)) fun x => ?_
  exact (isCertifiedInterval_iff_list x.1 x.2.1 x.2.2).symm

/-- The rational intervals that have a certificate form a computably enumerable relation,
uniformly in the code. -/
theorem rePred_exists_isCertifiedInterval :
    REPred fun x : Code × (ℚ × ℚ) => ∃ F, IsCertifiedInterval x.1 x.2 F := by
  have hc : Computable fun y : (Code × (ℚ × ℚ)) × List ℕ => y.1.1 :=
    Computable.fst.comp Computable.fst
  have hJ : Computable fun y : (Code × (ℚ × ℚ)) × List ℕ => y.1.2 :=
    Computable.snd.comp Computable.fst
  have hF : Computable fun y : (Code × (ℚ × ℚ)) × List ℕ => y.2 := Computable.snd
  have h := rePred_isCertifiedInterval.preimage (hc.pair (hJ.pair hF))
  exact (REPred.exists (p := fun (x : Code × (ℚ × ℚ)) (F : List ℕ) =>
    IsCertifiedInterval x.1 x.2 F) (h.of_eq fun _ => Iff.rfl)).of_eq fun _ => Iff.rfl

namespace IsUnitOpenName

variable {c : Code} {O : Set ℝ}

/-- **A rational closed subinterval of `[0, 1]` has a certificate iff it lies in `O`**
(compactness). -/
theorem exists_isCertifiedInterval_iff (hc : IsUnitOpenName c O) {J : ℚ × ℚ} (h₀ : 0 ≤ J.1)
    (h₁₂ : J.1 ≤ J.2) (h₁ : J.2 ≤ 1) :
    (∃ F, IsCertifiedInterval c J F) ↔ Icc (J.1 : ℝ) J.2 ⊆ O := by
  refine ⟨fun ⟨F, hF⟩ => IsCertifiedInterval.subset hc hF, fun hsub => ?_⟩
  have hcov : Icc (J.1 : ℝ) J.2 ⊆
      ⋃ i : {p : ℕ × (ℚ × ℚ) // p.2 ∈ c.evalDecode (β := ℚ × ℚ) p.1},
        ratIoo i.val.2 := by
    intro x hx
    obtain ⟨-, n, I, hI, hxI⟩ := hc.mem_iff.1 (hsub hx)
    exact mem_iUnion.2 ⟨⟨(n, I), hI⟩, hxI⟩
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover
    (fun i : {p : ℕ × (ℚ × ℚ) // p.2 ∈ c.evalDecode (β := ℚ × ℚ) p.1} =>
      ratIoo i.val.2)
    (fun i => isOpen_ratIoo _) hcov
  refine ⟨t.toList.map (fun i => i.val.1), h₀, h₁₂, h₁, ?_, ?_⟩
  · intro m hm
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hm
    exact Nat.Partrec.Code.dom_of_mem_evalDecode i.property
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion₂.2 ⟨i.val.1, List.mem_map.2 ⟨i, Finset.mem_toList.2 hi, rfl⟩,
      mem_iUnion₂.2 ⟨i.val.2, i.property, hxi⟩⟩

/-- Every point of `O` is interior, relative to `[0, 1]`, to a certified interval. -/
theorem exists_isCertifiedInterval_mem_nhdsWithin (hc : IsUnitOpenName c O) {y : ℝ}
    (hy : y ∈ O) :
    ∃ J F, IsCertifiedInterval c J F ∧ Icc (J.1 : ℝ) J.2 ∈ 𝓝[Icc 0 1] y := by
  obtain ⟨⟨hy0, hy1⟩, n, I, hI, hyI⟩ := hc.mem_iff.1 hy
  rw [mem_ratIoo] at hyI
  obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn hyI.1
  obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn hyI.2
  have hab : a ≤ b := by exact_mod_cast (show (a : ℝ) ≤ b by linarith)
  have ha1 : a ≤ 1 := by exact_mod_cast (show (a : ℝ) ≤ 1 by linarith)
  have hb0 : (0 : ℚ) ≤ b := by exact_mod_cast (show (0 : ℝ) ≤ b by linarith)
  have c1 : ((max a 0 : ℚ) : ℝ) = max (a : ℝ) 0 := by simp only [Rat.cast_max, Rat.cast_zero]
  have c2 : ((min b 1 : ℚ) : ℝ) = min (b : ℝ) 1 := by simp only [Rat.cast_min, Rat.cast_one]
  have hJ : Icc ((max a 0 : ℚ) : ℝ) ((min b 1 : ℚ) : ℝ) ⊆ ratIoo I := by
    intro x hx
    rw [Set.mem_Icc, c1, c2] at hx
    rw [mem_ratIoo]
    exact ⟨by linarith [hx.1, le_max_left (a : ℝ) 0],
      by linarith [hx.2, min_le_left (b : ℝ) 1]⟩
  have hnhds : Icc ((max a 0 : ℚ) : ℝ) ((min b 1 : ℚ) : ℝ) ∈ 𝓝[Icc 0 1] y := by
    rw [mem_nhdsWithin]
    refine ⟨Ioo (a : ℝ) b, isOpen_Ioo, ⟨ha₂, hb₁⟩, fun x hx => ?_⟩
    obtain ⟨⟨hx₁, hx₂⟩, hx₀, hx₃⟩ := hx
    rw [Set.mem_Icc, c1, c2]
    exact ⟨max_le hx₁.le hx₀, le_min hx₂.le hx₃⟩
  exact ⟨(max a 0, min b 1), [n], IsCertifiedInterval.singleton hI (le_max_right _ _)
    (le_min (max_le hab hb0) (max_le ha1 zero_le_one)) (min_le_right _ _) hJ, hnhds⟩

end IsUnitOpenName
