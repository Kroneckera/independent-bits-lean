/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Extreme values of a function on a finite set

Outline: `GUIDE.md` §4.1.

`relayMin A c S` is the least value of `c` on `A ∩ S`, and `clusterMax w S` is the largest value of
`w` on `S`. Both are `0` when there is no such point. This file gives their basic properties and the
layer-cake formula `exists_strictMono_clusterMax_eq_sum`: for nonnegative `w`, the maximum of `w` on
`S` is a sum of positive coefficients over the members of a strict chain of sets that meet `S`.
-/

@[expose] public section

open Finset

namespace Percolation

variable {V : Type*}

/-! ### Membership and extreme values on a set -/

/-- The indicator that a finite set contains `a` is a monotone function of the set. -/
theorem monotone_ite_mem [DecidableEq V] (a : V) :
    Monotone fun S : Finset V => if a ∈ S then (1 : ℝ) else 0 :=
  Monotone.ite_one_zero fun _ _ h => @h a

section RelayMin

variable [DecidableEq V]

/-- The least value of `c` on `A ∩ S`, and `0` when `A` does not meet `S`. -/
noncomputable def relayMin (A : Finset V) (c : V → ℝ) (S : Finset V) : ℝ :=
  if h : (A ∩ S).Nonempty then (A ∩ S).inf' h c else 0

/-- Unfolding of `relayMin`. -/
theorem relayMin_apply (A : Finset V) (c : V → ℝ) (S : Finset V) :
    relayMin A c S = if h : (A ∩ S).Nonempty then (A ∩ S).inf' h c else 0 :=
  rfl

/-- Without relay points the value is `0`. -/
@[simp]
theorem relayMin_empty_left (c : V → ℝ) (S : Finset V) : relayMin ∅ c S = 0 := by
  simp [relayMin]

/-- The least value of a constant on `A ∩ S` is the constant if `A` meets `S`, and `0` otherwise. -/
theorem relayMin_const (A : Finset V) (l : ℝ) (S : Finset V) :
    relayMin A (fun _ => l) S = if Disjoint A S then 0 else l := by
  rw [relayMin_apply]
  by_cases h : (A ∩ S).Nonempty
  · have hd : ¬Disjoint A S := fun hd => h.ne_empty (disjoint_iff_inter_eq_empty.1 hd)
    simp only [h, hd, dite_true, ite_false, inf'_const]
  · have hd : Disjoint A S := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h)
    simp only [h, hd, dite_false, ite_true]

/-- The relay minimum on a set that contains a relay point `z` is at most `c z`. -/
theorem relayMin_le_of_mem {A S : Finset V} (c : V → ℝ) {z : V} (h : z ∈ A ∩ S) :
    relayMin A c S ≤ c z := by
  have hne : (A ∩ S).Nonempty := ⟨z, h⟩
  simp only [relayMin_apply, hne, dite_true]
  exact inf'_le c h

/-- Removing a relay point `z` does not change the relay minimum on a set `S` avoiding `z`. -/
theorem relayMin_erase_of_notMem (A : Finset V) (c : V → ℝ) {z : V} {S : Finset V}
    (hz : z ∉ S) : relayMin (A.erase z) c S = relayMin A c S := by
  have hz' : z ∉ A ∩ S := fun h => hz (mem_of_mem_inter_right h)
  simp only [relayMin_apply, erase_inter, erase_eq_of_notMem hz']

end RelayMin

/-- The largest value of `w` on `S`, and `0` for the empty set. -/
noncomputable def clusterMax (w : V → ℝ) (S : Finset V) : ℝ :=
  if h : S.Nonempty then S.sup' h w else 0

/-- Unfolding of `clusterMax`. -/
theorem clusterMax_apply (w : V → ℝ) (S : Finset V) :
    clusterMax w S = if h : S.Nonempty then S.sup' h w else 0 :=
  rfl

/-- The value on the empty set is `0`. -/
@[simp]
theorem clusterMax_empty (w : V → ℝ) : clusterMax w ∅ = 0 := by
  simp [clusterMax]

/-- The largest value of a nonnegative function is nonnegative. -/
theorem clusterMax_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (S : Finset V) :
    0 ≤ clusterMax w S := by
  rw [clusterMax]
  split_ifs with hS
  · exact (hw _).trans (le_sup' w hS.choose_spec)
  · exact le_rfl

/-- `clusterMax w S` depends only on the values of `w` on `S`. -/
theorem clusterMax_congr {w w' : V → ℝ} {S : Finset V} (h : ∀ v ∈ S, w v = w' v) :
    clusterMax w S = clusterMax w' S := by
  simp only [clusterMax_apply]
  split_ifs with hS
  · exact sup'_congr hS rfl h
  · rfl

/-- If `w` attains its largest value on `S` at `z ∈ S`, then `clusterMax w S` is `w z`. -/
theorem clusterMax_eq_of_forall_le {w : V → ℝ} {S : Finset V} {z : V} (hz : z ∈ S)
    (h : ∀ v ∈ S, w v ≤ w z) : clusterMax w S = w z := by
  rw [clusterMax_apply, dite_eq_left ⟨z, hz⟩]
  exact le_antisymm (sup'_le _ _ h) (le_sup' w hz)

/-- `w v ≤ clusterMax w S` for `v ∈ S`. -/
theorem le_clusterMax_of_mem {w : V → ℝ} {S : Finset V} {v : V} (hv : v ∈ S) :
    w v ≤ clusterMax w S := by
  rw [clusterMax_apply, dite_eq_left ⟨v, hv⟩]
  exact le_sup' w hv

/-- `clusterMax w S ≤ c` when `S` is nonempty and `w ≤ c` on `S`. -/
theorem clusterMax_le_of_forall {w : V → ℝ} {S : Finset V} {c : ℝ} (x : V) (hx : x ∈ S)
    (h : ∀ v ∈ S, w v ≤ c) : clusterMax w S ≤ c := by
  rw [clusterMax_apply, dite_eq_left ⟨x, hx⟩]
  exact sup'_le _ _ h

/-! ### The layer cake -/

/-- **One step of the layer cake.** Let `w z` be the least positive value of a nonnegative `w`.
Lowering all positive values of `w` by `w z` lowers the largest value of `w` on `S` by `w z` if `S`
meets the set where `w` is positive, and leaves it equal to `0` otherwise. -/
private theorem clusterMax_eq_clusterMax_sub_add [Fintype V] [DecidableEq V] {w : V → ℝ} {z : V}
    (hw : ∀ v, 0 ≤ w v) (hz : 0 < w z) (hmin : ∀ v, 0 < w v → w z ≤ w v) (S : Finset V) :
    clusterMax w S = clusterMax (fun v => max (w v - w z) 0) S +
      if Disjoint ({v | 0 < w v} : Finset V) S then 0 else w z := by
  by_cases hd : Disjoint ({v | 0 < w v} : Finset V) S
  · rw [ite_eq_left hd, add_zero]
    refine clusterMax_congr fun v hv => ?_
    have hv0 : w v = 0 := le_antisymm (not_lt.1 fun h =>
      Finset.disjoint_left.1 hd (mem_filter.2 ⟨mem_univ v, h⟩) hv) (hw v)
    rw [hv0, zero_sub, max_eq_right (neg_nonpos.2 hz.le)]
  · -- both functions attain their largest value on `S` at the same point `x`
    obtain ⟨y, hyP, hyS⟩ := Finset.not_disjoint_iff.1 hd
    obtain ⟨x, hxS, hx⟩ := exists_max_image S w ⟨y, hyS⟩
    have hzx : w z ≤ w x := (hmin y (mem_filter.1 hyP).2).trans (hx y hyS)
    rw [ite_eq_right hd, clusterMax_eq_of_forall_le hxS hx, clusterMax_eq_of_forall_le hxS
      fun v hv => max_le_max_right 0 (sub_le_sub_right (hx v hv) (w z)),
      max_eq_left (sub_nonneg.2 hzx), sub_add_cancel]

/-- **Layer cake for the maximum.** For nonnegative `w`, the largest value of `w` on `S` is the sum
of positive coefficients `t i` over the members `A i` of a strict chain that meet `S`. The sets
`A i` are nonempty and `w` is positive on each of them. -/
theorem exists_strictMono_clusterMax_eq_sum [DecidableEq V] [Finite V] {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) :
    ∃ (k : ℕ) (t : Fin k → ℝ) (A : Fin k → Finset V), (∀ i, 0 < t i) ∧ StrictMono A ∧
      (∀ i, (A i).Nonempty) ∧ (∀ i, ∀ v ∈ A i, 0 < w v) ∧
      ∀ S, clusterMax w S = ∑ i, if Disjoint (A i) S then 0 else t i := by
  have := Fintype.ofFinite V
  -- induction on the set `P` where `w` is positive
  induction hP : ({v | 0 < w v} : Finset V) using Finset.strongInduction generalizing w with
  | H P ih =>
  have hmem : ∀ v, v ∈ P ↔ 0 < w v := fun v => by simp [← hP]
  rcases P.eq_empty_or_nonempty with rfl | hne
  · have hw0 : w = fun _ => 0 := funext fun v =>
      le_antisymm (not_lt.1 fun h => notMem_empty v ((hmem v).2 h)) (hw v)
    exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun S => by simp [hw0, clusterMax_apply]⟩
  -- lower the positive values by the least one, `w z`, and append `P` to the chain
  obtain ⟨z, hzP, hmin⟩ := exists_min_image P w hne
  have hz := (hmem z).1 hzP
  have hpos : ∀ v, 0 < max (w v - w z) 0 ↔ w z < w v := fun v => by simp
  have hlt : ∀ {Q : Finset V}, (∀ v ∈ Q, w z < w v) → Q ⊂ P := fun hQ =>
    (ssubset_iff_of_subset fun v hv => (hmem v).2 (hz.trans (hQ v hv))).2
      ⟨z, hzP, fun h => lt_irrefl _ (hQ z h)⟩
  obtain ⟨k, t, A, ht, hA, hAne, hApos, hsum⟩ :=
    ih _ (hlt fun v hv => (hpos v).1 (mem_filter.1 hv).2) (fun v => le_max_right _ _) rfl
  have hAP : ∀ i, A i ⊂ P := fun i => hlt fun v hv => (hpos v).1 (hApos i v hv)
  refine ⟨k + 1, Fin.snoc (α := fun _ => ℝ) t (w z), Fin.snoc (α := fun _ => Finset V) A P,
    ?_, ?_, ?_, ?_, fun S => ?_⟩
  · simpa [Fin.forall_fin_succ'] using ⟨ht, hz⟩
  · intro i j hij
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hij.trans_le (Fin.le_last j)).ne
    induction j using Fin.lastCases with
    | last => simpa using hAP i
    | cast j => simpa using hA (Fin.castSucc_lt_castSucc_iff.1 hij)
  · simpa [Fin.forall_fin_succ'] using ⟨hAne, hne⟩
  · simpa [Fin.forall_fin_succ', hmem] using fun i v hv => (hmem v).1 ((hAP i).subset hv)
  · subst hP
    rw [clusterMax_eq_clusterMax_sub_add hw hz fun v hv => hmin v ((hmem v).2 hv), hsum,
      Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]

end Percolation
