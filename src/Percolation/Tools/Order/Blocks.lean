/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Order.Partition.Finpartition
public import Percolation.Tools.Order.SetoidLattice

/-!
# Blocks of finite equivalence relations

The parts of `Finpartition.ofSetoid` are the blocks, independently of decidability data.
See `GUIDE.md` §1.
-/

@[expose] public section

namespace Percolation

variable {S : Type*} [Fintype S] [DecidableEq S]

open scoped Classical in
/-- The collection of nonempty equivalence classes. -/
noncomputable def blockSet (σ : Setoid S) : Finset (Finset S) := (Finpartition.ofSetoid σ).parts

/-- Membership in `blockSet σ`. -/
theorem mem_blockSet_iff (σ : Setoid S) (L : Finset S) :
    L ∈ blockSet σ ↔ ∃ x : S, (∀ y : S, y ∈ L ↔ σ x y) := by
  classical
  constructor
  · intro hL
    obtain ⟨x, hx⟩ := (Finpartition.ofSetoid σ).nonempty_of_mem_parts hL
    refine ⟨x, fun y => ?_⟩
    rw [← (Finpartition.ofSetoid σ).part_eq_of_mem hL hx, Finpartition.mem_part_ofSetoid_iff_rel]
  · rintro ⟨x, hx⟩
    have hmem : (Finpartition.ofSetoid σ).part x ∈ (Finpartition.ofSetoid σ).parts :=
      ((Finpartition.ofSetoid σ).part_mem).2 (Finset.mem_univ x)
    have heq : (Finpartition.ofSetoid σ).part x = L := by
      ext y
      rw [Finpartition.mem_part_ofSetoid_iff_rel, hx y]
    rwa [heq] at hmem

/-- Every block of `σ` is nonempty. -/
theorem nonempty_of_mem_blockSet {σ : Setoid S} {L : Finset S} (hL : L ∈ blockSet σ) :
    L.Nonempty := by
  classical
  exact (Finpartition.ofSetoid σ).nonempty_of_mem_parts hL

/-- Two blocks of `σ` that share an element are equal. -/
theorem eq_of_mem_blockSet_of_mem {σ : Setoid S} {L₁ L₂ : Finset S}
    (h₁ : L₁ ∈ blockSet σ) (h₂ : L₂ ∈ blockSet σ) {x : S} (hx₁ : x ∈ L₁) (hx₂ : x ∈ L₂) :
    L₁ = L₂ := by
  classical
  exact ((Finpartition.ofSetoid σ).part_eq_of_mem h₁ hx₁).symm.trans
    ((Finpartition.ofSetoid σ).part_eq_of_mem h₂ hx₂)

/-- Distinct blocks of `σ` are disjoint. -/
theorem disjoint_of_mem_blockSet_ne {σ : Setoid S} {L₁ L₂ : Finset S}
    (h₁ : L₁ ∈ blockSet σ) (h₂ : L₂ ∈ blockSet σ) (hne : L₁ ≠ L₂) : Disjoint L₁ L₂ :=
  Finset.disjoint_left.2 fun _ hx₁ hx₂ => hne (eq_of_mem_blockSet_of_mem h₁ h₂ hx₁ hx₂)

/-- Every element of `S` belongs to a unique block of `σ`. -/
theorem existsUnique_mem_blockSet (σ : Setoid S) (x : S) :
    ∃! L : Finset S, L ∈ blockSet σ ∧ x ∈ L := by
  classical
  exact (Finpartition.ofSetoid σ).existsUnique_mem (Finset.mem_univ x)

/-- The blocks of `σ` are in bijection with `Quotient σ`. -/
theorem card_blockSet_eq_card_quotient (σ : Setoid S) :
    (blockSet σ).card = Nat.card (Quotient σ) := by
  classical
  have : Fintype (Quotient σ) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  refine Finset.card_bij (fun L hL => Quotient.mk σ (nonempty_of_mem_blockSet hL).choose)
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro L₁ h₁ L₂ h₂ heq
    have hx₁ := (nonempty_of_mem_blockSet h₁).choose_spec
    have hx₂ := (nonempty_of_mem_blockSet h₂).choose_spec
    have hrel : σ (nonempty_of_mem_blockSet h₁).choose (nonempty_of_mem_blockSet h₂).choose :=
      Quotient.exact heq
    obtain ⟨a, ha⟩ := (mem_blockSet_iff σ L₁).1 h₁
    have hx₂_in_L₁ : (nonempty_of_mem_blockSet h₂).choose ∈ L₁ :=
      (ha _).2 (σ.trans' ((ha _).1 hx₁) hrel)
    exact eq_of_mem_blockSet_of_mem h₁ h₂ hx₂_in_L₁ hx₂
  · intro q _
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    let L := Finset.univ.filter fun y : S => σ x y
    have hL : L ∈ blockSet σ := (mem_blockSet_iff σ L).2 ⟨x, fun y => by simp [L]⟩
    refine ⟨L, hL, Quotient.sound ?_⟩
    have hx := (nonempty_of_mem_blockSet hL).choose_spec
    exact σ.symm' (Finset.mem_filter.1 hx).2

/-- Two partitions with the same block set are equal. -/
theorem eq_of_blockSet_eq {σ₁ σ₂ : Setoid S} (h : blockSet σ₁ = blockSet σ₂) : σ₁ = σ₂ := by
  refine Setoid.ext fun x y => ?_
  obtain ⟨L, ⟨hL1, hxL⟩, _⟩ := existsUnique_mem_blockSet σ₁ x
  have hL2 : L ∈ blockSet σ₂ := h ▸ hL1
  obtain ⟨a, ha⟩ := (mem_blockSet_iff σ₁ L).1 hL1
  obtain ⟨b, hb⟩ := (mem_blockSet_iff σ₂ L).1 hL2
  have hax := (ha x).1 hxL
  have hbx := (hb x).1 hxL
  have h1 : σ₁ x y ↔ y ∈ L := by rw [ha y]; exact ⟨σ₁.trans' hax, σ₁.trans' (σ₁.symm' hax)⟩
  have h2 : σ₂ x y ↔ y ∈ L := by rw [hb y]; exact ⟨σ₂.trans' hbx, σ₂.trans' (σ₂.symm' hbx)⟩
  exact h1.trans h2.symm

/-- For nonempty `S`, the top partition has the single block `Finset.univ`. -/
theorem blockSet_top [Nonempty S] : blockSet (⊤ : Setoid S) = {Finset.univ} := by
  ext L
  rw [mem_blockSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx⟩
    ext y; simp [hx y]
  · rintro rfl
    exact ⟨Classical.arbitrary S, fun y => by simp⟩

/-- For nonempty `S`, `|(blockSet σ)| = 1` iff `σ = ⊤`. -/
theorem card_blockSet_eq_one_iff [Nonempty S] (σ : Setoid S) :
    (blockSet σ).card = 1 ↔ σ = ⊤ := by
  constructor
  · intro h
    obtain ⟨L, hL⟩ := Finset.card_eq_one.1 h
    have huniv : L = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨K, ⟨hK, hxK⟩, _⟩ := existsUnique_mem_blockSet σ x
      rw [hL, Finset.mem_singleton] at hK
      rwa [← hK]
    subst huniv
    exact eq_of_blockSet_eq (hL.trans blockSet_top.symm)
  · rintro rfl; rw [blockSet_top, Finset.card_singleton]

/-- For nonempty `S`, every partition `σ ≠ ⊤` has at least `2` blocks. -/
theorem two_le_card_blockSet_iff [Nonempty S] (σ : Setoid S) :
    2 ≤ (blockSet σ).card ↔ σ ≠ ⊤ := by
  have hpos : 0 < (blockSet σ).card := by
    obtain ⟨L, ⟨hL, _⟩, _⟩ := existsUnique_mem_blockSet σ (Classical.arbitrary S)
    exact Finset.card_pos.2 ⟨L, hL⟩
  rw [ne_eq, ← card_blockSet_eq_one_iff]
  omega

end Percolation
