/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Combinatorics.Bell

/-!
# Sizes of rectangular star families

See `GUIDE.md` §10. An extension of a partition of `C` is encoded by the free points
outside `C`, a partition of those points and a label for every remaining point outside `C`.
Marking a block disjoint from `C` amounts to marking a block of the free partition.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair

/-- Extension bound for a partition of `c` out of `m` points with `r` blocks. -/
def rectN (m c r : ℕ) : ℕ :=
  ∑ j ∈ range (m - c + 1), (m - c).choose j * r ^ (m - c - j) * Nat.bell j

/-- Extension bound when one block avoiding the original points is marked. -/
def rectM (m c r : ℕ) : ℕ :=
  ∑ j ∈ range (m - c + 1), (m - c).choose j * r ^ (m - c - j) *
    (Nat.bell (j + 1) - Nat.bell j)

/-- Number of samples on the first star, including the exceptional one-block column. -/
def rectH (m c : ℕ) : ℕ :=
  (Icc 1 c).sup fun r => max (rectN m c r) (rectM m c r + if r = 1 then 1 else 0)

/-- Number of pointed partitions on the overlap together with the extra point. -/
def rectL (c : ℕ) : ℕ := Nat.bell (c + 2) - Nat.bell (c + 1)

private theorem small_bells :
    Nat.bell 3 = 5 ∧ Nat.bell 4 = 15 ∧ Nat.bell 5 = 52 ∧ Nat.bell 6 = 203 := by
  have recBell (n : ℕ) : Nat.bell (n + 1) =
      ∑ i ∈ range (n + 1), n.choose i * Nat.bell (n - i) := by
    rw [Nat.bell_succ, Nat.range_succ_eq_Iic]
  have b3 : Nat.bell 3 = 5 := by
    rw [recBell 2]
    simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.bell_zero, Nat.bell_one,
      Nat.bell_two, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self]
  have b4 : Nat.bell 4 = 15 := by
    rw [recBell 3]
    simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.bell_zero, Nat.bell_one,
      Nat.bell_two, b3, Nat.choose_succ_self_right, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.choose_self]
  have b5 : Nat.bell 5 = 52 := by
    rw [recBell 4]
    simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.bell_zero, Nat.bell_one,
      Nat.bell_two, b3, b4, Nat.choose_succ_self_right, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.choose_self, show Nat.choose 4 2 = 6 by simp [Nat.choose]]
  refine ⟨b3, b4, b5, ?_⟩
  rw [recBell 5]
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.bell_zero, Nat.bell_one,
    Nat.bell_two, b3, b4, b5, Nat.choose_succ_self_right, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, show Nat.choose 5 2 = 10 by simp [Nat.choose],
    show Nat.choose 5 3 = 10 by simp [Nat.choose]]

/-- Exact sample sizes for the six marginal eliminations of sizes three through eight. -/
theorem rectHL_values :
    (rectH 2 1 = 2 ∧ rectL 1 = 3) ∧
    (rectH 3 1 = 6 ∧ rectL 1 = 3) ∧
    (rectH 4 2 = 10 ∧ rectL 2 = 10) ∧
    (rectH 5 2 = 40 ∧ rectL 2 = 10) ∧
    (rectH 6 3 = 77 ∧ rectL 3 = 37) ∧
    (rectH 7 4 = 141 ∧ rectL 4 = 151) := by
  obtain ⟨b3, b4, b5, b6⟩ := small_bells
  have i2 : Icc 1 2 = ({2, 1} : Finset ℕ) := by ext x; simp; omega
  have i3 : Icc 1 3 = ({3, 2, 1} : Finset ℕ) := by ext x; simp; omega
  have i4 : Icc 1 4 = ({4, 3, 2, 1} : Finset ℕ) := by ext x; simp; omega
  simp only [rectL, rectH, Icc_self, i2, i3, i4, sup_insert, sup_singleton,
    rectN, rectM, Nat.reduceSub, Nat.reduceAdd, sum_range_succ, sum_range_zero,
    Nat.bell_zero, Nat.bell_one, Nat.bell_two, b3, b4, b5, b6, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.choose_succ_self_right, Nat.reducePow,
    Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte]
  simp

section Extensions

private theorem card_le_by_free_set {X D : Type*} [Fintype X] [Fintype D] [DecidableEq D]
    (s : X → Finset D) (r : ℕ) (f : ℕ → ℕ)
    (h : ∀ A : Finset D, Fintype.card {x // s x = A} ≤
      r ^ (Fintype.card D - A.card) * f A.card) :
    Fintype.card X ≤ ∑ j ∈ range (Fintype.card D + 1),
      (Fintype.card D).choose j * r ^ (Fintype.card D - j) * f j := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv s), Fintype.card_sigma]
  refine (sum_le_sum fun A _ => h A).trans_eq ?_
  simpa only [powerset_univ, card_univ, smul_eq_mul, mul_assoc] using
    (sum_powerset_apply_card (x := (univ : Finset D)) fun j => r ^ (Fintype.card D - j) * f j)

variable {B : Type*} [Fintype B] [DecidableEq B] (C : Finset B)

private noncomputable def freeSet (σ : Setoid B) : Finset {b // b ∉ C} :=
  open scoped Classical in univ.filter fun d => ¬∃ c : C, σ d.val c.val

private theorem mem_freeSet (σ : Setoid B) (d : {b // b ∉ C}) :
    d ∈ freeSet C σ ↔ ¬∃ c : C, σ d.val c.val := by simp [freeSet]

variable {C} {α : Setoid C} {σ τ : Setoid B} {A : Finset {b // b ∉ C}}

private theorem exists_contact (h : freeSet C σ = A) (d : {d // d ∉ A}) :
    ∃ c : C, σ d.val.val c.val := by
  by_contra hn
  exact d.property (h ▸ (mem_freeSet C σ d.val).2 hn)

private noncomputable def contactLabel (α : Setoid C) (h : freeSet C σ = A)
    (d : {d // d ∉ A}) : Quotient α :=
  Quotient.mk α (exists_contact h d).choose

private theorem contactLabel_eq (hs : σ.comap Subtype.val = α) (h : freeSet C σ = A)
    (d : {d // d ∉ A}) (c : C) :
    contactLabel α h d = Quotient.mk α c ↔ σ d.val.val c.val := by
  subst α
  rw [contactLabel, Quotient.eq, Setoid.comap_rel]
  have hc := (exists_contact h d).choose_spec
  exact ⟨σ.trans' hc, σ.trans' (σ.symm' hc)⟩

private theorem extension_ext (hs : σ.comap Subtype.val = α) (ht : τ.comap Subtype.val = α)
    (ha : freeSet C σ = A) (hb : freeSet C τ = A)
    (hl : contactLabel α ha = contactLabel α hb)
    (hp : σ.comap (fun z : A => z.val.val) = τ.comap (fun z : A => z.val.val)) : σ = τ := by
  have contact (b : B) (c : C) : σ b c.val ↔ τ b c.val := by
    by_cases h : b ∈ C
    · change (σ.comap Subtype.val) (⟨b, h⟩ : C) c ↔ (τ.comap Subtype.val) (⟨b, h⟩ : C) c
      rw [hs, ht]
    let d : {b // b ∉ C} := ⟨b, h⟩
    by_cases hd : d ∈ A
    · have h₁ := (mem_freeSet C σ d).1 (ha.symm ▸ hd)
      have h₂ := (mem_freeSet C τ d).1 (hb.symm ▸ hd)
      exact iff_of_false (fun h' => h₁ ⟨c, h'⟩) (fun h' => h₂ ⟨c, h'⟩)
    · exact (contactLabel_eq hs ha ⟨d, hd⟩ c).symm.trans
        (hl ▸ contactLabel_eq ht hb ⟨d, hd⟩ c)
  have free (x : B) (hx : ¬∃ c : C, σ x c.val) : ∃ d : A, d.val.val = x := by
    have h : x ∉ C := fun h => hx ⟨⟨x, h⟩, σ.refl' x⟩
    exact ⟨⟨⟨x, h⟩, ha ▸ (mem_freeSet C σ _).2 hx⟩, rfl⟩
  have anchored (x y : B) (c : C) (hx : σ x c.val) : σ x y ↔ τ x y := by
    have hx' := (contact x c).1 hx
    exact ⟨fun h => τ.trans' hx' (τ.symm' ((contact y c).1 (σ.trans' (σ.symm' h) hx))),
      fun h => σ.trans' hx (σ.symm' ((contact y c).2 (τ.trans' (τ.symm' h) hx')))⟩
  refine Setoid.ext fun x y => ?_
  by_cases hx : ∃ c : C, σ x c.val
  · exact anchored x y _ hx.choose_spec
  by_cases hy : ∃ c : C, σ y c.val
  · exact σ.comm'.trans ((anchored y x _ hy.choose_spec).trans τ.comm')
  obtain ⟨a, rfl⟩ := free x hx
  obtain ⟨b, rfl⟩ := free y hy
  exact Iff.of_eq (congrArg (fun r : Setoid A => r a b) hp)

open scoped Classical in
private theorem card_labels (α : Setoid C) (A : Finset {b // b ∉ C}) :
    Fintype.card ({d // d ∉ A} → Quotient α) =
      (blockSet α).card ^ (Fintype.card {b // b ∉ C} - A.card) := by
  rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe,
    card_blockSet_eq_card_quotient, Nat.card_eq_fintype_card]

/-- The number of extensions is bounded by `rectN` at the number of old blocks. -/
theorem card_extensions_le (C : Finset B) (α : Setoid C) :
    Fintype.card {σ : Setoid B // σ.comap Subtype.val = α} ≤
      rectN (Fintype.card B) C.card (blockSet α).card := by
  classical
  let X := {σ : Setoid B // σ.comap Subtype.val = α}
  have hd : Fintype.card {b // b ∉ C} = Fintype.card B - C.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [rectN, ← hd]
  refine card_le_by_free_set (fun x : X => freeSet C x.val) _ Nat.bell fun A => ?_
  let enc (x : {x : X // freeSet C x.val = A}) :
      ({d // d ∉ A} → Quotient α) × Setoid A :=
    (contactLabel α x.property, x.val.val.comap fun z => z.val.val)
  have hi : Function.Injective enc := by
    intro x y h
    exact Subtype.ext (Subtype.ext (extension_ext x.val.property y.val.property
      x.property y.property (congrArg Prod.fst h) (congrArg Prod.snd h)))
  exact (Fintype.card_le_of_injective enc hi).trans_eq (by
    rw [Fintype.card_prod, card_labels, card_setoid, Fintype.card_coe])

private theorem free_of_mark {H : Finset B} (hm : H ∈ blockSet σ) (hd : Disjoint H C)
    (ha : freeSet C σ = A) {b : B} (hb : b ∈ H) : ∃ z : A, z.val.val = b := by
  obtain ⟨x, hx⟩ := (mem_blockSet_iff _ _).1 hm
  have hn := disjoint_left.1 hd hb
  refine ⟨⟨⟨b, hn⟩, ?_⟩, rfl⟩
  rw [← ha, mem_freeSet]
  rintro ⟨c, hc⟩
  exact disjoint_left.1 hd ((hx _).2 (σ.trans' ((hx _).1 hb) hc)) c.property

private theorem free_mark {H : Finset B} (hm : H ∈ blockSet σ) (hd : Disjoint H C)
    (ha : freeSet C σ = A) :
    (univ.filter fun z : A => z.val.val ∈ H) ∈
      blockSet (σ.comap fun z : A => z.val.val) := by
  obtain ⟨x, hx⟩ := (mem_blockSet_iff _ _).1 hm
  obtain ⟨z, rfl⟩ := free_of_mark hm hd ha ((hx _).2 (σ.refl' x))
  exact (mem_blockSet_iff _ _).2 ⟨z, fun y => by simp [hx, Setoid.comap_rel]⟩

/-- The number of extensions with a marked free block is bounded by `rectM`. -/
theorem card_disjointPointedExtensions_le (C : Finset B) (α : Setoid C) :
    Fintype.card {p : Setoid B × Finset B //
      p.1.comap Subtype.val = α ∧ p.2 ∈ blockSet p.1 ∧ Disjoint p.2 C} ≤
      rectM (Fintype.card B) C.card (blockSet α).card := by
  classical
  let X := {p : Setoid B × Finset B //
    p.1.comap Subtype.val = α ∧ p.2 ∈ blockSet p.1 ∧ Disjoint p.2 C}
  have hd : Fintype.card {b // b ∉ C} = Fintype.card B - C.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [rectM, ← hd]
  refine card_le_by_free_set (fun x : X => freeSet C x.val.1) _
    (fun j => Nat.bell (j + 1) - Nat.bell j) fun A => ?_
  let Y := {x : X // freeSet C x.val.1 = A}
  let enc (x : Y) : ({d // d ∉ A} → Quotient α) ×
      {p : Setoid A × Finset A // p.2 ∈ blockSet p.1} :=
    (contactLabel α x.property, ⟨(_, _),
      free_mark x.val.property.2.1 x.val.property.2.2 x.property⟩)
  have mark (x : Y) : (enc x).2.val.2.image (fun z : A => z.val.val) = x.val.val.2 := by
    ext b
    rw [mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (mem_filter.1 hz).2
    · intro hb
      obtain ⟨z, rfl⟩ := free_of_mark x.val.property.2.1 x.val.property.2.2 x.property hb
      exact ⟨z, mem_filter.2 ⟨mem_univ _, hb⟩, rfl⟩
  have hi : Function.Injective enc := by
    intro x y h
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · exact extension_ext x.val.property.1 y.val.property.1 x.property y.property
        (congrArg Prod.fst h) (congrArg (fun z => z.2.val.1) h)
    · rw [← mark x, ← mark y, h]
  exact (Fintype.card_le_of_injective enc hi).trans_eq (by
    rw [Fintype.card_prod, card_labels, card_pointedPartitions, Fintype.card_coe])

end Extensions

end Percolation.BondPair
