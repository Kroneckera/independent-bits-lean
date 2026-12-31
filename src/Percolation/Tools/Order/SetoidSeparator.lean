/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Percolation.Tools.Order.SetoidLattice

/-!
# Traces of joins and pairs of classes

A trace preserves a join if it sees every point where a chain can change from one
relation to the other. We also index the unordered pairs of distinct classes of a finite
partition and sum weights along the quotient map. See `GUIDE.md` §1.3.
-/

@[expose] public section

open Finset

namespace Setoid

variable {V W : Type*}

/-- If two equivalence relations are supported on sets whose intersection lies in the
range of `f`, the trace of their join along `f` is the join of their traces. -/
theorem comap_sup_of_inter_subset_range {r s : Setoid V} {P Q : Set V} {f : W → V}
    (hr : r ≤ block P) (hs : s ≤ block Q) (hPQ : P ∩ Q ⊆ Set.range f) :
    (r ⊔ s).comap f = r.comap f ⊔ s.comap f := by
  refine le_antisymm (fun x x' hxx' => ?_) (sup_le (fun _ _ h => (le_sup_left : r ≤ r ⊔ s) h)
    fun _ _ h => (le_sup_right : s ≤ r ⊔ s) h)
  set J := r.comap f ⊔ s.comap f
  have hrJ : r.comap f ≤ J := le_sup_left
  have hsJ : s.comap f ≤ J := le_sup_right
  have hchain : Relation.ReflTransGen (fun u v => r u v ∨ s u v) (f x) (f x') := by
    have h : Relation.EqvGen (fun u v => r u v ∨ s u v) (f x) (f x') := by
      have := hxx'
      rwa [Setoid.comap_rel, Setoid.sup_eq_eqvGen] at this
    have hsymm : Std.Symm (fun u v => r u v ∨ s u v) :=
      ⟨fun _ _ h => h.imp r.symm' s.symm'⟩
    exact Relation.eqvGen_eq_reflTransGen (r := fun u v => r u v ∨ s u v) ▸ h
  have key : ∀ v, Relation.ReflTransGen (fun u v => r u v ∨ s u v) (f x) v →
      ∃ y, J x y ∧ (r (f y) v ∨ s (f y) v) := by
    intro v hv
    induction hv with
    | refl => exact ⟨x, J.refl' x, .inl (r.refl' _)⟩
    | @tail v w _ hvw ih =>
      obtain ⟨y, hxy, hy⟩ := ih
      rcases hy with hy | hy <;> rcases hvw with hvw | hvw
      · exact ⟨y, hxy, .inl (r.trans' hy hvw)⟩
      · rcases Setoid.block_rel.1 (hr hy) with e | ⟨-, hvP⟩
        · exact ⟨y, hxy, .inr (e ▸ hvw)⟩
        · rcases Setoid.block_rel.1 (hs hvw) with e | ⟨hvQ, -⟩
          · exact ⟨y, hxy, .inl (e ▸ hy)⟩
          · obtain ⟨z, rfl⟩ := hPQ ⟨hvP, hvQ⟩
            exact ⟨z, J.trans' hxy (hrJ hy), .inr hvw⟩
      · rcases Setoid.block_rel.1 (hs hy) with e | ⟨-, hvQ⟩
        · exact ⟨y, hxy, .inl (e ▸ hvw)⟩
        · rcases Setoid.block_rel.1 (hr hvw) with e | ⟨hvP, -⟩
          · exact ⟨y, hxy, .inr (e ▸ hy)⟩
          · obtain ⟨z, rfl⟩ := hPQ ⟨hvP, hvQ⟩
            exact ⟨z, J.trans' hxy (hsJ hy), .inl hvw⟩
      · exact ⟨y, hxy, .inr (s.trans' hy hvw)⟩
  obtain ⟨y, hxy, h | h⟩ := key _ hchain
  · exact J.trans' hxy (hrJ h)
  · exact J.trans' hxy (hsJ h)

/-- The unordered pairs of distinct classes of a finite partition. -/
noncomputable def classPairs [Finite V] (π : Setoid V) : Finset (Sym2 (Quotient π)) :=
  (Set.toFinite (Sym2.diagSet (α := Quotient π))ᶜ).toFinset

/-- Membership in the class pairs excludes exactly the diagonal. -/
theorem mem_classPairs [Finite V] {π : Setoid V} {P : Sym2 (Quotient π)} :
    P ∈ π.classPairs ↔ ¬P.IsDiag := by
  simp [classPairs]

/-- Two classes give an element of `classPairs` exactly when they are distinct. -/
@[simp]
theorem mk_mem_classPairs [Finite V] {π : Setoid V} {A B : Quotient π} :
    s(A, B) ∈ π.classPairs ↔ A ≠ B := by
  simp [mem_classPairs]

variable [Fintype V] {M : Type*} [AddCommMonoid M]

/-- Total weight in one fibre of the quotient map. -/
noncomputable def classMass (π : Setoid V) (w : V → M) (q : Quotient π) : M :=
  open Classical in ∑ v with Quotient.mk π v = q, w v

open Classical in
/-- The class mass is a sum over the points sent to the given class. -/
theorem classMass_apply (π : Setoid V) (w : V → M) (q : Quotient π) :
    π.classMass w q = ∑ v with Quotient.mk π v = q, w v := rfl

open Classical in
/-- Compute the mass of a class from any representative. -/
@[simp]
theorem classMass_mk (π : Setoid V) (w : V → M) (x : V) :
    π.classMass w ⟦x⟧ = ∑ v with π x v, w v := by
  rw [classMass_apply]
  refine Finset.sum_congr (Finset.filter_congr fun v _ => ?_) (fun _ _ => rfl)
  rw [Quotient.eq]
  exact ⟨fun h => π.symm' h, fun h => π.symm' h⟩

/-- Summing the class masses recovers the total weight. -/
@[simp]
theorem sum_classMass (π : Setoid V) [Fintype (Quotient π)] (w : V → M) :
    ∑ q, π.classMass w q = ∑ v, w v := by
  classical
  simp only [classMass_apply]
  exact Finset.sum_fiberwise _ _ _

end Setoid
