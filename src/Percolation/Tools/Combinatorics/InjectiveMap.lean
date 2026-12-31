/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum

/-!
# Injective maps of a finite type

Mathlib-only tool. Outline: `GUIDE.md` §6.2.

* `exists_injective_extend`: a partial injective map of a finite type extends to an injective map.
* `exists_disjoint_iterates`: if no point of `D` is mapped into `A`, then the orbits of the points
  of `A`, followed until they leave `D`, are injective and pairwise disjoint.
-/

@[expose] public section

open Finset Function

namespace Percolation

variable {V : Type*}

/-- A partial injective map of a finite type, given by the pairs `(e j, w)` with `r j = inl w`,
extends to an injective map. -/
theorem exists_injective_extend [Finite V] {J W : Type*} (e : J ↪ V) (r : J ↪ V ⊕ W) :
    ∃ g : V → V, Injective g ∧ ∀ j w, r j = .inl w → g (e j) = w := by
  classical
  have := Fintype.ofFinite V
  let g₀ : V → V := extend e (fun j => (r j).elim id fun _ => e j) id
  have hg₀ : ∀ j w, r j = .inl w → g₀ (e j) = w := fun j w hw =>
    (e.injective.extend_apply ..).trans (congrArg (Sum.elim id fun _ => e j) hw)
  have hinj : Set.InjOn g₀ {v | ∃ j w, e j = v ∧ r j = .inl w} := by
    rintro _ ⟨i, v, rfl, hv⟩ _ ⟨j, w, rfl, hw⟩ hvw
    rw [hg₀ i v hv, hg₀ j w hw] at hvw
    rw [r.injective (hv.trans ((congrArg Sum.inl hvw).trans hw.symm))]
  obtain ⟨g, hg⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (t := univ) card_univ.symm
    (fun v _ => mem_coe.2 (mem_univ _)) hinj
  exact ⟨fun v => g v, Subtype.val_injective.comp g.injective,
    fun j w hw => (hg _ ⟨j, w, rfl, hw⟩).trans (hg₀ j w hw)⟩

/-- Let `g` be an injective map of a finite type, and let `D` be a set such that `g` maps no point
of `D` into `A`. Then the orbit of every point `a ∈ A` leaves `D`, at a first time `n a`, and up to
these times the orbits of the points of `A` are injective and pairwise disjoint. -/
theorem exists_disjoint_iterates [Finite V] {g : V → V} (hg : Injective g) {A D : Set V}
    (hD : ∀ v ∈ D, g v ∉ A) :
    ∃ n : V → ℕ, (∀ a ∈ A, g^[n a] a ∉ D ∧ ∀ i < n a, g^[i] a ∈ D) ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ i ≤ n a, ∀ j ≤ n b, g^[i] a = g^[j] b → a = b ∧ i = j := by
  classical
  have key : ∀ a ∈ A, ∀ b i j, i ≤ j → (∀ l < j, g^[l] b ∈ D) → g^[i] a = g^[j] b →
      a = b ∧ i = j := by
    intro a ha b i j hij hb h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [iterate_add_apply] at h
    have hab := hg.iterate i h
    cases m with
    | zero => exact ⟨hab, rfl⟩
    | succ m =>
      rw [iterate_succ_apply'] at hab
      exact absurd (hab ▸ ha) (hD _ (hb m (by omega)))
  have hex : ∀ a ∈ A, ∃ i, g^[i] a ∉ D := by
    intro a ha
    by_contra! h
    refine not_injective_infinite_finite (fun i : ℕ => g^[i] a) fun i j hij => ?_
    rcases le_total i j with hle | hle
    · exact (key a ha a i j hle (fun l _ => h l) hij).2
    · exact (key a ha a j i hle (fun l _ => h l) hij.symm).2.symm
  have hn : ∀ a, ∃ n, a ∈ A → g^[n] a ∉ D ∧ ∀ i < n, g^[i] a ∈ D := fun a => by
    by_cases ha : a ∈ A
    · exact ⟨Nat.find (hex a ha), fun _ => ⟨Nat.find_spec (hex a ha),
        fun i hi => not_not.1 (Nat.find_min (hex a ha) hi)⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose n hn using hn
  refine ⟨n, hn, fun a ha b hb i hi j hj h => ?_⟩
  rcases le_total i j with hle | hle
  · exact key a ha b i j hle (fun l hl => (hn b hb).2 l (hl.trans_le hj)) h
  · have := key b hb a j i hle (fun l hl => (hn a ha).2 l (hl.trans_le hi)) h.symm
    exact ⟨this.1.symm, this.2.symm⟩

end Percolation
