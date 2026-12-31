/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Percolation.Network.Operations
public import Percolation.Tools.Order.SetoidSeparator

/-!
# Crossing rates of a partition

Count a hyperedge once for each unordered pair of classes it meets. The definition works
for a connectivity partition as well as a join with an initial partition. Mapping the
vertices corresponds to pulling back the partition. See `GUIDE.md` §8.1.
-/

@[expose] public section

open Finset

namespace Percolation.Network

variable {V W E F : Type*} (G : Network V E)

/-- The classes in `P` have representatives on the hyperedge `e`. -/
def Crosses (π : Setoid V) (e : E) (P : Sym2 (Quotient π)) : Prop :=
  ∃ u ∈ G.members e, ∃ v ∈ G.members e, s((⟦u⟧ : Quotient π), ⟦v⟧) = P

/-- Incidence with a pair of classes in terms of representatives. -/
theorem crosses_def (π : Setoid V) (e : E) (P : Sym2 (Quotient π)) :
    G.Crosses π e P ↔ ∃ u ∈ G.members e, ∃ v ∈ G.members e,
      s((⟦u⟧ : Quotient π), ⟦v⟧) = P := Iff.rfl

/-- The representatives can be chosen in the indicated order. -/
@[simp]
theorem crosses_mk (π : Setoid V) (e : E) (A B : Quotient π) :
    G.Crosses π e s(A, B) ↔
      (∃ u ∈ G.members e, ⟦u⟧ = A) ∧ ∃ v ∈ G.members e, ⟦v⟧ = B := by
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    · exact ⟨⟨v, hv, rfl⟩, ⟨u, hu, rfl⟩⟩
  · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    exact ⟨u, hu, v, hv, rfl⟩

/-- Reindexing the edges pulls back incidence. -/
@[simp]
theorem crosses_comp (f : F → E) (π : Setoid V) (e : F) (P : Sym2 (Quotient π)) :
    (G.comp f).Crosses π e P ↔ G.Crosses π (f e) P := Iff.rfl

/-- Incidence after mapping vertices is incidence for the trace partition. -/
@[simp]
theorem crosses_map [DecidableEq W] (q : V → W) (π : Setoid W) (e : E)
    (P : Sym2 (Quotient (π.comap q))) :
    (G.map q).Crosses π e (P.map (Quotient.map' q fun _ _ h => h)) ↔
      G.Crosses (π.comap q) e P := by
  have hinj : Function.Injective
      (Quotient.map' q (fun _ _ h => h) : Quotient (π.comap q) → Quotient π) := by
    intro a b h
    induction a using Quotient.inductionOn with | _ a
    induction b using Quotient.inductionOn with | _ b
    have h' : (⟦q a⟧ : Quotient π) = ⟦q b⟧ := h
    exact Quotient.sound (Quotient.exact h' : π (q a) (q b))
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    rw [members_map, mem_image] at hu hv
    obtain ⟨u, hu, rfl⟩ := hu
    obtain ⟨v, hv, rfl⟩ := hv
    exact ⟨u, hu, v, hv, Sym2.map.injective hinj h⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨q u, by rw [members_map]; exact mem_image_of_mem q hu, q v,
      by rw [members_map]; exact mem_image_of_mem q hv, rfl⟩

variable [Fintype E]

open Classical in
/-- Total rate of the hyperedges incident to both classes of `P`. -/
noncomputable def crossingRate (r : E → ℝ) (π : Setoid V) (P : Sym2 (Quotient π)) : ℝ :=
  ∑ e with G.Crosses π e P, r e

open Classical in
/-- The crossing rate is a filtered sum, without multiplicities from representatives. -/
theorem crossingRate_def (r : E → ℝ) (π : Setoid V) (P : Sym2 (Quotient π)) :
    G.crossingRate r π P = ∑ e with G.Crosses π e P, r e := rfl

/-- Nonnegative edge rates give nonnegative crossing rates. -/
theorem crossingRate_nonneg {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (π : Setoid V)
    (P : Sym2 (Quotient π)) : 0 ≤ G.crossingRate r π P :=
  sum_nonneg fun e _ => hr e

/-- A bijective relabelling of the edges preserves the crossing rate. -/
@[simp]
theorem crossingRate_comp [Fintype F] (r : E → ℝ) (f : F ≃ E) (π : Setoid V)
    (P : Sym2 (Quotient π)) : (G.comp f).crossingRate (r ∘ f) π P = G.crossingRate r π P := by
  classical
  simp only [crossingRate, crosses_comp, Finset.sum_filter, Function.comp_apply]
  exact Equiv.sum_comp f (fun e => if G.Crosses π e P then r e else 0)

/-- Mapping the vertices and pulling back the partition give the same crossing rates. -/
@[simp]
theorem crossingRate_map [DecidableEq W] (r : E → ℝ) (q : V → W) (π : Setoid W)
    (P : Sym2 (Quotient (π.comap q))) :
    (G.map q).crossingRate r π (P.map (Quotient.map' q fun _ _ h => h)) =
      G.crossingRate r (π.comap q) P := by
  classical
  simp only [crossingRate, crosses_map]

end Percolation.Network
