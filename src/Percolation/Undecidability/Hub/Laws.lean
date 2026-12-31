/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.ImageLaws
public import Percolation.Undecidability.GroupProduct

/-!
# The class of the hub laws

Outline: `GUIDE.md` §10.4. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`, §6.4.

The hub laws are the laws of bond networks without an edge between two hidden vertices
(`Network.termLaw_mem_hubLaws`, for any finite type of hidden vertices). They are nonnegative
(`nonneg_of_mem_hubLaws`), and their closure lies in the closure of the finite image laws
(`closure_hubLaws_subset_closure_finiteImageLaws`). The class and its closure are closed under

* images of the terminals (`lawMap_mem_hubLaws`), in particular renamings (`lawComap_mem_hubLaws`,
  `lawComap_mem_closure_hubLaws`);
* independent products over colour classes and over disjoint sets of terminals
  (`groupProduct_mem_hubLaws`, `jointLaw_mem_hubLaws`).

Traces along maps that are not surjective lead out of the class: a forgotten terminal becomes a
hidden vertex that may be joined to other hidden vertices.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation

variable {T : Type*}

/-! ### Membership -/

/-- Laws of `hubLaws` are nonnegative. -/
theorem nonneg_of_mem_hubLaws {μ : Setoid T → ℝ} (hμ : μ ∈ hubLaws T) (π : Setoid T) :
    0 ≤ μ π := by
  obtain ⟨h, m, G, p, -, -, hp, rfl⟩ := hμ
  exact G.termLaw_nonneg Sum.inl hp π

variable (T) in
/-- The closure of the hub laws lies in the closure of the finite image laws. -/
theorem closure_hubLaws_subset_closure_finiteImageLaws :
    closure (hubLaws T) ⊆ closure (finiteImageLaws (Setoid T)) :=
  (closure_mono (hubLaws_subset_bondLaws T)).trans (bondClosure_subset_closure_finiteImageLaws T)

/-- A relabelling of the vertices that preserves the hidden vertices does not increase the number
of hidden members of a hyperedge. -/
private theorem card_filter_isRight_image_le {T T' A A' : Type*} [DecidableEq (T' ⊕ A')]
    (f : T ⊕ A → T' ⊕ A') (hf : ∀ v, (f v).isRight = v.isRight) (s : Finset (T ⊕ A)) :
    ((s.image f).filter fun v => v.isRight).card ≤ (s.filter fun v => v.isRight).card := by
  rw [Finset.filter_image]
  refine card_image_le.trans (le_of_eq ?_)
  simp only [hf]

/-- The law of a bond network with finitely many hidden vertices, none of them joined to another,
is a hub law. -/
theorem Network.termLaw_mem_hubLaws {A E : Type*} [Finite A] [Fintype E] [DecidableEq E]
    (G : Network (T ⊕ A) E) (hG : G.IsBond)
    (hA : ∀ e, ((G.members e).filter fun v => v.isRight).card ≤ 1) {p : E → ℝ} (hp : IsBias p) :
    G.termLaw Sum.inl p ∈ hubLaws T := by
  classical
  have := Fintype.ofFinite A
  let eA := Fintype.equivFin A
  let eE := Fintype.equivFin E
  have hg : (Sum.map id eA : T ⊕ A → T ⊕ Fin _).Injective :=
    Sum.map_injective.2 ⟨Function.injective_id, eA.injective⟩
  refine ⟨_, _, (G.map (Sum.map id eA)).comp eE.symm, p ∘ eE.symm,
    isBond_comp (isBond_map hG _) _, fun e => ?_, fun _ => hp _, ?_⟩
  · exact (card_filter_isRight_image_le _ (fun v => by rcases v with v | v <;> rfl) _).trans
      (hA (eE.symm e))
  · rw [termLaw_comp]
    exact (G.termLaw_map hg Sum.inl p).symm

/-! ### Images and products -/

/-- The image of a hub law is a hub law. -/
theorem lawMap_mem_hubLaws {T' : Type*} [Finite T] (f : T → T') {μ : Setoid T → ℝ}
    (hμ : μ ∈ hubLaws T) : lawMap f μ ∈ hubLaws T' := by
  classical
  obtain ⟨h, m, G, p, hG, hA, hp, rfl⟩ := hμ
  exact ⟨h, m, G.map (Sum.map f id), p, Network.isBond_map hG _, fun e =>
    (card_filter_isRight_image_le _ (fun v => by rcases v with v | v <;> rfl) _).trans (hA e), hp,
    G.lawMap_termLaw f p⟩

/-- Renaming the terminals keeps the hub laws. -/
theorem lawComap_mem_hubLaws {T' : Type*} [Finite T] (e : T' ≃ T) {μ : Setoid T → ℝ}
    (hμ : μ ∈ hubLaws T) : lawComap e μ ∈ hubLaws T' := by
  have := Finite.of_equiv T e.symm
  have h : lawMap e (lawMap e.symm μ) = μ := by rw [← lawMap_comp, e.self_comp_symm, lawMap_id]
  rw [← h, lawComap_lawMap e.injective]
  exact lawMap_mem_hubLaws _ hμ

/-- Renaming the terminals keeps the closure of the hub laws. -/
theorem lawComap_mem_closure_hubLaws {T' : Type*} [Finite T] (e : T' ≃ T) {μ : Setoid T → ℝ}
    (hμ : μ ∈ closure (hubLaws T)) : lawComap e μ ∈ closure (hubLaws T') :=
  map_mem_closure (continuous_lawComap e) hμ fun _ h => lawComap_mem_hubLaws e h

/-- **Independent groups**: independent hub laws of the colour classes give a hub law. -/
theorem groupProduct_mem_hubLaws {G : Type*} [Fintype G] {g : T → G}
    {ν : (γ : G) → Setoid {i // g i = γ} → ℝ} (hν : ∀ γ, ν γ ∈ hubLaws {i // g i = γ}) :
    groupProduct g ν ∈ hubLaws T := by
  classical
  choose h m N p hN hA hp hνeq using hν
  rw [show ν = _ from funext hνeq, ← Network.termLaw_ofFibers N fun e => p e.1 e.2]
  refine Network.termLaw_mem_hubLaws _ (fun e => ?_) (fun e => ?_) fun e => hp e.1 e.2
  · exact (card_map _).trans_le (hN e.1 e.2)
  · rw [Network.ofFibers, filter_map, card_map]
    refine (congrArg card (filter_congr fun v _ => ?_)).trans_le (hA e.1 e.2)
    rcases v with v | v <;> rfl

/-- Independent hub laws on disjoint sets of terminals give a hub law. -/
theorem jointLaw_mem_hubLaws {G : Type*} [Fintype G] {S : G → Type*} [∀ γ, Finite (S γ)]
    (f : (γ : G) → S γ → T) {ν : (γ : G) → Setoid (S γ) → ℝ} (hν : ∀ γ, ν γ ∈ hubLaws (S γ)) :
    jointLaw f ν ∈ hubLaws T :=
  lawMap_mem_hubLaws _ (groupProduct_mem_hubLaws fun γ => lawComap_mem_hubLaws _ (hν γ))

end Percolation
