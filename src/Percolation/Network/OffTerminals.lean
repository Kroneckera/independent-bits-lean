/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.Separation
public import Percolation.Law.TwoValues

/-!
# Connecting terminals through a component off the terminal set

The network is finite and connections are equivalence classes of vertices. See `GUIDE.md` §1.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

section OffComponents

variable {V E : Type*}

/-- Adjacency off a terminal set `Q : Finset V`: two vertices outside `Q` sharing an edge of `G`. -/
def offAdj (G : Network V E) (Q : Finset V) (u v : V) : Prop :=
  u ∉ Q ∧ v ∉ Q ∧ ∃ e : E, u ∈ G.members e ∧ v ∈ G.members e

/-- Equivalence relation of connected components of `G` off `Q`. -/
@[instance_reducible]
def offRel (G : Network V E) (Q : Finset V) : Setoid V :=
  Relation.EqvGen.setoid (offAdj G Q)

/-- `offRel G Q` preserves membership outside `Q`. -/
theorem not_mem_iff_of_offRel {G : Network V E} {Q : Finset V} {u v : V}
    (h : offRel G Q u v) : u ∉ Q ↔ v ∉ Q := by
  induction h with
  | rel _ _ hab => exact iff_of_true hab.1 hab.2.1
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- A vertex `v ∉ Q` touches terminal `q ∈ Q` if some vertex in `v`'s off-`Q` component shares an
edge of `G` with `q`. -/
def compTouches (G : Network V E) (Q : Finset V) (v q : V) : Prop :=
  ∃ u : V, offRel G Q v u ∧ ∃ e : E, u ∈ G.members e ∧ q ∈ G.members e

/-- `compTouches` depends only on the `offRel G Q`-component of `v`. -/
theorem compTouches_of_offRel {G : Network V E} {Q : Finset V} {v w q : V}
    (hvw : offRel G Q v w) (h : compTouches G Q v q) : compTouches G Q w q := by
  obtain ⟨u, hvu, he⟩ := h
  exact ⟨u, (offRel G Q).trans' ((offRel G Q).symm' hvw) hvu, he⟩

/-- In a loopless bond network (`|members e| = 2`), any edge containing distinct `x, y` has
`members e = {x, y}`. -/
theorem members_eq_pair_of_card_two [DecidableEq V] {G : Network V E}
    (hcard : ∀ e, (G.members e).card = 2) {e : E} {x y : V} (hxy : x ≠ y)
    (hx : x ∈ G.members e) (hy : y ∈ G.members e) : G.members e = {x, y} := by
  have hsub : ({x, y} : Finset V) ⊆ G.members e := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxy, hcard e])).symm

/-- **Opening a single off-`Q` component to connect two distinct terminals `q₁, q₂ ∈ Q`**:
in a loopless bond network (`|members e| = 2`), if `v ∉ Q` has `compTouches G Q v q₁` and
`compTouches G Q v q₂` (`q₁, q₂ ∈ Q`), then there exists a configuration `ω` in which `q₁ ∼ q₂`
while every `q₃ ∈ Q \ {q₁, q₂}` is isolated from `{q₁, q₂}`. -/
theorem exists_config_connecting_pair_off
    (G : Network V E) (hcard : ∀ e, (G.members e).card = 2)
    (Q : Finset V) {v q₁ q₂ : V} (hv : v ∉ Q) (hq₁ : q₁ ∈ Q) (hq₂ : q₂ ∈ Q)
    (ht1 : compTouches G Q v q₁) (ht2 : compTouches G Q v q₂) :
    ∃ ω : E → Bool, G.conn ω q₁ q₂ ∧
      ∀ q₃ ∈ Q, q₃ ≠ q₁ → q₃ ≠ q₂ → ¬G.conn ω q₁ q₃ := by
  classical
  obtain ⟨u₁, hvu₁, e₁, hu₁_e₁, hq₁_e₁⟩ := ht1
  obtain ⟨u₂, hvu₂, e₂, hu₂_e₂, hq₂_e₂⟩ := ht2
  have hu₁Q : u₁ ∉ Q := (not_mem_iff_of_offRel hvu₁).1 hv
  have hu₂Q : u₂ ∉ Q := (not_mem_iff_of_offRel hvu₂).1 hv
  have he₁_mem : G.members e₁ = {u₁, q₁} :=
    members_eq_pair_of_card_two hcard (fun h => hu₁Q (h ▸ hq₁)) hu₁_e₁ hq₁_e₁
  have he₂_mem : G.members e₂ = {u₂, q₂} :=
    members_eq_pair_of_card_two hcard (fun h => hu₂Q (h ▸ hq₂)) hu₂_e₂ hq₂_e₂
  let ω : E → Bool := fun e =>
    decide (e = e₁ ∨ e = e₂ ∨ (∀ z ∈ G.members e, offRel G Q v z))
  have hcomp_conn : ∀ a b : V, offRel G Q a b → offRel G Q v a → G.conn ω a b := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      intro hvx
      by_cases hxy_eq : x = y
      · subst hxy_eq; exact (G.conn ω).refl' _
      · obtain ⟨hxQ, hyQ, e, hxe, hye⟩ := hxy
        have hvy : offRel G Q v y :=
          (offRel G Q).trans' hvx (Relation.EqvGen.rel _ _ ⟨hxQ, hyQ, e, hxe, hye⟩)
        have he_mem : G.members e = {x, y} := members_eq_pair_of_card_two hcard hxy_eq hxe hye
        have he_open : ω e = true := by
          dsimp only [ω]; rw [decide_eq_true_iff]; right; right
          intro z hze
          rw [he_mem, Finset.mem_insert, Finset.mem_singleton] at hze
          rcases hze with rfl | rfl <;> assumption
        exact Network.conn_of_mem_members he_open hxe hye
    | refl _ => intro _; exact (G.conn ω).refl' _
    | symm x y hxy ih =>
      intro hvy
      have hvx : offRel G Q v x := (offRel G Q).trans' hvy ((offRel G Q).symm' hxy)
      exact (G.conn ω).symm' (ih hvx)
    | trans x y z hxy _ ih1 ih2 =>
      intro hvx
      have hvy : offRel G Q v y := (offRel G Q).trans' hvx hxy
      exact (G.conn ω).trans' (ih1 hvx) (ih2 hvy)
  refine ⟨ω, ?_, ?_⟩
  · have hq1u1 : G.conn ω q₁ u₁ :=
      Network.conn_of_mem_members (by simp [ω]) hq₁_e₁ hu₁_e₁
    have hu1u2 : G.conn ω u₁ u₂ :=
      hcomp_conn u₁ u₂ ((offRel G Q).trans' ((offRel G Q).symm' hvu₁) hvu₂) hvu₁
    have hu2q2 : G.conn ω u₂ q₂ :=
      Network.conn_of_mem_members (by simp [ω]) hu₂_e₂ hq₂_e₂
    exact (G.conn ω).trans' hq1u1 ((G.conn ω).trans' hu1u2 hu2q2)
  · intro q₃ hq₃ hne1 hne2 hconn
    have hno_edge : ∀ e : E, ω e = true → q₃ ∉ G.members e := by
      intro e he hq3e
      dsimp only [ω] at he
      rw [decide_eq_true_iff] at he
      rcases he with rfl | rfl | hall
      · rw [he₁_mem, Finset.mem_insert, Finset.mem_singleton] at hq3e
        rcases hq3e with rfl | rfl
        · exact hu₁Q hq₃
        · exact hne1 rfl
      · rw [he₂_mem, Finset.mem_insert, Finset.mem_singleton] at hq3e
        rcases hq3e with rfl | rfl
        · exact hu₂Q hq₃
        · exact hne2 rfl
      · exact (not_mem_iff_of_offRel (hall q₃ hq3e)).1 hv hq₃
    have hmem := Network.mem_of_conn (G := G) (W := {q₃})
      (fun e he u hu huW _ _ => by
        rw [Set.mem_singleton_iff] at huW; subst huW; exact absurd hu (hno_edge e he))
      ((G.conn ω).symm' hconn) (Set.mem_singleton q₃)
    rw [Set.mem_singleton_iff] at hmem
    exact hne1 hmem.symm


end OffComponents

end Percolation
