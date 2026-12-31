/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Arms.PretrialCompat
public import Percolation.Influence.Uniform.NeighbourCounts
public import Percolation.Tools.Combinatorics.VertexDeletion

/-!
# Counting the trials that meet an open neighbour

Reinsert the contact edge. Its trials inject into the components meeting it after deletion
in the intersection graph, with one extra slot for the target itself. The argument allows
several neighbours at one port. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Finset Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [DecidableEq E] {G : Network V E} {ω : E → Bool}
  {i : {e // ω e = true}} {t p q : V} {γ : ArmState (PortLabel V E) V E}

/-- With the contact reinserted, count a trial if the seed is the target or lies on
another open edge. The interior is tested with the contact still absent. -/
def Charged (G : Network V E) (t : V) (γ : ArmState (PortLabel V E) V E) (ω : E → Bool) : Prop :=
  ω γ.label.edge = true ∧ γ.Interior (Function.update ω γ.label.edge false) ∧
    (γ.seed = t ∨ ∃ f, f ≠ γ.label.edge ∧ ω f = true ∧ γ.seed ∈ G.members f)

/-- The contact is occupied on the charged event. -/
theorem Charged.opened (h : Charged G t γ ω) : ω γ.label.edge = true := h.1

private def Codes (G : Network V E) (i : {e // ω e = true}) (t p : V) :
    Option ↥((G.interGraph ω).adjComponents i) → Prop
  | none => p = t
  | some C => ∃ f : {f : {e // ω e = true} // f ≠ i}, p ∈ G.members f.val.val ∧
      ((G.interGraph ω).induce {w | w ≠ i}).connectedComponentMk f = C.val

private theorem Charged.exists_code (h : Charged G t γ ω) (he : γ.label.edge = i.val)
    (hm : γ.seed ∈ G.members γ.label.edge) : ∃ c, Codes G i t γ.seed c := by
  rcases h.2.2 with ht | ⟨f, hf, ho, hp⟩
  · exact ⟨none, ht⟩
  rw [he] at hf hm
  let v : {e // ω e = true} := ⟨f, ho⟩
  have hn : v ≠ i := fun hvi => hf (congrArg Subtype.val hvi)
  have ha : (G.interGraph ω).Adj i v :=
    G.interGraph_adj.mpr ⟨hn.symm, not_disjoint_iff.mpr ⟨_, hm, hp⟩⟩
  exact ⟨some ⟨_, (SimpleGraph.connectedComponentMk_mem_adjComponents_iff
    (w := ⟨v, hn⟩)).mpr ha.reachable⟩, ⟨v, hn⟩, hp, rfl⟩

variable [Fintype V]

private theorem cluster_eq_of_deleted_path {f g : {f : {e // ω e = true} // f ≠ i}}
    (h : ((G.interGraph ω).induce {w | w ≠ i}).Reachable f g) :
    G.cluster (Function.update ω i.val false) (G.members f.val.val) =
      G.cluster (Function.update ω i.val false) (G.members g.val.val) := by
  have ho (v : {f : {e // ω e = true} // f ≠ i}) :
      Function.update ω i.val false v.val.val = true := by
    rw [Function.update_of_ne (fun he => v.property (Subtype.ext he))]
    exact v.val.property
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ ha ih =>
    have hd := (G.interGraph_adj.mp (SimpleGraph.induce_adj.mp ha)).2
    exact ih.trans (G.cluster_members_eq_of_not_disjoint_cluster (ho _) (ho _)
      fun hdis => hd (hdis.mono_right (G.subset_cluster _ _)))

omit [Fintype V] in
private theorem Codes.conn [Finite V] {c : Option ↥((G.interGraph ω).adjComponents i)}
    (h : Codes G i t p c) (h' : Codes G i t q c) :
    G.conn (Function.update ω i.val false) p q := by
  cases c with
  | none =>
    change p = t at h
    change q = t at h'
    rw [h, h']
  | some C =>
    let := Fintype.ofFinite V
    obtain ⟨f, hp, hf⟩ := h
    obtain ⟨g, hq, hg⟩ := h'
    have he := cluster_eq_of_deleted_path (SimpleGraph.ConnectedComponent.exact
      (hf.trans hg.symm))
    have ho : Function.update ω i.val false f.val.val = true := by
      rw [Function.update_of_ne (fun hfi => f.property (Subtype.ext hfi))]
      exact f.val.property
    rw [← Network.mem_cluster_singleton, ← G.cluster_members_eq_of_mem ho hp, he]
    exact G.subset_cluster _ _ hq

variable [LinearOrder V] [Fintype E] {a b : V} {arm : Bool}

private theorem card_charged_fiber (S : Finset (ArmState (PortLabel V E) V E))
    (hS : ∀ γ ∈ S, IsPretrial G a b arm γ ∧ Charged G (if arm then b else a) γ ω)
    (i : {e // ω e = true}) :
    #{γ ∈ S | γ.label.edge = i.val} ≤ ((G.interGraph ω).adjComponents i).ncard + 1 := by
  classical
  let D := S.filter fun γ => γ.label.edge = i.val
  have spec (γ : D) : IsPretrial G a b arm γ.val ∧
      γ.val.Interior (Function.update ω i.val false) ∧ γ.val.label.edge = i.val := by
    obtain ⟨hm, he⟩ := mem_filter.mp γ.property
    obtain ⟨h, hc⟩ := hS _ hm
    exact ⟨h, he ▸ hc.2.1, he⟩
  have hcode (γ : D) : ∃ c, Codes G i (if arm then b else a) γ.val.seed c := by
    obtain ⟨h, hi, he⟩ := spec γ
    exact (hS _ (mem_filter.mp γ.property).1).2.exists_code he (h.firstPort hi).1
  choose code hcode using hcode
  have hinj : Function.Injective code := by
    intro γ δ hcd
    obtain ⟨h, hi, he⟩ := spec γ
    obtain ⟨h', hi', he'⟩ := spec δ
    exact Subtype.ext (h.eq_of_conn h' hi hi' (he.trans he'.symm)
      ((hcode γ).conn (hcd.symm ▸ hcode δ)))
  let := Fintype.ofFinite ((G.interGraph ω).adjComponents i)
  have h := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_coe, Fintype.card_option, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq] at h
  exact h

/-- All simultaneously charged histories of either arm cost at most three per open edge. -/
theorem card_charged_le (S : Finset (ArmState (PortLabel V E) V E))
    (hS : ∀ γ ∈ S, IsPretrial G a b arm γ ∧ Charged G (if arm then b else a) γ ω) :
    #S ≤ 3 * #{e | ω e = true} := by
  have hm : Set.MapsTo (fun γ : ArmState (PortLabel V E) V E => γ.label.edge) ↑S
      ↑({e | ω e = true} : Finset E) :=
    fun γ h => mem_filter.mpr ⟨mem_univ _, (hS γ h).2.opened⟩
  rw [card_eq_sum_card_fiberwise hm,
    sum_subtype (p := fun e => ω e = true) (F := inferInstance) {e | ω e = true}
      (fun e => by simp)
      (fun e => #{γ ∈ S | γ.label.edge = e})]
  refine (sum_le_sum fun i _ => card_charged_fiber S hS i).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one, ← Fintype.card_subtype]
  have h := (G.interGraph ω).sum_adj_components_le_two_mul_card
  rw [Nat.card_eq_fintype_card] at h
  exact (Nat.add_le_add_right h _).trans_eq (by rw [← Nat.succ_mul])

end Percolation.Influence.HyperedgeClock
