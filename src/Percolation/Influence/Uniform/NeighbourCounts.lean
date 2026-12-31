/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Percolation.Influence.Uniform.Neighbours

/-!
# The mean numbers of neighbours at the fair level

Outline: `GUIDE.md` §11.5. Source: the logarithmic gain for influences, §3 (the spanning-tree bound
(5), and the components without an open hyperedge).

Two counts over all hyperedges `i` of a network with `m` hyperedges, each open with probability
`1/2`:

* **First open neighbours** (`Network.sum_bernExp_card_firstOpen_le`, eq. (5)):
  `∑ᵢ E #firstOpen(i) ≤ 2 m`. For each configuration, a first open neighbour of an open hyperedge
  `i` is determined by the neighbour of `i` on its path to `i` in a spanning forest of the
  intersection graph of the open hyperedges (`Network.interGraph`), so the first open neighbours of
  the open hyperedges are at most twice the open hyperedges (`Network.sum_card_firstOpen_le`).
* **Isolated heavy vertices** (`Network.sum_bernExp_card_isolatedHeavy_le`):
  `∑ᵢ E #isolatedHeavy(i) ≤ (∑ w) / s`, since a vertex on `d` hyperedges contributes
  `d 2^{-(d - 1)} ≤ 1` and at most `(∑ w) / s` vertices have mass at least `s`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

namespace Network

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E] (G : Network V E)
  [Fintype V] {w : V → ℝ}

/-! ### The spanning-tree bound (5) -/

/-- The intersection graph of the open hyperedges: distinct open hyperedges are adjacent when they
share a vertex. -/
def interGraph (ω : E → Bool) : SimpleGraph {e // ω e = true} :=
  SimpleGraph.fromRel fun a b => ¬Disjoint (G.members a.val) (G.members b.val)

omit [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype V] in
/-- Adjacency in the intersection graph of the open hyperedges. -/
theorem interGraph_adj {ω : E → Bool} {a b : {e // ω e = true}} :
    (G.interGraph ω).Adj a b ↔ a ≠ b ∧ ¬Disjoint (G.members a.val) (G.members b.val) := by
  simp only [interGraph, SimpleGraph.fromRel_adj]
  exact and_congr_right fun _ => or_iff_left_of_imp fun h hd => h hd.symm

omit [DecidableEq V] [Fintype E] in
/-- Along a walk of the intersection graph that avoids `i`, the clusters with `i` closed agree. -/
private theorem cluster_eq_of_walk {ω : E → Bool} {F : SimpleGraph {e // ω e = true}}
    (hF : ∀ {a b}, F.Adj a b → ¬Disjoint (G.members a.val) (G.members b.val))
    {i a b : {e // ω e = true}} (p : F.Walk a b) :
    (∀ x ∈ p.support, x ≠ i) →
      G.cluster (Function.update ω i.val false) (G.members a.val) =
        G.cluster (Function.update ω i.val false) (G.members b.val) := by
  induction p with
  | nil => intro _; rfl
  | @cons u v w h q ih =>
    intro hp
    have hopen : ∀ x : {e // ω e = true}, x ≠ i → Function.update ω i.val false x.val = true := by
      intro x hx
      rw [Function.update_of_ne (fun h' => hx (Subtype.ext h'))]
      exact x.property
    have hq : ∀ x ∈ q.support, x ≠ i := fun x hx => hp x (by simp [hx])
    exact (G.cluster_members_eq_of_not_disjoint_cluster (hopen u (hp u (by simp)))
      (hopen v (hp v (by simp))) (fun hd => hF h (hd.mono_right (G.subset_cluster _ _)))).trans
        (ih hq)

/-- The first open neighbours of `i` inject into the `F`-neighbours of `i`, for a spanning forest
`F` of the intersection graph: a first open neighbour is determined by the neighbour `g` on its
path to `i`, since both have the cluster of `g`. -/
private theorem card_firstOpen_le_degree {ω : E → Bool} {F : SimpleGraph {e // ω e = true}}
    [DecidableRel F.Adj] (hF : ∀ {a b}, F.Adj a b → ¬Disjoint (G.members a.val) (G.members b.val))
    (hr : ∀ a b : {e // ω e = true}, a ≠ b → ¬Disjoint (G.members a.val) (G.members b.val) →
      F.Reachable a b)
    (i : {e // ω e = true}) : #(G.firstOpen i.val ω) ≤ F.degree i := by
  classical
  have hopen : ∀ {z}, z ∈ G.firstOpen i.val ω → ω z = true :=
    fun hz => (Finset.mem_filter.1 hz).2.1
  -- the neighbour `g` of `i` on a path from `i` to `z`, the path avoiding `i` after `g`
  have key : ∀ z : {e // ω e = true}, ∃ g : {e // ω e = true}, z.val ∈ G.firstOpen i.val ω →
      F.Adj i g ∧ ∃ p : F.Walk g z, ∀ x ∈ p.support, x ≠ i := by
    intro z
    by_cases hz : z.val ∈ G.firstOpen i.val ω
    · obtain ⟨hnb, -⟩ := Finset.mem_filter.1 hz
      obtain ⟨hne, hdis⟩ := G.mem_nbrs.1 hnb
      have hne' : i ≠ z := fun h => hne (congrArg Subtype.val h).symm
      obtain ⟨p0⟩ := hr i z hne' fun hd => hdis hd.symm
      obtain ⟨q, hq⟩ : ∃ q : F.Walk i z, q.IsPath := ⟨p0.bypass, p0.bypass_isPath⟩
      cases q with
      | nil => exact absurd rfl hne'
      | cons h p =>
        rw [SimpleGraph.Walk.cons_isPath_iff] at hq
        exact ⟨_, fun _ => ⟨h, p, fun x hx hxi => hq.2 (hxi ▸ hx)⟩⟩
    · exact ⟨i, fun h => absurd h hz⟩
  choose g hg using key
  let f : E → {e // ω e = true} := fun e => if h : ω e = true then g ⟨e, h⟩ else i
  have hf : ∀ {e} (he : e ∈ G.firstOpen i.val ω), f e = g ⟨e, hopen he⟩ :=
    fun he => dite_eq_left (hopen he)
  have hmaps : Set.MapsTo f (G.firstOpen i.val ω) (F.neighborFinset i) := by
    intro e he
    have he' : e ∈ G.firstOpen i.val ω := he
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, hf he']
    exact (hg ⟨e, hopen he'⟩ he').1
  have hinj : Set.InjOn f (G.firstOpen i.val ω) := by
    intro e he e' he' hee
    have he0 : e ∈ G.firstOpen i.val ω := he
    have he0' : e' ∈ G.firstOpen i.val ω := he'
    have hgeq : g ⟨e, hopen he0⟩ = g ⟨e', hopen he0'⟩ := by
      rw [← hf he0, ← hf he0']
      exact hee
    obtain ⟨-, p, hp⟩ := hg ⟨e, hopen he0⟩ he0
    obtain ⟨-, p', hp'⟩ := hg ⟨e', hopen he0'⟩ he0'
    have c1 := G.cluster_eq_of_walk hF p hp
    have c2 := G.cluster_eq_of_walk hF p' hp'
    have hc : G.cluster (Function.update ω i.val false) (G.members e) =
        G.cluster (Function.update ω i.val false) (G.members e') := by
      rw [← c1, ← c2, hgeq]
    exact G.eq_of_isFirstOpen (Finset.mem_filter.1 he0).1 (Finset.mem_filter.1 he0').1
      (Finset.mem_filter.1 he0).2 (Finset.mem_filter.1 he0').2 hc
  calc #(G.firstOpen i.val ω) ≤ #(F.neighborFinset i) := Finset.card_le_card_of_injOn f hmaps hinj
    _ = F.degree i := by rw [SimpleGraph.card_neighborFinset_eq_degree]

/-- **The open hyperedges carry few first open neighbours**: summed over the open hyperedges `i`,
the numbers of first open neighbours are at most twice the number of open hyperedges (a spanning
forest of the intersection graph of the open hyperedges: `#firstOpen(i)` is at most the degree
of `i` in the forest). -/
theorem sum_card_firstOpen_le (ω : E → Bool) :
    ∑ i with ω i = true, #(G.firstOpen i ω) ≤ 2 * #{e | ω e = true} := by
  classical
  obtain ⟨F, hFle, hFac, hFreach⟩ := (G.interGraph ω).exists_isAcyclic_reachable_eq_le
  have hF : ∀ {a b}, F.Adj a b → ¬Disjoint (G.members a.val) (G.members b.val) := fun {a b} h =>
    ((G.interGraph_adj).1 (hFle h)).2
  have hr : ∀ a b : {e // ω e = true}, a ≠ b → ¬Disjoint (G.members a.val) (G.members b.val) →
      F.Reachable a b := fun a b hab hd => by
    rw [hFreach]
    exact SimpleGraph.Adj.reachable (G.interGraph_adj.2 ⟨hab, hd⟩)
  have hsum : ∑ i with ω i = true, #(G.firstOpen i ω) =
      ∑ i : {e // ω e = true}, #(G.firstOpen i.val ω) :=
    Finset.sum_subtype (Finset.univ.filter fun e => ω e = true) (fun x => by simp)
      (fun i => #(G.firstOpen i ω))
  have hcard : #{e | ω e = true} = Fintype.card {e // ω e = true} :=
    (Fintype.card_subtype _).symm
  have hedges : #F.edgeFinset ≤ Fintype.card {e // ω e = true} := by
    have h := hFac.ncard_edgeSet_add_card_connectedComponent
    have h2 : Nat.card {e // ω e = true} = Fintype.card {e // ω e = true} :=
      Nat.card_eq_fintype_card
    have h3 : F.edgeSet.ncard = #F.edgeFinset := by
      rw [SimpleGraph.edgeFinset_card, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    omega
  rw [hsum, hcard]
  calc ∑ i : {e // ω e = true}, #(G.firstOpen i.val ω)
      ≤ ∑ i : {e // ω e = true}, F.degree i :=
        Finset.sum_le_sum fun i _ => G.card_firstOpen_le_degree hF hr i
    _ = 2 * #F.edgeFinset := F.sum_degrees_eq_twice_card_edges
    _ ≤ 2 * Fintype.card {e // ω e = true} := Nat.mul_le_mul_left 2 hedges

/-- The state of `i` does not change the number of first open neighbours of `i`. -/
private theorem dependsOn_card_firstOpen (i : E) :
    DependsOn (fun ω => (#(G.firstOpen i ω) : ℝ)) ({i}ᶜ : Set E) := fun ω ω' h => by
  have hu : Function.update ω i false = Function.update ω' i false := funext fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simpa [hj] using h j hj
  simp only [← G.firstOpen_update i ω false, ← G.firstOpen_update i ω' false, hu]

/-- **(5)**: `∑ᵢ E_{1/2} #firstOpen(i) ≤ 2 m`, the sum of the expected numbers of open components
that meet the hyperedges. -/
theorem sum_bernExp_card_firstOpen_le :
    ∑ i, bernExp (fun _ => 1 / 2) (fun ω => (#(G.firstOpen i ω) : ℝ)) ≤ 2 * Fintype.card E := by
  have hp : IsBias (fun _ : E => (1 / 2 : ℝ)) := fun _ => ⟨by norm_num, by norm_num⟩
  have hterm : ∀ i : E, bernExp (fun _ => 1 / 2) (fun ω => (#(G.firstOpen i ω) : ℝ)) =
      2 * bernExp (fun _ => 1 / 2) (fun ω => bitInd (ω i) * (#(G.firstOpen i ω) : ℝ)) := by
    intro i
    have hbit : DependsOn (fun ω : E → Bool => bitInd (ω i)) ({i} : Set E) :=
      fun _ _ h => congrArg bitInd (h i (Set.mem_singleton i))
    rw [bernExp_mul_of_dependsOn _ disjoint_compl_right hbit (G.dependsOn_card_firstOpen i),
      bernExp_bit]
    ring
  have hpt : ∀ ω : E → Bool, ∑ i, bitInd (ω i) * (#(G.firstOpen i ω) : ℝ) ≤
      2 * ∑ e, bitInd (ω e) := by
    intro ω
    have h1 : ∑ i, bitInd (ω i) * (#(G.firstOpen i ω) : ℝ) =
        ((∑ i with ω i = true, #(G.firstOpen i ω) : ℕ) : ℝ) := by
      rw [Nat.cast_sum, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      cases ω i <;> simp [bitInd]
    have h2 : ∑ e, bitInd (ω e) = (#{e | ω e = true} : ℝ) := by
      rw [Finset.natCast_card_filter]
      refine sum_congr rfl fun e _ => ?_
      cases ω e <;> simp [bitInd]
    rw [h1, h2]
    exact_mod_cast G.sum_card_firstOpen_le ω
  have hB : bernExp (fun _ : E => (1 / 2 : ℝ)) (fun ω => ∑ e, bitInd (ω e)) =
      (Fintype.card E : ℝ) * (1 / 2) := by
    rw [bernExp_finset_sum]
    simp only [bernExp_bit, sum_const, card_univ, nsmul_eq_mul]
  calc ∑ i, bernExp (fun _ => 1 / 2) (fun ω => (#(G.firstOpen i ω) : ℝ))
      = ∑ i, 2 * bernExp (fun _ => 1 / 2) (fun ω => bitInd (ω i) * (#(G.firstOpen i ω) : ℝ)) :=
        sum_congr rfl fun i _ => hterm i
    _ = 2 * bernExp (fun _ => 1 / 2)
          (fun ω => ∑ i, bitInd (ω i) * (#(G.firstOpen i ω) : ℝ)) := by
        rw [← mul_sum, bernExp_finset_sum]
    _ ≤ 2 * bernExp (fun _ => 1 / 2) (fun ω => 2 * ∑ e, bitInd (ω e)) :=
        mul_le_mul_of_nonneg_left (bernExp_mono hp hpt) (by norm_num)
    _ = 4 * bernExp (fun _ => 1 / 2) (fun ω => ∑ e, bitInd (ω e)) := by
        rw [bernExp_const_mul]
        ring
    _ = 2 * Fintype.card E := by
        rw [hB]
        ring

/-! ### Isolated heavy vertices -/

omit [Fintype V] in
/-- At a vertex `v` on `d` hyperedges, the mean number of hyperedges `i` at `v` such that every
other hyperedge at `v` is closed is `d (1/2)^{d - 1} ≤ 1`. -/
private theorem bernExp_card_lonely_le (v : V) :
    bernExp (fun _ : E => (1 / 2 : ℝ)) (fun ω => ∑ i, if v ∈ G.members i ∧
      ∀ e, e ≠ i → ω e = true → v ∉ G.members e then (1 : ℝ) else 0) ≤ 1 := by
  set D : Finset E := {e | v ∈ G.members e} with hD
  have hterm : ∀ i : E, bernExp (fun _ : E => (1 / 2 : ℝ)) (fun ω => if v ∈ G.members i ∧
      ∀ e, e ≠ i → ω e = true → v ∉ G.members e then (1 : ℝ) else 0) =
        if i ∈ D then (1 / 2 : ℝ) ^ (#D - 1) else 0 := fun i => by
    by_cases hi : v ∈ G.members i
    · have hiD : i ∈ D := by simpa [hD] using hi
      have hset : ∀ ω : E → Bool, (v ∈ G.members i ∧ ∀ e, e ≠ i → ω e = true →
          v ∉ G.members e) ↔ ∀ e ∈ D.erase i, ω e = false := fun ω => by
        simp only [hi, true_and, hD, mem_erase, mem_filter, mem_univ, and_imp]
        refine forall₂_congr fun e _ => ?_
        rw [← Bool.not_eq_true]
        exact imp_not_comm
      simp only [hset]
      rw [bernExp_ite_one, bernProb_forall_mem_false, prod_const, card_erase_of_mem hiD,
        ite_eq_left hiD]
      norm_num
    · simp [hi, hD, bernExp_const]
  rw [bernExp_finset_sum]
  simp only [hterm]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos #D with h0 | hpos
  · simp [h0]
  · obtain ⟨k, hk⟩ : ∃ k, #D = k + 1 := ⟨#D - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, one_div_pow, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast Nat.lt_two_pow_self

/-- **Few isolated heavy vertices**: `∑ᵢ E_{1/2} #isolatedHeavy(i) ≤ (∑ w) / s` for `s > 0`. -/
theorem sum_bernExp_card_isolatedHeavy_le (hw : ∀ v, 0 ≤ w v) {s : ℝ} (hs : 0 < s) :
    ∑ i, bernExp (fun _ => 1 / 2) (fun ω => (#(G.isolatedHeavy w s i ω) : ℝ)) ≤
      (∑ v, w v) / s := by
  -- count the pairs of a heavy vertex and a hyperedge by the vertex
  have hcount : ∀ ω : E → Bool, ∑ i, (#(G.isolatedHeavy w s i ω) : ℝ) =
      ∑ v with s ≤ w v, ∑ i, if v ∈ G.members i ∧ ∀ e, e ≠ i → ω e = true → v ∉ G.members e
        then (1 : ℝ) else 0 := fun ω => by
    simp only [sum_boole, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact sum_comm' fun i v => by simp [isolatedHeavy, and_left_comm, and_comm]
  calc ∑ i, bernExp (fun _ => 1 / 2) (fun ω => (#(G.isolatedHeavy w s i ω) : ℝ))
      = ∑ v with s ≤ w v, bernExp (fun _ => 1 / 2) (fun ω => ∑ i, if v ∈ G.members i ∧
          ∀ e, e ≠ i → ω e = true → v ∉ G.members e then (1 : ℝ) else 0) := by
        rw [← bernExp_finset_sum, ← bernExp_finset_sum]
        exact bernExp_congr _ hcount
    _ ≤ ∑ v with s ≤ w v, w v / s := sum_le_sum fun v hv =>
        (G.bernExp_card_lonely_le v).trans ((one_le_div hs).2 (mem_filter.1 hv).2)
    _ ≤ ∑ v, w v / s :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ => div_nonneg (hw v) hs.le
    _ = (∑ v, w v) / s := (sum_div _ _ _).symm

end Network

end Percolation
