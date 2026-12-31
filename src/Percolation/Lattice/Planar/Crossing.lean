/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Phase.PathStep
public import Percolation.Lattice.Planar.RectPotential

/-!
# Open walks and crossings of rectangles

Outline: `GUIDE.md` §12.15a.

* `SimpleGraph.Walk.exists_subwalk_between`: a walk between two levels of an integer function that
  changes by at most one along the edges.
* `Lattice.bondEdge`, `Lattice.IsOpenWalk`: a bond as an edge of the nearest-neighbour graph, and
  the walks in `ℤ^d` whose bonds are open. A connection inside a set `S` is an open walk in `S`
  (`Lattice.IsOpenWalk.conn_inside`, `Lattice.exists_isOpenWalk_of_conn_inside`).
* `Lattice.conn_bondNetwork_restrict`: the connections inside `S` in the network of the bonds
  inside `S`.
* `Lattice.crossEvent S A B`: some site of `A` is joined to some site of `B` inside `S`. This is an
  increasing measurable event that depends only on the bonds inside `S`.
* `Lattice.planeHorizCross`, `Lattice.planeVertCross`: the open crossings of a rectangle of `ℤ²`
  from left to right and from below to above.
* `Lattice.rectCrossProb p W l`: the probability `H_p(W, l)` of an open crossing of a rectangle with
  the width `W` and the height `l`. It does not depend on the position
  (`Lattice.measureReal_planeHorizCross`, `Lattice.measureReal_planeVertCross`), decreases in `W`
  and increases in `l` (`Lattice.rectCrossProb_le_rectCrossProb`).
-/

@[expose] public section

open BernoulliCube MeasureTheory SimpleGraph

namespace SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V}

/-- The prefix of a walk up to its first vertex at level `b`, for a function `f` that rises by at
most one along each edge. -/
private theorem exists_prefix_first_eq {V : Type*} {G : SimpleGraph V} {f : V → ℤ}
    (hf : ∀ u v, G.Adj u v → f v ≤ f u + 1) {b : ℤ} {x y : V}
    (w : G.Walk x y) (hx : f x ≤ b) (hy : b ≤ f y) :
    ∃ (v : V) (w' : G.Walk x v), f v = b ∧
      (∀ z ∈ w'.support, z ∈ w.support ∧ f z ≤ b) ∧
      (∀ e ∈ w'.edges, e ∈ w.edges) ∧
      (∀ p q, s(p, q) ∈ w'.edges → f p < b ∨ f q < b) := by
  induction w with
  | nil => exact ⟨_, .nil, le_antisymm hx hy, by simp [hx], by simp, by simp⟩
  | @cons u v z huv w ih =>
    rcases hx.eq_or_lt with hxb | hlt
    · exact ⟨u, .nil, hxb, by simp [hxb], by simp, by simp⟩
    · have hv : f v ≤ b := by have := hf u v huv; omega
      obtain ⟨v', w', hv', hsupp, hedges, hlt_edge⟩ := ih hv hy
      refine ⟨v', .cons huv w', hv', fun t ht => ?_, fun e he => ?_, fun p q hpq => ?_⟩
      · rw [Walk.support_cons, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact ⟨Walk.start_mem_support _, hx⟩
        · exact ⟨List.mem_cons_of_mem _ (hsupp t ht).1, (hsupp t ht).2⟩
      · rw [Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hedges e he)
      · rw [Walk.edges_cons, List.mem_cons] at hpq
        rcases hpq with h | h
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .inl hlt
          · exact .inr hlt
        · exact hlt_edge p q h

/-- **A walk between two levels.** Let the integer function `f` change by at most one along the
edges. A walk from a vertex below the level `a` to a vertex above the level `b ≥ a` contains a walk
from the level `a` to the level `b` that stays between the levels and has no edge inside one of the
two levels. -/
theorem exists_subwalk_between {f : V → ℤ} (hf : ∀ u v, G.Adj u v → f v ≤ f u + 1) {a b : ℤ}
    (hab : a ≤ b) {x y : V} (w : G.Walk x y) (hx : f x ≤ a) (hy : b ≤ f y) :
    ∃ (u v : V) (w' : G.Walk u v), f u = a ∧ f v = b ∧
      (∀ z ∈ w'.support, z ∈ w.support ∧ a ≤ f z ∧ f z ≤ b) ∧ (∀ e ∈ w'.edges, e ∈ w.edges) ∧
      ∀ p q, s(p, q) ∈ w'.edges → (a < f p ∨ a < f q) ∧ (f p < b ∨ f q < b) := by
  obtain ⟨v, w₁, hv, hsupp₁, hedges₁, hlt₁⟩ := exists_prefix_first_eq hf w (hx.trans hab) hy
  let g : V → ℤ := fun z => -f z
  have hfneg : ∀ p q, G.Adj p q → g q ≤ g p + 1 := fun p q h => by
    have := hf q p h.symm
    dsimp only [g]
    omega
  obtain ⟨u, w₂, hu, hsupp₂, hedges₂, hlt₂⟩ :=
    exists_prefix_first_eq (f := g) hfneg (b := -a) w₁.reverse
      (by dsimp only [g]; omega) (by dsimp only [g]; omega)
  refine ⟨u, v, w₂.reverse, by dsimp only [g] at hu; omega, hv, fun z hz => ?_, fun e he => ?_,
    fun p q hpq => ?_⟩
  · rw [Walk.support_reverse, List.mem_reverse] at hz
    have h2 := hsupp₂ z hz
    rw [Walk.support_reverse, List.mem_reverse] at h2
    have h1 := hsupp₁ z h2.1
    dsimp only [g] at h2
    exact ⟨h1.1, by omega, h1.2⟩
  · rw [Walk.edges_reverse, List.mem_reverse] at he
    have h2 := hedges₂ e he
    rw [Walk.edges_reverse, List.mem_reverse] at h2
    exact hedges₁ e h2
  · rw [Walk.edges_reverse, List.mem_reverse] at hpq
    have h2 := hlt₂ p q hpq
    dsimp only [g] at h2
    have he₁ : s(p, q) ∈ w₁.edges := by
      have := hedges₂ _ hpq
      rwa [Walk.edges_reverse, List.mem_reverse] at this
    have h1 := hlt₁ p q he₁
    exact ⟨by omega, h1⟩

end SimpleGraph.Walk

namespace Percolation.Lattice

variable {d : ℕ} {ω ω' : Bond d → Bool}

/-! ### Open walks -/

/-- The edge of the nearest-neighbour graph that belongs to a bond. -/
def bondEdge (e : Bond d) : Sym2 (Site d) := s(e.1, e.1 + step e.2)

/-- Unfolding of `Lattice.bondEdge`. -/
theorem bondEdge_def (e : Bond d) : bondEdge e = s(e.1, e.1 + step e.2) := rfl

/-- The ends of a bond are the ends of its edge. -/
theorem mem_bondEdge {e : Bond d} {x : Site d} : x ∈ bondEdge e ↔ x ∈ (network d).members e := by
  rw [bondEdge_def, members_network, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]

/-- The edge of a bond whose two different ends are `x` and `y` is `s(x, y)`. -/
private theorem bondEdge_eq_of_mem {e : Bond d} {x y : Site d} (hx : x ∈ (network d).members e)
    (hy : y ∈ (network d).members e) (hxy : x ≠ y) : bondEdge e = s(x, y) := by
  have hx' : x ∈ s(e.1, e.1 + step e.2) := mem_bondEdge.2 hx
  have hy' : y ∈ s(e.1, e.1 + step e.2) := mem_bondEdge.2 hy
  rw [Sym2.mem_iff] at hx' hy'
  rw [bondEdge_def]
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hxy

/-- A bond is determined by its edge. -/
theorem bondEdge_injective : Function.Injective (bondEdge : Bond d → Sym2 (Site d)) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  simp only [bondEdge_def, Sym2.eq_iff] at h
  rcases h with ⟨rfl, h⟩ | ⟨h1, h2⟩
  · obtain rfl := step_injective (add_left_cancel h)
    rfl
  · exfalso
    have hsum : step j + step i = 0 :=
      add_left_cancel (a := y) (by rw [add_zero, ← add_assoc, ← h1, h2])
    have h0 := congrFun hsum j
    rw [Pi.add_apply, step_self, Pi.zero_apply, step_apply] at h0
    split_ifs at h0 <;> omega

/-- The edges of the nearest-neighbour graph are the edges of the bonds. -/
theorem exists_bondEdge_eq {e : Sym2 (Site d)} (he : e ∈ (graph d).edgeSet) :
    ∃ b, bondEdge b = e := by
  induction e using Sym2.ind with
  | mk x y =>
    obtain ⟨i, rfl | rfl⟩ := graph_adj.1 ((graph d).mem_edgeSet.1 he)
    · exact ⟨(x, i), rfl⟩
    · exact ⟨(y, i), by rw [bondEdge_def]; exact Sym2.eq_swap⟩

/-- The bonds passed by the walk are open. -/
def IsOpenWalk (ω : Bond d → Bool) {u v : Site d} (w : (graph d).Walk u v) : Prop :=
  ∀ e, bondEdge e ∈ w.edges → ω e = true

variable {u v u' v' x : Site d} {w : (graph d).Walk u v} {w' : (graph d).Walk u' v'}
  {S A B S' A' B' : Set (Site d)}

/-- A walk is open if all its edges belong to an open walk. -/
theorem IsOpenWalk.of_edges_subset (hw : IsOpenWalk ω w) (h : ∀ e ∈ w'.edges, e ∈ w.edges) :
    IsOpenWalk ω w' :=
  fun e he => hw e (h _ he)

/-- The reverse of an open walk is open. -/
theorem IsOpenWalk.reverse (hw : IsOpenWalk ω w) : IsOpenWalk ω w.reverse :=
  hw.of_edges_subset fun e he => by simpa using he

/-- An open walk in `S` joins its ends inside `S`. -/
theorem IsOpenWalk.conn_inside (hw : IsOpenWalk ω w) (hS : ∀ z ∈ w.support, z ∈ S) :
    (network d).conn ((network d).inside S ω) u v := by
  induction w with
  | nil => exact ((network d).conn _).refl' _
  | @cons a b c hab p ih =>
    obtain ⟨e, he⟩ : ∃ e : Bond d, bondEdge e = s(a, b) :=
      exists_bondEdge_eq ((graph d).mem_edgeSet.2 hab)
    have hopen : ω e = true := hw e (by simp [he])
    have hmem : ∀ z, z ∈ (network d).members e ↔ z = a ∨ z = b := fun z => by
      rw [← mem_bondEdge, he, Sym2.mem_iff]
    have hsub : ((network d).members e : Set (Site d)) ⊆ S := fun z hz => by
      rcases (hmem z).1 (Finset.mem_coe.1 hz) with rfl | rfl
      · exact hS _ (by simp)
      · exact hS _ (by simp)
    have hab' : (network d).conn ((network d).inside S ω) a b :=
      Network.conn_of_mem_members (Network.inside_eq_true.2 ⟨hopen, hsub⟩)
        ((hmem a).2 (.inl rfl)) ((hmem b).2 (.inr rfl))
    exact ((network d).conn _).trans' hab'
      (ih (hw.of_edges_subset fun f hf => by simp [hf]) fun z hz => hS z (by simp [hz]))

/-- An open walk in `S` joins its start to each of its sites inside `S`. -/
theorem IsOpenWalk.conn_inside_of_mem (hw : IsOpenWalk ω w) (hS : ∀ z ∈ w.support, z ∈ S)
    (hx : x ∈ w.support) : (network d).conn ((network d).inside S ω) u x := by
  classical
  exact (hw.of_edges_subset (w' := w.takeUntil x hx)
    fun e he => w.edges_takeUntil_subset_edges hx he).conn_inside
      fun z hz => hS z (w.support_takeUntil_subset_support hx hz)

/-- An open walk joins its start to each of its sites. -/
theorem IsOpenWalk.conn_of_mem (hw : IsOpenWalk ω w) (hx : x ∈ w.support) :
    (network d).conn ω u x :=
  Network.conn_of_conn_inside _ (hw.conn_inside_of_mem (S := Set.univ) (fun _ _ => trivial) hx)

/-- A connection inside `S` is realized by an open walk in `S`. -/
theorem exists_isOpenWalk_of_conn_inside (hu : u ∈ S)
    (h : (network d).conn ((network d).inside S ω) u v) :
    ∃ w : (graph d).Walk u v, (∀ z ∈ w.support, z ∈ S) ∧ IsOpenWalk ω w := by
  rw [Network.conn_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨.nil, by simp [hu], by intro e he; simp at he⟩
  | @tail x y _ hxy ih =>
    obtain ⟨w, hwS, hwe⟩ := ih
    obtain ⟨e, he, hxe, hye⟩ := hxy
    rw [Network.inside_eq_true] at he
    have hyS : y ∈ S := he.2 (Finset.mem_coe.2 hye)
    rcases eq_or_ne x y with rfl | hne
    · exact ⟨w, hwS, hwe⟩
    · have hadj : (graph d).Adj x y := (network d).openGraph_adj.2 ⟨hne, e, rfl, hxe, hye⟩
      refine ⟨w.concat hadj, fun z hz => ?_, fun b hb => ?_⟩
      · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hwS z hz
        · exact hyS
      · rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | hb
        · exact hwe b hb
        · obtain rfl := bondEdge_injective ((bondEdge_eq_of_mem hxe hye hne).trans hb.symm)
          exact he.1

/-- A connection is realized by an open walk. -/
theorem exists_isOpenWalk_of_conn (h : (network d).conn ω u v) :
    ∃ w : (graph d).Walk u v, IsOpenWalk ω w := by
  obtain ⟨w, -, hw⟩ := exists_isOpenWalk_of_conn_inside (S := Set.univ) (Set.mem_univ u)
    (show (network d).conn ((network d).inside Set.univ ω) u v by rwa [(network d).inside_univ])
  exact ⟨w, hw⟩

/-- The connections in the network of the bonds inside a set `S` are the connections inside `S`. -/
theorem conn_bondNetwork_restrict {F : Finset (Bond d)}
    (hF : ∀ e, e ∈ F ↔ ((network d).members e : Set (Site d)) ⊆ S) (ω : Bond d → Bool) :
    (bondNetwork F).conn (F.restrict ω) = (network d).conn ((network d).inside S ω) := by
  have hin : (bondNetwork F).inside S (F.restrict ω) = F.restrict ω := by
    funext e
    have hS : ((network d).members e.val : Set (Site d)) ⊆ S := (hF e.val).1 e.property
    rw [Bool.eq_iff_iff, Network.inside_eq_true]
    exact ⟨fun h => h.1, fun h => ⟨h, hS⟩⟩
  have h : (bondNetwork F).conn ((bondNetwork F).inside S (F.restrict ω)) =
      (network d).conn ((network d).inside S ω) :=
    (network d).conn_inside_comp (W := S) (fun e he _ => (hF e).2 he) ω
  rw [hin] at h
  exact h

/-! ### Crossing events -/

/-- The event that some site of `A` is joined to some site of `B` inside `S`. -/
def crossEvent (S A B : Set (Site d)) : Set (Bond d → Bool) :=
  {ω | ∃ u ∈ A, ∃ v ∈ B, (network d).conn ((network d).inside S ω) u v}

/-- Membership in a crossing event. -/
theorem mem_crossEvent : ω ∈ crossEvent S A B ↔
    ∃ u ∈ A, ∃ v ∈ B, (network d).conn ((network d).inside S ω) u v :=
  Iff.rfl

/-- A crossing is realized by an open walk. -/
theorem mem_crossEvent_iff_exists_walk (hA : A ⊆ S) : ω ∈ crossEvent S A B ↔
    ∃ u ∈ A, ∃ v ∈ B, ∃ w : (graph d).Walk u v, (∀ z ∈ w.support, z ∈ S) ∧ IsOpenWalk ω w :=
  exists_congr fun _ => and_congr_right fun hu => exists_congr fun _ => and_congr_right fun _ =>
    ⟨exists_isOpenWalk_of_conn_inside (hA hu), fun ⟨_, hS, hw⟩ => hw.conn_inside hS⟩

/-- Crossing events are increasing. -/
theorem isUpperSet_crossEvent (S A B : Set (Site d)) : IsUpperSet (crossEvent S A B) :=
  fun _ _ h ⟨u, hu, v, hv, hc⟩ =>
    ⟨u, hu, v, hv, (network d).conn_mono ((network d).inside_mono S h) hc⟩

/-- Crossing events are measurable. -/
theorem measurableSet_crossEvent (S A B : Set (Site d)) : MeasurableSet (crossEvent S A B) := by
  have h : crossEvent S A B = ⋃ u : Site d, ⋃ v : Site d, ⋃ _ : u ∈ A, ⋃ _ : v ∈ B,
      {ω | (network d).conn ((network d).inside S ω) u v} := by
    ext ω
    simp only [mem_crossEvent, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨u, hu, v, hv, hc⟩ => ⟨u, v, hu, hv, hc⟩,
      fun ⟨u, v, hu, hv, hc⟩ => ⟨u, hu, v, hv, hc⟩⟩
  rw [h]
  exact .iUnion fun u => .iUnion fun v => .iUnion fun _ => .iUnion fun _ =>
    (network d).measurableSet_setOf_conn_inside S u v

/-- A crossing event depends only on the bonds inside `S`. -/
theorem dependsOn_crossEvent (S A B : Set (Site d)) :
    DependsOn (· ∈ crossEvent S A B) {e | ((network d).members e : Set (Site d)) ⊆ S} := by
  intro ω ω' h
  have hi := (network d).dependsOn_inside S h
  simp only [mem_crossEvent]
  rw [hi]

/-- A translation carries the ends of a bond to the ends of the translated bond. -/
theorem add_mem_members_iff (a : Site d) (e : Bond d) (v : Site d) :
    a + v ∈ (network d).members ((Equiv.addLeft a).prodCongr (.refl (Fin d)) e) ↔
      v ∈ (network d).members e := by
  simp only [members_network, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.coe_addLeft,
    Equiv.coe_refl, id_eq, Finset.mem_insert, Finset.mem_singleton, add_right_inj, add_assoc]

/-- An isomorphism of the lattice carries crossing events to crossing events. -/
theorem mem_crossEvent_image_iff (f : Site d ≃ Site d) (g : Bond d ≃ Bond d)
    (h : ∀ e v, f v ∈ (network d).members (g e) ↔ v ∈ (network d).members e) :
    ω ∈ crossEvent (f '' S) (f '' A) (f '' B) ↔ ω ∘ g ∈ crossEvent S A B := by
  simp only [mem_crossEvent, Set.exists_mem_image]
  refine exists_congr fun u => and_congr_right fun _ => exists_congr fun v =>
    and_congr_right fun _ => ?_
  exact Network.conn_inside_relabel (G := network d) (G' := network d) f g h S ω u v

/-! ### Crossings of rectangles -/

section Plane

variable {x₀ y₀ : ℤ} {W l : ℕ} {ω : Bond 2 → Bool}

/-- The event of an open crossing of `[x₀, x₀ + W] × [y₀, y₀ + l]` from the left to the right
side. -/
def planeHorizCross (x₀ y₀ : ℤ) (W l : ℕ) : Set (Bond 2 → Bool) :=
  crossEvent (planeRect x₀ y₀ W l) {v ∈ planeRect x₀ y₀ W l | v 0 = x₀}
    {v ∈ planeRect x₀ y₀ W l | v 0 = x₀ + W}

/-- The event of an open crossing of `[x₀, x₀ + W] × [y₀, y₀ + l]` from the lower to the upper
side. -/
def planeVertCross (x₀ y₀ : ℤ) (W l : ℕ) : Set (Bond 2 → Bool) :=
  crossEvent (planeRect x₀ y₀ W l) {v ∈ planeRect x₀ y₀ W l | v 1 = y₀}
    {v ∈ planeRect x₀ y₀ W l | v 1 = y₀ + l}

/-- A horizontal crossing is realized by an open walk. -/
theorem mem_planeHorizCross_iff : ω ∈ planeHorizCross x₀ y₀ W l ↔
    ∃ (u v : Site 2) (w : (graph 2).Walk u v), u 0 = x₀ ∧ v 0 = x₀ + W ∧
      (∀ z ∈ w.support, z ∈ planeRect x₀ y₀ W l) ∧ IsOpenWalk ω w := by
  have hA : {v ∈ planeRect x₀ y₀ W l | v 0 = x₀} ⊆ planeRect x₀ y₀ W l := fun _ hv => hv.1
  rw [planeHorizCross, mem_crossEvent_iff_exists_walk hA]
  constructor
  · rintro ⟨u, ⟨-, hu⟩, v, ⟨-, hv⟩, w, hS, hw⟩
    exact ⟨u, v, w, hu, hv, hS, hw⟩
  · rintro ⟨u, v, w, hu, hv, hS, hw⟩
    exact ⟨u, ⟨hS _ w.start_mem_support, hu⟩, v, ⟨hS _ w.end_mem_support, hv⟩, w, hS, hw⟩

/-- A vertical crossing is realized by an open walk. -/
theorem mem_planeVertCross_iff : ω ∈ planeVertCross x₀ y₀ W l ↔
    ∃ (u v : Site 2) (w : (graph 2).Walk u v), u 1 = y₀ ∧ v 1 = y₀ + l ∧
      (∀ z ∈ w.support, z ∈ planeRect x₀ y₀ W l) ∧ IsOpenWalk ω w := by
  have hA : {v ∈ planeRect x₀ y₀ W l | v 1 = y₀} ⊆ planeRect x₀ y₀ W l := fun _ hv => hv.1
  rw [planeVertCross, mem_crossEvent_iff_exists_walk hA]
  constructor
  · rintro ⟨u, ⟨-, hu⟩, v, ⟨-, hv⟩, w, hS, hw⟩
    exact ⟨u, v, w, hu, hv, hS, hw⟩
  · rintro ⟨u, v, w, hu, hv, hS, hw⟩
    exact ⟨u, ⟨hS _ w.start_mem_support, hu⟩, v, ⟨hS _ w.end_mem_support, hv⟩, w, hS, hw⟩

/-- An open walk in a horizontal strip that leads from the left of a rectangle to its right crosses
the rectangle. -/
theorem mem_planeHorizCross_of_walk {u v : Site 2} {w : (graph 2).Walk u v} (hw : IsOpenWalk ω w)
    (hu : u 0 ≤ x₀) (hv : x₀ + W ≤ v 0) (h : ∀ z ∈ w.support, y₀ ≤ z 1 ∧ z 1 ≤ y₀ + l) :
    ω ∈ planeHorizCross x₀ y₀ W l := by
  have hadj : ∀ a b : Site 2, (graph 2).Adj a b → b 0 ≤ a 0 + 1 := fun a b hab => by
    have := graph_two_adj_iff.1 hab
    omega
  obtain ⟨a, b, w', ha, hb, hsub, hedges, -⟩ :=
    SimpleGraph.Walk.exists_subwalk_between (f := fun z : Site 2 => z 0) hadj
      (by omega : x₀ ≤ x₀ + W) w hu hv
  refine mem_planeHorizCross_iff.2 ⟨a, b, w', ha, hb, fun z hz => ?_, hw.of_edges_subset hedges⟩
  obtain ⟨hzw, hz0, hz1⟩ := hsub z hz
  exact mem_planeRect.2 ⟨⟨hz0, hz1⟩, h z hzw⟩

/-- An open walk in a vertical strip that leads from below a rectangle to above it crosses the
rectangle. -/
theorem mem_planeVertCross_of_walk {u v : Site 2} {w : (graph 2).Walk u v} (hw : IsOpenWalk ω w)
    (hu : u 1 ≤ y₀) (hv : y₀ + l ≤ v 1) (h : ∀ z ∈ w.support, x₀ ≤ z 0 ∧ z 0 ≤ x₀ + W) :
    ω ∈ planeVertCross x₀ y₀ W l := by
  have hadj : ∀ a b : Site 2, (graph 2).Adj a b → b 1 ≤ a 1 + 1 := fun a b hab => by
    have := graph_two_adj_iff.1 hab
    omega
  obtain ⟨a, b, w', ha, hb, hsub, hedges, -⟩ :=
    SimpleGraph.Walk.exists_subwalk_between (f := fun z : Site 2 => z 1) hadj
      (by omega : y₀ ≤ y₀ + l) w hu hv
  refine mem_planeVertCross_iff.2 ⟨a, b, w', ha, hb, fun z hz => ?_, hw.of_edges_subset hedges⟩
  obtain ⟨hzw, hz0, hz1⟩ := hsub z hz
  exact mem_planeRect.2 ⟨h z hzw, hz0, hz1⟩

/-- The probability `H_p(W, l)` of an open crossing of `[0, W] × [0, l]` from the left to the right
side. -/
noncomputable def rectCrossProb (p : unitInterval) (W l : ℕ) : ℝ :=
  (law 2 p).real (planeHorizCross 0 0 W l)

/-- Unfolding of `Lattice.rectCrossProb`. -/
theorem rectCrossProb_def (p : unitInterval) (W l : ℕ) :
    rectCrossProb p W l = (law 2 p).real (planeHorizCross 0 0 W l) :=
  rfl

/-- Crossing probabilities are nonnegative. -/
theorem rectCrossProb_nonneg (p : unitInterval) (W l : ℕ) : 0 ≤ rectCrossProb p W l :=
  measureReal_nonneg

/-- Crossing probabilities are at most one. -/
theorem rectCrossProb_le_one (p : unitInterval) (W l : ℕ) : rectCrossProb p W l ≤ 1 :=
  measureReal_le_one

/-- The translation by `![x₀, y₀]` carries the rectangle `[0, W] × [0, l]` to `planeRect x₀ y₀ W l`.
-/
private theorem image_addLeft_planeRect (x₀ y₀ : ℤ) (W l : ℕ) :
    (Equiv.addLeft ![x₀, y₀]) '' planeRect 0 0 W l = planeRect x₀ y₀ W l := by
  ext v
  simp only [Set.mem_image, Equiv.coe_addLeft, mem_planeRect]
  constructor
  · rintro ⟨u, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨v - ![x₀, y₀], ?_, add_sub_cancel _ v⟩
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-- The translation by `![x₀, y₀]` carries the side `{v | v 0 = c}` of `[0, W] × [0, l]` to the
side `{v | v 0 = x₀ + c}` of `planeRect x₀ y₀ W l`. -/
private theorem image_addLeft_side (x₀ y₀ : ℤ) (W l : ℕ) (c : ℤ) :
    (Equiv.addLeft ![x₀, y₀]) '' {v ∈ planeRect 0 0 W l | v 0 = c} =
      {v ∈ planeRect x₀ y₀ W l | v 0 = x₀ + c} := by
  ext v
  simp only [Set.mem_image, Equiv.coe_addLeft, Set.mem_ofPred_eq, mem_planeRect]
  constructor
  · rintro ⟨u, ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, rfl⟩
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
    refine ⟨v - ![x₀, y₀], ?_, add_sub_cancel _ v⟩
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-- Horizontal crossings are measurable events. -/
private theorem measurableSet_planeHorizCross (x₀ y₀ : ℤ) (W l : ℕ) :
    MeasurableSet (planeHorizCross x₀ y₀ W l) :=
  measurableSet_crossEvent _ _ _

/-- Horizontal crossings of translated rectangles have the same probability. -/
theorem measureReal_planeHorizCross (p : unitInterval) (x₀ y₀ : ℤ) (W l : ℕ) :
    (law 2 p).real (planeHorizCross x₀ y₀ W l) = rectCrossProb p W l := by
  have hS := image_addLeft_planeRect x₀ y₀ W l
  have hA : (Equiv.addLeft ![x₀, y₀]) '' {v ∈ planeRect 0 0 W l | v 0 = 0} =
      {v ∈ planeRect x₀ y₀ W l | v 0 = x₀} := by
    rw [image_addLeft_side, add_zero]
  have hB : (Equiv.addLeft ![x₀, y₀]) '' {v ∈ planeRect 0 0 W l | v 0 = 0 + W} =
      {v ∈ planeRect x₀ y₀ W l | v 0 = x₀ + W} := by
    rw [image_addLeft_side, zero_add]
  have h := fun ω : Bond 2 → Bool => mem_crossEvent_image_iff (ω := ω)
    (S := planeRect 0 0 W l) (A := {v ∈ planeRect 0 0 W l | v 0 = 0})
    (B := {v ∈ planeRect 0 0 W l | v 0 = 0 + W}) (Equiv.addLeft ![x₀, y₀])
    ((Equiv.addLeft ![x₀, y₀]).prodCongr (.refl (Fin 2)))
    (fun e v => add_mem_members_iff _ e v)
  rw [hS, hA, hB] at h
  have hpre : planeHorizCross x₀ y₀ W l =
      (fun (ω : Bond 2 → Bool) (e : Bond 2) => ω (![x₀, y₀] + e.1, e.2)) ⁻¹'
        planeHorizCross 0 0 W l := by
    ext ω
    exact h ω
  rw [hpre, (measurePreserving_add_left p ![x₀, y₀]).measureReal_preimage
    (measurableSet_planeHorizCross 0 0 W l).nullMeasurableSet, rectCrossProb_def]

/-- The coordinate swap of `ℤ²` exchanges the two coordinates. -/
private theorem signedPerm_swap_apply (v : Site 2) :
    (signedPerm (Equiv.swap 0 1) 1).toEquiv v = ![v 1, v 0] := by
  ext i
  fin_cases i <;> simp

/-- The coordinate swap carries `planeRect y₀ x₀ l W` to `planeRect x₀ y₀ W l`. -/
private theorem image_swap_planeRect (x₀ y₀ : ℤ) (W l : ℕ) :
    (signedPerm (Equiv.swap 0 1) 1).toEquiv '' planeRect y₀ x₀ l W = planeRect x₀ y₀ W l := by
  ext v
  simp only [Set.mem_image, signedPerm_swap_apply, mem_planeRect]
  constructor
  · rintro ⟨u, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨h3, h4⟩, h1, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨![v 1, v 0], ⟨⟨h3, h4⟩, h1, h2⟩, ?_⟩
    ext i
    fin_cases i <;> simp

/-- The coordinate swap carries the side `{v | v 0 = c}` of `planeRect y₀ x₀ l W` to the side
`{v | v 1 = c}` of `planeRect x₀ y₀ W l`. -/
private theorem image_swap_side (x₀ y₀ : ℤ) (W l : ℕ) (c : ℤ) :
    (signedPerm (Equiv.swap 0 1) 1).toEquiv '' {v ∈ planeRect y₀ x₀ l W | v 0 = c} =
      {v ∈ planeRect x₀ y₀ W l | v 1 = c} := by
  ext v
  simp only [Set.mem_image, signedPerm_swap_apply, Set.mem_ofPred_eq, mem_planeRect]
  constructor
  · rintro ⟨u, ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, rfl⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
    refine ⟨![v 1, v 0], ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    · ext i
      fin_cases i <;> simp

/-- A vertical crossing is a horizontal crossing of the rectangle with exchanged sides. -/
theorem measureReal_planeVertCross (p : unitInterval) (x₀ y₀ : ℤ) (W l : ℕ) :
    (law 2 p).real (planeVertCross x₀ y₀ W l) = rectCrossProb p l W := by
  have hS := image_swap_planeRect x₀ y₀ W l
  have h := fun ω : Bond 2 → Bool => mem_crossEvent_image_iff (ω := ω)
    (S := planeRect y₀ x₀ l W) (A := {v ∈ planeRect y₀ x₀ l W | v 0 = y₀})
    (B := {v ∈ planeRect y₀ x₀ l W | v 0 = y₀ + l})
    (signedPerm (Equiv.swap 0 1) 1).toEquiv (signedPermBond (Equiv.swap 0 1) 1)
    (signedPerm_mem_members (Equiv.swap 0 1) 1)
  rw [hS, image_swap_side x₀ y₀ W l y₀, image_swap_side x₀ y₀ W l (y₀ + l)] at h
  have hpre : planeVertCross x₀ y₀ W l =
      (fun ω : Bond 2 → Bool => ω ∘ signedPermBond (Equiv.swap 0 1) 1) ⁻¹'
        planeHorizCross y₀ x₀ l W := by
    ext ω
    exact h ω
  rw [hpre, (measurePreserving_signedPerm p (Equiv.swap 0 1) 1).measureReal_preimage
    (measurableSet_planeHorizCross y₀ x₀ l W).nullMeasurableSet, measureReal_planeHorizCross]

/-- A shorter and higher rectangle is easier to cross. -/
theorem rectCrossProb_le_rectCrossProb (p : unitInterval) {W W' l l' : ℕ} (hW : W' ≤ W)
    (hl : l ≤ l') : rectCrossProb p W l ≤ rectCrossProb p W' l' := by
  rw [rectCrossProb_def, rectCrossProb_def]
  refine measureReal_mono (fun ω hω => ?_)
  obtain ⟨u, v, w, hu, hv, hS, hopen⟩ := mem_planeHorizCross_iff.1 hω
  refine mem_planeHorizCross_of_walk hopen (by omega) (by omega) fun z hz => ?_
  obtain ⟨-, h1, h2⟩ := mem_planeRect.1 (hS z hz)
  exact ⟨by omega, by omega⟩

end Plane

end Percolation.Lattice
