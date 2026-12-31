/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.CycleRank
public import Percolation.Network.Operations
public import Percolation.Tools.Combinatorics.GraphPieces

/-!
# Spanning forests and the cycle rank of a bond network

Outline: `GUIDE.md` §8.4.

Let `G` be a bond network, `ω` a configuration, and choose a root in every open cluster. Every other
vertex can be given an open edge to a vertex one step nearer to its root, and different vertices
receive different edges.

* `Network.IsBond.exists_injective`, `Network.IsBond.exists_injOn`: spanning forests of the open
  clusters, as an injective choice of an open edge at every vertex that is not a root.
* `Network.IsBond.card_cluster_le`: a cluster of `n` vertices has at least `n - 1` open edges that
  are not loops; `Network.IsBond.cycleRank_add_card_cluster`: the natural subtraction in
  `Network.cycleRank` loses nothing.
* `Network.card_le_cycleRank_of_injOn`: a component has at most `cycleRank` edges besides those of a
  spanning tree.
* `Network.IsBond.exists_closed_forest`: a spanning forest of closed edges between the open
  clusters. In each component choose a root cluster. Every other cluster takes a closed edge to
  another cluster, different clusters take different edges, and at most `cycleRank` other closed
  edges of the component join different clusters.
-/

@[expose] public section

open Finset

/-- A choice of a root in every class of a partition, with `z` as the root of its class. -/
theorem Setoid.exists_root_map {V : Type*} (r : Setoid V) (z : V) :
    ∃ ρ : V → V, (∀ x, r x (ρ x)) ∧ (∀ x y, r x y → ρ x = ρ y) ∧ ρ z = z := by
  classical
  refine ⟨fun x => if r x z then z else (Quotient.mk r x).out, fun x => ?_, fun x y h => ?_,
    ite_eq_left (r.refl' z)⟩
  · dsimp only
    split_ifs with h
    exacts [h, r.symm' (Quotient.mk_out x)]
  · have hxy : r x z ↔ r y z := ⟨r.trans' (r.symm' h), r.trans' h⟩
    simp only [hxy, Quotient.sound h]

namespace Percolation.Network

variable {V E : Type*} {G : Network V E}

/-! ### Spanning forests of the open clusters -/

/-- **Spanning forests of a bond network.** Choose a root `root v` in the open cluster of every
vertex, the same for the members of an open edge. Then every vertex that is not a root can be
given an open edge that contains it and another vertex, different vertices receiving different
edges. -/
theorem IsBond.exists_injective (hG : G.IsBond) {ω : E → Bool} {root : V → V}
    (hconn : ∀ v, G.conn ω v (root v))
    (hroot : ∀ e, ω e = true → ∀ u ∈ G.members e, ∀ v ∈ G.members e, root u = root v) :
    ∃ φ : {v // root v ≠ v} → E, Function.Injective φ ∧ ∀ v,
      ω (φ v) = true ∧ (v : V) ∈ G.members (φ v) ∧ ∃ u ∈ G.members (φ v), u ≠ v := by
  classical
  have key : ∀ v, root v ≠ v → ∃ e u, ω e = true ∧ v ∈ G.members e ∧ u ∈ G.members e ∧
      u ≠ v ∧ (G.openGraph ω).dist v (root v) = (G.openGraph ω).dist u (root v) + 1 := by
    intro v hv
    have hr : (G.openGraph ω).Reachable v (root v) := G.conn_iff_reachable.1 (hconn v)
    obtain ⟨u, hadj, hd⟩ := hr.exists_adj_dist_eq_add_one hv.symm
    obtain ⟨hvu, e, he, hv', hu'⟩ := G.openGraph_adj.1 hadj
    exact ⟨e, u, he, hv', hu', hvu.symm, hd⟩
  choose e u he hm hu hne hd using key
  refine ⟨fun v => e v.val v.property, fun ⟨v, hv⟩ ⟨v', hv'⟩ hE => Subtype.ext ?_,
    fun v => ⟨he _ _, hm _ _, u _ _, hu _ _, hne _ _⟩⟩
  simp only at hE
  by_contra hne'
  have hset : G.members (e v hv) = {v, u v hv} :=
    hG.members_eq_pair (hm v hv) (hu v hv) (hne v hv).symm
  have hm' : v' ∈ G.members (e v hv) := hE ▸ hm v' hv'
  have hu' : u v' hv' ∈ G.members (e v hv) := hE ▸ hu v' hv'
  rw [hset, Finset.mem_insert, Finset.mem_singleton] at hm' hu'
  have hvv' : v' = u v hv := hm'.resolve_left (Ne.symm hne')
  have huv : u v' hv' = v := hu'.resolve_right fun h => hne v' hv' (h.trans hvv'.symm)
  have hrr : root v' = root v :=
    (hroot (e v hv) (he v hv) v (hm v hv) v' (hE ▸ hm v' hv')).symm
  have hd' := hd v' hv'
  rw [hrr, huv, hvv'] at hd'
  have := hd v hv
  omega

/-- **Spanning forests of a bond network**, with a choice of an edge at every vertex: the same as
`Network.IsBond.exists_injective` when there is an edge. -/
theorem IsBond.exists_injOn [Nonempty E] (hG : G.IsBond) {ω : E → Bool} {root : V → V}
    (hconn : ∀ v, G.conn ω v (root v))
    (hroot : ∀ e, ω e = true → ∀ u ∈ G.members e, ∀ v ∈ G.members e, root u = root v) :
    ∃ φ : V → E, Set.InjOn φ {v | root v ≠ v} ∧ ∀ v, root v ≠ v →
      ω (φ v) = true ∧ v ∈ G.members (φ v) ∧ ∃ u ∈ G.members (φ v), u ≠ v := by
  classical
  obtain ⟨φ, hinj, hφ⟩ := hG.exists_injective hconn hroot
  refine ⟨fun v => if h : root v ≠ v then φ ⟨v, h⟩ else Classical.arbitrary E,
    fun v hv v' hv' h => ?_, fun v hv => ?_⟩
  · have hv : root v ≠ v := hv
    have hv' : root v' ≠ v' := hv'
    dsimp only at h
    simp only [hv, hv', ne_eq, not_false_eq_true, ↓reduceDIte] at h
    exact congrArg Subtype.val (hinj h)
  · simpa only [hv, ne_eq, not_false_eq_true, ↓reduceDIte] using hφ ⟨v, hv⟩

open Classical in
/-- A path of hyperedges gives a path of closed hyperedges between the open clusters. -/
theorem conn_map_mk_of_conn_true {ω : E → Bool} {x y : V} (h : G.conn (fun _ => true) x y) :
    (G.map (Quotient.mk (G.conn ω))).conn (fun e => !ω e) (Quotient.mk _ x)
      (Quotient.mk _ y) := by
  classical
  have key : ∀ b, Relation.ReflTransGen (G.Joins fun _ => true) x b →
      Relation.ReflTransGen ((G.map (Quotient.mk (G.conn ω))).Joins fun e => !ω e)
        (Quotient.mk (G.conn ω) x) (Quotient.mk (G.conn ω) b) := by
    intro b hb
    induction hb with
    | refl => exact .refl
    | @tail b c hab hbc ih =>
      obtain ⟨e, -, hb', hc⟩ := hbc
      cases hω : ω e with
      | true =>
        have hq : Quotient.mk (G.conn ω) b = Quotient.mk (G.conn ω) c :=
          Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, hω, hb', hc⟩)
        rw [← hq]
        exact ih
      | false =>
        exact ih.tail ⟨e, by simp [hω], Finset.mem_image_of_mem _ hb',
          Finset.mem_image_of_mem _ hc⟩
  exact ((G.map (Quotient.mk (G.conn ω))).conn_iff_reflTransGen).2
    (key y (G.conn_iff_reflTransGen.1 h))

/-! ### The cycle rank -/

variable [Fintype V] [Fintype E]

open Classical in
/-- **A cluster of `n` vertices of a bond network has at least `n - 1` open edges that are not
loops.** -/
theorem IsBond.card_cluster_le (hG : G.IsBond) (ω : E → Bool) (v : V) :
    #(G.cluster ω {v}) ≤
      #{e | ω e = true ∧ 2 ≤ #(G.members e) ∧ ¬Disjoint (G.members e) (G.cluster ω {v})} + 1 := by
  classical
  obtain ⟨ρ, hρ, hρ_eq, hρv⟩ := (G.conn ω).exists_root_map v
  obtain ⟨φ, hφ_inj, hφ⟩ := hG.exists_injective hρ fun e he x hx y hy =>
    hρ_eq x y (conn_of_mem_members he hx hy)
  have hroot (u : {u // u ∈ (G.cluster ω {v}).erase v}) : ρ u ≠ u := by
    obtain ⟨huv, hu⟩ := mem_erase.1 u.property
    rw [hρ_eq u v ((G.conn ω).symm' (mem_cluster_singleton.1 hu)), hρv]
    exact huv.symm
  have hle := card_le_card_of_injective
    (f := fun u : {u // u ∈ (G.cluster ω {v}).erase v} =>
      (⟨φ ⟨u, hroot u⟩, by
        obtain ⟨h1, h2, x, hx, hxu⟩ := hφ ⟨u, hroot u⟩
        exact mem_filter.2 ⟨mem_univ _, h1, one_lt_card.2 ⟨u, h2, x, hx, hxu.symm⟩,
          not_disjoint_iff.2 ⟨u, h2, (mem_erase.1 u.property).2⟩⟩⟩ :
        {e // e ∈ ({e | ω e = true ∧ 2 ≤ #(G.members e) ∧
          ¬Disjoint (G.members e) (G.cluster ω {v})} : Finset E)}))
    fun u u' h => Subtype.ext (Subtype.mk.inj (hφ_inj (Subtype.ext_iff.1 h)))
  rw [card_erase_of_mem (mem_cluster_singleton.2 ((G.conn ω).refl' v))] at hle
  exact Nat.sub_le_iff_le_add.1 hle

open Classical in
/-- In a bond network the cycle rank of a component is its number of edges that are not loops,
plus one, minus its number of vertices, without truncation. -/
theorem IsBond.cycleRank_add_card_cluster (hG : G.IsBond) (v : V) :
    G.cycleRank v + #(G.cluster (fun _ => true) {v}) =
      #{e | 2 ≤ #(G.members e) ∧ ¬Disjoint (G.members e) (G.cluster (fun _ => true) {v})} + 1 := by
  classical
  have hf : ({e | (fun _ => true) e = true ∧ 2 ≤ #(G.members e) ∧
      ¬Disjoint (G.members e) (G.cluster (fun _ => true) {v})} : Finset E) =
      ({e | 2 ≤ #(G.members e) ∧ ¬Disjoint (G.members e) (G.cluster (fun _ => true) {v})} :
        Finset E) := by
    ext e
    simp
  have h : #(G.cluster (fun _ => true) {v}) ≤
      #{e | 2 ≤ #(G.members e) ∧ ¬Disjoint (G.members e) (G.cluster (fun _ => true) {v})} + 1 := by
    rw [← hf]
    exact hG.card_cluster_le (fun _ => true) v
  rw [Network.cycleRank]
  omega

open Classical in
/-- **Counting the edges outside a spanning tree of a component.** If `ψ` maps the vertices of
the component of `v`, except `ρ`, injectively to edges that are not loops, then at most
`G.cycleRank v` other edges of the component are not loops. -/
theorem card_le_cycleRank_of_injOn {v ρ : V} (hρ : ρ ∈ G.cluster (fun _ => true) {v})
    {ψ : V → E} {Y : Finset E} (hinj : Set.InjOn ψ ((G.cluster (fun _ => true) {v}).erase ρ))
    (hψ : ∀ u ∈ (G.cluster (fun _ => true) {v}).erase ρ, ψ u ∉ Y ∧ 2 ≤ #(G.members (ψ u)) ∧
      ¬Disjoint (G.members (ψ u)) (G.cluster (fun _ => true) {v}))
    (hY : ∀ e ∈ Y, 2 ≤ #(G.members e) ∧ ¬Disjoint (G.members e) (G.cluster (fun _ => true) {v})) :
    #Y ≤ G.cycleRank v := by
  classical
  have hK : 0 < #(G.cluster (fun _ => true) {v}) := Finset.card_pos.2 ⟨ρ, hρ⟩
  have hI : #(((G.cluster (fun _ => true) {v}).erase ρ).image ψ) =
      #(G.cluster (fun _ => true) {v}) - 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hρ]
  have hdisj : Disjoint Y (((G.cluster (fun _ => true) {v}).erase ρ).image ψ) := by
    rw [Finset.disjoint_left]
    intro e heY heI
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 heI
    exact (hψ u hu).1 heY
  have hsub : Y ∪ ((G.cluster (fun _ => true) {v}).erase ρ).image ψ ⊆
      ({e | 2 ≤ #(G.members e) ∧ ¬Disjoint (G.members e) (G.cluster (fun _ => true) {v})} :
        Finset E) := by
    intro e he
    rcases Finset.mem_union.1 he with he | he
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hY e he⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 he
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hψ u hu).2.1, (hψ u hu).2.2⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hI] at hle
  rw [Network.cycleRank]
  omega

/-! ### A spanning forest of closed edges between the clusters -/

open Classical in
/-- **A spanning forest of closed edges between the open clusters** of a bond network. The clusters
of the set `R`, all but one in each component, take different closed edges `φ a`, each of which
joins its cluster `a` to another one; the cluster of `z` does not lie in `R`. A component has at
most `G.cycleRank v` other closed edges between different clusters: together with spanning trees of
its clusters the edges `φ a` form a spanning tree of the component. -/
theorem IsBond.exists_closed_forest [Nonempty E] (hG : G.IsBond) (ω : E → Bool) (z : V) :
    ∃ (R : Finset (Quotient (G.conn ω))) (φ : Quotient (G.conn ω) → E),
      Quotient.mk _ z ∉ R ∧ Set.InjOn φ R ∧
      (∀ a ∈ R, ω (φ a) = false ∧ ∃ x ∈ G.members (φ a), ∃ y ∈ G.members (φ a),
        Quotient.mk _ x = a ∧ ¬G.conn ω x y) ∧
      ∀ v, #{e | (ω e = false ∧ ∃ x ∈ G.members e, ∃ y ∈ G.members e, ¬G.conn ω x y) ∧
        e ∉ R.image φ ∧ ¬Disjoint (G.members e) (G.cluster (fun _ => true) {v})} ≤
          G.cycleRank v := by
  classical
  set r := G.conn ω with hr
  set T := G.conn fun _ => true with hT
  have hrT : r ≤ T := G.conn_mono fun e => Bool.le_true (ω e)
  -- the roots of the components and of the clusters, and spanning trees of the clusters
  obtain ⟨ρT, hρT, hρT_eq, hρTz⟩ := T.exists_root_map z
  obtain ⟨ρ, hρ, hρ_eq, -⟩ := r.exists_root_map z
  obtain ⟨φO, hφO_inj, hφO⟩ := hG.exists_injOn hρ fun e he x hx y hy =>
    hρ_eq x y (conn_of_mem_members he hx hy)
  -- the root clusters, and the spanning forest of closed edges
  let ρC : Quotient r → Quotient r :=
    Quotient.lift (fun x => Quotient.mk r (ρT x)) fun x y h => by rw [hρT_eq x y (hrT h)]
  obtain ⟨φC, hφC_inj, hφC⟩ := (isBond_map hG (Quotient.mk r)).exists_injOn
    (ω := fun e => !ω e) (root := ρC)
    (fun a => by
      induction a using Quotient.inductionOn with
      | h x => exact conn_map_mk_of_conn_true (hρT x))
    (fun e _ a ha b hb => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
      exact congrArg (Quotient.mk r) (hρT_eq x y (conn_of_mem_members rfl hx hy)))
  have hC (a) (ha : ρC a ≠ a) : ω (φC a) = false ∧ ∃ x ∈ G.members (φC a),
      ∃ y ∈ G.members (φC a), Quotient.mk r x = a ∧ ¬r x y := by
    obtain ⟨hcl, hmem, b, hb, hba⟩ := hφC a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hmem
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    exact ⟨by simpa using hcl, x, hx, y, hy, rfl, fun h => hba (Quotient.sound h).symm⟩
  refine ⟨univ.filter fun a => ρC a ≠ a, φC,
    fun h => (mem_filter.1 h).2 (congrArg (Quotient.mk r) hρTz),
    hφC_inj.mono fun a ha => (mem_filter.1 ha).2, fun a ha => hC a (mem_filter.1 ha).2,
    fun v => ?_⟩
  -- the root of the component of `v`; every other vertex takes an edge of one of the forests
  have hv {u : V} : u ∈ G.cluster (fun _ => true) {v} ↔ T v u := mem_cluster_singleton
  have hcluster {u : V} (hu : T v u) (hne : u ≠ ρ (ρT v)) (hroot : ρ u = u) :
      ρC (Quotient.mk r u) ≠ Quotient.mk r u := fun h => hne <| by
    rw [← hroot, ← hρ_eq _ _ (Quotient.exact h), hρT_eq u v (T.symm' hu)]
  refine card_le_cycleRank_of_injOn (hv.2 (T.trans' (hρT v) (hrT (hρ (ρT v)))))
    (ψ := fun u => if ρ u = u then φC (Quotient.mk r u) else φO u) (fun u hu u' hu' h => ?_)
    (fun u hu => ?_) (fun e he => ?_)
  · obtain ⟨hne, hu⟩ := mem_erase.1 hu
    obtain ⟨hne', hu'⟩ := mem_erase.1 hu'
    by_cases h1 : ρ u = u <;> by_cases h2 : ρ u' = u' <;> simp only [h1, h2, ↓reduceIte] at h
    · rw [← h1, ← h2]
      exact hρ_eq _ _ (Quotient.exact
        (hφC_inj (hcluster (hv.1 hu) hne h1) (hcluster (hv.1 hu') hne' h2) h))
    · have hcl := (hC _ (hcluster (hv.1 hu) hne h1)).1
      rw [h, (hφO u' h2).1] at hcl
      exact absurd hcl (by decide)
    · have hcl := (hC _ (hcluster (hv.1 hu') hne' h2)).1
      rw [← h, (hφO u h1).1] at hcl
      exact absurd hcl (by decide)
    · exact hφO_inj h1 h2 h
  · obtain ⟨hne, hu⟩ := mem_erase.1 hu
    by_cases h1 : ρ u = u <;> simp only [h1, ↓reduceIte]
    · have hR := hcluster (hv.1 hu) hne h1
      obtain ⟨-, x, hx, y, hy, hxu, hxy⟩ := hC _ hR
      exact ⟨fun he => (mem_filter.1 he).2.2.1
          (mem_image_of_mem φC (mem_filter.2 ⟨mem_univ _, hR⟩)),
        one_lt_card.2 ⟨x, hx, y, hy, fun h => hxy (h ▸ r.refl' x)⟩,
        not_disjoint_iff.2 ⟨x, hx, hv.2 (T.trans' (hv.1 hu) (hrT (r.symm' (Quotient.exact hxu))))⟩⟩
    · obtain ⟨hop, hmem, y, hy, hyu⟩ := hφO u h1
      refine ⟨fun he => ?_, one_lt_card.2 ⟨u, hmem, y, hy, hyu.symm⟩,
        not_disjoint_iff.2 ⟨u, hmem, hu⟩⟩
      rw [(mem_filter.1 he).2.1.1] at hop
      exact absurd hop (by decide)
  · obtain ⟨-, ⟨-, x, hx, y, hy, hxy⟩, -, hK⟩ := mem_filter.1 he
    exact ⟨one_lt_card.2 ⟨x, hx, y, hy, fun h => hxy (h ▸ r.refl' x)⟩, hK⟩

end Percolation.Network
