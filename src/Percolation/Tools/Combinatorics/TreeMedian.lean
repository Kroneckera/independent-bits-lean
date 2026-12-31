/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Combinatorics.Walk

/-!
# A tripod and a pairing of four vertices

For the marked-cluster estimate in `GUIDE.md` §8, one needs just the part of a tree joining
four specified vertices. In any graph, stop a path from the third vertex at its first contact
with a path between the first two. The contact point is the median of this tripod. Stop a path
from the fourth vertex when it reaches any arm, and pair the vertex with the end of that arm.
The two paths of the resulting pairing share no edge. The vertices need not be distinct.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {a b c d : V}

/-- Walks with at most one common vertex have no common edge. -/
theorem Walk.disjoint_edges_of_common_vertex {p : G.Walk a b} {q : G.Walk c d} {z : V}
    (h : ∀ x ∈ p.support, x ∈ q.support → x = z) : List.Disjoint p.edges q.edges := by
  intro e hp hq
  induction e using Sym2.ind with
  | mk u v =>
    have hu := h u (p.fst_mem_support_of_mem_edges hp) (q.fst_mem_support_of_mem_edges hq)
    have hv := h v (p.snd_mem_support_of_mem_edges hp) (q.snd_mem_support_of_mem_edges hq)
    exact (p.adj_of_mem_edges hp).ne (hu.trans hv.symm)

/-- Three vertices of one component can be reached from a single vertex by pairwise
edge-disjoint paths. -/
theorem Reachable.exists_tripod (hab : G.Reachable a b) (hac : G.Reachable a c) :
    ∃ (m : V) (p : G.Path m a) (q : G.Path m b) (r : G.Path m c),
      List.Disjoint p.val.edges q.val.edges ∧ List.Disjoint p.val.edges r.val.edges ∧
      List.Disjoint q.val.edges r.val.edges := by
  classical
  obtain ⟨w, hw⟩ := hab.exists_isPath
  obtain ⟨u⟩ := hac.symm
  obtain ⟨m, hm, t, ht, hfirst, -⟩ := u.exists_isPath_forall_mem_eq
    (A := w.support.toFinset) (List.mem_toFinset.mpr w.start_mem_support)
  have hmw := List.mem_toFinset.mp hm
  have hd : List.Disjoint w.edges t.edges := Walk.disjoint_edges_of_common_vertex
    fun x hx hxt => hfirst x hxt (List.mem_toFinset.mpr hx)
  refine ⟨m, ⟨(w.takeUntil m hmw).reverse, (hw.takeUntil hmw).reverse⟩,
    ⟨w.dropUntil m hmw, hw.dropUntil hmw⟩, ⟨t.reverse, ht.reverse⟩, ?_, ?_, ?_⟩
  · simpa only [Walk.edges_reverse, List.disjoint_reverse_left] using
      hw.isTrail.disjoint_edges_takeUntil_dropUntil hmw
  · simp only [Walk.edges_reverse, List.disjoint_reverse_left, List.disjoint_reverse_right]
    exact fun _ he => hd (w.edges_takeUntil_subset_edges hmw he)
  · simp only [Walk.edges_reverse, List.disjoint_reverse_right]
    exact fun _ he => hd (w.edges_dropUntil_subset_edges hmw he)

/-- Join the incoming path to the rest of the arm it hits, and pair the other two arms. -/
private theorem pair_at_arm {m z : V} (t : G.Walk d z) (p : G.Walk m a)
    (q : G.Walk m b) (r : G.Walk m c) (hz : z ∈ p.support)
    (htq : List.Disjoint t.edges q.edges) (htr : List.Disjoint t.edges r.edges)
    (hpq : List.Disjoint p.edges q.edges) (hpr : List.Disjoint p.edges r.edges) :
    ∃ (u : G.Path d a) (v : G.Path b c), List.Disjoint u.val.edges v.val.edges := by
  classical
  let u := t.append (p.dropUntil z hz)
  let v := q.reverse.append r
  refine ⟨u.toPath, v.toPath, fun e he he' => ?_⟩
  have hu := u.edges_toPath_subset_edges he
  have hv := v.edges_toPath_subset_edges he'
  simp only [u, v, Walk.edges_append, Walk.edges_reverse, List.mem_append,
    List.mem_reverse] at hu hv
  rcases hu with ht | hp
  · exact hv.elim (htq ht) (htr ht)
  · have heₚ := p.edges_dropUntil_subset_edges hz hp
    exact hv.elim (hpq heₚ) (hpr heₚ)

/-- Among four vertices of one component, some pairing is joined by edge-disjoint paths. -/
theorem Reachable.exists_disjoint_paths_four (hab : G.Reachable a b) (hac : G.Reachable a c)
    (hda : G.Reachable d a) :
    (∃ (u : G.Path d a) (v : G.Path b c), List.Disjoint u.val.edges v.val.edges) ∨
    (∃ (u : G.Path d b) (v : G.Path a c), List.Disjoint u.val.edges v.val.edges) ∨
    (∃ (u : G.Path d c) (v : G.Path a b), List.Disjoint u.val.edges v.val.edges) := by
  classical
  obtain ⟨m, ⟨p, _⟩, ⟨q, _⟩, ⟨r, _⟩, hpq, hpr, hqr⟩ := hab.exists_tripod hac
  let S := (p.support ++ q.support ++ r.support).toFinset
  have mem (x : V) : x ∈ S ↔ (x ∈ p.support ∨ x ∈ q.support) ∨ x ∈ r.support := by
    simp only [S, List.mem_toFinset, List.mem_append]
  obtain ⟨w⟩ := hda
  obtain ⟨z, hz, t, -, hfirst, -⟩ := w.exists_isPath_forall_mem_eq
    ((mem a).mpr (.inl (.inl p.end_mem_support)))
  have ht {x : V} (s : G.Walk m x) (hs : ∀ y ∈ s.support, y ∈ S) :
      List.Disjoint t.edges s.edges :=
    Walk.disjoint_edges_of_common_vertex fun y hy hy' => hfirst y hy (hs y hy')
  have htp := ht p fun y hy => (mem y).mpr (.inl (.inl hy))
  have htq := ht q fun y hy => (mem y).mpr (.inl (.inr hy))
  have htr := ht r fun y hy => (mem y).mpr (.inr hy)
  rcases (mem z).mp hz with (hz | hz) | hz
  · exact .inl (pair_at_arm t p q r hz htq htr hpq hpr)
  · exact .inr (.inl (pair_at_arm t q p r hz htp htr hpq.symm hqr))
  · exact .inr (.inr (pair_at_arm t r p q hz htp htq hpr.symm hqr.symm))

end SimpleGraph
