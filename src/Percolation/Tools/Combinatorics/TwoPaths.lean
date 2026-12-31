/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.DisjointOccurrence.Menger
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Two internally disjoint paths or a separating vertex

Apply vertex Menger to the graph with the endpoints closed. Its source and target sets
are the two neighbour sets. Bypassing loops makes the cut statement valid for every walk.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Percolation

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) {u v : V}

open scoped Classical in
/-- Open all vertices except the two endpoints and follow graph adjacency. -/
private noncomputable def interior (u v : V) (x : V) : Option (Set V) :=
  if x = u ∨ x = v then none else some (G.neighborSet x)

/-- Inside the open vertices the interior is the neighbour set. -/
private theorem interior_eq_some {x : V} (hx : x ≠ u ∧ x ≠ v) :
    G.interior u v x = some (G.neighborSet x) := by
  simp [interior, hx.1, hx.2]

/-- The two endpoints are closed in the interior. -/
private theorem interior_eq_none {x : V} (hx : x = u ∨ x = v) : G.interior u v x = none := by
  simp [interior, hx]

/-- Away from the endpoints, the open-path relation is adjacency. -/
private theorem isChain_interior_iff {l : List V} (hl : ∀ x ∈ l, x ≠ u ∧ x ≠ v) :
    l.IsChain (fun a b => ∃ S ∈ G.interior u v a, b ∈ S) ↔ l.IsChain G.Adj := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : ∀ b, (∃ S ∈ G.interior u v a, b ∈ S) ↔ G.Adj a b := fun b => by
      rw [G.interior_eq_some (hl a (by simp))]
      simp
    rw [List.isChain_cons, List.isChain_cons, ih (fun x hx => hl x (by simp [hx]))]
    simp only [ha]

/-- A chain with given first and last vertices is the support of a walk between them. -/
private theorem exists_walk_of_support {a b : V} {s : List V} (hne : s ≠ [])
    (hs : s.IsChain G.Adj) (ha : s.head hne = a) (hb : s.getLast hne = b) :
    ∃ p : G.Walk a b, p.support = s := by
  subst ha hb
  exact ⟨Walk.ofSupport (G := G) s hne hs, Walk.support_ofSupport (G := G) hne hs⟩

/-- A vertex chain with the stated endpoints is the support of a walk. -/
theorem exists_walk_support {l : List V} (hl : (u :: l).IsChain G.Adj)
    (hv : v ∈ (u :: l).getLast?) : ∃ p : G.Walk u v, p.support = u :: l := by
  have hne : u :: l ≠ [] := List.cons_ne_nil u l
  have hend : (u :: l).getLast hne = v := by
    rw [Option.mem_def, List.getLast?_eq_some_getLast hne, Option.some.injEq] at hv
    exact hv
  exact G.exists_walk_of_support hne hl (by simp) hend

/-- A list with head `u` and last element `v`, where `u ≠ v`, has the form `u :: (m ++ [v])`. -/
private theorem exists_split_of_getLast? {s : List V} (hs : s.head? = some u)
    (hv : s.getLast? = some v) (huv : u ≠ v) : ∃ m : List V, s = u :: (m ++ [v]) := by
  cases s with
  | nil => simp at hs
  | cons a t =>
    have hau : a = u := by simpa using hs
    cases t with
    | nil =>
      have hav : a = v := by simpa using hv
      exact absurd (hau.symm.trans hav) huv
    | cons b t' =>
      rw [List.getLast?_cons_cons] at hv
      refine ⟨(b :: t').dropLast, ?_⟩
      rw [← hau, List.dropLast_append_getLast? v (Option.mem_def.mpr hv)]

/-- Open internal paths avoid both endpoints. -/
private theorem interior_ne_ends {l : List V}
    (hl : IsOpenVertexPath (G.interior u v) (G.neighborSet u) (G.neighborSet v) l)
    {x : V} (hx : x ∈ l) : x ≠ u ∧ x ≠ v :=
  ⟨fun e => hl.isOpen x hx (G.interior_eq_none (Or.inl e)),
    fun e => hl.isOpen x hx (G.interior_eq_none (Or.inr e))⟩

/-- Omitting the endpoints of a simple path gives an open path between the neighbour sets. -/
private theorem interior_of_path (huv : u ≠ v) (hadj : ¬G.Adj u v) (p : G.Walk u v)
    (hp : p.IsPath) :
    ∃ l : List V, IsOpenVertexPath (G.interior u v) (G.neighborSet u) (G.neighborSet v) l ∧
      l ⊆ p.support := by
  have hhead : p.support.head? = some u := by
    rw [List.head?_eq_some_head p.support_ne_nil, Walk.head_support]
  have hlast : p.support.getLast? = some v := by
    rw [List.getLast?_eq_some_getLast p.support_ne_nil]
    simp
  obtain ⟨m, hm⟩ := exists_split_of_getLast? hhead hlast huv
  have hnd : (u :: (m ++ [v])).Nodup := by
    rw [← hm]
    exact hp.support_nodup
  have hch : ((u :: m) ++ [v]).IsChain G.Adj := by
    rw [List.cons_append, ← hm]
    exact p.isChain_adj_support
  obtain ⟨hum, -, hcross⟩ := List.isChain_append.mp hch
  have hmC : m.IsChain G.Adj := hum.tail
  have hu_notin : u ∉ m ++ [v] := (List.nodup_cons.mp hnd).1
  have hnd2 : (m ++ [v]).Nodup := (List.nodup_cons.mp hnd).2
  have hdis := List.disjoint_of_nodup_append hnd2
  have hxm : ∀ x ∈ m, x ≠ u ∧ x ≠ v := fun x hx =>
    ⟨fun e => hu_notin (List.mem_append_left _ (by rw [← e]; exact hx)),
      fun e => hdis hx (by rw [e]; exact List.mem_singleton_self v)⟩
  have hsub : m ⊆ p.support := by
    intro x hx
    rw [hm]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  have hmne : m ≠ [] := by
    rintro rfl
    exact hadj (hcross u (by simp) v (by simp))
  have hhead' : ∃ x ∈ m.head?, G.Adj u x := by
    obtain ⟨a, m', rfl⟩ := List.exists_cons_of_ne_nil hmne
    exact ⟨a, by simp, (List.isChain_cons_cons.mp hum).1⟩
  have hlast' : ∃ x ∈ m.getLast?, G.Adj x v := by
    obtain ⟨a, m', rfl⟩ := List.exists_cons_of_ne_nil hmne
    refine ⟨(a :: m').getLast (List.cons_ne_nil a m'), ?_, ?_⟩
    · rw [Option.mem_def]
      exact List.getLast?_eq_some_getLast _
    · have hmem : (a :: m').getLast (List.cons_ne_nil a m') ∈ (u :: a :: m').getLast? := by
        rw [Option.mem_def, List.getLast?_cons_cons]
        exact List.getLast?_eq_some_getLast _
      exact hcross _ hmem v (by simp)
  obtain ⟨x, hx, hxA⟩ := hhead'
  obtain ⟨y, hy, hyB⟩ := hlast'
  refine ⟨m, ⟨hnd2.sublist (List.sublist_append_left m [v]), fun z hz => ?_,
    (G.isChain_interior_iff hxm).mpr hmC, ⟨x, hx, (G.mem_neighborSet u x).mpr hxA⟩,
    ⟨y, hy, (G.mem_neighborSet v y).mpr hyB.symm⟩⟩, hsub⟩
  rw [G.interior_eq_some (hxm z hz)]
  exact Option.some_ne_none _

/-- Add the two endpoints to an open internal path. -/
private theorem path_of_interior {l : List V} (huv : u ≠ v)
    (hl : IsOpenVertexPath (G.interior u v) (G.neighborSet u) (G.neighborSet v) l) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.support = u :: (l ++ [v]) := by
  have hopen : ∀ x ∈ l, x ≠ u ∧ x ≠ v := fun x hx => G.interior_ne_ends hl hx
  have hchain : (u :: (l ++ [v])).IsChain G.Adj := by
    cases l with
    | nil =>
      obtain ⟨x, hx, -⟩ := hl.head_mem
      simp at hx
    | cons a l' =>
      have hadj : G.Adj u a := by
        obtain ⟨x, hx, hxA⟩ := hl.head_mem
        have hxa : a = x := by simpa using hx
        rw [← hxa] at hxA
        exact (G.mem_neighborSet u a).mp hxA
      have hlastadj : ∀ x ∈ (a :: l').getLast?, G.Adj x v := by
        intro x hx
        obtain ⟨y, hy, hyB⟩ := hl.last_mem
        have hyx : y = x := Option.mem_unique hy hx
        rw [← hyx]
        exact ((G.mem_neighborSet v y).mp hyB).symm
      rw [List.isChain_cons]
      refine ⟨fun y hy => ?_, List.isChain_append.mpr
        ⟨(G.isChain_interior_iff hopen).mp hl.isChain, List.isChain_singleton v,
          fun x hx y hy => ?_⟩⟩
      · have hya : a = y := by simpa using hy
        rw [← hya]
        exact hadj
      · have hyv : v = y := by simpa using hy
        rw [← hyv]
        exact hlastadj x hx
  have hnd : (u :: (l ++ [v])).Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun h => ?_, ?_⟩
    · rcases List.mem_append.mp h with h | h
      · exact (hopen u h).1 rfl
      · exact huv (List.mem_singleton.mp h)
    · exact List.nodup_append.mpr ⟨hl.nodup, List.nodup_singleton v,
        fun a ha b hb e => (hopen a ha).2 (e.trans (List.mem_singleton.mp hb))⟩
  have hlastv : v ∈ (u :: (l ++ [v])).getLast? := by
    rw [Option.mem_def, List.getLast?_cons, List.getLast?_concat, Option.getD_some]
  obtain ⟨p, hp⟩ := G.exists_walk_support hchain hlastv
  exact ⟨p, by rw [Walk.isPath_def, hp]; exact hnd, hp⟩

/-- For distinct nonadjacent vertices in the same component, either an internal vertex lies
on every walk between them or two paths meet only at the ends. -/
theorem exists_two_disjoint_paths_or_separating_vertex [Finite V] (huv : u ≠ v)
    (hadj : ¬G.Adj u v) (h : G.Reachable u v) :
    (∃ w, w ≠ u ∧ w ≠ v ∧ ∀ p : G.Walk u v, w ∈ p.support) ∨
      ∃ p q : G.Walk u v, p.IsPath ∧ q.IsPath ∧ ∀ x ∈ p.support, x ∈ q.support → x = u ∨ x = v := by
  classical
  by_cases cut : ∃ w, w ≠ u ∧ w ≠ v ∧ ∀ p : G.Walk u v, w ∈ p.support
  · exact Or.inl cut
  right
  have many : ∀ C : Finset V, (∀ l, IsOpenVertexPath (G.interior u v)
      (G.neighborSet u) (G.neighborSet v) l → ∃ w ∈ l, w ∈ C) → 2 ≤ C.card := by
    intro C hC
    by_contra! hc
    obtain ⟨p⟩ := h
    obtain ⟨l, hl, -⟩ := G.interior_of_path huv hadj p.bypass p.bypass_isPath
    obtain ⟨w, hw, hwC⟩ := hC l hl
    obtain ⟨hu, hv⟩ := G.interior_ne_ends hl hw
    refine cut ⟨w, hu, hv, fun q => ?_⟩
    obtain ⟨m, hm, hsub⟩ := G.interior_of_path huv hadj q.bypass q.bypass_isPath
    obtain ⟨z, hz, hzC⟩ := hC m hm
    have he := Finset.card_le_one_iff.mp (show C.card ≤ 1 by omega) hwC hzC
    exact he.symm ▸ q.support_bypass_subset_support (hsub hz)
  obtain ⟨P, hP, hd⟩ := exists_disjoint_isOpenVertexPath_iff.mpr many
  obtain ⟨p, hp, hep⟩ := G.path_of_interior huv (hP 0)
  obtain ⟨q, hq, heq⟩ := G.path_of_interior huv (hP 1)
  refine ⟨p, q, hp, hq, ?_⟩
  rw [hep, heq]
  intro x hx hy
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx hy
  rcases hx with h | h | h
  · exact .inl h
  · rcases hy with e | h' | e
    · exact .inl e
    · exact (hd (show (0 : Fin 2) ≠ 1 by decide) h h').elim
    · exact .inr e
  · exact .inr h

end SimpleGraph
