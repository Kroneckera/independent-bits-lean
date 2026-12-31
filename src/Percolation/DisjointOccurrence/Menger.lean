/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.DisjointOccurrence.OpenConnections

/-!
# Menger's theorem for open paths and for connections to a root

Outline: `GUIDE.md` §6.8.

Menger's theorem is not in Mathlib. Here it is proved for directed graphs with open and closed
vertices, and then for connections of any number of vertices to one root in a network of
hyperedges, the form used by the bound for the covariance of two connections to a root.

* `exists_disjoint_isOpenVertexPath_iff`: **Menger's theorem**, vertex form. In a finite directed
  graph with open and closed vertices there are `k` vertex-disjoint open paths from `A` to `B`
  exactly when every set of vertices that meets all open paths from `A` to `B` has at least `k`
  points. The cut comes from the minimum formula of König and Ore for the transversal rank
  (`pathCut`, `card_pathCut_add_le`).
* `Network.fanState`, `Network.fanEnds`: the directed graph of the connections from vertices
  `t j` to a root `r`. Its vertices are the indices `j` and the hyperedges; an index points to the
  hyperedges at `t j`, and an open hyperedge to the hyperedges that meet it. A path that starts at
  `j` visits no other index.
* `Network.mem_boxAll_conn_iff`: **Menger's theorem for connections to a root**, for networks of
  hyperedges. The vertices `t j` are joined to `r` by pairwise disjoint sets of open hyperedges
  exactly when, for every set `Z` of hyperedges, at most `#Z` of the vertices `t j` are separated
  from `r` after `Z` is closed.
-/

@[expose] public section

open BernoulliCube Finset Function

namespace Percolation

/-! ### Menger's theorem, vertex form -/

section VertexForm

variable {V : Type*} [Fintype V] [DecidableEq V] {N : V → Option (Set V)} {A B : Set V} {k : ℕ}

omit [Fintype V] [DecidableEq V] in
/-- The vertices of `k` disjoint open paths from `A` to `B` meet every set `C` that meets all open
paths from `A` to `B` in `k` different points. -/
theorem le_card_of_isOpenVertexPath {P : Fin k → List V} (hP : ∀ j, IsOpenVertexPath N A B (P j))
    (hd : Pairwise fun i j => (P i).Disjoint (P j)) {C : Finset V}
    (hC : ∀ l, IsOpenVertexPath N A B l → ∃ v ∈ l, v ∈ C) : k ≤ #C := by
  choose c hcP hcC using fun j => hC (P j) (hP j)
  calc k = #(univ : Finset (Fin k)) := by simp
    _ ≤ #C := card_le_card_of_injOn c (fun j _ => hcC j) fun i _ j _ h => by
      by_contra hne
      exact hd hne (hcP i) (by rw [h]; exact hcP j)

open scoped Classical in
/-- The cut defined by a set `D` of vertices: the vertices outside `D` that lie in `A` or are
out-neighbours of `D`, and the open vertices of `D` that lie in `B`. -/
noncomputable def pathCut (N : V → Option (Set V)) (A B : Set V) (D : Finset V) : Finset V :=
  {w | if w ∈ D then w ∈ B ∧ N w ≠ none else w ∈ A ∨ ∃ v ∈ D, ∃ S ∈ N v, w ∈ S}

/-- The cut defined by `D` meets every open path from `A` to `B`: a path that avoids it starts in
`D`, stays in `D`, and ends at an open vertex of `D ∩ B`. -/
theorem exists_mem_pathCut (D : Finset V) {l : List V} (hl : IsOpenVertexPath N A B l) :
    ∃ v ∈ l, v ∈ pathCut N A B D := by
  by_contra hno
  push Not at hno
  have hnoOut : ∀ w ∈ l, w ∉ D → ¬(w ∈ A ∨ ∃ v ∈ D, ∃ S ∈ N v, w ∈ S) :=
    fun w hw hwD hc => hno w hw (by simpa [pathCut, hwD] using hc)
  have hnoClosed : ∀ w ∈ l, w ∈ D → N w ≠ none → w ∈ B → False :=
    fun w hw hwD hN hwB => hno w hw (by simpa [pathCut, hwD] using ⟨hwB, hN⟩)
  cases l with
  | nil =>
    obtain ⟨v, hv, -⟩ := hl.head_mem
    simp at hv
  | cons a m =>
    obtain ⟨v, hv, hvA⟩ := hl.head_mem
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
    rw [← hv] at hvA
    have haD : a ∈ D := by
      by_contra h
      exact hnoOut a List.mem_cons_self h (Or.inl hvA)
    -- every vertex of a chain starting in `D` stays in `D`
    have key : ∀ (k : List V) (b : V), (b :: k).IsChain (fun v w => ∃ S ∈ N v, w ∈ S) →
        b ∈ D → (∀ w ∈ b :: k, w ∈ a :: m) → ∀ w ∈ b :: k, w ∈ D := by
      intro k
      induction k with
      | nil =>
        intro b _ hb _ w hw
        simp only [List.mem_singleton] at hw
        rw [hw]
        exact hb
      | cons c k ih =>
        intro b hc hb hall w hw
        obtain ⟨⟨S, hS, hcS⟩, hc'⟩ := List.isChain_cons_cons.1 hc
        have hcD : c ∈ D := by
          by_contra h
          exact hnoOut c (hall c (List.mem_cons_of_mem _ List.mem_cons_self)) h
            (Or.inr ⟨b, hb, S, hS, hcS⟩)
        rcases List.mem_cons.1 hw with rfl | hw'
        · exact hb
        · exact ih c hc' hcD (fun x hx => hall x (List.mem_cons_of_mem _ hx)) w hw'
    have hallD : ∀ w ∈ a :: m, w ∈ D := key m a hl.isChain haD (fun _ h => h)
    obtain ⟨u, hu, huB⟩ := hl.last_mem
    have huL : u ∈ a :: m := List.mem_of_mem_getLast? hu
    exact hnoClosed u huL (hallD u huL) (hl.isOpen u huL) huB

/-- The cut defined by `D` has at most as many points as the term of `D` in the minimum formula of
the transversal rank, minus the number of vertices outside `A`. -/
theorem card_pathCut_add_le (D : Finset V) :
    #(pathCut N A B D) + Aᶜ.ncard ≤
      #(D.biUnion fun v => pathTargets A B v (N v)) + #(univ \ D) := by
  classical
  have hA : Aᶜ.ncard = #(univ.filter fun w => w ∉ A) := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp
  have hD : #(univ \ D) = #(univ.filter fun w => w ∉ D) := by
    congr 1
    ext w
    simp
  have hcut : pathCut N A B D = univ.filter fun w => if w ∈ D then w ∈ B ∧ N w ≠ none
      else w ∈ A ∨ ∃ v ∈ D, ∃ S ∈ N v, w ∈ S := by
    ext w
    simp [pathCut]
  have hT : D.biUnion (fun v => pathTargets A B v (N v)) =
      (univ.filter fun w => w ∉ A ∧ (w ∈ D ∨ ∃ v ∈ D, ∃ S ∈ N v, w ∈ S)).disjSum
        (univ.filter fun v => v ∈ D ∧ v ∈ B ∧ N v ≠ none) := by
    ext r
    rcases r with w | v
    · rw [mem_biUnion, mem_disjSum]
      constructor
      · rintro ⟨u, huD, hw⟩
        rw [inl_mem_pathTargets] at hw
        refine Or.inl ⟨w, mem_filter.2 ⟨mem_univ _, hw.1, ?_⟩, rfl⟩
        rcases hw.2 with rfl | ⟨S, hS, hwS⟩
        · exact Or.inl huD
        · exact Or.inr ⟨u, huD, S, hS, hwS⟩
      · rintro (⟨a, ha, h⟩ | ⟨b, -, h⟩)
        · obtain rfl := Sum.inl.inj h
          obtain ⟨-, hwA, hwD⟩ := mem_filter.1 ha
          rcases hwD with hwD | ⟨u, huD, S, hS, hwS⟩
          · exact ⟨a, hwD, inl_mem_pathTargets.2 ⟨hwA, Or.inl rfl⟩⟩
          · exact ⟨u, huD, inl_mem_pathTargets.2 ⟨hwA, Or.inr ⟨S, hS, hwS⟩⟩⟩
        · exact (Sum.inr_ne_inl h).elim
    · rw [mem_biUnion, mem_disjSum]
      constructor
      · rintro ⟨u, huD, hv⟩
        rw [inr_mem_pathTargets] at hv
        obtain ⟨hvu, hB, hN⟩ := hv
        refine Or.inr ⟨u, mem_filter.2 ⟨mem_univ _, huD, hB, hN⟩, ?_⟩
        rw [hvu]
      · rintro (⟨a, -, h⟩ | ⟨b, hb, h⟩)
        · exact (Sum.inl_ne_inr h).elim
        · obtain rfl := Sum.inr.inj h
          obtain ⟨-, hbD, hbB, hbN⟩ := mem_filter.1 hb
          exact ⟨b, hbD, inr_mem_pathTargets.2 ⟨rfl, hbB, hbN⟩⟩
  rw [hA, hD, hT, card_disjSum, hcut]
  simp only [card_filter, ← sum_add_distrib]
  refine le_of_eq (sum_congr rfl fun w _ => ?_)
  by_cases hwD : w ∈ D <;> by_cases hwA : w ∈ A <;> simp [hwA, hwD, add_comm]

omit [Fintype V] [DecidableEq V] in
/-- If there are no `k` vertex-disjoint open paths from `A` to `B`, then fewer than `k` vertices
meet all open paths from `A` to `B`. -/
theorem exists_card_lt_of_not_exists_paths [Finite V]
    (h : ¬∃ P : Fin k → List V, (∀ j, IsOpenVertexPath N A B (P j)) ∧
      Pairwise fun i j => (P i).Disjoint (P j)) :
    ∃ C : Finset V, #C < k ∧ ∀ l, IsOpenVertexPath N A B l → ∃ v ∈ l, v ∈ C := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨D, hD⟩ := exists_transversalRank_image_eq fun v => pathTargets A B v (N v)
  have hlt : transversalRank Prod.snd (univ.image fun v => (v, pathTargets A B v (N v))) <
      Aᶜ.ncard + k := by
    by_contra hle
    exact h (exists_paths_of_le_transversalRank (not_lt.1 hle))
  refine ⟨pathCut N A B D, ?_, fun l hl => exists_mem_pathCut D hl⟩
  have := card_pathCut_add_le (N := N) (A := A) (B := B) D
  omega

omit [Fintype V] [DecidableEq V] in
/-- **Menger's theorem**, vertex form: in a finite directed graph with open and closed vertices,
there are `k` vertex-disjoint open paths from `A` to `B` exactly when every set of vertices that
meets all open paths from `A` to `B` has at least `k` points. -/
theorem exists_disjoint_isOpenVertexPath_iff [Finite V] :
    (∃ P : Fin k → List V, (∀ j, IsOpenVertexPath N A B (P j)) ∧
      Pairwise fun i j => (P i).Disjoint (P j)) ↔
    ∀ C : Finset V, (∀ l, IsOpenVertexPath N A B l → ∃ v ∈ l, v ∈ C) → k ≤ #C := by
  refine ⟨fun ⟨P, hP, hd⟩ C hC => le_card_of_isOpenVertexPath hP hd hC, fun h => ?_⟩
  by_contra hn
  obtain ⟨C, hC, hCl⟩ := exists_card_lt_of_not_exists_paths hn
  exact (h C hCl).not_gt hC

end VertexForm

/-! ### The directed graph of a fan -/

namespace Network

variable {V E J : Type*} (G : Network V E)

/-- The directed graph of the connections from the vertices `t j` to a root. Its vertices are the
indices `j` and the hyperedges. The index `j` is open and points to the hyperedges that contain
`t j`; an open hyperedge points to the hyperedges that meet it, and a closed one is closed. No
vertex points to an index. -/
def fanState (t : J → V) (ω : E → Bool) : J ⊕ E → Option (Set (J ⊕ E))
  | .inl j => some (Sum.inr '' {e | t j ∈ G.members e})
  | .inr e => (edgeState (fun e => (G.members e : Set V)) (fun e => (G.members e : Set V)) e
      (ω e)).map (Sum.inr '' ·)

/-- The ends of the paths of a fan to the root `r`: the indices `j` with `t j = r` and the
hyperedges that contain `r`. -/
def fanEnds (t : J → V) (r : V) : Set (J ⊕ E) :=
  {f | Sum.elim (fun j => t j = r) (fun e => r ∈ G.members e) f}

/-- The state of an index. -/
@[simp]
theorem fanState_inl (t : J → V) (ω : E → Bool) (j : J) :
    G.fanState t ω (.inl j) = some (Sum.inr '' {e | t j ∈ G.members e}) :=
  rfl

variable {G} in
/-- The ends of a fan that are indices. -/
@[simp]
theorem inl_mem_fanEnds {t : J → V} {r : V} {j : J} : .inl j ∈ G.fanEnds t r ↔ t j = r :=
  Iff.rfl

variable {G} in
/-- The ends of a fan that are hyperedges. -/
@[simp]
theorem inr_mem_fanEnds {t : J → V} {r : V} {e : E} : .inr e ∈ G.fanEnds t r ↔ r ∈ G.members e :=
  Iff.rfl

variable {G}

/-- Every out-neighbour in the directed graph of a fan is a hyperedge. -/
theorem exists_eq_inr_of_mem_fanState {t : J → V} {ω : E → Bool} {v : J ⊕ E}
    {S : Set (J ⊕ E)} (hS : S ∈ G.fanState t ω v) {f : J ⊕ E} (hf : f ∈ S) : ∃ e, f = .inr e := by
  cases v with
  | inl i =>
    obtain rfl : Sum.inr '' {e | t i ∈ G.members e} = S := Option.some.inj hS
    obtain ⟨e, -, rfl⟩ := hf
    exact ⟨e, rfl⟩
  | inr e =>
    obtain ⟨S', -, rfl⟩ := Option.map_eq_some_iff.1 hS
    obtain ⟨e', -, rfl⟩ := hf
    exact ⟨e', rfl⟩

/-- A hyperedge is an open vertex of the fan exactly when it is open. -/
theorem fanState_inr_ne_none {t : J → V} {ω : E → Bool} {e : E} :
    G.fanState t ω (.inr e) ≠ none ↔ ω e = true := by
  simp only [fanState, ne_eq, Option.map_eq_none_iff]
  exact edgeState_ne_none

/-- A step from a hyperedge to a hyperedge in the fan is a step in the directed graph of the
hyperedges. -/
theorem exists_mem_fanState_inr_iff {t : J → V} {ω : E → Bool} {e e' : E} :
    (∃ S ∈ G.fanState t ω (.inr e), Sum.inr e' ∈ S) ↔
      ∃ S ∈ edgeState (fun e => (G.members e : Set V)) (fun e => (G.members e : Set V)) e (ω e),
        e' ∈ S := by
  simp only [fanState, Option.mem_def, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, he'⟩
    exact ⟨S, hS, Sum.inr_injective.mem_set_image.1 he'⟩
  · rintro ⟨S, hS, he'⟩
    exact ⟨_, ⟨S, hS, rfl⟩, Set.mem_image_of_mem _ he'⟩

/-- The vertices after the first one on a chain of the fan are hyperedges. -/
theorem exists_eq_inr_of_mem_tail {t : J → V} {ω : E → Bool} :
    ∀ {l : List (J ⊕ E)}, l.IsChain (fun v w => ∃ S ∈ G.fanState t ω v, w ∈ S) →
      ∀ f ∈ l.tail, ∃ e, f = .inr e
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · obtain ⟨S, hS, hb⟩ := h.1
      exact exists_eq_inr_of_mem_fanState hS hb
    · exact exists_eq_inr_of_mem_tail h.2 f hf

/-- A list of hyperedges, written as vertices of the fan. -/
private theorem exists_eq_map_inr {l : List (J ⊕ E)} (h : ∀ f ∈ l, ∃ e, f = .inr e) :
    ∃ m : List E, l = m.map .inr := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons f l ih =>
    obtain ⟨e, rfl⟩ := h f List.mem_cons_self
    obtain ⟨m, rfl⟩ := ih fun f hf => h f (List.mem_cons_of_mem _ hf)
    exact ⟨e :: m, rfl⟩

/-- An open path of a fan starts at an index `j`, visits no other index, and its hyperedges are
open and join `t j` to the root. -/
theorem _root_.Percolation.IsOpenVertexPath.fan_conn [DecidableEq J] [DecidableEq E]
    {t : J → V} {r : V} {ω : E → Bool} {l : List (J ⊕ E)}
    (hl : IsOpenVertexPath (G.fanState t ω) (Set.range Sum.inl) (G.fanEnds t r) l) :
    ∃ j, l.head? = some (.inl j) ∧ (∀ i, .inl i ∈ l → i = j) ∧ (∀ e, .inr e ∈ l → ω e = true) ∧
      G.conn (fun e => decide (.inr e ∈ l)) (t j) r := by
  obtain ⟨_, hhead, j, rfl⟩ := hl.head_mem
  obtain ⟨l', rfl⟩ : ∃ l', l = .inl j :: l' := by
    cases l with
    | nil => simp at hhead
    | cons a l' => exact ⟨l', by simpa using hhead⟩
  obtain ⟨m, rfl⟩ := exists_eq_map_inr (exists_eq_inr_of_mem_tail hl.isChain)
  have hopen : ∀ e, .inr e ∈ Sum.inl j :: m.map Sum.inr → ω e = true := fun e he =>
    fanState_inr_ne_none.1 (hl.isOpen _ he)
  refine ⟨j, rfl, fun i hi => by simpa using hi, hopen, ?_⟩
  cases m with
  | nil =>
    obtain ⟨_, hlast, hr⟩ := hl.last_mem
    obtain rfl : Sum.inl j = _ := by simpa using hlast
    rw [inl_mem_fanEnds.1 hr]
  | cons e m =>
    rw [← Set.mem_ofPred_eq (p := fun ω => G.conn ω (t j) r), setOf_conn_eq_openConn]
    have hc := hl.isChain
    rw [List.map_cons, List.isChain_cons_cons, ← List.map_cons, List.isChain_map] at hc
    refine IsOpenVertexPath.mem_openConn (ω := ω) (l := e :: m) ⟨?_, fun e' he' => ?_, ?_, ?_, ?_⟩
      fun e' he' => decide_eq_true (List.mem_cons_of_mem _ (List.mem_map_of_mem he'))
    · exact (List.nodup_cons.1 hl.nodup).2.of_map _
    · exact edgeState_ne_none.2 (hopen e' (List.mem_cons_of_mem _ (List.mem_map_of_mem he')))
    · exact hc.2.imp fun _ _ => exists_mem_fanState_inr_iff.1
    · obtain ⟨S, hS, he⟩ := hc.1
      obtain rfl := Option.some.inj hS
      have hej : e ∈ {e | t j ∈ G.members e} := Sum.inr_injective.mem_set_image.1 he
      exact ⟨e, rfl, t j, hej, rfl⟩
    · obtain ⟨_, hlast, hr⟩ := hl.last_mem
      rw [List.map_cons, List.getLast?_cons_cons, ← List.map_cons, List.getLast?_map] at hlast
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 hlast
      exact ⟨e', he', r, inr_mem_fanEnds.1 hr, rfl⟩

/-- A connection of `t j` to the root by hyperedges that are open in `ω' ≤ ω` gives an open path of
the fan of `ω` that visits only `j` and hyperedges that are open in `ω'`. -/
theorem exists_isOpenVertexPath_fan_of_conn {t : J → V} {r : V} {ω ω' : E → Bool} (hω : ω' ≤ ω)
    {j : J} (h : G.conn ω' (t j) r) :
    ∃ l, IsOpenVertexPath (G.fanState t ω) (Set.range Sum.inl) (G.fanEnds t r) l ∧
      ∀ f ∈ l, f = .inl j ∨ ∃ e, f = .inr e ∧ ω' e = true := by
  by_cases hjr : t j = r
  · refine ⟨[.inl j], ⟨List.nodup_singleton _, by simp, List.isChain_singleton _,
      ⟨_, rfl, j, rfl⟩, ⟨_, rfl, hjr⟩⟩, by simp⟩
  have hmem : ω' ∈ openConn (fun e => (G.members e : Set V)) (fun e => (G.members e : Set V))
      {t j} {r} := by
    rw [← setOf_conn_eq_openConn]
    exact h
  obtain ⟨l, hl⟩ := exists_isOpenVertexPath_of_mem_openConn (Set.disjoint_singleton.2 hjr) hmem
  have hopen : ∀ e ∈ l, ω' e = true := fun e he => edgeState_ne_none.1 (hl.isOpen e he)
  obtain ⟨e₁, l', rfl⟩ : ∃ e₁ l', l = e₁ :: l' := by
    obtain ⟨_, hh, -⟩ := hl.head_mem
    cases l with
    | nil => simp at hh
    | cons e₁ l' => exact ⟨e₁, l', rfl⟩
  refine ⟨.inl j :: (e₁ :: l').map .inr, ⟨?_, fun v hv => ?_, ?_, ⟨_, rfl, j, rfl⟩, ?_⟩,
    fun f hf => ?_⟩
  · exact List.nodup_cons.2 ⟨by simp, hl.nodup.map Sum.inr_injective⟩
  · rcases List.mem_cons.1 hv with rfl | hv
    · simp
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
      exact fanState_inr_ne_none.2 (Bool.le_iff_imp.1 (hω e) (hopen e he))
  · rw [List.map_cons, List.isChain_cons_cons, ← List.map_cons, List.isChain_map]
    refine ⟨?_, hl.isChain.imp fun e e' he' => exists_mem_fanState_inr_iff.2 ?_⟩
    · obtain ⟨_, hh, x, hx, hxt⟩ := hl.head_mem
      obtain rfl : e₁ = _ := by simpa using hh
      obtain rfl : x = t j := hxt
      exact ⟨_, rfl, Set.mem_image_of_mem _ hx⟩
    · obtain ⟨S, hS, he'⟩ := he'
      obtain ⟨hω', rfl⟩ := mem_edgeState.1 hS
      exact ⟨_, mem_edgeState.2 ⟨Bool.le_iff_imp.1 (hω e) hω', rfl⟩, he'⟩
  · obtain ⟨e, he, y, hy, hyr⟩ := hl.last_mem
    obtain rfl : y = r := hyr
    refine ⟨.inr e, ?_, inr_mem_fanEnds.2 hy⟩
    rw [List.map_cons, List.getLast?_cons_cons, ← List.map_cons, List.getLast?_map, he]
    rfl
  · rcases List.mem_cons.1 hf with rfl | hf
    · exact .inl rfl
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hf
      exact .inr ⟨e, rfl, hopen e he⟩

/-- Disjoint connections to the root survive the closure of `Z` for all but at most `#Z` of the
vertices `t j`: a connection that is cut contains a hyperedge of `Z`, and the connections are
disjoint. -/
theorem ncard_not_conn_le_of_mem_boxAll [DecidableEq E] {t : J → V} {r : V} {ω : E → Bool}
    (h : ω ∈ boxAll fun j => {ω | G.conn ω (t j) r}) (Z : Finset E) :
    {j | ¬G.conn (fun e => ω e && decide (e ∉ Z)) (t j) r}.ncard ≤ #Z := by
  rw [IsUpperSet.mem_boxAll_iff fun _ _ _ h hω => G.conn_mono h hω] at h
  obtain ⟨K, hK, hKj⟩ := h
  have hcut : ∀ j, ¬G.conn (fun e => ω e && decide (e ∉ Z)) (t j) r → ∃ z ∈ K j, z ∈ Z := by
    intro j hj
    by_contra hz
    push Not at hz
    refine hj (G.conn_mono (fun e => Bool.le_iff_imp.2 fun he => ?_) (hKj j).2)
    have he' := of_decide_eq_true he
    simp [(hKj j).1 e he', hz e he']
  rcases isEmpty_or_nonempty E with hE | hE
  · have : {j | ¬G.conn (fun e => ω e && decide (e ∉ Z)) (t j) r} = ∅ :=
      Set.eq_empty_of_forall_notMem fun j hj => isEmptyElim (hcut j hj).choose
    simp [this]
  choose! z hzK hzZ using hcut
  rw [← Set.ncard_coe_finset Z]
  refine Set.ncard_le_ncard_of_injOn z (fun j hj => hzZ j hj) (fun i hi j hj hij => ?_)
    (Z.finite_toSet)
  by_contra hne
  exact Finset.disjoint_left.1 (hK hne) (hzK i hi) (hij ▸ hzK j hj)

/-- If closing any set `Z` of hyperedges separates at most `#Z` of the vertices `t j` from the
root, then the fan has one open path for every index. -/
theorem exists_fan_paths [Finite E] [DecidableEq E] [Fintype J] {t : J → V} {r : V}
    {ω : E → Bool}
    (h : ∀ Z : Finset E, {j | ¬G.conn (fun e => ω e && decide (e ∉ Z)) (t j) r}.ncard ≤ #Z) :
    ∃ P : Fin (Fintype.card J) → List (J ⊕ E),
      (∀ i, IsOpenVertexPath (G.fanState t ω) (Set.range Sum.inl) (G.fanEnds t r) (P i)) ∧
        Pairwise fun i j => (P i).Disjoint (P j) := by
  classical
  have := Fintype.ofFinite E
  by_contra hn
  obtain ⟨C, hC, hCl⟩ := exists_card_lt_of_not_exists_paths hn
  let I : Finset J := C.preimage Sum.inl Sum.inl_injective.injOn
  let Z : Finset E := C.preimage Sum.inr Sum.inr_injective.injOn
  -- an index outside `C` is separated after the hyperedges of `C` are closed
  have hsep : ∀ j ∉ I, ¬G.conn (fun e => ω e && decide (e ∉ Z)) (t j) r := by
    intro j hj hconn
    obtain ⟨l, hl, hlf⟩ := exists_isOpenVertexPath_fan_of_conn (ω := ω)
      (ω' := fun e => ω e && decide (e ∉ Z)) (fun e => Bool.le_iff_imp.2 fun he => by simp_all)
      hconn
    obtain ⟨v, hv, hvC⟩ := hCl l hl
    rcases hlf v hv with rfl | ⟨e, rfl, he⟩
    · exact hj (mem_preimage.2 hvC)
    · have he' : ω e = true ∧ e ∉ Z := by simpa using he
      exact he'.2 (mem_preimage.2 hvC)
  have h1 : #(univ \ I) ≤ #Z := by
    refine le_trans ?_ (h Z)
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun j hj => hsep j (mem_sdiff.1 hj).2) (Set.toFinite _)
  have h2 : #I + #Z ≤ #C := by
    rw [← card_disjSum]
    refine card_le_card fun x hx => ?_
    rcases x with j | e
    · exact mem_preimage.1 (inl_mem_disjSum.1 hx)
    · exact mem_preimage.1 (inr_mem_disjSum.1 hx)
  have h3 := card_sdiff_add_card_eq_card (subset_univ I)
  rw [card_univ] at h3
  omega

/-- One open path of the fan for every index gives disjoint connections to the root. -/
theorem mem_boxAll_of_fan_paths [Finite E] [Fintype J] {t : J → V} {r : V}
    {ω : E → Bool} {P : Fin (Fintype.card J) → List (J ⊕ E)}
    (hP : ∀ i, IsOpenVertexPath (G.fanState t ω) (Set.range Sum.inl) (G.fanEnds t r) (P i))
    (hd : Pairwise fun i j => (P i).Disjoint (P j)) :
    ω ∈ boxAll fun j => {ω | G.conn ω (t j) r} := by
  classical
  have := Fintype.ofFinite E
  choose h hh _ hopen hconn using fun i => (hP i).fan_conn
  have hmem : ∀ i, Sum.inl (h i) ∈ P i := fun i => List.mem_of_mem_head? (hh i)
  have hinj : Injective h := fun i i' hii' => by
    by_contra hne
    exact hd hne (hmem i) (hii' ▸ hmem i')
  let σ := Equiv.ofBijective h ((Fintype.bijective_iff_injective_and_card h).2 ⟨hinj, by simp⟩)
  rw [IsUpperSet.mem_boxAll_iff fun _ _ _ h hω => G.conn_mono h hω]
  refine ⟨fun j => {e | Sum.inr e ∈ P (σ.symm j)}, fun i j hij => ?_, fun j => ⟨fun e he =>
    hopen _ e (mem_filter.1 he).2, ?_⟩⟩
  · refine Finset.disjoint_left.2 fun e hi hj => ?_
    exact hd (σ.symm.injective.ne hij) (mem_filter.1 hi).2 (mem_filter.1 hj).2
  · have := hconn (σ.symm j)
    rw [show h (σ.symm j) = j from σ.apply_symm_apply j] at this
    simpa using this

variable (G)

/-- **Menger's theorem for connections to a root**, for networks of hyperedges: in the
configuration `ω`, the vertices `t j` are joined to `r` by disjoint sets of open hyperedges exactly
when, for every set `Z` of hyperedges, at most `#Z` of the vertices `t j` are separated from `r`
after `Z` is closed. -/
theorem mem_boxAll_conn_iff [Finite E] [DecidableEq E] [Finite J] (t : J → V) (r : V)
    (ω : E → Bool) :
    ω ∈ boxAll (fun j => {ω | G.conn ω (t j) r}) ↔
      ∀ Z : Finset E, {j | ¬G.conn (fun e => ω e && decide (e ∉ Z)) (t j) r}.ncard ≤ #Z := by
  have := Fintype.ofFinite E
  have := Fintype.ofFinite J
  exact ⟨ncard_not_conn_le_of_mem_boxAll, fun h =>
    let ⟨_, hP, hd⟩ := exists_fan_paths h
    mem_boxAll_of_fan_paths hP hd⟩

end Network

end Percolation
