/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.List.Range
public import Mathlib.Data.Set.Card
public import Percolation.DisjointOccurrence.Defs
public import Percolation.Tools.Combinatorics.InjectiveMap
public import Percolation.Tools.Matroid.RankTail
public import Percolation.Tools.Matroid.TransversalRank

/-!
# Vertex-disjoint open paths and transversal ranks

Outline: `GUIDE.md` §6.2.

Every vertex `v` of a finite directed graph has a random state `N v`: closed, or open with a set of
out-neighbours. The largest number of vertex-disjoint open paths from `A` to `B` is a transversal
rank, up to a constant.

* `pathTargets A B v o` is the finite set attached to the vertex `v` in the state `o`. It consists
  of the vertices outside `A` that are `v` itself or out-neighbours of `v`, and of a sink `v` if `v`
  is open and lies in `B`.
* `ncard_compl_add_le_transversalRank_iff`: there are `k` vertex-disjoint open paths from `A` to `B`
  exactly when the transversal rank of the sets `pathTargets A B v (N v)` is at least `k` plus the
  number of vertices outside `A`.
* `vertexDisjointPaths_logConcave`: if the states of the vertices are independent, then the
  probability of `k` vertex-disjoint open paths is log-concave in `k`.
-/

@[expose] public section

open Finset Function MeasureTheory

namespace Percolation

variable {V : Type*}

/-! ### The sets attached to the vertices -/

open scoped Classical in
/-- The finite set attached to the vertex `v` in the state `o`: the vertices outside `A` that are
`v` or out-neighbours of `v`, and the sink `v` if `v` is open and lies in `B`. -/
noncomputable def pathTargets [Fintype V] (A B : Set V) (v : V) (o : Option (Set V)) :
    Finset (V ⊕ V) :=
  {r | Sum.elim (fun w => w ∉ A ∧ (w = v ∨ ∃ S ∈ o, w ∈ S)) (fun b => b = v ∧ v ∈ B ∧ o ≠ none) r}

section PathTargets

variable [Fintype V] {A B : Set V} {v w : V} {o : Option (Set V)}

/-- The vertices in `pathTargets A B v o`. -/
@[simp]
theorem inl_mem_pathTargets :
    Sum.inl w ∈ pathTargets A B v o ↔ w ∉ A ∧ (w = v ∨ ∃ S ∈ o, w ∈ S) := by
  simp [pathTargets]

/-- The sink in `pathTargets A B v o`. -/
@[simp]
theorem inr_mem_pathTargets :
    Sum.inr w ∈ pathTargets A B v o ↔ w = v ∧ v ∈ B ∧ o ≠ none := by
  simp [pathTargets]

end PathTargets

/-! ### From paths to representatives -/

section OfPaths

variable {N : V → Option (Set V)} {A B : Set V} {k : ℕ} {P : Fin k → List V}

/-- A vertex has at most one position on disjoint lists without repetitions. -/
theorem eq_and_eq_of_getElem?_eq_some (hP : ∀ j, (P j).Nodup)
    (hd : Pairwise fun i j => (P i).Disjoint (P j)) {j j' : Fin k} {i i' : ℕ} {u : V}
    (h : (P j)[i]? = some u) (h' : (P j')[i']? = some u) : j = j' ∧ i = i' := by
  obtain rfl : j = j' := by
    by_contra hne
    exact hd hne (List.mem_of_getElem? h) (List.mem_of_getElem? h')
  exact ⟨rfl, ((hP j).getElem?_inj (List.getElem?_eq_some_iff.1 h).1).1 (h.trans h'.symm)⟩

/-- A vertex outside `A` is on none of the paths from `A`, or it has a predecessor on one of
them. -/
theorem exists_predecessor (hP : ∀ j, IsOpenVertexPath N A B (P j)) {v : V} (hv : v ∉ A) :
    ∃ u, (∃ j i, (P j)[i]? = some u ∧ (P j)[i + 1]? = some v) ∨ u = v ∧ ∀ j, v ∉ P j := by
  by_cases h : ∃ j, v ∈ P j
  · obtain ⟨j, hj⟩ := h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hj
    cases i with
    | zero =>
      obtain ⟨a, ha, haA⟩ := (hP j).head_mem
      rw [List.head?_eq_getElem?, Option.mem_def, hi] at ha
      exact absurd (Option.some.inj ha ▸ haA) hv
    | succ i =>
      have hlt := (List.getElem?_eq_some_iff.1 hi).1
      exact ⟨(P j)[i], .inl ⟨j, i, List.getElem?_eq_getElem _, hi⟩⟩
  · exact ⟨v, .inr ⟨rfl, not_exists.1 h⟩⟩

/-- `k` vertex-disjoint open paths from `A` to `B` give distinct representatives: a vertex outside
`A` represents its predecessor if it is on a path, and itself otherwise, and `k` sinks represent the
ends of the paths. -/
theorem ncard_compl_add_le_transversalRank [Fintype V] [DecidableEq V]
    (hP : ∀ j, IsOpenVertexPath N A B (P j)) (hd : Pairwise fun i j => (P i).Disjoint (P j)) :
    Aᶜ.ncard + k ≤
      transversalRank Prod.snd (univ.image fun v => (v, pathTargets A B v (N v))) := by
  classical
  have hpos := @eq_and_eq_of_getElem?_eq_some _ _ P (fun j => (hP j).nodup) hd
  choose pred hpred using fun v : ↥Aᶜ => exists_predecessor hP v.property
  have hlast : ∀ j, ∃ b ∈ B, (P j)[(P j).length - 1]? = some b := fun j => by
    obtain ⟨b, hb, hbB⟩ := (hP j).last_mem
    exact ⟨b, hbB, List.getLast?_eq_getElem?.symm.trans hb⟩
  choose last hlastB hlast using hlast
  have hlast_inj : Injective last := fun i j h => (hpos (hlast i) (h ▸ hlast j)).1
  have hinj : Injective (Sum.elim pred last) := by
    refine Injective.sumElim (fun v w h => ?_) hlast_inj fun v j h => ?_
    · rcases hpred v with ⟨j, i, h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hpred w with ⟨j', i', h1', h2'⟩ | ⟨h1', h2'⟩
      · obtain ⟨rfl, rfl⟩ := hpos h1 (h ▸ h1')
        exact Subtype.ext (Option.some.inj (h2.symm.trans h2'))
      · exact absurd (List.mem_of_getElem? (h.trans h1' ▸ h1)) (h2' j)
      · exact absurd (List.mem_of_getElem? (h.symm.trans h1 ▸ h1')) (h2 j')
      · exact Subtype.ext (h1.symm.trans (h.trans h1'))
    · rcases hpred v with ⟨j', i, h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := hpos h1 (h ▸ hlast j)
        have := (List.getElem?_eq_some_iff.1 h2).1
        omega
      · exact h2 j (List.mem_of_getElem? (h.symm.trans h1 ▸ hlast j))
  have h := card_le_transversalRank (N := Prod.snd)
    (A := univ.image fun v => (v, pathTargets A B v (N v)))
    (⟨fun x => (Sum.elim pred last x, pathTargets A B _ (N (Sum.elim pred last x))),
      fun x y h => hinj (congrArg Prod.fst h)⟩ : ↥Aᶜ ⊕ Fin k ↪ V × Finset (V ⊕ V))
    ⟨Sum.map Subtype.val last, Subtype.val_injective.sumMap hlast_inj⟩
    fun x => ⟨mem_image_of_mem _ (mem_univ _), ?_⟩
  · rwa [← Nat.card_eq_fintype_card, Nat.card_sum, Nat.card_fin, Nat.card_coe_set_eq] at h
  · rcases x with v | j
    · refine inl_mem_pathTargets.2 ⟨v.property, ?_⟩
      rcases hpred v with ⟨j, i, h1, h2⟩ | ⟨h1, -⟩
      · obtain ⟨hi, h1⟩ := List.getElem?_eq_some_iff.1 h1
        obtain ⟨hi', h2⟩ := List.getElem?_eq_some_iff.1 h2
        have h3 := List.isChain_iff_getElem.1 (hP j).isChain i hi'
        rw [h1, h2] at h3
        exact .inr h3
      · exact .inl h1.symm
    · exact inr_mem_pathTargets.2 ⟨rfl, hlastB j, (hP j).isOpen _ (List.mem_of_getElem? (hlast j))⟩

end OfPaths

/-! ### From representatives to paths -/

/-- A sequence of distinct vertices `w 0, …, w n`, each of them an out-neighbour of the preceding
one, is an open path if it starts in `A` and ends at an open vertex of `B`. -/
theorem isOpenVertexPath_map_range {N : V → Option (Set V)} {A B : Set V} {w : ℕ → V} {n : ℕ}
    (h0 : w 0 ∈ A) (hn : w n ∈ B ∧ N (w n) ≠ none) (hw : ∀ i ≤ n, ∀ j ≤ n, w i = w j → i = j)
    (hstep : ∀ i < n, ∃ S ∈ N (w i), w (i + 1) ∈ S) :
    IsOpenVertexPath N A B ((List.range (n + 1)).map w) where
  nodup := List.nodup_range.map_on fun i hi j hj h =>
    hw i (Nat.lt_succ_iff.1 (List.mem_range.1 hi)) j (Nat.lt_succ_iff.1 (List.mem_range.1 hj)) h
  isOpen v hv := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
    rcases (Nat.lt_succ_iff.1 (List.mem_range.1 hi)).lt_or_eq with hi | rfl
    · obtain ⟨S, hS, -⟩ := hstep i hi
      rw [Option.mem_def.1 hS]
      exact Option.some_ne_none S
    · exact hn.2
  isChain := by
    rw [List.isChain_map, List.isChain_range_succ]
    exact hstep
  head_mem := ⟨w 0, by simp [List.head?_range], h0⟩
  last_mem := ⟨w n, by simp [List.getLast?_range], hn.1⟩

variable [Fintype V] [DecidableEq V] {N : V → Option (Set V)} {A B : Set V} {k : ℕ}

/-- Distinct representatives for `k` more sets than there are vertices outside `A` give `k`
vertex-disjoint open paths from `A` to `B`: follow the representatives from every vertex of `A`. -/
theorem exists_paths_of_le_transversalRank (h : Aᶜ.ncard + k ≤
      transversalRank Prod.snd (univ.image fun v => (v, pathTargets A B v (N v)))) :
    ∃ P : Fin k → List V, (∀ j, IsOpenVertexPath N A B (P j)) ∧
      Pairwise fun i j => (P i).Disjoint (P j) := by
  obtain ⟨e, r, hr⟩ := le_transversalRank_image_iff.1 h
  obtain ⟨g, hg, hge⟩ := exists_injective_extend e r
  -- `D` is the set of the vertices `v` that are represented by a vertex, namely by `g v`
  let D : Set V := {v | ∃ j w, e j = v ∧ r j = .inl w}
  have hD : ∀ v ∈ D, g v ∉ A ∧ (g v = v ∨ ∃ S ∈ N v, g v ∈ S) := by
    rintro _ ⟨j, w, rfl, hw⟩
    rw [hge j w hw]
    exact inl_mem_pathTargets.1 (hw ▸ hr j)
  obtain ⟨n, hn, horb⟩ := exists_disjoint_iterates hg fun v hv => (hD v hv).1
  -- the orbits of at least `k` points of `A` end at open vertices of `B`
  let Q : Set V := {a | a ∈ A ∧ g^[n a] a ∈ B ∧ N (g^[n a] a) ≠ none}
  have hQA : Q ⊆ A := fun _ ha => ha.1
  have hQ : k ≤ Nat.card Q := by
    have h1 : (A \ Q).ncard ≤ (Set.range e)ᶜ.ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun a => g^[n a] a) (fun a ha => ?_) fun a ha b hb hab =>
        (horb a ha.1 b hb.1 _ le_rfl _ le_rfl hab).1
      rintro ⟨j, hj⟩
      rcases hrj : r j with w | b
      · exact (hn a ha.1).1 ⟨j, w, hj, hrj⟩
      · exact ha.2 ⟨ha.1, hj ▸ (inr_mem_pathTargets.1 (hrj ▸ hr j)).2⟩
    have h2 := Set.ncard_sdiff_add_ncard_of_subset hQA
    have h3 := Set.ncard_add_ncard_compl A
    have h4 := Set.ncard_add_ncard_compl (Set.range e)
    rw [Set.ncard_range_of_injective e.injective, Nat.card_fin] at h4
    rw [Nat.card_coe_set_eq]
    omega
  let p : Fin k ↪ Q := (Fin.castLEEmb hQ).trans (Finite.equivFin Q).symm.toEmbedding
  refine ⟨fun j => (List.range (n (p j) + 1)).map fun i => g^[i] (p j), fun j => ?_,
    fun i j hij v hv hv' => ?_⟩
  · have ha := hQA (p j).property
    refine isOpenVertexPath_map_range ha (p j).property.2
      (fun i hi l hl h => (horb _ ha _ ha i hi l hl h).2) fun i hi => ?_
    rw [iterate_succ_apply']
    refine (hD _ ((hn _ ha).2 i hi)).2.resolve_left fun h => ?_
    rw [← iterate_succ_apply' g] at h
    exact i.succ_ne_self (horb _ ha _ ha _ hi _ hi.le h).2
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hv
    obtain ⟨l', hl', h⟩ := List.mem_map.1 hv'
    rw [List.mem_range, Nat.lt_succ_iff] at hl hl'
    exact hij (p.injective (Subtype.ext
      (horb _ (hQA (p i).property) _ (hQA (p j).property) l hl l' hl' h.symm).1))

/-- **Vertex-disjoint open paths as a transversal rank**: there are `k` vertex-disjoint open paths
from `A` to `B` exactly when the sets `pathTargets A B v (N v)` have transversal rank at least `k`
plus the number of vertices outside `A`. -/
theorem ncard_compl_add_le_transversalRank_iff : Aᶜ.ncard + k ≤
      transversalRank Prod.snd (univ.image fun v => (v, pathTargets A B v (N v))) ↔
    ∃ P : Fin k → List V, (∀ j, IsOpenVertexPath N A B (P j)) ∧
      Pairwise fun i j => (P i).Disjoint (P j) :=
  ⟨exists_paths_of_le_transversalRank,
    fun ⟨_, hP, hd⟩ => ncard_compl_add_le_transversalRank hP hd⟩

omit [DecidableEq V] in
/-- **Log-concavity of the number of vertex-disjoint open paths** from `A` to `B`, when every
vertex has an independent random state: closed, or open with a random set of out-neighbours. -/
theorem vertexDisjointPaths_logConcave {Ω : V → Type*} [∀ i, Finite (Ω i)]
    [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (N : ∀ v, Ω v → Option (Set V)) (A B : Set V) (k : ℕ) :
    let f : ℕ → ℝ := fun k => (Measure.pi μ).real {ω | ∃ P : Fin k → List V,
      (∀ j, IsOpenVertexPath (fun v => N v (ω v)) A B (P j)) ∧
        Pairwise fun i j => (P i).Disjoint (P j)}
    f k * f (k + 2) ≤ f (k + 1) ^ 2 := by
  classical
  intro f
  simpa only [f, RankFunction.transversal_rk, add_assoc,
    ncard_compl_add_le_transversalRank_iff] using
    (RankFunction.transversal Prod.snd).tail_mul_tail_le_sq μ
      (fun v ω => (v, pathTargets A B v (N v ω))) (Aᶜ.ncard + k)

end Percolation
