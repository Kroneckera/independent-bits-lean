/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.Linarith

/-!
# Pieces of a weighted connected graph

Mathlib-only tool. Outline: `GUIDE.md` §8.5.

* `SimpleGraph.Reachable.exists_adj_dist_eq_add_one`: a vertex from which `v` is reachable has a
  neighbour one step nearer to `v`.
* `SimpleGraph.exists_adj_connected_induce_erase`: a finite connected set of at least two vertices
  has a vertex whose removal leaves it connected.
* `SimpleGraph.exists_disjoint_pieces`: a connected finite graph whose vertex weights are small and
  whose total weight is large splits into `k + 1` pieces of large weight with pairwise disjoint
  sets of edges and of vertices. Small and large are given by an increasing predicate `P`, so that
  one proof covers `s ≤ ·` and `M < ·`.
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

section Dist

variable {α : Type*} {H : SimpleGraph α} {u v : α}

/-- A vertex `u ≠ v` from which `v` is reachable has a neighbour that is one step nearer to
`v`. -/
theorem Reachable.exists_adj_dist_eq_add_one (h : H.Reachable u v) (hne : u ≠ v) :
    ∃ w, H.Adj u w ∧ H.dist u v = H.dist w v + 1 := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ w _ hadj q =>
    refine ⟨w, hadj, ?_⟩
    have hr : H.Reachable w v := ⟨q⟩
    obtain ⟨q', hq'⟩ := hr.exists_walk_length_eq_dist
    have h1 : H.dist u v ≤ (SimpleGraph.Walk.cons hadj q').length := SimpleGraph.dist_le _
    have h2 : H.dist w v ≤ q.length := SimpleGraph.dist_le q
    simp only [SimpleGraph.Walk.length_cons] at hp h1
    omega

end Dist

variable {α : Type*} {H : SimpleGraph α}

/-- A finite connected set of at least two vertices has a vertex `ℓ` whose removal leaves it
connected, and `ℓ` has a neighbour `x` in the set. -/
theorem exists_adj_connected_induce_erase [DecidableEq α] {S : Finset α}
    (hS : (H.induce (S : Set α)).Connected)
    (h2 : 1 < #S) : ∃ ℓ ∈ S, ∃ x ∈ S.erase ℓ, H.Adj x ℓ ∧
      (H.induce ((S.erase ℓ : Finset α) : Set α)).Connected := by
  have hnt : (S : Set α).Nontrivial := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card_iff_nontrivial.1 h2
    exact ⟨a, ha, b, hb, hab⟩
  have : Nontrivial (S : Set α) := Set.nontrivial_coe_sort.2 hnt
  obtain ⟨v, hv⟩ := hS.exists_connected_induce_compl_singleton_of_finite_nontrivial
  have hℓS : v.val ∈ S := v.property
  let f : ((H.induce (S : Set α)).induce {v}ᶜ) →g (H.induce ((S.erase v.val : Finset α) : Set α)) :=
    { toFun := fun a => ⟨a.val.val, Finset.mem_coe.2 (Finset.mem_erase.2
        ⟨fun h => a.property (Set.mem_singleton_iff.2 (Subtype.ext h)),
          Finset.mem_coe.1 a.val.property⟩)⟩
      map_rel' := fun h => h }
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨hyne, hyS⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hy)
    exact ⟨⟨⟨y, Finset.mem_coe.2 hyS⟩, Set.mem_compl_singleton_iff.2 (fun h => hyne
      (congrArg Subtype.val h))⟩, Subtype.ext rfl⟩
  have hconn : (H.induce ((S.erase v.val : Finset α) : Set α)).Connected := hv.map f hsurj
  obtain ⟨u, huS, hune⟩ := Finset.exists_mem_ne h2 v.val
  have key : ∀ {a b : ↥(S : Set α)} (p : (H.induce (S : Set α)).Walk a b), a ≠ b →
      ∃ c, (H.induce (S : Set α)).Adj a c := by
    intro a b p hab
    cases p with
    | nil => exact absurd rfl hab
    | cons h _ => exact ⟨_, h⟩
  obtain ⟨p⟩ := hS.preconnected v ⟨u, Finset.mem_coe.2 huS⟩
  obtain ⟨c, hc⟩ := key p (fun h => hune (congrArg Subtype.val h).symm)
  have hxne : c.val ≠ v.val := fun h => hc.ne.symm (Subtype.ext h)
  exact ⟨v.val, hℓS, c.val, Finset.mem_erase.2 ⟨hxne, Finset.mem_coe.1 c.property⟩, hc.symm,
    hconn⟩

/-- `n` pieces of the vertex set `S` of `H` for the weight `w`: pairwise disjoint sets of edges of
`H` inside `S`, and pairwise disjoint sets of vertices of `S` whose weights satisfy `P`, each of
them joined by the corresponding set of edges. -/
private def HasPieces (H : SimpleGraph α) (S : Finset α) (w : α → ℝ) (P : ℝ → Prop) (n : ℕ) :
    Prop :=
  ∃ (K : Fin n → Finset (Sym2 α)) (D : Fin n → Finset α),
    Pairwise (Disjoint on K) ∧ Pairwise (Disjoint on D) ∧
      ∀ i, (∀ e ∈ K i, e ∈ H.edgeSet ∧ ∀ v ∈ e, v ∈ S) ∧ D i ⊆ S ∧ P (∑ v ∈ D i, w v) ∧
        ∀ x ∈ D i, ∀ y ∈ D i, (fromEdgeSet (K i : Set (Sym2 α))).Reachable x y

/-- No pieces. -/
private theorem hasPieces_zero (S : Finset α) (w : α → ℝ) (P : ℝ → Prop) :
    HasPieces H S w P 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- Pieces of `S \ {ℓ}` for the weight in which `x` carries the weight of `ℓ` give pieces of `S`:
the piece that contains `x` receives `ℓ` and the edge `xℓ`. -/
private theorem hasPieces_of_merge [DecidableEq α] {S : Finset α} {ℓ x : α} (hℓ : ℓ ∈ S)
    (hx : x ∈ S.erase ℓ)
    (hxℓ : H.Adj x ℓ) {w : α → ℝ} {P : ℝ → Prop} {n : ℕ}
    (h : HasPieces H (S.erase ℓ) (update w x (w x + w ℓ)) P n) : HasPieces H S w P n := by
  obtain ⟨K, D, hK, hD, hKD⟩ := h
  have hxne : x ≠ ℓ := Finset.ne_of_mem_erase hx
  have hxS : x ∈ S := Finset.mem_of_mem_erase hx
  have hℓD : ∀ j, ℓ ∉ D j := fun j hj => Finset.notMem_erase ℓ S ((hKD j).2.1 hj)
  have hnotK : ∀ j, s(x, ℓ) ∉ K j := fun j hj =>
    Finset.notMem_erase ℓ S (((hKD j).1 _ hj).2 ℓ (Sym2.mem_mk_right x ℓ))
  have hxD : ∀ i j, x ∈ D i → x ∈ D j → i = j := by
    intro i j hi hj
    by_contra hij
    exact Finset.disjoint_left.1 (hD hij) hi hj
  unfold HasPieces
  refine ⟨fun i => if x ∈ D i then insert s(x, ℓ) (K i) else K i,
    fun i => if x ∈ D i then insert ℓ (D i) else D i, ?_, ?_, fun i => ?_⟩
  · intro i j hij
    simp only [Function.onFun]
    by_cases hi : x ∈ D i <;> by_cases hj : x ∈ D j <;> simp only [hi, hj, ↓reduceIte]
    · exact absurd (hxD i j hi hj) hij
    · exact Finset.disjoint_insert_left.2 ⟨hnotK j, hK hij⟩
    · exact Finset.disjoint_insert_right.2 ⟨hnotK i, hK hij⟩
    · exact hK hij
  · intro i j hij
    simp only [Function.onFun]
    by_cases hi : x ∈ D i <;> by_cases hj : x ∈ D j <;> simp only [hi, hj, ↓reduceIte]
    · exact absurd (hxD i j hi hj) hij
    · exact Finset.disjoint_insert_left.2 ⟨hℓD j, hD hij⟩
    · exact Finset.disjoint_insert_right.2 ⟨hℓD i, hD hij⟩
    · exact hD hij
  · obtain ⟨hKi, hDi, hPi, hreach⟩ := hKD i
    have hKi' : ∀ e ∈ K i, e ∈ H.edgeSet ∧ ∀ v ∈ e, v ∈ S := fun e he =>
      ⟨(hKi e he).1, fun v hv => Finset.mem_of_mem_erase ((hKi e he).2 v hv)⟩
    have hDS : D i ⊆ S := hDi.trans (Finset.erase_subset ℓ S)
    by_cases hi : x ∈ D i
    · have hsum : ∑ v ∈ insert ℓ (D i), w v = ∑ v ∈ D i, update w x (w x + w ℓ) v := by
        rw [Finset.sum_insert (hℓD i), Finset.sum_update_of_mem hi, sdiff_singleton_eq_erase]
        have := Finset.add_sum_erase (D i) w hi
        linarith
      have hadj : (SimpleGraph.fromEdgeSet (↑(insert s(x, ℓ) (K i)) : Set (Sym2 α))).Adj x ℓ :=
        (SimpleGraph.fromEdgeSet_adj _).2 ⟨Finset.mem_coe.2 (Finset.mem_insert_self _ _), hxne⟩
      have hR : ∀ a ∈ insert ℓ (D i),
          (SimpleGraph.fromEdgeSet (↑(insert s(x, ℓ) (K i)) : Set (Sym2 α))).Reachable x a := by
        intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact hadj.reachable
        · exact (hreach x hi a ha).mono (SimpleGraph.fromEdgeSet_mono
            (Finset.coe_subset.2 (Finset.subset_insert _ _)))
      simp only [hi, ↓reduceIte]
      refine ⟨?_, Finset.insert_subset_iff.2 ⟨hℓ, hDS⟩, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.1 he with rfl | he
        · refine ⟨(H.mem_edgeSet).2 hxℓ, ?_⟩
          rintro v hv
          rcases Sym2.mem_iff.1 hv with rfl | rfl
          · exact hxS
          · exact hℓ
        · exact hKi' e he
      · rw [hsum]
        exact hPi
      · intro a ha b hb
        exact (hR a ha).symm.trans (hR b hb)
    · have hsum : ∑ v ∈ D i, w v = ∑ v ∈ D i, update w x (w x + w ℓ) v := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvx : v ≠ x := by
          rintro rfl
          exact hi hv
        exact (Function.update_of_ne hvx _ _).symm
      simp only [hi, ↓reduceIte]
      refine ⟨hKi', hDS, ?_, hreach⟩
      rw [hsum]
      exact hPi

/-- Pieces of `S \ {ℓ}` for the weight in which `x` has weight zero, and the piece `{x, ℓ}` with the
edge `xℓ`, give one more piece of `S`. -/
private theorem hasPieces_of_split [DecidableEq α] {S : Finset α} {ℓ x : α} (hℓ : ℓ ∈ S)
    (hx : x ∈ S.erase ℓ)
    (hxℓ : H.Adj x ℓ) {w : α → ℝ} {P : ℝ → Prop} (hP : P (w x + w ℓ)) {n : ℕ}
    (h : HasPieces H (S.erase ℓ) (update w x 0) P n) : HasPieces H S w P (n + 1) := by
  obtain ⟨K, D, hK, hD, hKD⟩ := h
  have hxne : x ≠ ℓ := Finset.ne_of_mem_erase hx
  have hxS : x ∈ S := Finset.mem_of_mem_erase hx
  have hℓD : ∀ j, ℓ ∉ D j := fun j hj => Finset.notMem_erase ℓ S ((hKD j).2.1 hj)
  have hnotK : ∀ j, s(x, ℓ) ∉ K j := fun j hj =>
    Finset.notMem_erase ℓ S (((hKD j).1 _ hj).2 ℓ (Sym2.mem_mk_right x ℓ))
  have hsumD : ∀ j, ∑ v ∈ (D j).erase x, w v = ∑ v ∈ D j, update w x 0 v := by
    intro j
    by_cases hj : x ∈ D j
    · rw [Finset.sum_update_of_mem hj, sdiff_singleton_eq_erase, zero_add]
    · rw [Finset.erase_eq_of_notMem hj]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvx : v ≠ x := by
        rintro rfl
        exact hj hv
      exact (Function.update_of_ne hvx _ _).symm
  refine ⟨(Fin.cons {s(x, ℓ)} K : Fin (n + 1) → Finset (Sym2 α)),
    (Fin.cons {x, ℓ} (fun j => (D j).erase x) : Fin (n + 1) → Finset α), ?_, ?_, fun i => ?_⟩
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j =>
        simp only [Function.onFun, Fin.cons_zero, Fin.cons_succ]
        exact Finset.disjoint_singleton_left.2 (hnotK j)
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp only [Function.onFun, Fin.cons_zero, Fin.cons_succ]
        exact Finset.disjoint_singleton_right.2 (hnotK i)
      | succ j =>
        simp only [Function.onFun, Fin.cons_succ]
        exact hK (fun h => hij (congrArg Fin.succ h))
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j =>
        simp only [Function.onFun, Fin.cons_zero, Fin.cons_succ]
        refine Finset.disjoint_left.2 (by
          intro a ha hb
          rcases Finset.mem_insert.1 ha with rfl | ha
          · exact Finset.ne_of_mem_erase hb rfl
          · have haℓ : a = ℓ := Finset.mem_singleton.1 ha
            exact hℓD j (by rw [← haℓ]; exact Finset.mem_of_mem_erase hb))
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp only [Function.onFun, Fin.cons_zero, Fin.cons_succ]
        refine Finset.disjoint_left.2 (by
          intro a ha hb
          rcases Finset.mem_insert.1 hb with rfl | hb
          · exact Finset.ne_of_mem_erase ha rfl
          · have hbℓ : a = ℓ := Finset.mem_singleton.1 hb
            exact hℓD i (by rw [← hbℓ]; exact Finset.mem_of_mem_erase ha))
      | succ j =>
        simp only [Function.onFun, Fin.cons_succ]
        exact Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
          (hD (fun h => hij (congrArg Fin.succ h)))
  · induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      have hadj : (SimpleGraph.fromEdgeSet (↑({s(x, ℓ)} : Finset (Sym2 α)) : Set (Sym2 α))).Adj
          x ℓ :=
        (SimpleGraph.fromEdgeSet_adj _).2 ⟨Finset.mem_coe.2 (Finset.mem_singleton_self _), hxne⟩
      have hR : ∀ a ∈ ({x, ℓ} : Finset α),
          (SimpleGraph.fromEdgeSet (↑({s(x, ℓ)} : Finset (Sym2 α)) : Set (Sym2 α))).Reachable
            x a := by
        intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact SimpleGraph.Reachable.refl _
        · rw [Finset.mem_singleton.1 ha]
          exact hadj.reachable
      refine ⟨?_, Finset.insert_subset_iff.2 ⟨hxS, Finset.singleton_subset_iff.2 hℓ⟩, ?_, ?_⟩
      · intro e he
        rw [Finset.mem_singleton.1 he]
        refine ⟨(H.mem_edgeSet).2 hxℓ, ?_⟩
        rintro v hv
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact hxS
        · exact hℓ
      · rw [Finset.sum_pair hxne]
        exact hP
      · intro a ha b hb
        exact (hR a ha).symm.trans (hR b hb)
    | succ i =>
      simp only [Fin.cons_succ]
      obtain ⟨hKi, hDi, hPi, hreach⟩ := hKD i
      refine ⟨fun e he => ⟨(hKi e he).1, fun v hv => Finset.mem_of_mem_erase ((hKi e he).2 v hv)⟩,
        fun v hv => Finset.mem_of_mem_erase (hDi (Finset.mem_of_mem_erase hv)), ?_, ?_⟩
      · rw [hsumD i]
        exact hPi
      · intro a ha b hb
        exact hreach a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)

/-- The total weight after the weight of `ℓ` is moved to `x`. -/
private theorem sum_erase_update_add [DecidableEq α] {S : Finset α} {ℓ x : α} (hℓ : ℓ ∈ S)
    (hx : x ∈ S.erase ℓ)
    (w : α → ℝ) : ∑ v ∈ S.erase ℓ, update w x (w x + w ℓ) v = ∑ v ∈ S, w v := by
  have h1 := Finset.add_sum_erase (S.erase ℓ) w hx
  have h2 := Finset.add_sum_erase S w hℓ
  rw [Finset.sum_update_of_mem hx, sdiff_singleton_eq_erase]
  linarith

/-- The total weight after `ℓ` is removed and `x` gets weight zero. -/
private theorem sum_erase_update_zero [DecidableEq α] {S : Finset α} {ℓ x : α} (hℓ : ℓ ∈ S)
    (hx : x ∈ S.erase ℓ)
    (w : α → ℝ) : ∑ v ∈ S.erase ℓ, update w x 0 v = ∑ v ∈ S, w v - w x - w ℓ := by
  have h1 := Finset.add_sum_erase (S.erase ℓ) w hx
  have h2 := Finset.add_sum_erase S w hℓ
  rw [Finset.sum_update_of_mem hx, sdiff_singleton_eq_erase]
  linarith

/-- **Splitting a weighted connected graph into pieces.** Let `P` be an increasing predicate on the
reals with `a ≤ s` whenever `P a` fails. If the vertices of a connected finite set `S` have
nonnegative weights, none of which satisfies `P`, and `P (w(S) - 2 k s)` holds, then there are
`k + 1` pairwise disjoint sets of edges inside `S` and `k + 1` pairwise disjoint sets of vertices of
`S` with weights that satisfy `P`, each of them joined by the corresponding set of edges.

For `P a ↔ s ≤ a`: weights below `s` and total at least `(2k + 1) s` give `k + 1` pieces of
weight at least `s`. For `P a ↔ M < a`: weights at most `M` and total above `(2k + 1) M` give
`k + 1` pieces of weight above `M`. -/
theorem exists_disjoint_pieces {S : Finset α} (hS : (H.induce (S : Set α)).Connected)
    {w : α → ℝ} (hw : ∀ v, 0 ≤ w v) {P : ℝ → Prop} (hP : Monotone P) {s : ℝ} (hs : 0 ≤ s)
    (hPs : ∀ a, ¬P a → a ≤ s) (hsmall : ∀ v ∈ S, ¬P (w v)) (k : ℕ)
    (hbig : P (∑ v ∈ S, w v - 2 * k * s)) :
    ∃ (K : Fin (k + 1) → Finset (Sym2 α)) (D : Fin (k + 1) → Finset α),
      Pairwise (Disjoint on K) ∧ Pairwise (Disjoint on D) ∧
        ∀ i, (∀ e ∈ K i, e ∈ H.edgeSet ∧ ∀ v ∈ e, v ∈ S) ∧ D i ⊆ S ∧ P (∑ v ∈ D i, w v) ∧
          ∀ x ∈ D i, ∀ y ∈ D i, (fromEdgeSet (K i : Set (Sym2 α))).Reachable x y := by
  classical
  suffices h : HasPieces H S w P (k + 1) from h
  induction S using Finset.strongInduction generalizing w k with
  | H S ih =>
  rcases Nat.lt_or_ge 1 #S with h2 | h1
  · obtain ⟨ℓ, hℓ, x, hx, hxℓ, hconn⟩ := exists_adj_connected_induce_erase hS h2
    have hsub : S.erase ℓ ⊂ S := erase_ssubset hℓ
    have hxS : x ∈ S := mem_of_mem_erase hx
    have hxs : w x ≤ s := hPs _ (hsmall x hxS)
    have hℓs : w ℓ ≤ s := hPs _ (hsmall ℓ hℓ)
    by_cases hxℓP : P (w x + w ℓ)
    · cases k with
      | zero => exact hasPieces_of_split hℓ hx hxℓ hxℓP (hasPieces_zero _ _ _)
      | succ k =>
        refine hasPieces_of_split hℓ hx hxℓ hxℓP
          (ih _ hsub hconn (fun v => ?_) (fun v hv => ?_) k ?_)
        · rcases eq_or_ne v x with rfl | hv
          · simp
          · simp [hv, hw v]
        · rcases eq_or_ne v x with rfl | hvx
          · simpa using fun h0 => hsmall v hxS (hP (hw v) h0)
          · simpa [hvx] using hsmall v (mem_of_mem_erase hv)
        · rw [sum_erase_update_zero hℓ hx]
          refine hP ?_ hbig
          push_cast
          linarith
    · refine hasPieces_of_merge hℓ hx hxℓ (ih _ hsub hconn (fun v => ?_) (fun v hv => ?_) k ?_)
      · rcases eq_or_ne v x with rfl | hv
        · simpa using add_nonneg (hw v) (hw ℓ)
        · simp [hv, hw v]
      · rcases eq_or_ne v x with rfl | hvx
        · simpa using hxℓP
        · simpa [hvx] using hsmall v (mem_of_mem_erase hv)
      · rwa [sum_erase_update_add hℓ hx]
  · -- one vertex: its weight would satisfy `P`
    obtain ⟨v, rfl⟩ : ∃ v, S = {v} :=
      card_eq_one.1 (le_antisymm h1 (card_pos.2 (let ⟨v⟩ := hS.nonempty; ⟨v.val, v.property⟩)))
    refine absurd (hP ?_ hbig) (hsmall v (mem_singleton_self v))
    rw [sum_singleton]
    have : 0 ≤ 2 * (k : ℝ) * s := by positivity
    linarith

end SimpleGraph
