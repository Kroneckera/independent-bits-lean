/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Reimer
public import Percolation.DisjointOccurrence.TJoin
public import Percolation.Network.Cluster

/-!
# Even clusters and pairings of terminals

Outline: `GUIDE.md` §6.4.

In a multigraph, every open cluster contains an even number of terminals exactly when the terminals
split into pairs that are joined disjointly.

* `Network.setOf_even_eq_iUnion_boxAll` is this identity of events, for labelled terminals
  `t : ι → V` that may coincide. `Network.setOf_even_inter_cluster_eq_iUnion_boxAll` is the case of
  a set of vertices.
* `Network.bernProb_even_le_sum_prod` and `Network.bernProb_even_inter_cluster_le_sum_prod` are the
  pairing (hafnian) inequality: by the van den Berg–Kesten–Reimer inequality, the probability of
  even clusters is at most the sum over the pairings of the products of the connection
  probabilities.
* `Network.bernProb_four_point_le_pairing` and `Network.bernProb_four_point_le_mul` are the pairing
  inequality and the product inequality for four vertices, which may coincide.

A multigraph is a network with `Network.IsBond`; loops and empty hyperedges are allowed.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E ι : Type*} {G : Network V E}

/-! ### The identity of events -/

/-- An open join of two terminals certifies that they are joined. -/
theorem IsTJoin.certifies {t : ι → V} {K : Finset E} {P : Finset ι} {ω : E → Bool}
    (h : G.IsTJoin t K P) (hK : ∀ e ∈ K, ω e = true) (hP : #P = 2) :
    Certifies {ω | ∀ i ∈ P, ∀ j ∈ P, G.conn ω (t i) (t j)} K ω :=
  fun _ hy => h.conn_of_card_eq_two (fun e he => (hy e he).trans (hK e he)) hP

/-- If the terminals split into pairs of joined terminals, then every cluster contains an even
number of them. -/
theorem even_card_of_finpartition [DecidableEq ι] {t : ι → V} {S : Finset ι} {ω : E → Bool}
    [DecidableRel ⇑(G.conn ω)] (M : Finpartition S)
    (hM : ∀ P ∈ M.parts, #P = 2 ∧ ∀ i ∈ P, ∀ j ∈ P, G.conn ω (t i) (t j)) (v : V) :
    Even #{i ∈ S | G.conn ω v (t i)} := by
  rw [card_filter, ← M.biUnion_parts, sum_biUnion M.disjoint]
  refine even_sum _ fun P hP => ?_
  obtain ⟨hP2, hconn⟩ := hM P hP
  rw [id, ← card_filter]
  by_cases h : ∃ i ∈ P, G.conn ω v (t i)
  · obtain ⟨i, hi, hvi⟩ := h
    rw [filter_true_of_mem fun j hj => (G.conn ω).trans' hvi (hconn i hi j hj), hP2]
    exact even_two
  · rw [filter_false_of_mem fun i hi hvi => h ⟨i, hi, hvi⟩, card_empty]
    exact Even.zero

/-- **Pairing of labelled terminals**, as an identity of events in a multigraph: every cluster
contains an even number of the terminals in `S` exactly when, for some partition of `S` into pairs,
the two terminals of each pair are joined and these connections occur disjointly. -/
theorem setOf_even_eq_iUnion_boxAll [DecidableEq ι] [∀ ω, DecidableRel ⇑(G.conn ω)]
    (hG : G.IsBond) (t : ι → V) (S : Finset ι) :
    {ω | ∀ v, Even #{i ∈ S | G.conn ω v (t i)}} =
      ⋃ M ∈ {M : Finpartition S | ∀ P ∈ M.parts, #P = 2},
        boxAll fun P : M.parts => {ω | ∀ i ∈ P.val, ∀ j ∈ P.val, G.conn ω (t i) (t j)} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · intro h
    obtain ⟨J, hJ, hJS⟩ := exists_isTJoin hG h
    obtain ⟨M, K, hM, hdisj, hK⟩ := hJS.exists_finpartition hG
    refine ⟨M, hM, fun P => K P, fun P Q hPQ => hdisj P.property Q.property
      (Subtype.coe_ne_coe.2 hPQ), fun ⟨P, hP⟩ => ?_⟩
    obtain ⟨hKJ, hKP⟩ := hK P hP
    exact hKP.certifies (fun e he => hJ e (hKJ he)) (hM P hP)
  · rintro ⟨M, hM, K, -, hK⟩
    exact even_card_of_finpartition M fun P hP => ⟨hM P hP, (hK ⟨P, hP⟩).mem⟩

/-- The vertices of `T` in the cluster of `v`. -/
theorem inter_cluster_singleton [Fintype V] [DecidableEq V] (T : Finset V) (ω : E → Bool) (v : V)
    [DecidableRel ⇑(G.conn ω)] : T ∩ G.cluster ω {v} = {x ∈ T | G.conn ω v x} := by
  ext x
  simp

/-- **Pairing of the terminals**, as an identity of events in a multigraph: every cluster contains
an even number of the vertices of `T` exactly when, for some partition of `T` into pairs, the two
vertices of each pair are joined and these connections occur disjointly. -/
theorem setOf_even_inter_cluster_eq_iUnion_boxAll [Fintype V] [DecidableEq V] (hG : G.IsBond)
    (T : Finset V) :
    {ω | ∀ v, Even #(T ∩ G.cluster ω {v})} =
      ⋃ M ∈ {M : Finpartition T | ∀ P ∈ M.parts, #P = 2},
        boxAll fun P : M.parts => {ω | ∀ x ∈ P.val, ∀ y ∈ P.val, G.conn ω x y} := by
  classical
  simp only [inter_cluster_singleton]
  exact setOf_even_eq_iUnion_boxAll hG (fun x => x) T

/-! ### The pairing inequality -/

variable [Fintype E] [DecidableEq E] {p : E → ℝ}

/-- **Pairing (hafnian) inequality for labelled terminals** of a multigraph: the probability that
every cluster contains an even number of the terminals in `S` is at most the sum, over the
partitions of `S` into pairs, of the products of the connection probabilities of the pairs. -/
theorem bernProb_even_le_sum_prod [DecidableEq ι] [∀ ω, DecidableRel ⇑(G.conn ω)]
    (hG : G.IsBond) (hp : IsBias p) (t : ι → V) (S : Finset ι) :
    bernProb p {ω | ∀ v, Even #{i ∈ S | G.conn ω v (t i)}} ≤
      ∑ M : Finpartition S with ∀ P ∈ M.parts, #P = 2,
        ∏ P ∈ M.parts, bernProb p {ω | ∀ i ∈ P, ∀ j ∈ P, G.conn ω (t i) (t j)} := by
  let B (M : Finpartition S) : Set (E → Bool) :=
    boxAll fun P : M.parts => {ω | ∀ i ∈ P.val, ∀ j ∈ P.val, G.conn ω (t i) (t j)}
  calc bernProb p {ω | ∀ v, Even #{i ∈ S | G.conn ω v (t i)}}
      = bernProb p (⋃ M ∈ ({M | ∀ P ∈ M.parts, #P = 2} : Finset (Finpartition S)), B M) := by
        simp only [setOf_even_eq_iUnion_boxAll hG, B, mem_filter_univ, Set.mem_ofPred_eq]
    _ ≤ ∑ M : Finpartition S with ∀ P ∈ M.parts, #P = 2, bernProb p (B M) :=
        bernProb_biUnion_le hp _ B
    _ ≤ _ := sum_le_sum fun M _ => (bernProb_boxAll_le_prod hp _).trans_eq
        (prod_coe_sort M.parts fun P => bernProb p {ω | ∀ i ∈ P, ∀ j ∈ P, G.conn ω (t i) (t j)})

/-- **Pairing (hafnian) inequality**: in a multigraph, the probability that every cluster contains
an even number of the vertices of `T` is at most the sum, over the partitions of `T` into pairs, of
the products of the connection probabilities of the pairs. -/
theorem bernProb_even_inter_cluster_le_sum_prod [Fintype V] [DecidableEq V] (hG : G.IsBond)
    (hp : IsBias p) (T : Finset V) :
    bernProb p {ω | ∀ v, Even #(T ∩ G.cluster ω {v})} ≤
      ∑ M : Finpartition T with ∀ P ∈ M.parts, #P = 2,
        ∏ P ∈ M.parts, bernProb p {ω | ∀ x ∈ P, ∀ y ∈ P, G.conn ω x y} := by
  classical
  simp only [inter_cluster_singleton]
  convert bernProb_even_le_sum_prod hG hp (fun x => x) T

/-! ### Four vertices -/

omit [Fintype E] [DecidableEq E] in
/-- If four vertices of a multigraph, possibly equal, are joined in pairs, then they are joined
disjointly in pairs, possibly in other ones. -/
theorem setOf_four_point_subset (hG : G.IsBond) (a b c d : V) :
    {ω | G.conn ω a b ∧ G.conn ω c d ∨ G.conn ω a c ∧ G.conn ω b d ∨ G.conn ω a d ∧ G.conn ω b c} ⊆
      box {ω | G.conn ω a b} {ω | G.conn ω c d} ∪
        (box {ω | G.conn ω a c} {ω | G.conn ω b d} ∪
          box {ω | G.conn ω a d} {ω | G.conn ω b c}) := by
  classical
  intro ω h
  -- the four vertices as terminals with distinct labels
  let t : Fin 4 → V := ![a, b, c, d]
  have hiff {x y : V} (hxy : G.conn ω x y) (v : V) := (G.conn ω).rel_congr_right hxy (x := v)
  have heven (v : V) : Even #{i ∈ (univ : Finset (Fin 4)) | G.conn ω v (t i)} := by
    rw [card_filter, Fin.sum_univ_four]
    change Even ((if G.conn ω v a then 1 else 0) + (if G.conn ω v b then 1 else 0) +
      (if G.conn ω v c then 1 else 0) + if G.conn ω v d then 1 else 0)
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp only [hiff h v, hiff h' v] <;>
      split_ifs <;> decide
  obtain ⟨J, hJ, hJS⟩ := exists_isTJoin hG heven
  obtain ⟨j, -, hj, K, hKJ, hK, hK'⟩ := hJS.exists_pair hG (mem_univ 0)
  have hcert {k l : Fin 4} (hkl : k ≠ l) {L : Finset E} (hL : L ⊆ J) (h : G.IsTJoin t L {k, l}) :
      Certifies {ω | G.conn ω (t k) (t l)} L ω :=
    (h.certifies (fun e he => hJ e (hL he)) (card_pair hkl)).mono
      (fun _ h => h k (by simp) l (by simp)) subset_rfl
  have hbox (k l : Fin 4) (hkl : univ \ {0, j} = ({k, l} : Finset (Fin 4))) (hne : k ≠ l) :
      ω ∈ box {ω | G.conn ω (t 0) (t j)} {ω | G.conn ω (t k) (t l)} :=
    ⟨K, J \ K, disjoint_sdiff, hcert hj.symm hKJ hK, hcert hne sdiff_subset (hkl ▸ hK')⟩
  fin_cases j
  · exact absurd rfl hj
  · exact .inl (hbox 2 3 (by decide) (by decide))
  · exact .inr (.inl (hbox 1 3 (by decide) (by decide)))
  · exact .inr (.inr (hbox 1 2 (by decide) (by decide)))

/-- The left side of the four-point inequalities is the probability that the four vertices are
joined in pairs, so it is at most the probability that they are joined disjointly in pairs. -/
theorem bernProb_four_point_le_box (hG : G.IsBond) (hp : IsBias p) (a b c d : V) :
    bernProb p {ω | G.conn ω a b ∧ G.conn ω c d} +
        bernProb p {ω | G.conn ω a c ∧ G.conn ω b d ∧ ¬G.conn ω a b} +
        bernProb p {ω | G.conn ω a d ∧ G.conn ω b c ∧ ¬G.conn ω a b} ≤
      bernProb p (box {ω | G.conn ω a b} {ω | G.conn ω c d} ∪
        (box {ω | G.conn ω a c} {ω | G.conn ω b d} ∪
          box {ω | G.conn ω a d} {ω | G.conn ω b c})) := by
  rw [← bernProb_union_disjoint, ← bernProb_union_disjoint]
  · refine bernProb_mono hp (Set.Subset.trans ?_ (setOf_four_point_subset hG a b c d))
    rintro ω ((h | h) | h)
    exacts [.inl h, .inr (.inl ⟨h.1, h.2.1⟩), .inr (.inr ⟨h.1, h.2.1⟩)]
  · refine Set.disjoint_left.2 ?_
    rintro ω (h | h) h'
    exacts [h'.2.2 h.1, h.2.2 ((G.conn ω).trans' h.1 ((G.conn ω).symm' h'.2.1))]
  · exact Set.disjoint_left.2 fun ω h h' => h'.2.2 h.1

/-- **Pairing inequality for four vertices** of a multigraph, which may coincide. The last two
events on the left are the exact partitions `ac|bd` and `ad|bc`. -/
theorem bernProb_four_point_le_pairing (hG : G.IsBond) (hp : IsBias p) (a b c d : V) :
    bernProb p {ω | G.conn ω a b ∧ G.conn ω c d} +
        bernProb p {ω | G.conn ω a c ∧ G.conn ω b d ∧ ¬G.conn ω a b} +
        bernProb p {ω | G.conn ω a d ∧ G.conn ω b c ∧ ¬G.conn ω a b} ≤
      bernProb p {ω | G.conn ω a b} * bernProb p {ω | G.conn ω c d} +
        bernProb p {ω | G.conn ω a c} * bernProb p {ω | G.conn ω b d} +
        bernProb p {ω | G.conn ω a d} * bernProb p {ω | G.conn ω b c} := by
  refine (bernProb_four_point_le_box hG hp a b c d).trans ?_
  grw [bernProb_union_le hp, bernProb_union_le hp, bernProb_box_le_mul hp, bernProb_box_le_mul hp,
    bernProb_box_le_mul hp, add_assoc]

/-- **Product inequality for four vertices** of a multigraph, which may coincide: the left side of
`Network.bernProb_four_point_le_pairing` is at most the probability that `a` is joined to one of
`b`, `c`, `d` times the probability that two of `b`, `c`, `d` are joined. -/
theorem bernProb_four_point_le_mul (hG : G.IsBond) (hp : IsBias p) (a b c d : V) :
    bernProb p {ω | G.conn ω a b ∧ G.conn ω c d} +
        bernProb p {ω | G.conn ω a c ∧ G.conn ω b d ∧ ¬G.conn ω a b} +
        bernProb p {ω | G.conn ω a d ∧ G.conn ω b c ∧ ¬G.conn ω a b} ≤
      bernProb p {ω | G.conn ω a b ∨ G.conn ω a c ∨ G.conn ω a d} *
        bernProb p {ω | G.conn ω b c ∨ G.conn ω b d ∨ G.conn ω c d} := by
  refine (bernProb_four_point_le_box hG hp a b c d).trans
    ((bernProb_mono hp ?_).trans (bernProb_box_le_mul hp _ _))
  exact Set.union_subset (box_mono (fun _ => .inl) fun _ h => .inr (.inr h))
    (Set.union_subset (box_mono (fun _ h => .inr (.inl h)) fun _ h => .inr (.inl h))
      (box_mono (fun _ h => .inr (.inr h)) fun _ => .inl))

end Percolation.Network
