/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Nat.Choose.Sum
public import Percolation.Law.Basic
public import Percolation.Network.Deletion
public import Percolation.Network.FreshExterior

/-!
# Complete graphs with blocks of outside points

Outline: `GUIDE.md` §3.8.

Let every edge of the complete graph on a finite set `V` be closed with probability `q`. Outside the
graph there are points, divided into blocks with the labels `j ∈ J`, and for every vertex `v` all
edges from `v` to the block `j` are closed with probability `t j`; all edges are independent, and
there are no edges between outside points. So it is enough to know for every pair `(v, j)` whether
some edge from `v` to the block `j` is open, and in `completeNetwork V J` every block is one vertex.
(For convenience there is also a bond from every vertex to itself; it has no influence.)

* `completeConn q n` is defined by a recursion (`completeConn_eq`), and it is the probability that
  the random graph on `n` vertices is connected (`bernProb_completeGraph_conn_eq_top`).
* `completeSep q t n` is defined by a recursion (`completeSep_eq`), and it is the probability that
  no component of the random graph on `n` vertices is joined to two different blocks
  (`bernProb_completeGood`), that is, that no two different blocks are joined in
  `completeNetwork V J` (`termLaw_completeNetwork_bot`).

So these probabilities are polynomials in `q` and `t j` that can be calculated exactly. Both
recursions look at the component of one vertex. In the graph on a set of `n` vertices it is a given
set `W` of `k` vertices with probability `completeConn q k * q ^ (k * (n - k))`
(`bernProb_componentIn_eq_mul`).
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-! ### The recursions -/

section Recursion

variable {R J : Type*} [CommRing R] [Fintype J] [DecidableEq J]

/-- The probability that the complete graph on `n` vertices is connected when every edge is closed
with probability `q`, as a recursion. The value at `0` is a convention. -/
def completeConn (q : R) : ℕ → R
  | 0 => 1
  | n + 1 => 1 - ∑ i : Fin n,
      n.choose i * completeConn q (i + 1) * q ^ ((i + 1) * (n - i))

/-- The probability that a set of `k` vertices is joined to at most one block of outside points. -/
def blockFactor (t : J → R) (k : ℕ) : R :=
  ∑ j, (∏ i ∈ univ.erase j, t i) ^ k - (Fintype.card J - 1) * (∏ i, t i) ^ k

/-- The probability that no component of the random graph on `n` vertices is joined to two different
blocks of outside points, as a recursion. -/
def completeSep (q : R) (t : J → R) : ℕ → R
  | 0 => 1
  | n + 1 => ∑ i : Fin (n + 1), n.choose i * completeConn q (i + 1) * q ^ ((i + 1) * (n - i)) *
      blockFactor t (i + 1) * completeSep q t (n - i)

/-- A single vertex is connected. -/
@[simp]
theorem completeConn_one (q : R) : completeConn q 1 = 1 :=
  (completeConn.eq_2 q 0).trans (by simp only [univ_eq_empty, sum_empty, sub_zero])

/-- Without vertices nothing is joined. -/
@[simp]
theorem completeSep_zero (q : R) (t : J → R) : completeSep q t 0 = 1 := by rw [completeSep]

/-- The recursion for the probability that a complete graph is connected, with `k` in the place of
`n + 1`: for `k ≥ 1`, `c k = 1 - ∑ i ∈ [1, k), (k - 1).choose (i - 1) * c i * q ^ (i * (k - i))`. -/
theorem completeConn_eq (q : R) {k : ℕ} (hk : 1 ≤ k) : completeConn q k =
    1 - ∑ i ∈ Ico 1 k, (k - 1).choose (i - 1) * completeConn q i * q ^ (i * (k - i)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [completeConn, sum_Ico_eq_sum_range, Fin.sum_univ_eq_sum_range
    (fun i => (n.choose i : R) * completeConn q (i + 1) * q ^ ((i + 1) * (n - i)))]
  refine congrArg (1 - ·) (sum_congr (by simp) fun i _ => ?_)
  rw [add_comm 1 i, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_add_right]

/-- The recursion for the probability that no component is joined to two blocks: for `n ≥ 1`,
`G n = ∑ k ∈ [1, n], (n - 1).choose (k - 1) * c k * q ^ (k * (n - k)) *
(∑ j, (∏ i ≠ j, t i) ^ k - (#J - 1) * (∏ i, t i) ^ k) * G (n - k)`. -/
theorem completeSep_eq (q : R) (t : J → R) {n : ℕ} (hn : 1 ≤ n) : completeSep q t n =
    ∑ k ∈ Icc 1 n, (n - 1).choose (k - 1) * completeConn q k * q ^ (k * (n - k)) *
      (∑ j, (∏ i ∈ univ.erase j, t i) ^ k - (Fintype.card J - 1) * (∏ i, t i) ^ k) *
        completeSep q t (n - k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [completeSep, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Fin.sum_univ_eq_sum_range
    (fun i => (n.choose i : R) * completeConn q (i + 1) * q ^ ((i + 1) * (n - i)) *
      blockFactor t (i + 1) * completeSep q t (n - i))]
  refine sum_congr (by simp) fun i _ => ?_
  rw [add_comm 1 i, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_add_right, blockFactor]

end Recursion

/-! ### The component of a vertex -/

section Component

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (V) in
/-- The complete graph on `V`, with a bond from every vertex to itself. -/
def completeGraphNetwork : Network V (Sym2 V) :=
  .ofBonds id

/-- The component of `v` in the part of the open graph with the vertices in `S`. -/
noncomputable def componentIn (S : Finset V) (ω : Sym2 V → Bool) (v : V) : Finset V :=
  (completeGraphNetwork V).cluster ((completeGraphNetwork V).avoid Sᶜ ω) {v}

/-- The edges between `W` and `S \ W`. -/
def crossingEdges (S W : Finset V) : Finset (Sym2 V) :=
  (W ×ˢ (S \ W)).image fun x => s(x.1, x.2)

/-- Membership in the component. -/
theorem mem_componentIn {S : Finset V} {ω : Sym2 V → Bool} {v x : V} : x ∈ componentIn S ω v ↔
    (completeGraphNetwork V).conn ((completeGraphNetwork V).avoid Sᶜ ω) v x := by
  simp [componentIn]

/-- Membership in the component in the whole graph. -/
theorem mem_componentIn_univ {ω : Sym2 V → Bool} {v x : V} :
    x ∈ componentIn univ ω v ↔ (completeGraphNetwork V).conn ω v x := by
  rw [mem_componentIn, compl_univ, Network.avoid_empty]

/-- The vertex lies in its component. -/
theorem self_mem_componentIn (S : Finset V) (ω : Sym2 V → Bool) (v : V) :
    v ∈ componentIn S ω v :=
  mem_componentIn.2 (Setoid.refl' _ _)

/-- The component of a vertex of `S` lies in `S`. -/
theorem componentIn_subset {S : Finset V} {v : V} (hv : v ∈ S) (ω : Sym2 V → Bool) :
    componentIn S ω v ⊆ S := by
  have h := (completeGraphNetwork V).disjoint_cluster_avoid (S := Sᶜ) (U := {v})
    (disjoint_singleton_left.2 (by simpa using hv)) ω
  exact fun x hx => by simpa using disjoint_left.1 h hx

/-- An edge of the complete graph avoids the complement of `S` when both ends lie in `S`. -/
theorem disjoint_members_compl_iff {S : Finset V} {x y : V} :
    Disjoint ((completeGraphNetwork V).members s(x, y)) Sᶜ ↔ x ∈ S ∧ y ∈ S := by
  simp [completeGraphNetwork, Network.ofBonds, disjoint_left, Sym2.mem_iff]

omit [Fintype V] in
/-- Membership in the edges between `W` and `S \ W`. -/
theorem mem_crossingEdges {S W : Finset V} {e : Sym2 V} :
    e ∈ crossingEdges S W ↔ ∃ x ∈ W, ∃ y ∈ S, y ∉ W ∧ s(x, y) = e := by
  simp only [crossingEdges, mem_image, mem_product, mem_sdiff, Prod.exists]
  grind

omit [Fintype V] in
/-- The number of the edges between `W` and `S \ W`. -/
theorem card_crossingEdges {S W : Finset V} (h : W ⊆ S) :
    #(crossingEdges S W) = #W * (#S - #W) := by
  rw [crossingEdges, card_image_of_injOn, card_product, card_sdiff_of_subset h]
  rintro ⟨x, y⟩ hx ⟨x', y'⟩ hx' heq
  simp only [coe_product, coe_sdiff, Set.mem_prod, mem_coe, Set.mem_sdiff] at hx hx'
  rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · have h1 : x = y' := h1
    exact absurd (h1 ▸ hx.1) hx'.2.2

/-- The component of `v` in `S` is `W` when it is `W` in the graph on `W` and all edges between `W`
and `S \ W` are closed. -/
theorem componentIn_eq_iff {S W : Finset V} (hW : W ⊆ S) {v : V} (hv : v ∈ W)
    (ω : Sym2 V → Bool) :
    componentIn S ω v = W ↔ componentIn W ω v = W ∧ ∀ e ∈ crossingEdges S W, ω e = false := by
  constructor
  · intro h
    refine ⟨(componentIn_subset hv ω).antisymm fun x hx => ?_, fun e he => ?_⟩
    · rw [← h, mem_componentIn] at hx
      rw [mem_componentIn]
      refine Network.conn_of_forall_mem hx fun e he a ha hva => ?_
      refine Network.avoid_eq_true _ |>.2 ⟨((Network.avoid_eq_true _).1 he).1, ?_⟩
      have hsub := Network.members_subset_cluster (G := completeGraphNetwork V) (U := {v}) he
        (not_disjoint_iff.2 ⟨a, ha, mem_componentIn.2 hva⟩)
      exact disjoint_left.2 fun b hb hb' => (mem_compl.1 hb') (h ▸ hsub hb)
    · obtain ⟨x, hx, y, hy, hyW, rfl⟩ := mem_crossingEdges.1 he
      by_contra hne
      refine hyW ?_
      rw [← h, mem_componentIn] at hx ⊢
      refine Setoid.trans' _ hx (Network.conn_of_mem_members (e := s(x, y)) ?_
        (Network.mem_ofBonds.2 (Sym2.mem_mk_left x y))
        (Network.mem_ofBonds.2 (Sym2.mem_mk_right x y)))
      exact (Network.avoid_eq_true _).2 ⟨by simpa using hne, disjoint_members_compl_iff.2
        ⟨hW (h ▸ mem_componentIn.2 hx), hy⟩⟩
  · rintro ⟨h, hcross⟩
    refine subset_antisymm (Network.cluster_subset _ (singleton_subset_iff.2 hv)
      fun e he hd => ?_) ?_
    · obtain ⟨he, hS⟩ := (Network.avoid_eq_true _).1 he
      induction e with
      | _ x y =>
        obtain ⟨hx, hy⟩ := disjoint_members_compl_iff.1 hS
        have hxy : x ∈ W ↔ y ∈ W := by
          constructor <;> intro hmem <;> by_contra hn
          · simp [hcross s(x, y) (mem_crossingEdges.2 ⟨x, hmem, y, hy, hn, rfl⟩)] at he
          · simp [hcross s(x, y) (mem_crossingEdges.2 ⟨y, hmem, x, hx, hn, Sym2.eq_swap⟩)] at he
        obtain ⟨z, hz, hzW⟩ := not_disjoint_iff.1 hd
        intro a ha
        rcases Sym2.mem_iff.1 (Network.mem_ofBonds.1 hz) with rfl | rfl <;>
          rcases Sym2.mem_iff.1 (Network.mem_ofBonds.1 ha) with rfl | rfl <;> simp_all
    · conv_lhs => rw [← h]
      exact Network.cluster_mono _ (Network.avoid_anti _ (compl_subset_compl.2 hW) ω) _

/-- Independence of two events that depend on disjoint sets of bits. -/
private theorem bernProb_inter_of_dependsOn {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    {A B : Set (ι → Bool)} {s t : Set ι} (hst : Disjoint s t) (hA : DependsOn (· ∈ A) s)
    (hB : DependsOn (· ∈ B) t) : bernProb p (A ∩ B) = bernProb p A * bernProb p B := by
  rw [← bernExp_indicator_mul_indicator]
  exact bernExp_mul_of_dependsOn p hst (dependsOn_indicator_one hA) (dependsOn_indicator_one hB)

omit [Fintype V] in
/-- A sum over the sets between `{v}` and `S` of a function of their size. -/
private theorem sum_powerset_mem {M : Type*} [CommRing M] {S : Finset V} {v : V} (hv : v ∈ S)
    (f : ℕ → M) : ∑ W ∈ S.powerset with v ∈ W, f #W =
      ∑ i ∈ range #S, (#S - 1).choose i * f (i + 1) := by
  have himage : {W ∈ S.powerset | v ∈ W} = (S.erase v).powerset.image (insert v) := by
    ext W
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hW, hvW⟩
      exact ⟨W.erase v, erase_subset_erase v hW, insert_erase hvW⟩
    · rintro ⟨X, hX, rfl⟩
      exact ⟨insert_subset hv (hX.trans (erase_subset v S)), mem_insert_self v X⟩
  have hnot {X : Finset V} (hX : X ∈ (S.erase v).powerset) : v ∉ X := fun h =>
    notMem_erase v S (mem_powerset.1 hX h)
  rw [himage, sum_image fun X hX Y hY h => by
      rw [← erase_insert (hnot hX), h, erase_insert (hnot hY)],
    sum_congr rfl fun X hX => by rw [card_insert_of_notMem (hnot hX)],
    sum_powerset_apply_card (fun k => f (k + 1)), card_erase_of_mem hv,
    Nat.sub_add_cancel (card_pos.2 ⟨v, hv⟩)]
  exact sum_congr rfl fun i _ => nsmul_eq_mul _ _

/-- **The component of a vertex in a complete graph.** Let every edge be closed with probability
`q`. The component of `v` in the graph on `S` is a given set `W` with the probability that the graph
on `W` is connected times `q ^ (#W * (#S - #W))`. -/
theorem bernProb_componentIn_eq_mul (q : ℝ) {S W : Finset V} (hW : W ⊆ S) {v : V} (hv : v ∈ W) :
    bernProb (fun _ => 1 - q) {ω : Sym2 V → Bool | componentIn S ω v = W} =
      bernProb (fun _ => 1 - q) {ω : Sym2 V → Bool | componentIn W ω v = W} *
        q ^ (#W * (#S - #W)) := by
  have h : {ω : Sym2 V → Bool | componentIn S ω v = W} =
      {ω | componentIn W ω v = W} ∩ {ω | ∀ e ∈ crossingEdges S W, ω e = false} :=
    Set.ext fun ω => componentIn_eq_iff hW hv ω
  rw [h, bernProb_inter_of_dependsOn _ (t := crossingEdges S W) ?_
    ((completeGraphNetwork V).dependsOn_cluster_avoid_eq Wᶜ {v} W) ?_, bernProb_forall_mem_false,
    prod_const, sub_sub_cancel, card_crossingEdges hW]
  · refine Set.disjoint_left.2 fun e he he' => ?_
    obtain ⟨x, -, y, -, hy, rfl⟩ := mem_crossingEdges.1 he'
    exact hy (disjoint_members_compl_iff.1 he.1).2
  · exact fun ω ω' h => propext (forall₂_congr fun e he => by rw [h e he])

/-- **Connected complete graphs.** When every edge is closed with probability `q`, the complete
graph on a set `W` of `n ≥ 1` vertices is connected with probability `completeConn q n`. -/
theorem bernProb_componentIn_self (q : ℝ) (W : Finset V) {v : V} (hv : v ∈ W) :
    bernProb (fun _ => 1 - q) {ω : Sym2 V → Bool | componentIn W ω v = W} =
      completeConn q #W := by
  induction W using Finset.strongInduction generalizing v with
  | H W ih =>
    -- the probabilities of all possible components have the sum one
    have h1 := sum_bernProb_eq_one (fun _ : Sym2 V => 1 - q) fun ω => componentIn W ω v
    have hmem : W ∈ W.powerset.filter (v ∈ ·) := mem_filter.2 ⟨mem_powerset_self W, hv⟩
    rw [← sum_subset (subset_univ (W.powerset.filter (v ∈ ·))) fun X _ hX => ?_,
      ← add_sum_erase _ _ hmem] at h1
    · have h2 : ∑ X ∈ W.powerset.filter (v ∈ ·), completeConn q #X * q ^ (#X * (#W - #X)) = 1 := by
        rw [sum_powerset_mem hv fun k => completeConn q k * q ^ (k * (#W - k))]
        obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (card_pos.2 ⟨v, hv⟩)
        rw [hn, sum_range_succ, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, one_mul,
          Nat.sub_self, mul_zero, pow_zero, mul_one]
        have h3 := completeConn.eq_2 q n
        rw [Fin.sum_univ_eq_sum_range
          (fun i => (n.choose i : ℝ) * completeConn q (i + 1) * q ^ ((i + 1) * (n - i)))] at h3
        rw [h3]
        simp only [Nat.add_sub_add_right, mul_assoc]
        ring
      rw [← add_sum_erase _ _ hmem, Nat.sub_self, mul_zero, pow_zero, mul_one] at h2
      have h4 : ∑ X ∈ (W.powerset.filter (v ∈ ·)).erase W,
          bernProb (fun _ => 1 - q) {ω : Sym2 V → Bool | componentIn W ω v = X} =
          ∑ X ∈ (W.powerset.filter (v ∈ ·)).erase W, completeConn q #X * q ^ (#X * (#W - #X)) := by
        refine sum_congr rfl fun X hX => ?_
        obtain ⟨hne, hX⟩ := mem_erase.1 hX
        obtain ⟨hXW, hvX⟩ := mem_filter.1 hX
        rw [bernProb_componentIn_eq_mul q (mem_powerset.1 hXW) hvX,
          ih X ((mem_powerset.1 hXW).ssubset_of_ne hne) hvX]
      rw [h4] at h1
      linarith
    · have : {ω : Sym2 V → Bool | componentIn W ω v = X} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω (hω : componentIn W ω v = X) => hX <|
          mem_filter.2 ⟨mem_powerset.2 (hω ▸ componentIn_subset hv ω),
            hω ▸ self_mem_componentIn W ω v⟩
      rw [this, bernProb_empty]

/-- **Connected complete graphs.** The open graph on `n ≥ 1` vertices is connected with probability
`completeConn q n`, if every edge is closed with probability `q`. -/
theorem bernProb_completeGraph_conn_eq_top [Nonempty V] (q : ℝ) :
    bernProb (fun _ => 1 - q) {ω : Sym2 V → Bool | (completeGraphNetwork V).conn ω = ⊤} =
      completeConn q (Fintype.card V) := by
  let v : V := Classical.arbitrary V
  rw [← card_univ, ← bernProb_componentIn_self q univ (mem_univ v)]
  have huniv (ω : Sym2 V → Bool) := eq_univ_iff_forall (s := componentIn univ ω v)
  refine congrArg _ (Set.ext fun ω => Setoid.eq_top_iff.trans
    (Iff.trans ⟨fun h x => ?_, fun h x y => ?_⟩ (huniv ω).symm))
  · exact mem_componentIn_univ.2 (h v x)
  · exact Setoid.trans' _ (Setoid.symm' _ (mem_componentIn_univ.1 (h x)))
      (mem_componentIn_univ.1 (h y))

end Component

/-! ### Blocks of outside points -/

section Blocks

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

/-- The probabilities that the edges of the complete graph on `V` are open, and that a vertex is
joined to a block of outside points by an open edge, when they are closed with the probabilities `q`
and `t j`. -/
def completeBias (V : Type*) (q : ℝ) (t : J → ℝ) : Sym2 V ⊕ V × J → ℝ :=
  Sum.elim (fun _ => 1 - q) fun x => 1 - t x.2

omit [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] in
/-- The open edges from `W` to outside points lead to at most one block. -/
def OneBlock (W : Finset V) (ω : Sym2 V ⊕ V × J → Bool) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, ∀ i j, ω (.inr (x, i)) = true → ω (.inr (y, j)) = true → i = j

/-- No component of the open graph on `S` is joined to two different blocks. -/
def CompleteGood (S : Finset V) (ω : Sym2 V ⊕ V × J → Bool) : Prop :=
  ∀ x ∈ S, ∀ y ∈ componentIn S (fun e => ω (.inl e)) x, ∀ i j,
    ω (.inr (x, i)) = true → ω (.inr (y, j)) = true → i = j

omit [Fintype J] [DecidableEq J] in
/-- **Removal of one component.** Let `W` be the component of `v ∈ S`. No component of the graph on
`S` is joined to two blocks if and only if `W` is not, and no component of the graph on `S \ W`. -/
theorem completeGood_iff {S W : Finset V} {v : V} (hv : v ∈ S) {ω : Sym2 V ⊕ V × J → Bool}
    (hW : componentIn S (fun e => ω (.inl e)) v = W) :
    CompleteGood S ω ↔ OneBlock W ω ∧ CompleteGood (S \ W) ω := by
  set ω₁ : Sym2 V → Bool := fun e => ω (.inl e) with hω₁
  have hWS : W ⊆ S := hW ▸ componentIn_subset hv ω₁
  -- the components outside `W` do not change
  have hout {x y : V} (hx : x ∉ W) :
      y ∈ componentIn (S \ W) ω₁ x ↔ y ∈ componentIn S ω₁ x := by
    have h : (S \ W)ᶜ = W ∪ Sᶜ := by ext; simp; tauto
    rw [mem_componentIn, mem_componentIn, h, ← Network.avoid_avoid_eq_union]
    exact Network.conn_avoid_iff_of_subset_cluster _ (B := {v}) hW.ge
      fun h => hx (hW.subset h)
  have hrel {x : V} (hx : x ∈ W) := mem_componentIn.1 (hW.symm ▸ hx)
  constructor
  · refine fun h => ⟨fun x hx y hy => h x (hWS hx) y ?_, fun x hx y hy => ?_⟩
    · exact mem_componentIn.2 (Setoid.trans' _ (Setoid.symm' _ (hrel hx)) (hrel hy))
    · obtain ⟨hxS, hxW⟩ := mem_sdiff.1 hx
      exact h x hxS y ((hout hxW).1 hy)
  · rintro ⟨h1, h2⟩ x hx y hy
    by_cases hxW : x ∈ W
    · refine h1 x hxW y ?_
      rw [← hW]
      exact mem_componentIn.2 (Setoid.trans' _ (hrel hxW) (mem_componentIn.1 hy))
    · exact h2 x (mem_sdiff.2 ⟨hx, hxW⟩) y ((hout hxW).2 hy)

/-- **One block.** A set of `k` vertices is joined to at most one block with probability
`blockFactor t k`. -/
theorem bernProb_oneBlock (q : ℝ) (t : J → ℝ) (W : Finset V) :
    bernProb (completeBias V q t) {ω | OneBlock W ω} = blockFactor t #W := by
  classical
  -- no open edge from `W` to a block in `B`
  let N : Finset J → Set (Sym2 V ⊕ V × J → Bool) := fun B =>
    {ω | ∀ b ∈ (W ×ˢ B).map .inr, ω b = false}
  have hN (B : Finset J) : bernProb (completeBias V q t) (N B) = (∏ i ∈ B, t i) ^ #W := by
    rw [bernProb_forall_mem_false, prod_map, prod_product]
    simp [completeBias]
  have hpoint (ω : Sym2 V ⊕ V × J → Bool) : ({ω | OneBlock W ω} : Set _).indicator 
      (1 : (Sym2 V ⊕ V × J → Bool) → ℝ) ω =
      ∑ j, (N (univ.erase j)).indicator 1 ω - (Fintype.card J - 1) * (N univ).indicator 1 ω := by
    -- the blocks that are joined to `W`
    let A : Finset J := {j | ∃ x ∈ W, ω (.inr (x, j)) = true}
    have hA {j : J} : j ∈ A ↔ ∃ x ∈ W, ω (.inr (x, j)) = true := mem_filter_univ _
    have hNA (B : Finset J) : ω ∈ N B ↔ Disjoint A B := by
      simp only [N, Set.mem_ofPred_eq, mem_map, mem_product, disjoint_left, hA]
      constructor
      · rintro h j ⟨x, hx, hxj⟩ hj
        exact Bool.false_ne_true ((h _ ⟨(x, j), ⟨hx, hj⟩, rfl⟩).symm.trans hxj)
      · rintro h _ ⟨⟨x, j⟩, ⟨hx, hj⟩, rfl⟩
        by_contra hne
        exact h ⟨x, hx, by simpa using hne⟩ hj
    have hone : OneBlock W ω ↔ #A ≤ 1 := by
      rw [card_le_one]
      simp only [hA]
      exact ⟨fun h i ⟨x, hx, hi⟩ j ⟨y, hy, hj⟩ => h x hx y hy i j hi hj,
        fun h x hx y hy i j hi hj => h i ⟨x, hx, hi⟩ j ⟨y, hy, hj⟩⟩
    have herase (j : J) : Disjoint A (univ.erase j) ↔ A ⊆ {j} := by
      simp only [disjoint_left, subset_iff, mem_erase, mem_univ, and_true, mem_singleton, not_not]
    have huniv : Disjoint A univ ↔ A = ∅ := disjoint_top
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hNA, hone, herase, Pi.one_apply, huniv]
    rcases A.eq_empty_or_nonempty with h0 | hne
    · simp [h0]
    · rw [ite_eq_right hne.ne_empty, mul_zero, sub_zero]
      split_ifs with h1
      · obtain ⟨a, ha⟩ := card_eq_one.1 (le_antisymm h1 hne.card_pos)
        simp [ha]
      · refine (sum_eq_zero fun j _ => ite_eq_right fun h => h1 ?_).symm
        exact (card_le_card h).trans_eq (card_singleton j)
  rw [bernProb_def, bernExp_congr _ hpoint, bernExp_sub, bernExp_finset_sum, bernExp_const_mul]
  simp only [← bernProb_def, hN]
  rfl

omit [Fintype J] [DecidableEq J] in
/-- Whether some component of the graph on `S` is joined to two blocks is decided by the edges of
the graph on `S` and the edges from `S` to outside points. -/
theorem dependsOn_completeGood (S : Finset V) :
    DependsOn (· ∈ {ω : Sym2 V ⊕ V × J → Bool | CompleteGood S ω})
      {b | b.elim (fun e => Disjoint ((completeGraphNetwork V).members e) Sᶜ)
        fun x => x.1 ∈ S} := by
  intro ω ω' h
  have h1 (x : V) : componentIn S (fun e => ω (.inl e)) x =
      componentIn S (fun e => ω' (.inl e)) x := by
    rw [componentIn, componentIn]
    congr 1
    exact (completeGraphNetwork V).dependsOn_avoid Sᶜ fun e he => h (.inl e) he
  refine propext (forall₂_congr fun x hx => ?_)
  rw [h1]
  refine forall₂_congr fun y hy => forall₂_congr fun i j => ?_
  rw [h (.inr (x, i)) hx, h (.inr (y, j)) (componentIn_subset hx _ hy)]

/-- **No component is joined to two blocks.** In the complete graph on a set `S` of `n` vertices,
with edges closed with probability `q` and with the probabilities `t j` that a vertex is not joined
to the block `j`, no component is joined to two different blocks with probability
`completeSep q t n`. -/
theorem bernProb_completeGood (q : ℝ) (t : J → ℝ) (S : Finset V) :
    bernProb (completeBias V q t) {ω | CompleteGood S ω} = completeSep q t #S := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · have : {ω : Sym2 V ⊕ V × J → Bool | CompleteGood ∅ ω} = Set.univ :=
        Set.eq_univ_of_forall fun ω x hx => absurd hx (notMem_empty x)
      rw [this, bernProb_univ, card_empty, completeSep]
    let X : (Sym2 V ⊕ V × J → Bool) → Finset V := fun ω => componentIn S (fun e => ω (.inl e)) v
    have hterm {W : Finset V} (hW : W ⊆ S) (hvW : v ∈ W) :
        bernProb (completeBias V q t) ({ω | CompleteGood S ω} ∩ {ω | X ω = W}) =
          completeConn q #W * q ^ (#W * (#S - #W)) * blockFactor t #W *
            completeSep q t (#S - #W) := by
      have hset : ({ω | CompleteGood S ω} ∩ {ω | X ω = W} : Set (Sym2 V ⊕ V × J → Bool)) =
          ({ω | X ω = W} ∩ {ω | OneBlock W ω}) ∩ {ω | CompleteGood (S \ W) ω} := by
        ext ω
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h2, ((completeGood_iff hv h2).1 h1).1⟩, ((completeGood_iff hv h2).1 h1).2⟩
        · rintro ⟨⟨h2, h1⟩, h3⟩
          exact ⟨(completeGood_iff hv h2).2 ⟨h1, h3⟩, h2⟩
      -- the three events read different edges
      have hX : DependsOn (· ∈ {ω : Sym2 V ⊕ V × J → Bool | X ω = W})
          (.inl '' (completeGraphNetwork V).readSet Sᶜ W) := fun ω ω' h =>
        (completeGraphNetwork V).dependsOn_cluster_avoid_eq Sᶜ {v} W fun e he =>
          h (.inl e) ⟨e, he, rfl⟩
      have hB : DependsOn (· ∈ {ω : Sym2 V ⊕ V × J → Bool | OneBlock W ω})
          (.inr '' {x | x.1 ∈ W}) := fun ω ω' h => by
        refine propext (forall₂_congr fun x hx => forall₂_congr fun y hy =>
          forall₂_congr fun i j => ?_)
        rw [h (.inr (x, i)) ⟨(x, i), hx, rfl⟩, h (.inr (y, j)) ⟨(y, j), hy, rfl⟩]
      have hXp : bernProb (completeBias V q t) {ω | X ω = W} =
          completeConn q #W * q ^ (#W * (#S - #W)) := by
        rw [← bernProb_componentIn_self q W hvW, ← bernProb_componentIn_eq_mul q hW hvW]
        exact bernExp_comp_inl _ _
          (({ω : Sym2 V → Bool | componentIn S ω v = W} : Set _).indicator 1)
      have hXB : DependsOn (· ∈ {ω : Sym2 V ⊕ V × J → Bool | X ω = W} ∩ {ω | OneBlock W ω})
          (.inl '' (completeGraphNetwork V).readSet Sᶜ W ∪ .inr '' {x | x.1 ∈ W}) := fun ω ω' h =>
        congrArg₂ And (hX fun b hb => h b (.inl hb)) (hB fun b hb => h b (.inr hb))
      rw [hset, bernProb_inter_of_dependsOn _ ?_ hXB (dependsOn_completeGood _),
        bernProb_inter_of_dependsOn _ ?_ hX hB, hXp, bernProb_oneBlock,
        ih (S \ W) (sdiff_ssubset hW ⟨v, hvW⟩), card_sdiff_of_subset hW]
      · refine Set.disjoint_left.2 ?_
        rintro _ ⟨e, -, rfl⟩ ⟨x, -, h⟩
        exact Sum.inr_ne_inl h
      · refine Set.disjoint_left.2 ?_
        rintro _ (⟨e, ⟨-, he⟩, rfl⟩ | ⟨x, hx, rfl⟩) h
        · refine he (Disjoint.mono_right ?_ h)
          exact fun x hx => by simp [hx]
        · exact (mem_sdiff.1 h).2 hx
    rw [← sum_bernProb_inter_eq (completeBias V q t) _ X,
      ← sum_subset (subset_univ (S.powerset.filter (v ∈ ·))) fun W _ hW => ?_,
      sum_congr rfl fun W hW => hterm (mem_powerset.1 (mem_filter.1 hW).1) (mem_filter.1 hW).2,
      sum_powerset_mem hv fun k => completeConn q k * q ^ (k * (#S - k)) * blockFactor t k *
        completeSep q t (#S - k)]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (card_pos.2 ⟨v, hv⟩)
      rw [hn, completeSep, Nat.add_sub_cancel, Fin.sum_univ_eq_sum_range
        (fun i => (n.choose i : ℝ) * completeConn q (i + 1) * q ^ ((i + 1) * (n - i)) *
          blockFactor t (i + 1) * completeSep q t (n - i))]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.add_sub_add_right]
      ring
    · have : ({ω | CompleteGood S ω} ∩ {ω | X ω = W} : Set _) = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω ⟨_, (hω : X ω = W)⟩ => hW <|
          mem_filter.2 ⟨mem_powerset.2 (hω ▸ componentIn_subset hv _),
            hω ▸ self_mem_componentIn S _ v⟩
      rw [this, bernProb_empty]

/-- The complete graph on `V`, with a bond from every vertex to itself, and one more vertex for
every block `j ∈ J` of outside points, with a bond to every vertex of `V`. -/
def completeNetwork (V J : Type*) [DecidableEq V] [DecidableEq J] :
    Network (V ⊕ J) (Sym2 V ⊕ V × J) where
  members := Sum.elim (fun e => e.toFinset.map .inl) fun x => {.inl x.1, .inr x.2}

omit [Fintype J] in
/-- No two blocks are joined in the network if and only if no component of the complete graph is
joined to two different blocks. -/
theorem termPartition_completeNetwork_eq_bot_iff (ω : Sym2 V ⊕ V × J → Bool) :
    (completeNetwork V J).termPartition .inr ω = ⊥ ↔ CompleteGood univ ω := by
  set ω₁ : Sym2 V → Bool := fun e => ω (.inl e) with hω₁
  have hedge {x : V} {j : J} (h : ω (.inr (x, j)) = true) :
      (completeNetwork V J).conn ω (.inl x) (.inr j) :=
    Network.conn_of_mem_members h (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self _))
  constructor
  · intro h x _ y hy i j hi hj
    -- a component of the graph is joined in the network
    have hle : (completeGraphNetwork V).conn ω₁ ≤ ((completeNetwork V J).conn ω).comap .inl :=
      Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => Network.conn_of_mem_members (e := .inl e) he
        (mem_map_of_mem _ ha) (mem_map_of_mem _ hb)
    have hij : (completeNetwork V J).conn ω (.inr i) (.inr j) :=
      Setoid.trans' _ (Setoid.symm' _ (hedge hi))
        (Setoid.trans' _ (hle (mem_componentIn_univ.1 hy)) (hedge hj))
    exact (congrArg (fun ρ : Setoid J => ρ i j) h).mp hij
  · intro h
    refine eq_bot_iff.2 fun i j hij => ?_
    -- the block `i` and the components that are joined to it
    let W : Set (V ⊕ J) := {z | z.elim (fun y => ∃ x, (completeGraphNetwork V).conn ω₁ x y ∧
      ω (.inr (x, i)) = true) (· = i)}
    refine (Network.mem_of_conn (W := W) ?_ hij (rfl : i = i) : j = i).symm
    rintro (e | ⟨x, k⟩) he a ha haW b hb
    · obtain ⟨a, ha', rfl⟩ := mem_map.1 ha
      obtain ⟨b, hb', rfl⟩ := mem_map.1 hb
      obtain ⟨x, hx, hxi⟩ := haW
      exact ⟨x, Setoid.trans' _ hx (Network.conn_of_mem_members (e := e) he ha' hb'), hxi⟩
    · have hk : k = i := by
        rcases mem_insert.1 ha with rfl | ha
        · obtain ⟨y, hy, hyi⟩ := haW
          exact (h y (mem_univ y) x (mem_componentIn_univ.2 hy) i k hyi he).symm
        · obtain rfl := mem_singleton.1 ha
          exact haW
      subst hk
      rcases mem_insert.1 hb with rfl | hb
      · exact ⟨x, Setoid.refl' _ _, he⟩
      · obtain rfl := mem_singleton.1 hb
        exact (rfl : k = k)

/-- **A complete graph between blocks of points.** Let every edge of the complete graph on `n`
vertices be closed with probability `q`, and let every vertex be joined to the block `j` by a bond
that is closed with probability `t j`, all independently. Then no two different blocks are joined
with probability `completeSep q t n`. -/
theorem termLaw_completeNetwork_bot (q : ℝ) (t : J → ℝ) :
    (completeNetwork V J).termLaw .inr (completeBias V q t) ⊥ =
      completeSep q t (Fintype.card V) := by
  simp only [Network.termLaw_apply, termPartition_completeNetwork_eq_bot_iff]
  rw [bernProb_completeGood, card_univ]

end Blocks

end Percolation
