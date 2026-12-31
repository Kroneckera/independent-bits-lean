/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.Partition.Finpartition
public import Percolation.Network.Basic

/-!
# Joins of terminals in a multigraph

Outline: `GUIDE.md` §6.4.

Terminals are labelled: `t : ι → V` gives their vertices, which may coincide, and `S` is a finite
set of labels. A finite set `K` of edges is an `S`-join (`Network.IsTJoin G t K S`) when its
boundary modulo 2 is the sum of the terminals in `S`. For distinct terminals this is the usual
notion of a `T`-join. The vertices and the edges may be infinite in number.

* `Network.IsTJoin.even_card`: when the edges of an `S`-join are open, every cluster contains an
  even number of terminals of `S`. This holds for hyperedges of all sizes.
* `Network.exists_isTJoin`: conversely, when every cluster contains an even number of terminals of
  `S`, some set of open edges is an `S`-join.
* `Network.IsTJoin.exists_pair`: an `S`-join splits, for every `i ∈ S`, into an `{i, j}`-join with
  another `j ∈ S` and a join of the other terminals.
* `Network.IsTJoin.exists_finpartition`: an `S`-join contains pairwise disjoint joins of the parts
  of some partition of `S` into pairs.
-/

@[expose] public section

open Finset

namespace Percolation.Network

variable {V E ι : Type*} (G : Network V E)

/-- The boundary of a hyperedge modulo 2, as a formal sum of vertices. For an edge with two ends it
is the sum of the ends; for a loop and for an empty hyperedge it is zero. -/
noncomputable def boundary (e : E) : V →₀ ZMod 2 :=
  ((#(G.members e) : ZMod 2) + 1) • ∑ v ∈ G.members e, Finsupp.single v 1

/-- Unfolding of `Network.boundary`. -/
theorem boundary_def (e : E) :
    G.boundary e = ((#(G.members e) : ZMod 2) + 1) • ∑ v ∈ G.members e, Finsupp.single v 1 :=
  rfl

/-- `K` is an `S`-join: modulo 2, the boundary of the set `K` of hyperedges is the sum of the
terminals `t i` with `i ∈ S`. -/
def IsTJoin (t : ι → V) (K : Finset E) (S : Finset ι) : Prop :=
  ∑ e ∈ K, G.boundary e = ∑ i ∈ S, Finsupp.single (t i) 1

variable {G} {t : ι → V} {J K : Finset E} {S P : Finset ι} {ω : E → Bool}

/-- Unfolding of `Network.IsTJoin`. -/
theorem isTJoin_iff :
    G.IsTJoin t K S ↔ ∑ e ∈ K, G.boundary e = ∑ i ∈ S, Finsupp.single (t i) 1 :=
  Iff.rfl

/-- The difference of two nested joins is a join of the remaining terminals. -/
theorem IsTJoin.sdiff [DecidableEq E] [DecidableEq ι] (hJ : G.IsTJoin t J S)
    (hK : G.IsTJoin t K P) (hKJ : K ⊆ J) (hPS : P ⊆ S) : G.IsTJoin t (J \ K) (S \ P) := by
  rw [isTJoin_iff, sum_sdiff_eq_sub hKJ, sum_sdiff_eq_sub hPS, hJ, hK]

/-- **Parity.** When the hyperedges of an `S`-join are open, every cluster contains an even number
of the terminals in `S`. -/
theorem IsTJoin.even_card [DecidableRel ⇑(G.conn ω)] (h : G.IsTJoin t K S)
    (hK : ∀ e ∈ K, ω e = true) (v : V) :
    Even #{i ∈ S | G.conn ω v (t i)} := by
  -- count the points of the cluster of `v` modulo 2
  let φ : (V →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    Finsupp.linearCombination (ZMod 2) fun x => if G.conn ω v x then 1 else 0
  have hφ (x : V) : φ (Finsupp.single x 1) = if G.conn ω v x then 1 else 0 := by
    simp [φ, Finsupp.linearCombination_single]
  have hmul : ∀ n : ZMod 2, (n + 1) * n = 0 := by decide
  have h0 : ∀ e ∈ K, φ (G.boundary e) = 0 := fun e he => by
    rw [boundary_def, map_smul, map_sum, smul_eq_mul]
    simp only [hφ]
    by_cases hx : ∃ x ∈ G.members e, G.conn ω v x
    · obtain ⟨x, hx, hvx⟩ := hx
      have hv : ∀ y ∈ G.members e, G.conn ω v y := fun y hy =>
        (G.conn ω).trans' hvx (.rel _ _ ⟨e, hK e he, hx, hy⟩)
      rw [sum_congr rfl fun y hy => ite_eq_left (hv y hy), sum_const, nsmul_one, hmul]
    · rw [sum_eq_zero fun y hy => ite_eq_right fun hy' => hx ⟨y, hy, hy'⟩, mul_zero]
  rw [← ZMod.natCast_eq_zero_iff_even, ← sum_boole]
  simpa only [map_sum, hφ, sum_eq_zero h0] using (congrArg φ h).symm

/-- When the hyperedges of an `S`-join are open, every terminal in `S` is joined to another one. -/
theorem IsTJoin.one_lt_card [DecidableRel ⇑(G.conn ω)] (h : G.IsTJoin t K S)
    (hK : ∀ e ∈ K, ω e = true) {i : ι} (hi : i ∈ S) : 1 < #{j ∈ S | G.conn ω (t i) (t j)} :=
  Nat.le_of_dvd (card_pos.2 ⟨i, mem_filter.2 ⟨hi, (G.conn ω).refl' _⟩⟩)
    (h.even_card hK (t i)).two_dvd

/-- When the hyperedges of a join of two terminals are open, the two terminals are joined. -/
theorem IsTJoin.conn_of_card_eq_two (h : G.IsTJoin t K S) (hK : ∀ e ∈ K, ω e = true)
    (hS : #S = 2) : ∀ i ∈ S, ∀ j ∈ S, G.conn ω (t i) (t j) := fun i hi => by
  classical
  exact card_filter_eq_iff.1 (le_antisymm (card_filter_le S _) (hS.trans_le (h.one_lt_card hK hi)))

/-- In a multigraph, the difference of two joined vertices is a sum of boundaries of open edges. -/
theorem single_sub_single_mem_span_boundary (hG : G.IsBond) {x y : V} (h : G.conn ω x y) :
    (Finsupp.single x 1 - Finsupp.single y 1 : V →₀ ZMod 2) ∈
      Submodule.span (ZMod 2) (G.boundary '' {e | ω e = true}) := by
  classical
  set W := Submodule.span (ZMod 2) (G.boundary '' {e | ω e = true})
  suffices hle : G.conn ω ≤ Setoid.ker fun x => W.mkQ (Finsupp.single x 1) from
    (Submodule.Quotient.eq W).1 (hle h)
  refine Setoid.eqvGen_le fun x y ⟨e, he, hx, hy⟩ => (Submodule.Quotient.eq W).2 ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hm : {x, y} = G.members e :=
      eq_of_subset_of_card_le (by simp [insert_subset_iff, hx, hy]) (by simpa [hxy] using hG e)
    have hb : G.boundary e = Finsupp.single x 1 - Finsupp.single y 1 := by
      rw [boundary_def, ← hm, card_pair hxy, sum_pair hxy, ZModModule.sub_eq_add,
        show ((2 : ℕ) : ZMod 2) + 1 = 1 by decide, one_smul]
    exact hb ▸ Submodule.subset_span ⟨e, he, rfl⟩

/-- **Existence of joins.** In a multigraph, when every cluster contains an even number of the
terminals in `S`, some finite set of open edges is an `S`-join. -/
theorem exists_isTJoin [DecidableRel ⇑(G.conn ω)] (hG : G.IsBond)
    (h : ∀ v, Even #{i ∈ S | G.conn ω v (t i)}) :
    ∃ K : Finset E, (∀ e ∈ K, ω e = true) ∧ G.IsTJoin t K S := by
  classical
  -- `r x` is a representative of the cluster of `x`
  let r : V → V := fun x => (Quotient.mk (G.conn ω) x).out
  have hr (x : V) : G.conn ω (r x) x := Quotient.mk_out (s := G.conn ω) x
  have hrr {x y : V} (hxy : G.conn ω x y) : r x = r y :=
    congrArg Quotient.out (Quotient.sound (s := G.conn ω) hxy)
  have h0 : ∑ i ∈ S, Finsupp.single (r (t i)) (1 : ZMod 2) = 0 := by
    ext v
    rw [sum_apply, zero_apply]
    simp only [Finsupp.single_apply, sum_boole, ZMod.natCast_eq_zero_iff_even, eq_comm (a := v)]
    by_cases hv : r v = v
    · convert h v using 5 with i
      exact ⟨fun hi => hi ▸ hr (t i), fun hi => (hrr hi).symm.trans hv⟩
    · rw [filter_false_of_mem fun i _ hi => hv ((hrr (hi ▸ hr (t i))).trans hi), card_empty]
      exact Even.zero
  have hmem : ∑ i ∈ S, Finsupp.single (t i) (1 : ZMod 2) ∈
      Submodule.span (ZMod 2) (G.boundary '' {e | ω e = true}) := by
    rw [← sub_zero (∑ i ∈ S, _), ← h0, ← sum_sub_distrib]
    exact Submodule.sum_mem _ fun i _ =>
      single_sub_single_mem_span_boundary hG ((G.conn ω).symm' (hr (t i)))
  obtain ⟨l, hl, hsum⟩ := (Finsupp.mem_span_image_iff_linearCombination (ZMod 2)).1 hmem
  refine ⟨l.support, fun e he => (Finsupp.mem_supported _ _).1 hl he, ?_⟩
  rw [isTJoin_iff, ← hsum, Finsupp.linearCombination_apply, Finsupp.sum]
  refine sum_congr rfl fun e he => ?_
  rw [show l e = 1 from (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (Finsupp.mem_support_iff.1 he),
    one_smul]

/-- **Splitting off a pair.** In a multigraph, an `S`-join is, for every terminal `i ∈ S`, the
disjoint union of a join of `i` with another terminal `j ∈ S` and of a join of the remaining
terminals. -/
theorem IsTJoin.exists_pair [DecidableEq E] [DecidableEq ι] (hG : G.IsBond) (h : G.IsTJoin t J S)
    {i : ι} (hi : i ∈ S) : ∃ j ∈ S, j ≠ i ∧ ∃ K ⊆ J, G.IsTJoin t K {i, j} ∧
      G.IsTJoin t (J \ K) (S \ {i, j}) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : E → Bool, ∀ e, c e = true ↔ e ∈ J := ⟨fun e => decide (e ∈ J), by simp⟩
  obtain ⟨j, hj, hji⟩ := exists_mem_ne (h.one_lt_card (fun e => (hc e).2) hi) i
  obtain ⟨hjS, hij⟩ := mem_filter.1 hj
  obtain ⟨K, hKJ, hK⟩ := exists_isTJoin (ω := c) (t := t) (S := {i, j}) hG fun v => by
    have hv : G.conn c v (t i) ↔ G.conn c v (t j) := (G.conn c).rel_congr_right hij
    by_cases hvi : G.conn c v (t i)
    · rw [filter_true_of_mem (by simp [hvi, ← hv]), card_pair hji.symm]
      exact even_two
    · rw [filter_false_of_mem (by simp [hvi, ← hv]), card_empty]
      exact Even.zero
  have hKJ' : K ⊆ J := fun e he => (hc e).1 (hKJ e he)
  exact ⟨j, hjS, hji, K, hKJ', hK, h.sdiff hK hKJ' (by simp [insert_subset_iff, hi, hjS])⟩

/-- **Pairing of the terminals.** In a multigraph, an `S`-join contains pairwise disjoint joins of
the parts of some partition of `S` into pairs. -/
theorem IsTJoin.exists_finpartition [DecidableEq ι] (hG : G.IsBond) (h : G.IsTJoin t J S) :
    ∃ (M : Finpartition S) (K : Finset ι → Finset E), (∀ P ∈ M.parts, #P = 2) ∧
      (M.parts : Set (Finset ι)).PairwiseDisjoint K ∧
        ∀ P ∈ M.parts, K P ⊆ J ∧ G.IsTJoin t (K P) P := by
  classical
  induction S using Finset.strongInduction generalizing J with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨Finpartition.empty _, fun _ => ∅, by simp⟩
    obtain ⟨j, hj, hji, K₀, hK₀, hpair, hrest⟩ := h.exists_pair hG hi
    have hsub : ({i, j} : Finset ι) ⊆ S := by simp [insert_subset_iff, hi, hj]
    obtain ⟨M, K, hM, hdisj, hK⟩ := ih (S \ {i, j})
      (sdiff_ssubset hsub (insert_nonempty i {j})) hrest
    have hne : ∀ P ∈ M.parts, P ≠ {i, j} := by
      rintro P hP rfl
      exact (mem_sdiff.1 (M.le hP (mem_insert_self i _))).2 (mem_insert_self i _)
    refine ⟨M.extend (insert_nonempty i {j}).ne_empty sdiff_disjoint (sdiff_union_of_subset hsub),
      Function.update K {i, j} K₀, ?_, ?_, ?_⟩
    · simpa [card_pair hji.symm] using hM
    · rw [Finpartition.extend_parts, coe_insert, Set.pairwiseDisjoint_insert]
      refine ⟨fun P hP Q hQ hPQ => ?_, fun P hP _ => ?_⟩
      · rw [Function.onFun, Function.update_of_ne (hne P hP), Function.update_of_ne (hne Q hQ)]
        exact hdisj hP hQ hPQ
      · rw [Function.update_self, Function.update_of_ne (hne P hP)]
        exact disjoint_sdiff.mono_right (hK P hP).1
    · rw [Finpartition.extend_parts, forall_mem_insert, Function.update_self]
      refine ⟨⟨hK₀, hpair⟩, fun P hP => ?_⟩
      rw [Function.update_of_ne (hne P hP)]
      exact ⟨(hK P hP).1.trans sdiff_subset, (hK P hP).2⟩

end Percolation.Network
