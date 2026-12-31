/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import BernoulliCube.Reimer
public import Mathlib.Data.Set.Card
public import Percolation.Network.Basic
public import Percolation.Tools.Combinatorics.TreeMedian

/-!
# Variance of the number of marked clusters

See `GUIDE.md` §8. Write `A j` for the event that mark `j` connects to an earlier mark.
For fixed `j`, the events that `A i` and `A j` both hold but not disjointly are pairwise
disjoint as `i` ranges over earlier marks. Indeed, two such indices `i < k < j` and a witness
`a < i` for `A i` would lie in one cluster. Any edge-disjoint pairing of `a, i, k, j` witnesses
`A j` disjointly with either `A i` or `A k`. Reimer's inequality now bounds the covariance of
the indicator of `A j` with the number of earlier hits by the probability of `A j`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} {G : Network V E}

/-- Edge-disjoint walks in the open graph give disjoint certificates of the two connections.
This also holds for parallel bonds: one open label suffices for each step of a walk. -/
theorem IsBond.mem_box_conn_of_disjoint_walks (hG : G.IsBond) {ω : E → Bool}
    {a b c d : V} (p : (G.openGraph ω).Walk a b) (q : (G.openGraph ω).Walk c d)
    (hd : List.Disjoint p.edges q.edges) :
    ω ∈ box {η | G.conn η a b} {η | G.conn η c d} := by
  classical
  have cert {x y : V} (w : (G.openGraph ω).Walk x y) :
      ∃ K : Finset E, Certifies {η | G.conn η x y} K ω ∧
        ∀ e ∈ K, ∃ z ∈ w.edges, G.members e = z.toFinset := by
    induction w with
    | nil => exact ⟨∅, fun η _ => (G.conn η).refl' _, by simp⟩
    | @cons u v _ huv w ih =>
      obtain ⟨K, hc, hK⟩ := ih
      obtain ⟨hne, e, he, hu, hv⟩ := G.openGraph_adj.mp huv
      refine ⟨insert e K, fun η hη => ?_, fun f hf => ?_⟩
      · have heη := (hη e (mem_insert_self _ _)).trans he
        exact (G.conn η).trans' (conn_of_mem_members heη hu hv)
          (hc η fun f hf => hη f (mem_insert_of_mem hf))
      · rcases mem_insert.mp hf with rfl | hf
        · exact ⟨s(u, v), by simp, by rw [Sym2.toFinset_mk_eq, hG.members_eq_pair hu hv hne]⟩
        · obtain ⟨z, hz, hzf⟩ := hK f hf
          exact ⟨z, List.mem_cons_of_mem _ hz, hzf⟩
  obtain ⟨K, hK, hp⟩ := cert p
  obtain ⟨L, hL, hq⟩ := cert q
  refine ⟨K, L, disjoint_left.mpr ?_, hK, hL⟩
  intro e he he'
  obtain ⟨z, hz, hze⟩ := hp e he
  obtain ⟨t, ht, hte⟩ := hq e he'
  have hzt : z = t := Sym2.ext fun x => by
    rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, ← hze, ← hte]
  exact hd hz (hzt.symm ▸ ht)

section Order

variable {κ : Type*} [LinearOrder κ] (v : κ → V)

/-- The mark `i` is not the first mark of its cluster. -/
private def hitEarlier (G : Network V E) (v : κ → V) (i : κ) : Set (E → Bool) :=
  {ω | ∃ k < i, G.conn ω (v i) (v k)}

/-- The first occurrence of each marked cluster gives one representative of the range. -/
private theorem card_range_mk_eq_sub [Fintype κ] (G : Network V E) (ω : E → Bool) :
    (Nat.card (Set.range fun i => (⟦v i⟧ : Quotient (G.conn ω))) : ℝ) =
      Fintype.card κ - ∑ i, (G.hitEarlier v i).indicator (1 : (E → Bool) → ℝ) ω := by
  classical
  let f (i : κ) := (⟦v i⟧ : Quotient (G.conn ω))
  let S : Finset κ := {i | ω ∉ G.hitEarlier v i}
  have hS : #S = Nat.card (Set.range f) := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun i _ => f i) (fun i _ => Set.mem_range_self i) ?_ ?_
    · intro i j hi hj h
      have hc : G.conn ω (v i) (v j) := Quotient.exact h
      rcases lt_trichotomy i j with hij | hij | hij
      · exact (((mem_filter_univ _).mp hj) ⟨i, hij, (G.conn ω).symm' hc⟩).elim
      · exact hij
      · exact (((mem_filter_univ _).mp hi) ⟨j, hij, hc⟩).elim
    · rintro q ⟨i, rfl⟩
      obtain ⟨j, hj, hmin⟩ := exists_min_image (univ.filter fun k => f k = f i) id
        ⟨i, (mem_filter_univ _).mpr rfl⟩
      have heq := (mem_filter_univ _).mp hj
      refine ⟨j, (mem_filter_univ _).mpr ?_, heq⟩
      rintro ⟨k, hkj, hk⟩
      exact hkj.not_ge (hmin k ((mem_filter_univ _).mpr
        ((Quotient.sound ((G.conn ω).symm' hk)).trans heq)))
  have hcard := card_filter_add_card_filter_not (s := univ) (fun i => ω ∈ G.hitEarlier v i)
  rw [card_univ] at hcard
  simp only [Set.indicator_apply, Pi.one_apply, sum_boole]
  rw [eq_sub_iff_add_eq', ← Nat.cast_add]
  exact congrArg Nat.cast ((congrArg (_ + ·) hS.symm).trans hcard)

variable {v}

private theorem conn_subset_hitEarlier {i j : κ} (h : i < j) :
    {ω | G.conn ω (v j) (v i)} ⊆ G.hitEarlier v j := fun _ hc => ⟨i, h, hc⟩

/-- A failure of disjoint occurrence forces both marks into the same cluster. -/
private theorem IsBond.conn_of_interference (hG : G.IsBond) {ω : E → Bool} {i j : κ}
    (h : ω ∈ (G.hitEarlier v i ∩ G.hitEarlier v j) \ box (G.hitEarlier v i) (G.hitEarlier v j)) :
    G.conn ω (v i) (v j) := by
  obtain ⟨⟨⟨a, ha, hia⟩, ⟨b, hb, hjb⟩⟩, hnot⟩ := h
  obtain ⟨p⟩ := G.conn_iff_reachable.mp hia
  obtain ⟨q⟩ := G.conn_iff_reachable.mp hjb
  by_contra hne
  refine hnot (box_mono (conn_subset_hitEarlier ha) (conn_subset_hitEarlier hb)
    (hG.mem_box_conn_of_disjoint_walks p q ?_))
  refine SimpleGraph.Walk.disjoint_edges_of_common_vertex (z := v i) fun x hx hx' => ?_
  exact (hne (G.conn_iff_reachable.mpr
    ((SimpleGraph.Walk.reachable_of_mem_support p.start_mem_support hx).trans
      (SimpleGraph.Walk.reachable_of_mem_support hx' q.start_mem_support)))).elim

/-- For each `j`, at most one earlier mark can interfere with `j`. -/
private theorem IsBond.pairwiseDisjoint_interference (hG : G.IsBond) {s : Finset κ} {j : κ}
    (hs : ∀ i ∈ s, i < j) (v : κ → V) :
    (s : Set κ).PairwiseDisjoint fun i =>
      (G.hitEarlier v i ∩ G.hitEarlier v j) \ box (G.hitEarlier v i) (G.hitEarlier v j) := by
  intro i hi k hk hne
  wlog hik : i < k generalizing i k
  · exact (this hk hi hne.symm (lt_of_le_of_ne (not_lt.mp hik) hne.symm)).symm
  refine Set.disjoint_left.mpr fun ω hiω hkω => ?_
  obtain ⟨a, hai, hia⟩ := hiω.1.1
  have hij := hG.conn_of_interference hiω
  have hkj := hG.conn_of_interference hkω
  have hki := (G.conn ω).trans' hkj ((G.conn ω).symm' hij)
  have join {l u t : κ} (hul : u < l) (htj : t < j)
      (p : (G.openGraph ω).Path (v j) (v t)) (q : (G.openGraph ω).Path (v l) (v u))
      (hd : List.Disjoint p.val.edges q.val.edges) :
      ω ∈ box (G.hitEarlier v l) (G.hitEarlier v j) :=
    box_mono (conn_subset_hitEarlier hul) (conn_subset_hitEarlier htj)
      (hG.mem_box_conn_of_disjoint_walks q.val p.val hd.symm)
  rcases (G.conn_iff_reachable.mp hki).exists_disjoint_paths_four
      (G.conn_iff_reachable.mp ((G.conn ω).trans' hki hia))
      (G.conn_iff_reachable.mp hkj).symm with ⟨p, q, hd⟩ | ⟨p, q, hd⟩ | ⟨p, q, hd⟩
  · exact hiω.2 (join hai (hs k hk) p q hd)
  · exact hkω.2 (join (hai.trans hik) (hs i hi) p q hd)
  · exact hkω.2 (join hik (hai.trans (hs i hi)) p q hd)

variable [Fintype E] [DecidableEq E] {p : E → ℝ}

/-- The covariance of a new hit with all previous hits costs at most its probability. -/
private theorem IsBond.bernCov_hitEarlier_sum_le (hG : G.IsBond) (hp : IsBias p)
    (v : κ → V) {s : Finset κ} {j : κ} (hs : ∀ i ∈ s, i < j) :
    bernCov p (fun ω => ∑ i ∈ s, (G.hitEarlier v i).indicator 1 ω)
      ((G.hitEarlier v j).indicator 1) ≤ bernProb p (G.hitEarlier v j) := by
  rw [bernCov_finset_sum_left]
  refine (sum_le_sum fun i _ => ?_).trans (sum_bernProb_le_of_pairwiseDisjoint hp
    (hG.pairwiseDisjoint_interference hs v) fun _ _ _ h => h.1.2)
  rw [bernCov_indicator_one]
  have h := bernProb_inter_add_bernProb_diff p (G.hitEarlier v i ∩ G.hitEarlier v j)
    (box (G.hitEarlier v i) (G.hitEarlier v j))
  rw [Set.inter_eq_right.mpr (box_subset_inter _ _)] at h
  exact sub_le_iff_le_add'.mpr (h.symm.le.trans
    (add_le_add_left (bernProb_box_le_mul hp _ _) _))

/-- Add the hits in increasing order. The variance increment is at most `3p - p² ≤ 2`,
where `p` is the probability of the last hit. -/
private theorem IsBond.bernCov_sum_hitEarlier_le (hG : G.IsBond) (hp : IsBias p)
    (v : κ → V) (s : Finset κ) :
    bernCov p (fun ω => ∑ i ∈ s, (G.hitEarlier v i).indicator 1 ω)
      (fun ω => ∑ i ∈ s, (G.hitEarlier v i).indicator 1 ω) ≤ 2 * #s := by
  induction s using induction_on_max with
  | empty => simp only [sum_empty, bernCov_const_left, card_empty, Nat.cast_zero, mul_zero, le_refl]
  | insert j s hs ih =>
    have hj : j ∉ s := fun h => (hs j h).false
    let X (i : κ) := (G.hitEarlier v i).indicator (1 : (E → Bool) → ℝ)
    let Y (ω : E → Bool) := ∑ i ∈ s, X i ω
    have hcov : bernCov p Y (X j) ≤ bernProb p (G.hitEarlier v j) :=
      hG.bernCov_hitEarlier_sum_le hp v hs
    have hdiag : bernCov p (X j) (X j) + 2 * bernCov p Y (X j) ≤ 2 := by
      unfold X
      rw [bernCov_indicator_one, Set.inter_self]
      linarith only [hcov, bernProb_le_one hp (G.hitEarlier v j),
        sq_nonneg (1 - bernProb p (G.hitEarlier v j))]
    simp only [sum_insert hj, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    change bernCov p (fun ω => X j ω + Y ω) (fun ω => X j ω + Y ω) ≤ _
    rw [bernCov_add_left, bernCov_add_right, bernCov_add_right, bernCov_comm p (X j) Y]
    change bernCov p Y Y ≤ _ at ih
    linarith only [hdiag, ih]

end Order

/-- With finitely many bonds, the number of distinct open clusters hit by a finite family
of marks has variance at most twice its size. The vertex type may be infinite. -/
theorem IsBond.bernCov_card_range_mk_le [Fintype E] [DecidableEq E]
    {G : Network V E} (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) {κ : Type*} [Fintype κ]
    (v : κ → V) :
    bernCov p (fun ω => (Nat.card (Set.range fun i => (⟦v i⟧ : Quotient (G.conn ω))) : ℝ))
      (fun ω => (Nat.card (Set.range fun i => (⟦v i⟧ : Quotient (G.conn ω))) : ℝ)) ≤
      2 * Fintype.card κ := by
  let := LinearOrder.lift' (Fintype.equivFin κ) (Fintype.equivFin κ).injective
  simp only [card_range_mk_eq_sub, bernCov_sub_left, bernCov_const_left, bernCov_sub_right,
    bernCov_const_right, zero_sub, neg_neg]
  simpa only [card_univ] using hG.bernCov_sum_hitEarlier_le hp v univ

end Percolation.Network
