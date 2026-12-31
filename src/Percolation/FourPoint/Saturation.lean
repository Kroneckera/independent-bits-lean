/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.FourPoint.OuterClusters

/-!
# Saturation of one connection

Outline: `GUIDE.md` §9.5. Source: the cluster-exploration identity of the two-terminal saturation
theorem (part 1).

Let `r = P(a ∼ b)` in hyperedge percolation, and let `U` be the mean, on `a ≁ b`, of the product of
`1 - pₑ` over the hyperedges that meet the clusters of `a` and of `b`.

* `Network.not_mem_cluster_iff_forall`: for `b ∉ K`, the vertex `b` is not joined to `K` exactly
  when every hyperedge that meets `K` and the cluster of `b` off `K` is closed.
* `Network.bernExp_prod_eq_bernProb`: for `b ∉ K`, the mean over a fresh configuration of the
  product of `1 - pₑ` over these hyperedges is `P(K ≁ b)`.
* `Network.bernExp_prod_le`: exploring the cluster `K` of `a` gives
  `U = E[P'(K ≁ b); a ≁ b] ≤ (1 - r) ^ 2`.
* `Network.twoTerminalSaturation_le`: `r (1 - r) ≤ (1 - r) - U`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] [Fintype V] {G : Network V E}

/-- **The closed boundary.** If `b ∉ K`, then `b` is not joined to `K` exactly when every
hyperedge that meets `K` and the cluster of `b` after the deletion of `K` is closed. -/
theorem not_mem_cluster_iff_forall {K : Finset V} {b : V} (hb : b ∉ K) (ω : E → Bool) :
    b ∉ G.cluster ω K ↔ ∀ e, ¬Disjoint (G.members e) K →
      ¬Disjoint (G.members e) (G.cluster (G.avoid K ω) {b}) → ω e = false := by
  constructor
  · intro hbK e hK hC
    by_contra hne
    have he : ω e = true := by simpa using hne
    obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.1 hC
    have hmeet : ¬Disjoint (G.members e) (G.cluster ω {b}) :=
      Finset.not_disjoint_iff.2 ⟨x, hx1, G.cluster_mono (G.avoid_le K ω) {b} hx2⟩
    obtain ⟨k, hk1, hk2⟩ := Finset.not_disjoint_iff.1 hK
    obtain ⟨u, hu, huk⟩ := G.mem_cluster.1 (G.members_subset_cluster he hmeet hk1)
    rw [Finset.mem_singleton.1 hu] at huk
    exact hbK (G.mem_cluster.2 ⟨k, hk2, (G.conn ω).symm' huk⟩)
  · intro hF hbC
    obtain ⟨u, huK, hub⟩ := G.mem_cluster.1 hbC
    have huC : u ∈ G.cluster ω {b} :=
      G.mem_cluster.2 ⟨b, Finset.mem_singleton_self b, (G.conn ω).symm' hub⟩
    have huN : u ∉ G.cluster (G.avoid K ω) {b} := fun h => by
      rw [Finset.mem_singleton.1 (G.mem_of_mem_cluster_avoid huK h)] at huK
      exact hb huK
    obtain ⟨e, he, hmeet, hnsub⟩ : ∃ e, ω e = true ∧
        ¬Disjoint (G.members e) (G.cluster (G.avoid K ω) {b}) ∧
          ¬G.members e ⊆ G.cluster (G.avoid K ω) {b} := by
      by_contra hc
      push Not at hc
      exact huN (G.cluster_subset (G.subset_cluster (G.avoid K ω) {b}) hc huC)
    by_cases hK : ¬Disjoint (G.members e) K
    · rw [hF e hK hmeet] at he
      exact absurd he Bool.false_ne_true
    · have hav : G.avoid K ω e = true := G.avoid_eq_true.2 ⟨he, not_not.1 hK⟩
      exact absurd (G.members_subset_cluster hav hmeet) hnsub

variable [Fintype E] [DecidableEq E]

/-- **The boundary mean.** If `b ∉ K`, the mean of the product of `1 - pₑ` over the hyperedges
that meet `K` and the cluster of `b` after the deletion of `K` is the probability that `b` is not
joined to `K`. -/
theorem bernExp_prod_eq_bernProb {p : E → ℝ} {K : Finset V} {b : V} (hb : b ∉ K) :
    (bernExp p fun ω => ∏ e with ¬Disjoint (G.members e) K ∧
        ¬Disjoint (G.members e) (G.cluster (G.avoid K ω) {b}), (1 - p e)) =
      bernProb p {ω | b ∉ G.cluster ω K} := by
  set F : (E → Bool) → Finset E := fun ω => univ.filter (fun e =>
    ¬Disjoint (G.members e) K ∧ ¬Disjoint (G.members e) (G.cluster (G.avoid K ω) {b})) with hF
  have hfilt : ∀ x, (F x).filter (fun e => ¬Disjoint (G.members e) K) = F x := fun x =>
    Finset.filter_true_of_mem fun e he => (Finset.mem_filter.1 he).2.1
  have hf : ∀ w : Finset E, DependsOn (fun x => if F x = w then (1 : ℝ) else 0)
      {e | Disjoint (G.members e) K} := fun w x y hxy => by
    simp only [hF, G.dependsOn_avoid K hxy]
  have hg : ∀ w : Finset E, DependsOn (fun ω => if ∀ e ∈ w.filter
      (fun e => ¬Disjoint (G.members e) K), ω e = false then (1 : ℝ) else 0)
      {e | Disjoint (G.members e) K}ᶜ := fun w x y hxy => by
    have hiff : (∀ e ∈ w.filter (fun e => ¬Disjoint (G.members e) K), x e = false) ↔
        (∀ e ∈ w.filter (fun e => ¬Disjoint (G.members e) K), y e = false) :=
      forall_congr' fun e => imp_congr_right fun he => by
        rw [hxy e (Finset.mem_filter.1 he).2]
    simp only [hiff]
  have hfresh := bernExp_fresh p F (fun _ => {e | Disjoint (G.members e) K})
    (fun _ _ => (1 : ℝ))
    (fun w ω => if ∀ e ∈ w.filter (fun e => ¬Disjoint (G.members e) K), ω e = false then
      (1 : ℝ) else 0) hf hg
  have hset : ∀ ω, (∀ e ∈ F ω, ω e = false) ↔ b ∉ G.cluster ω K := fun ω => by
    rw [not_mem_cluster_iff_forall hb ω]
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and, and_imp]
  change bernExp p (fun ω => ∏ e ∈ F ω, (1 - p e)) = _
  calc bernExp p (fun ω => ∏ e ∈ F ω, (1 - p e))
      = bernExp p (fun x => 1 * bernExp p (fun ω => if ∀ e ∈ (F x).filter
          (fun e => ¬Disjoint (G.members e) K), ω e = false then (1 : ℝ) else 0)) :=
        bernExp_congr p fun x => by
          rw [one_mul, hfilt x, bernExp_ite_one, bernProb_forall_mem_false]
    _ = bernExp p (fun x => 1 * (if ∀ e ∈ (F x).filter (fun e => ¬Disjoint (G.members e) K),
          x e = false then (1 : ℝ) else 0)) := hfresh.symm
    _ = bernExp p (fun x => if ∀ e ∈ F x, x e = false then (1 : ℝ) else 0) :=
        bernExp_congr p fun x => by rw [one_mul, hfilt x]
    _ = bernProb p {ω | ∀ e ∈ F ω, ω e = false} :=
        bernExp_ite_one p (fun x => ∀ e ∈ F x, x e = false)
    _ = bernProb p {ω | b ∉ G.cluster ω K} := congrArg (bernProb p) (Set.ext hset)

/-- **The exploration identity**: the mean, on `a ≁ b`, of the product of `1 - pₑ` over the
hyperedges that meet the clusters of `a` and of `b` is the mean, on `a ≁ b`, of the probability
that a fresh configuration does not join `b` to the cluster of `a`. -/
theorem bernExp_prod_eq (p : E → ℝ) (a b : V) :
    bernExp p ({ω | ¬G.conn ω a b}.indicator fun ω =>
        ∏ e with ¬Disjoint (G.members e) (G.cluster ω {a}) ∧
          ¬Disjoint (G.members e) (G.cluster ω {b}), (1 - p e)) =
      bernExp p ({ω | ¬G.conn ω a b}.indicator fun ω =>
        bernProb p {ω' | b ∉ G.cluster ω' (G.cluster ω {a})}) := by
  have h := G.bernExp_cluster_fresh p ∅ {a} (fun W => if b ∈ W then (0 : ℝ) else 1)
    (fun W ω => ∏ e with ¬Disjoint (G.members e) W ∧
      ¬Disjoint (G.members e) (G.cluster ω {b}), (1 - p e))
  simp only [avoid_empty] at h
  refine Eq.trans (bernExp_congr p fun ω => ?_) (Eq.trans h (bernExp_congr p fun ω => ?_))
  · by_cases hc : G.conn ω a b
    · simp [hc, G.mem_cluster_singleton.2 hc]
    · have hb : b ∉ G.cluster ω {a} := mt G.mem_cluster_singleton.1 hc
      rw [Set.indicator_of_mem (show ω ∈ {ω | ¬G.conn ω a b} from hc),
        G.cluster_avoid_cluster {b} {a} ω (Finset.disjoint_singleton_left.2 hb)]
      simp only [hb, ↓reduceIte, one_mul]
  · by_cases hc : G.conn ω a b
    · simp [hc, G.mem_cluster_singleton.2 hc]
    · have hb : b ∉ G.cluster ω {a} := mt G.mem_cluster_singleton.1 hc
      rw [Set.indicator_of_mem (show ω ∈ {ω | ¬G.conn ω a b} from hc)]
      simp only [hb, ↓reduceIte, one_mul]
      exact G.bernExp_prod_eq_bernProb hb

/-- The mean, on `a ≁ b`, of the product of `1 - pₑ` over the hyperedges that meet the clusters of
`a` and of `b` is at most `(1 - r) ^ 2`. -/
theorem bernExp_prod_le {p : E → ℝ} (hp : IsBias p) (a b : V) :
    bernExp p ({ω | ¬G.conn ω a b}.indicator fun ω =>
        ∏ e with ¬Disjoint (G.members e) (G.cluster ω {a}) ∧
          ¬Disjoint (G.members e) (G.cluster ω {b}), (1 - p e)) ≤
      bernProb p {ω | ¬G.conn ω a b} ^ 2 := by
  rw [G.bernExp_prod_eq p a b]
  have hle : ∀ ω, ({ω | ¬G.conn ω a b}.indicator fun ω' =>
      bernProb p {ω'' | b ∉ G.cluster ω'' (G.cluster ω' {a})}) ω ≤
      bernProb p {ω'' | ¬G.conn ω'' a b} * {ω | ¬G.conn ω a b}.indicator 1 ω := by
    intro ω
    by_cases hc : ω ∈ {ω | ¬G.conn ω a b}
    · rw [Set.indicator_of_mem hc, Set.indicator_of_mem hc, Pi.one_apply, mul_one]
      refine bernProb_mono hp fun ω' (hω' : b ∉ G.cluster ω' (G.cluster ω {a})) hconn => hω' ?_
      exact G.cluster_mono_right ω' (G.subset_cluster ω {a})
        (G.mem_cluster.2 ⟨a, Finset.mem_singleton_self a, hconn⟩)
    · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem hc, mul_zero]
  refine (bernExp_mono hp hle).trans_eq ?_
  rw [bernExp_const_mul, ← bernProb_def, sq]

/-- **Saturation of one connection**: with `r = P(a ∼ b)`,
`r (1 - r) ≤ E[1 - ∏ (1 - pₑ); a ≁ b]`, the product over the hyperedges that meet the clusters of
`a` and of `b`. -/
theorem twoTerminalSaturation_le {p : E → ℝ} (hp : IsBias p) (a b : V) :
    bernProb p {ω | G.conn ω a b} * bernProb p {ω | ¬G.conn ω a b} ≤
      bernExp p ({ω | ¬G.conn ω a b}.indicator fun ω =>
        1 - ∏ e with ¬Disjoint (G.members e) (G.cluster ω {a}) ∧
          ¬Disjoint (G.members e) (G.cluster ω {b}), (1 - p e)) := by
  have hsplit : bernExp p ({ω | ¬G.conn ω a b}.indicator fun ω =>
      1 - ∏ e with ¬Disjoint (G.members e) (G.cluster ω {a}) ∧
        ¬Disjoint (G.members e) (G.cluster ω {b}), (1 - p e)) =
      bernProb p {ω | ¬G.conn ω a b} - bernExp p ({ω | ¬G.conn ω a b}.indicator fun ω =>
        ∏ e with ¬Disjoint (G.members e) (G.cluster ω {a}) ∧
          ¬Disjoint (G.members e) (G.cluster ω {b}), (1 - p e)) := by
    classical
    rw [bernProb_def, ← bernExp_sub]
    exact bernExp_congr p fun ω => by
      simp only [Set.indicator_apply, Pi.one_apply]
      split_ifs <;> ring
  have hU := G.bernExp_prod_le hp a b
  have hcomp : bernProb p {ω | G.conn ω a b} = 1 - bernProb p {ω | ¬G.conn ω a b} := by
    rw [← bernProb_compl, Set.compl_ofPred]
    simp only [not_not]
  rw [hsplit, hcomp]
  have h2 : (1 - bernProb p {ω | ¬G.conn ω a b}) * bernProb p {ω | ¬G.conn ω a b} =
      bernProb p {ω | ¬G.conn ω a b} - bernProb p {ω | ¬G.conn ω a b} ^ 2 := by ring
  linarith [h2, hU]

end Percolation.Network
