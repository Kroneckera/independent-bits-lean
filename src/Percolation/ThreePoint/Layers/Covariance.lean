/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Deletion
public import Percolation.Network.FreshExterior
public import Percolation.ThreePoint.Layers.Potential

/-!
# A lower bound for a covariance by two independent clusters

* `Network.bernCov_conn_eq_deletion`: in every finite network the covariance of the events `a ∼ b`
  and `a ∼ c` is the mean, over the event that the cluster `C` of `b` does not contain `a`, of the
  probability that `c` is joined to `a`, but not without the vertices of `C`.
* `le_bernCov_rootedNetwork`: a lower bound for this covariance in the rooted network of a graph.
  Let `S` be the cluster of `b` in one configuration, and `T` the cluster of `c` off `S` in another
  one, and let both miss the root. If exactly one edge between `S` and `T` is open and its end in
  `S` is joined to the root off `T`, then `c` is joined to the root, but not without `S`. So the
  covariance is at least a multiple of the mean number of edges between `S` and `T`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

namespace Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

open Classical in
/-- **A covariance by two configurations.** The covariance of `a ∼ b` and `a ∼ c` is the mean, over
the event that the cluster `C` of `b` does not contain `a`, of the amount by which the deletion of
`C` raises the probability of `a ≁ c`. -/
theorem bernCov_conn_eq_deletion (p : E → ℝ) (a b c : V) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1) =
      bernExp p fun ω => if a ∈ G.cluster ω {b} then 0 else
        bernProb p {ω' | a ∉ G.cluster (G.avoid (G.cluster ω {b}) ω') {c}} -
          bernProb p {ω' | a ∉ G.cluster ω' {c}} := by
  -- pass to the complements
  have hset : ∀ x : V, {ω : E → Bool | G.conn ω a x} = {ω | a ∉ G.cluster ω {x}}ᶜ := fun x =>
    Set.ext fun ω => by
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not,
        mem_cluster_singleton_comm]
  have hcov : bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1) =
      bernProb p {ω | a ∉ G.cluster ω {b} ∧ a ∉ G.cluster ω {c}} -
        bernProb p {ω | a ∉ G.cluster ω {b}} * bernProb p {ω | a ∉ G.cluster ω {c}} := by
    rw [bernCov_indicator_one, hset b, hset c, ← Set.compl_union, bernProb_compl, bernProb_compl,
      bernProb_compl]
    have := bernProb_union_add_inter p {ω | a ∉ G.cluster ω {b}} {ω | a ∉ G.cluster ω {c}}
    rw [show {ω | a ∉ G.cluster ω {b} ∧ a ∉ G.cluster ω {c}} =
      {ω | a ∉ G.cluster ω {b}} ∩ {ω | a ∉ G.cluster ω {c}} from rfl]
    linear_combination -this
  have hfresh := G.bernExp_cluster_fresh p ∅ {b} (fun C => if a ∈ C then 0 else 1)
    fun _ ω => if a ∉ G.cluster ω {c} then 1 else 0
  simp only [avoid_empty, bernExp_ite_one] at hfresh
  have hjoint : bernProb p {ω | a ∉ G.cluster ω {b} ∧ a ∉ G.cluster ω {c}} =
      bernExp p fun ω => (if a ∈ G.cluster ω {b} then 0 else 1) *
        if a ∉ G.cluster (G.avoid (G.cluster ω {b}) ω) {c} then 1 else 0 := by
    rw [← bernExp_ite_one]
    refine bernExp_congr p fun ω => ?_
    by_cases hb : a ∈ G.cluster ω {b}
    · simp [hb]
    · have hc : a ∉ G.cluster (G.avoid (G.cluster ω {b}) ω) {c} ↔ a ∉ G.cluster ω {c} := by
        by_cases hcb : c ∈ G.cluster ω {b}
        · have h1 : a ∉ G.cluster ω {c} := by rwa [G.cluster_singleton_eq hcb]
          exact iff_of_true (fun h => h1 (G.cluster_mono (G.avoid_le _ ω) _ h)) h1
        · rw [G.cluster_avoid_cluster {c} {b} ω (disjoint_singleton_left.2 hcb)]
      simp only [hb, hc, not_false_eq_true, true_and, ite_false, one_mul]
  have hprod : bernProb p {ω | a ∉ G.cluster ω {b}} * bernProb p {ω | a ∉ G.cluster ω {c}} =
      bernExp p fun ω => (if a ∈ G.cluster ω {b} then 0 else 1) *
        bernProb p {ω | a ∉ G.cluster ω {c}} := by
    rw [← bernExp_ite_one p fun ω => a ∉ G.cluster ω {b}, mul_comm, ← bernExp_const_mul]
    refine bernExp_congr p fun ω => ?_
    by_cases hb : a ∈ G.cluster ω {b} <;> simp [hb]
  rw [hcov, hjoint, hfresh, hprod, ← bernExp_sub]
  refine bernExp_congr p fun ω => ?_
  by_cases hb : a ∈ G.cluster ω {b}
  · simp [hb]
  · simp only [hb, ite_false, one_mul]

end Network

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ### Edges between two sets -/

section Pairs

variable (Γ : SimpleGraph W)

open Classical in
/-- The pairs `(x, z)` of adjacent vertices with `x ∈ S` and `z ∈ T`. -/
private noncomputable def linkPairs (S T : Finset W) : Finset (W × W) :=
  {e ∈ S ×ˢ T | Γ.Adj e.1 e.2}

omit [Fintype W] [DecidableEq W] in
private theorem mem_linkPairs {S T : Finset W} {e : W × W} :
    e ∈ linkPairs Γ S T ↔ (e.1 ∈ S ∧ e.2 ∈ T) ∧ Γ.Adj e.1 e.2 := by
  classical
  rw [linkPairs, mem_filter, mem_product]

/-- The edge of the pair `e` is the only open one among the edges of the pairs in `P`. -/
private def OnlyOpen (P : Finset (W × W)) (e : W × W) (ω : Sym2 W ⊕ W → Bool) : Prop :=
  ω (.inl s(e.1, e.2)) = true ∧ ∀ e' ∈ P, e' ≠ e → ω (.inl s(e'.1, e'.2)) = false

omit [Fintype W] [DecidableEq W] in
/-- Different pairs between two disjoint sets are different edges. -/
private theorem linkPairs_injOn {S T : Finset W} (hST : Disjoint S T) :
    Set.InjOn (fun e : W × W => (Sum.inl s(e.1, e.2) : Sym2 W ⊕ W)) (linkPairs Γ S T) := by
  intro e he e' he' h
  rw [mem_coe, mem_linkPairs] at he he'
  rcases Sym2.eq_iff.1 (Sum.inl_injective h) with h | h
  · exact Prod.ext h.1 h.2
  · exact absurd (h.1 ▸ he.1.1) fun h' => disjoint_left.1 hST h' he'.1.2

/-- A given edge is the only open one with probability at least `r (1 - r) ^ n`, if there are at
most `n` edges. -/
private theorem le_bernProb_onlyOpen {r g : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {S T : Finset W}
    (hST : Disjoint S T) {n : ℕ} (hn : #(linkPairs Γ S T) ≤ n) {e : W × W}
    (he : e ∈ linkPairs Γ S T) :
    r * (1 - r) ^ n ≤ bernProb (rootedBias W r g) {ω | OnlyOpen (linkPairs Γ S T) e ω} := by
  classical
  set f : W × W → Sym2 W ⊕ W := fun e => Sum.inl s(e.1, e.2) with hf
  set J := ((linkPairs Γ S T).erase e).image f with hJ
  have hinj := linkPairs_injOn Γ hST
  have hfe : f e ∉ J := fun h => by
    obtain ⟨e', he', h⟩ := mem_image.1 h
    exact (mem_erase.1 he').1 (hinj (mem_of_mem_erase he') he h)
  have hset : ∀ ω, OnlyOpen (linkPairs Γ S T) e ω ↔ ω (f e) = true ∧ ∀ i ∈ J, ω i = false :=
    fun ω => by
      refine and_congr_right fun _ => ⟨fun h i hi => ?_, fun h e' he' hne => ?_⟩
      · obtain ⟨e', he', rfl⟩ := mem_image.1 hi
        exact h e' (mem_of_mem_erase he') (mem_erase.1 he').1
      · exact h _ (mem_image_of_mem f (mem_erase.2 ⟨hne, he'⟩))
  have hmul := bernExp_mul_of_dependsOn (rootedBias W r g) (s := {f e}) (t := (J : Set _))
    (f := fun ω => bitInd (ω (f e))) (g := fun ω => if ∀ i ∈ J, ω i = false then 1 else 0)
    (Set.disjoint_singleton_left.2 (by simpa using hfe))
    (fun ω ω' h => congrArg bitInd (h (f e) rfl))
    (fun ω ω' h => if_congr (forall₂_congr fun i hi => by rw [h i hi]) rfl rfl)
  rw [bernExp_bit, bernExp_ite_one, bernProb_forall_mem_false] at hmul
  have hcard : #J ≤ n := (card_image_le.trans (card_le_card (erase_subset _ _))).trans hn
  have h1r : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have hprod : ∏ i ∈ J, (1 - rootedBias W r g i) = (1 - r) ^ #J := by
    rw [prod_congr rfl fun i hi => ?_, prod_const]
    obtain ⟨e', -, rfl⟩ := mem_image.1 hi
    rfl
  rw [hprod] at hmul
  calc r * (1 - r) ^ n ≤ r * (1 - r) ^ #J :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h1r (sub_le_self 1 hr.1) hcard) hr.1
    _ = _ := by
        rw [← bernExp_ite_one]
        refine Eq.trans hmul.symm (bernExp_congr _ fun ω => ?_)
        by_cases h1 : ω (f e) = true <;> simp [hset, h1]

end Pairs

/-! ### The gain of a deletion -/

section Gain

variable (Γ : SimpleGraph W) {r g : ℝ} {K : ℕ} {ϑ : ℝ}

omit [Fintype W] [DecidableEq W] in
/-- A set of vertices that does not contain the root. -/
private theorem map_eraseNone_of_notMem {C : Finset (Option W)} (h : none ∉ C) :
    (eraseNone C).map .some = C := by
  classical
  rw [Finset.map_some_eraseNone, erase_eq_of_notMem h]

open Classical in
/-- **The gain of a deletion.** Let `S ∌ c` have fewer than `K` vertices. The deletion of `S` raises
the probability that `c` misses the root by at least `r (1 - r) ^ (K * K) * ϑ` times the mean number
of edges between `S` and the cluster of `c` off `S`, if this cluster misses the root and has fewer
than `K` vertices. -/
private theorem gain_ge (hr : r ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1) (hϑ : 0 ≤ ϑ)
    (hroot : ∀ T : Finset W, #T < K → ∀ x ∉ T,
      ϑ ≤ bernProb (rootedBias W r g) {ω | none ∈ rootedCluster Γ T {x} ω})
    {S : Finset W} (hS : #S < K) {c : W} (hc : c ∉ S) :
    r * (1 - r) ^ (K * K) * ϑ * ∑ x ∈ S, ∑ z ∈ outer Γ S ∅ x,
        missMean Γ r g S (fun C => if z ∈ C ∧ #C < K then 1 else 0) {c} ≤
      bernProb (rootedBias W r g) {ω | none ∉ (rootedNetwork Γ).cluster
          ((rootedNetwork Γ).avoid (S.map .some) ω) {some c}} -
        bernProb (rootedBias W r g) {ω | none ∉ (rootedNetwork Γ).cluster ω {some c}} := by
  set G := rootedNetwork Γ with hG
  set p := rootedBias W r g with hpdef
  have hp : IsBias p := isBias_rootedBias hr hg
  set φ : Finset (Option W) → ℝ := fun T => if none ∉ T ∧ #(eraseNone T) < K then 1 else 0 with hφ
  set F : Finset (Option W) → (Sym2 W ⊕ W → Bool) → ℝ := fun T ω =>
    ∑ e ∈ linkPairs Γ S (eraseNone T), if OnlyOpen (linkPairs Γ S (eraseNone T)) e ω ∧
      none ∈ G.cluster (G.avoid T ω) {some e.1} then 1 else 0 with hF
  have hφ0 : ∀ T, 0 ≤ φ T := fun T => by simp only [hφ]; split_ifs <;> norm_num
  -- the cluster of `c` off `S` does not meet `S`
  have hdisj : ∀ ω, Disjoint (G.cluster (G.avoid (S.map .some) ω) {some c}) (S.map .some) :=
    fun ω => G.disjoint_cluster_avoid (disjoint_singleton_left.2 (by simpa using hc)) ω
  have hdisj' : ∀ ω, Disjoint S (eraseNone (G.cluster (G.avoid (S.map .some) ω) {some c})) :=
    fun ω => disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 (hdisj ω) (mem_eraseNone.1 hx') (by simpa using hx)
  -- the two clusters are linked by at most one "only open" edge
  have hpt : ∀ ω, φ (G.cluster (G.avoid (S.map .some) ω) {some c}) *
      F (G.cluster (G.avoid (S.map .some) ω) {some c}) ω ≤
      (if none ∉ G.cluster (G.avoid (S.map .some) ω) {some c} then 1 else 0) -
        if none ∉ G.cluster ω {some c} then 1 else 0 := fun ω => by
    set T := G.cluster (G.avoid (S.map .some) ω) {some c} with hT
    have hTc : T ⊆ G.cluster ω {some c} := G.cluster_mono (G.avoid_le _ ω) _
    by_cases hφT : none ∉ T ∧ #(eraseNone T) < K
    · have hF1 : F T ω ≤ 1 := by
        simp only [hF]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        refine Nat.cast_le_one.2 (card_le_one.2 fun e he e' he' => ?_)
        rw [mem_filter] at he he'
        by_contra hne
        have := he.2.1.2 e' he'.1 (Ne.symm hne)
        rw [he'.2.1.1] at this
        exact absurd this (by simp)
      simp only [hφ, hφT, not_false_eq_true, and_self, ite_true, one_mul]
      by_cases hnone : none ∈ G.cluster ω {some c}
      · simpa [hnone] using hF1
      · have hF0 : F T ω = 0 := by
          refine sum_eq_zero fun e he => ite_eq_right fun ⟨ho, hn⟩ => hnone ?_
          rw [mem_linkPairs] at he
          have hz : some e.2 ∈ G.cluster ω {some c} := hTc (mem_eraseNone.1 he.1.2)
          have hx : some e.1 ∈ G.cluster ω {some c} := by
            refine G.members_subset_cluster ho.1 (not_disjoint_iff.2 ⟨some e.2, ?_, hz⟩) ?_ <;>
              rw [members_rootedNetwork_of_adj he.2] <;> simp
          exact G.cluster_subset_cluster (singleton_subset_iff.2 hx)
            (G.cluster_mono (G.avoid_le T ω) _ hn)
        rw [hF0]
        simp [hnone]
    · have : φ T = 0 := ite_eq_right hφT
      rw [this, zero_mul, sub_nonneg]
      by_cases h1 : none ∈ T
      · simp [h1, hTc h1]
      · rw [ite_eq_left h1]
        split_ifs <;> norm_num
  -- given the cluster of `c`, the other edges are fresh
  have hfresh := G.bernExp_cluster_strong p (S.map .some) {some c} (fun T _ => φ T) F
    (fun _ _ _ _ => rfl) fun T ω ω' h => by
      simp only [hF]
      refine sum_congr rfl fun e he => ?_
      have hopen : ∀ e' ∈ linkPairs Γ S (eraseNone T),
          ω (.inl s(e'.1, e'.2)) = ω' (.inl s(e'.1, e'.2)) := fun e' he' => by
        rw [mem_linkPairs] at he'
        refine h _ fun hread => ?_
        have hd := (Network.mem_readSet.1 hread).1
        rw [members_rootedNetwork_of_adj he'.2, disjoint_insert_left] at hd
        exact hd.1 (by simpa using he'.1.1)
      have h1 : OnlyOpen (linkPairs Γ S (eraseNone T)) e ω ↔
          OnlyOpen (linkPairs Γ S (eraseNone T)) e ω' := by
        rw [OnlyOpen, OnlyOpen, hopen e he]
        exact and_congr_right fun _ => forall₂_congr fun e' he' => by rw [hopen e' he']
      have h2 : G.avoid T ω = G.avoid T ω' := G.dependsOn_avoid T fun i hi =>
        h i fun hread => (Network.mem_readSet.1 hread).2 hi
      rw [h2]
      exact if_congr (and_congr_left fun _ => h1) rfl rfl
  -- the mean over the fresh edges
  have hmean : ∀ ω, φ (G.cluster (G.avoid (S.map .some) ω) {some c}) *
      (r * (1 - r) ^ (K * K) * ϑ *
        #(linkPairs Γ S (eraseNone (G.cluster (G.avoid (S.map .some) ω) {some c})))) ≤
      φ (G.cluster (G.avoid (S.map .some) ω) {some c}) *
        bernExp p (F (G.cluster (G.avoid (S.map .some) ω) {some c})) := fun ω => by
    have hST := hdisj' ω
    set T := G.cluster (G.avoid (S.map .some) ω) {some c} with hT
    by_cases hφT : none ∉ T ∧ #(eraseNone T) < K
    swap
    · have : φ T = 0 := ite_eq_right hφT
      rw [this, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hφ0 T)
    have hP : #(linkPairs Γ S (eraseNone T)) ≤ K * K := by
      refine (card_filter_le _ _).trans ?_
      rw [card_product]
      exact Nat.mul_le_mul hS.le hφT.2.le
    simp only [hF]
    rw [bernExp_finset_sum, mul_comm, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun e he => ?_
    have hmul := bernExp_mul_of_dependsOn p
      (s := {i | ¬Disjoint (G.members i) T}) (t := {i | Disjoint (G.members i) T})
      (f := fun ω => if OnlyOpen (linkPairs Γ S (eraseNone T)) e ω then 1 else 0)
      (g := fun ω => if none ∈ G.cluster (G.avoid T ω) {some e.1} then 1 else 0)
      (Set.disjoint_left.2 fun i h1 h2 => h1 h2) (fun ω ω' h => by
        have hopen : ∀ e' ∈ linkPairs Γ S (eraseNone T),
            ω (.inl s(e'.1, e'.2)) = ω' (.inl s(e'.1, e'.2)) := fun e' he' => by
          rw [mem_linkPairs] at he'
          refine h _ (not_disjoint_iff.2 ⟨some e'.2, ?_, mem_eraseNone.1 he'.1.2⟩)
          rw [members_rootedNetwork_of_adj he'.2]
          simp
        refine if_congr ?_ rfl rfl
        rw [OnlyOpen, OnlyOpen, hopen e he]
        exact and_congr_right fun _ => forall₂_congr fun e' he' => by rw [hopen e' he'])
      (fun ω ω' h => by
        have : G.avoid T ω = G.avoid T ω' := G.dependsOn_avoid T h
        simp only [this])
    rw [bernExp_ite_one, bernExp_ite_one] at hmul
    have h1 := le_bernProb_onlyOpen Γ (g := g) hr hST hP he
    have h2 : ϑ ≤ bernProb p {ω | none ∈ G.cluster (G.avoid T ω) {some e.1}} := by
      have h := hroot (eraseNone T) hφT.2 e.1
        (disjoint_left.1 hST ((mem_linkPairs Γ).1 he).1.1)
      simp only [rootedCluster, map_eraseNone_of_notMem hφT.1] at h
      exact h
    refine (mul_le_mul h1 h2 hϑ (bernProb_nonneg hp _)).trans_eq (hmul.symm.trans
      (bernExp_congr p fun ω => ?_))
    by_cases h1 : OnlyOpen (linkPairs Γ S (eraseNone T)) e ω <;> simp [h1]
  -- count the edges between `S` and the cluster of `c`
  have hcount : ∑ x ∈ S, ∑ z ∈ outer Γ S ∅ x,
      missMean Γ r g S (fun C => if z ∈ C ∧ #C < K then 1 else 0) {c} ≤
      bernExp p fun ω => φ (G.cluster (G.avoid (S.map .some) ω) {some c}) *
        #(linkPairs Γ S (eraseNone (G.cluster (G.avoid (S.map .some) ω) {some c}))) := by
    simp only [missMean_def, ← bernExp_finset_sum]
    refine bernExp_mono hp fun ω => ?_
    have hcl : rootedCluster Γ S {c} ω = G.cluster (G.avoid (S.map .some) ω) {some c} := by
      rw [rootedCluster, map_singleton]
      rfl
    rw [hcl]
    set T := G.cluster (G.avoid (S.map .some) ω) {some c}
    have hcard : (#(linkPairs Γ S (eraseNone T)) : ℝ) =
        ∑ x ∈ S, ∑ z ∈ eraseNone T, if Γ.Adj x z then 1 else 0 := by
      rw [linkPairs, card_filter, sum_product]
      push_cast
      rfl
    rw [hcard, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum, outer, sum_filter, ← univ_inter (eraseNone T), ← sum_ite_mem]
    refine sum_le_sum fun z _ => ?_
    by_cases h1 : none ∈ T
    · simp [hφ, h1]
    by_cases h2 : z ∈ eraseNone T <;> by_cases h3 : #(eraseNone T) < K <;>
      by_cases h4 : Γ.Adj x z <;> by_cases h5 : z ∈ S <;> simp [hφ, h1, h2, h3, h4, h5]
  have hρ : 0 ≤ r * (1 - r) ^ (K * K) * ϑ :=
    mul_nonneg (mul_nonneg hr.1 (pow_nonneg (sub_nonneg.2 hr.2) _)) hϑ
  calc _ ≤ r * (1 - r) ^ (K * K) * ϑ * bernExp p fun ω =>
        φ (G.cluster (G.avoid (S.map .some) ω) {some c}) *
          #(linkPairs Γ S (eraseNone (G.cluster (G.avoid (S.map .some) ω) {some c}))) :=
        mul_le_mul_of_nonneg_left hcount hρ
    _ = bernExp p fun ω => φ (G.cluster (G.avoid (S.map .some) ω) {some c}) *
          (r * (1 - r) ^ (K * K) * ϑ *
            #(linkPairs Γ S (eraseNone (G.cluster (G.avoid (S.map .some) ω) {some c})))) := by
        rw [← bernExp_const_mul]
        exact bernExp_congr p fun ω => mul_left_comm ..
    _ ≤ _ := (bernExp_mono hp hmean).trans (hfresh.symm.le.trans (bernExp_mono hp hpt))
    _ = _ := by rw [bernExp_sub, bernExp_ite_one, bernExp_ite_one]

/-- **A lower bound for the covariance** in the rooted network of a graph `Γ`, for the root and two
vertices `b` and `c`. Suppose that off every set of fewer than `K` vertices every vertex is joined
to the root with probability at least `ϑ`. Let the weights `w x` satisfy the following for every
set `S` of fewer than `K` vertices: the sum of `w` over `S` is at most `1 / (r (1 - r) ^ (K * K))`,
and for `c ∉ S` it is at most the mean number of edges between `S` and the cluster of `c` off `S`,
if this cluster misses the root and has fewer than `K` vertices. Then the covariance is at least
`r (1 - r) ^ (K * K) * ϑ` times the mean of the sum of `w` over the cluster of `b`, if this cluster
misses the root and has fewer than `K` vertices. -/
theorem le_bernCov_rootedNetwork (hr : r ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hK : 0 < K) (hϑ : 0 ≤ ϑ) (hroot : ∀ T : Finset W, #T < K → ∀ x ∉ T,
      ϑ ≤ bernProb (rootedBias W r g) {ω | none ∈ rootedCluster Γ T {x} ω}) (b c : W) {w : W → ℝ}
    (hw₁ : ∀ S : Finset W, #S < K → r * (1 - r) ^ (K * K) * ∑ x ∈ S, w x ≤ 1)
    (hwS : ∀ S : Finset W, #S < K → c ∉ S → ∑ x ∈ S, w x ≤ ∑ x ∈ S, ∑ z ∈ outer Γ S ∅ x,
      missMean Γ r g S (fun C => if z ∈ C ∧ #C < K then 1 else 0) {c}) :
    r * (1 - r) ^ (K * K) * ϑ *
        ∑ x, w x * missMean Γ r g ∅ (fun C => if x ∈ C ∧ #C < K then 1 else 0) {b} ≤
      bernCov (rootedBias W r g)
        ({ω | (rootedNetwork Γ).conn ω none (some b)}.indicator 1)
        ({ω | (rootedNetwork Γ).conn ω none (some c)}.indicator 1) := by
  classical
  set G := rootedNetwork Γ with hG
  set p := rootedBias W r g with hpdef
  have hp : IsBias p := isBias_rootedBias hr hg
  have hρ : 0 ≤ r * (1 - r) ^ (K * K) :=
    mul_nonneg hr.1 (pow_nonneg (sub_nonneg.2 hr.2) _)
  rw [G.bernCov_conn_eq_deletion]
  -- the gain for one cluster `C` of `b`
  have hgain : ∀ C : Finset (Option W), none ∉ C → #(eraseNone C) < K →
      r * (1 - r) ^ (K * K) * ϑ * ∑ x ∈ eraseNone C, w x ≤
        bernProb p {ω | none ∉ G.cluster (G.avoid C ω) {some c}} -
          bernProb p {ω | none ∉ G.cluster ω {some c}} := fun C hC hCK => by
    have hCmap := map_eraseNone_of_notMem hC
    by_cases hc : c ∈ eraseNone C
    · -- `c` is deleted, and it is joined to the root with probability at least `ϑ`
      have h1 : {ω | none ∉ G.cluster (G.avoid C ω) {some c}} = Set.univ := by
        refine Set.eq_univ_of_forall fun ω h => ?_
        have := Network.eq_of_conn_avoid (mem_eraseNone.1 hc) (Network.mem_cluster_singleton.1 h)
        simp at this
      have h2 := hroot ∅ (by simpa using hK) c (notMem_empty c)
      have h3 : {ω | none ∈ rootedCluster Γ ∅ {c} ω} = {ω | none ∉ G.cluster ω {some c}}ᶜ := by
        ext ω
        rw [Set.mem_ofPred_eq, rootedCluster, map_empty, Network.avoid_empty, map_singleton]
        exact not_not.symm
      rw [h3, bernProb_compl] at h2
      rw [h1, bernProb_univ]
      refine le_trans ?_ h2
      calc _ = ϑ * (r * (1 - r) ^ (K * K) * ∑ x ∈ eraseNone C, w x) := by ring
        _ ≤ ϑ := mul_le_of_le_one_right hϑ (hw₁ _ hCK)
    · have h := gain_ge Γ hr hg hϑ hroot hCK hc
      rw [hCmap] at h
      exact (mul_le_mul_of_nonneg_left (hwS _ hCK hc) (mul_nonneg hρ hϑ)).trans h
  have hcl : ∀ ω, rootedCluster Γ ∅ {b} ω = G.cluster ω {some b} := fun ω => by
    rw [rootedCluster, map_empty, Network.avoid_empty, map_singleton]
    rfl
  simp only [missMean_def, hcl, ← bernExp_const_mul, ← bernExp_finset_sum]
  refine bernExp_mono hp fun ω => ?_
  set C := G.cluster ω {some b}
  by_cases hC : none ∈ C
  · simp [hC]
  simp only [hC, ite_false]
  by_cases hCK : #(eraseNone C) < K
  · refine le_of_eq_of_le ?_ (hgain C hC hCK)
    refine congrArg _ ?_
    rw [← univ_inter (eraseNone C), ← sum_ite_mem]
    refine sum_congr rfl fun x _ => ?_
    simp [hCK]
  · refine le_of_eq_of_le (by simp [hCK]) (sub_nonneg.2 ?_)
    exact bernProb_mono hp fun ω' hω' h => hω' (G.cluster_mono (G.avoid_le C ω') _ h)

end Gain

end Percolation
