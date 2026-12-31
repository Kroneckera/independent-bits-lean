/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ZeroCovariance
public import Percolation.Elimination.Resample
public import Percolation.FourPoint.OuterClusters
public import Percolation.Network.ExplorationTree

/-!
# The shared segment

Outline: `GUIDE.md` §9.5. Sources: the shared-segment crossing payment and the shared-segment
covariance lower bound.

Let `S` be the event that `a ∼ b` and `c ∼ d`, that `a` and `b` are not joined after the deletion
of `c`, and that `c` and `d` are not joined after the deletion of `a`: every open path from `a` to
`b` passes through `c`, and every open path from `c` to `d` passes through `a`.

* `Network.IsBond.sharedSegment_crossing`: `P(S) P(a ≁ c) ≤ P(a ∼ c) P(ad | bc)`. This is the
  oriented deletion inequality for the terminals `a, c, d, b`: `S` lies in its oriented deletion
  event (`Network.IsBond.sharedSegment_subset`).
* `Network.IsBond.sharedSegment_cov`: `P(S) P(a ≁ c) ≤ v`. Explore the cluster `W` of `d` after
  the deletion of `a`. Given `W`, if `b, c ∉ W`, then `a ∼ b` is the connection of `a` and `b` off
  `W`, `c ∼ d` is the attachment of `W` to `a` together with the connection of `a` and `c` off `W`,
  and the covariance given `W` is at least `P(S | W) (1 - P(a ∼ c))`
  (`Network.IsBond.sharedSegment_leaf`). Otherwise `S` fails given `W`. Harris' inequality along
  the exploration (`BernoulliCube.IsDecisionTree.bernExp_bernCov_le`) sums the leaves.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] {G : Network V E}

/-! ### Clusters on the shared segment -/

section Cluster

variable [Fintype V]

/-- On the shared segment, neither `b` nor `c` lies in the cluster of `d` after the deletion of
`a`. -/
theorem IsBond.not_mem_cluster_of_sharedSegment (hG : G.IsBond) {a b c d : V} (hac : a ≠ c)
    {ω : E → Bool} (hab : G.conn ω a b) (hc : ¬G.conn (G.avoid {c} ω) a b)
    (ha : ¬G.conn (G.avoid {a} ω) c d) :
    b ∉ G.cluster (G.avoid {a} ω) {d} ∧ c ∉ G.cluster (G.avoid {a} ω) {d} := by
  refine ⟨fun hb => ?_, fun hcW => ?_⟩
  · obtain ⟨u, hu, hdb⟩ := mem_cluster.1 hb
    rw [Finset.mem_singleton.1 hu] at hdb
    have hcb : G.conn (G.avoid {a} ω) c b :=
      hG.conn_avoid_of_not_conn_avoid hac ((G.conn ω).symm' hab)
        (fun h => hc ((G.conn (G.avoid {c} ω)).symm' h))
        (fun h => hc ((G.conn (G.avoid {c} ω)).symm' h))
    exact ha ((G.conn (G.avoid {a} ω)).trans' hcb ((G.conn (G.avoid {a} ω)).symm' hdb))
  · obtain ⟨u, hu, hdc⟩ := mem_cluster.1 hcW
    rw [Finset.mem_singleton.1 hu] at hdc
    exact ha ((G.conn (G.avoid {a} ω)).symm' hdc)

/-- **A good leaf.** Let `W` be the cluster of `d` after the deletion of `a ≠ d`, and let
`b, c ∉ W`. Then `a ∼ b` is the connection of `a` and `b` off `W`, `c ∼ d` holds exactly when an
open edge joins `a` to `W` and `a ∼ c` off `W`, and `a ∼ b` after the deletion of `c` is the
connection of `a` and `b` off `insert c W`. -/
theorem IsBond.conn_iff_of_good_leaf (hG : G.IsBond) {a b c d : V} (had : a ≠ d)
    {ω : E → Bool} (hb : b ∉ G.cluster (G.avoid {a} ω) {d})
    (hc : c ∉ G.cluster (G.avoid {a} ω) {d}) :
    (G.conn ω a b ↔ G.conn (G.avoid (G.cluster (G.avoid {a} ω) {d}) ω) a b) ∧
      (G.conn ω c d ↔ (∃ e, ω e = true ∧ a ∈ G.members e ∧
          ¬Disjoint (G.members e) (G.cluster (G.avoid {a} ω) {d})) ∧
        G.conn (G.avoid (G.cluster (G.avoid {a} ω) {d}) ω) a c) ∧
      (G.conn (G.avoid {c} ω) a b ↔
        G.conn (G.avoid (insert c (G.cluster (G.avoid {a} ω) {d})) ω) a b) := by
  set W := G.cluster (G.avoid {a} ω) {d}
  have haW : a ∉ W := fun h =>
    had (Finset.mem_singleton.1 (mem_of_mem_cluster_avoid (Finset.mem_singleton_self a) h))
  have hW : ∀ e, ω e = true → ¬Disjoint (G.members e) W → G.members e ⊆ insert a W :=
    fun e he hd => hG.members_subset_insert_cluster_avoid haW he hd
  have hjoin : ∀ (e : E) (x y : V), ω e = true → x ∈ G.members e → y ∈ G.members e →
      G.conn ω x y := fun e x y he hx hy =>
    G.conn_iff_reflTransGen.2 (Relation.ReflTransGen.single (G.joins_iff.2 ⟨e, he, hx, hy⟩))
  have hWconn : ∀ x ∈ W, G.conn (G.avoid {a} ω) d x := fun x hx => by
    obtain ⟨u, hu, h⟩ := mem_cluster.1 hx
    rw [Finset.mem_singleton.1 hu] at h
    exact h
  have hW_mem : ∀ x, G.conn (G.avoid {a} ω) d x → x ∈ W := fun x h =>
    mem_cluster.2 ⟨d, Finset.mem_singleton_self d, h⟩
  -- An open edge joining `a` to `W` joins `a` to `d`.
  have hexit : ∀ e, ω e = true → a ∈ G.members e → ¬Disjoint (G.members e) W →
      G.conn ω a d := fun e he hae hWe => by
    obtain ⟨w, hwe, hwW⟩ := Finset.not_disjoint_iff.1 hWe
    exact (G.conn ω).trans' (hjoin e a w he hae hwe)
      ((G.conn ω).symm' (G.conn_mono (G.avoid_le {a} ω) (hWconn w hwW)))
  refine ⟨?_, ?_, ?_⟩
  · exact (G.conn_avoid_iff_of_boundary hW haW hb).symm
  · constructor
    · intro hcd
      have hnc : ¬G.conn (G.avoid {a} ω) d c := fun h => hc (hW_mem c h)
      obtain ⟨e, he, hae, hWe⟩ := G.exists_exit_of_not_conn_avoid ((G.conn ω).symm' hcd) hnc
      have hacω : G.conn ω a c := (G.conn ω).trans' (hexit e he hae hWe) ((G.conn ω).symm' hcd)
      exact ⟨⟨e, he, hae, hWe⟩, (G.conn_avoid_iff_of_boundary hW haW hc).2 hacω⟩
    · rintro ⟨⟨e, he, hae, hWe⟩, hac'⟩
      have haω : G.conn ω a c := (G.conn_avoid_iff_of_boundary hW haW hc).1 hac'
      exact (G.conn ω).trans' ((G.conn ω).symm' haω) (hexit e he hae hWe)
  · have hW' : ∀ e, G.avoid {c} ω e = true → ¬Disjoint (G.members e) W →
        G.members e ⊆ insert a W := fun e he hd => hW e ((G.avoid_eq_true.1 he).1) hd
    have hav : G.avoid (insert c W) ω = G.avoid W (G.avoid {c} ω) := by
      rw [avoid_avoid_eq_union, Finset.insert_eq, Finset.union_comm]
    rw [hav]
    exact (G.conn_avoid_iff_of_boundary hW' haW hb).symm

section Leaf

variable [Fintype E] [DecidableEq E]

/-- The indicator of a conjunction is the product of the indicators. -/
private theorem ite_and_eq_mul {A B : Prop} [Decidable A] [Decidable B] :
    (if A ∧ B then (1 : ℝ) else 0) = (if A then 1 else 0) * (if B then 1 else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

/-- The shared-segment indicator is `j (f - f')`: `f ∧ ¬f'` forces `t`. -/
private theorem ite_shared_eq {A A' B T : Prop} [Decidable A] [Decidable A'] [Decidable B]
    [Decidable T] (hA : A' → A) (hT : A → ¬A' → T) :
    (if A ∧ (B ∧ T) ∧ ¬A' then (1 : ℝ) else 0) =
      (if B then 1 else 0) * ((if A then 1 else 0) - if A' then 1 else 0) := by
  by_cases h1 : A <;> by_cases h2 : A' <;> by_cases h3 : B <;> by_cases h4 : T <;> simp_all

/-- The difference `f - f'` is unchanged by multiplication with `t`. -/
private theorem ite_sub_mul_eq {A A' T : Prop} [Decidable A] [Decidable A'] [Decidable T]
    (hA : A' → A) (hT : A → ¬A' → T) :
    ((if A then (1 : ℝ) else 0) - if A' then 1 else 0) * (if T then 1 else 0) =
      (if A then 1 else 0) - if A' then 1 else 0 := by
  by_cases h1 : A <;> by_cases h2 : A' <;> by_cases h4 : T <;> simp_all

/-- **One leaf of the exploration of the cluster of `d` after the deletion of `a`.** Given the
explored hyperedges, the covariance of `a ∼ b` and `c ∼ d` is at least `1 - P(a ∼ c)` times the
probability of the shared segment. -/
theorem IsBond.sharedSegment_leaf (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) {a b c d : V}
    (hac : a ≠ c) (had : a ≠ d) (x : E → Bool) :
    (1 - bernProb p {ω | G.conn ω a c}) *
        condOn p (G.avoidExploredEdges {a} {d} x)
          ({ω | G.conn ω a b ∧ G.conn ω c d ∧ ¬G.conn (G.avoid {c} ω) a b ∧
            ¬G.conn (G.avoid {a} ω) c d}.indicator 1) x ≤
      bernCov p
        (fun y => {ω | G.conn ω a b}.indicator 1
          ((G.avoidExploredEdges {a} {d} x).piecewise x y))
        (fun y => {ω | G.conn ω c d}.indicator 1
          ((G.avoidExploredEdges {a} {d} x).piecewise x y)) := by
  classical
  set S : Set (E → Bool) := {ω | G.conn ω a b ∧ G.conn ω c d ∧ ¬G.conn (G.avoid {c} ω) a b ∧
    ¬G.conn (G.avoid {a} ω) c d} with hSdef
  obtain ⟨W, hW⟩ : ∃ W, G.cluster (G.avoid {a} x) {d} = W := ⟨_, rfl⟩
  have hF1 : ∀ y, G.cluster (G.avoid {a} ((G.avoidExploredEdges {a} {d} x).piecewise x y)) {d}
      = W := fun y => (cluster_avoid_piecewise_avoidExploredEdges (G := G) {a} {d} x y).trans hW
  have hpw : ∀ y e, (Disjoint (G.members e) W ∨ a ∈ G.members e) →
      (G.avoidExploredEdges {a} {d} x).piecewise x y e = y e := by
    intro y e h
    apply Finset.piecewise_eq_of_notMem
    rw [mem_avoidExploredEdges, hW]
    rintro ⟨hda, hne⟩
    rcases h with h | h
    · exact hne h
    · exact Finset.disjoint_left.1 hda h (Finset.mem_singleton_self a)
  have hav : ∀ (S : Finset V) (y : E → Bool), W ⊆ S →
      G.avoid S ((G.avoidExploredEdges {a} {d} x).piecewise x y) = G.avoid S y := by
    intro S y hS
    funext e
    simp only [avoid_apply]
    by_cases hd : Disjoint (G.members e) S
    · rw [hpw y e (Or.inl (Disjoint.mono_right hS hd))]
    · simp [hd]
  have hjy : ∀ y, (∃ e, (G.avoidExploredEdges {a} {d} x).piecewise x y e = true ∧
      a ∈ G.members e ∧ ¬Disjoint (G.members e) W) ↔
      ∃ e, y e = true ∧ a ∈ G.members e ∧ ¬Disjoint (G.members e) W := by
    intro y
    refine exists_congr fun e => ?_
    by_cases h : a ∈ G.members e
    · rw [hpw y e (Or.inr h)]
    · simp [h]
  have hcd_avoid : ∀ y, c ∉ W →
      ¬G.conn (G.avoid {a} ((G.avoidExploredEdges {a} {d} x).piecewise x y)) c d := by
    intro y hc h
    apply hc
    rw [← hF1 y]
    exact G.mem_cluster.2 ⟨d, Finset.mem_singleton_self d, (G.conn _).symm' h⟩
  by_cases hbc : b ∈ W ∨ c ∈ W
  · have hzero : ∀ y, S.indicator (1 : (E → Bool) → ℝ)
        ((G.avoidExploredEdges {a} {d} x).piecewise x y) = 0 := by
      intro y
      refine Set.indicator_of_notMem (fun hS => ?_) _
      simp only [hSdef, Set.mem_ofPred_eq] at hS
      obtain ⟨h1, h2, h3, h4⟩ := hS
      have h := hG.not_mem_cluster_of_sharedSegment hac h1 h3 h4
      rw [hF1 y] at h
      rcases hbc with hb | hc
      · exact h.1 hb
      · exact h.2 hc
    have hpm : Monotone (fun y : E → Bool => (G.avoidExploredEdges {a} {d} x).piecewise x y) :=
      fun y y' h => Finset.piecewise_le_piecewise _ le_rfl h
    simp only [condOn_apply, hzero, bernExp_const, mul_zero]
    exact bernCov_nonneg hp ((G.isUpperSet_setOf_conn a b).monotone_indicator_one.comp hpm)
      ((G.isUpperSet_setOf_conn c d).monotone_indicator_one.comp hpm)
  · rw [not_or] at hbc
    obtain ⟨hb, hc⟩ := hbc
    -- The four functions of the explored configuration `y` that the leaf is written in.
    set P : (E → Bool) → ℝ := fun y => {ω : E → Bool | G.conn ω a b}.indicator 1 (G.avoid W y)
      with hP
    set Q : (E → Bool) → ℝ :=
      fun y => {ω : E → Bool | G.conn ω a b}.indicator 1 (G.avoid (insert c W) y) with hQ
    set R : (E → Bool) → ℝ := fun y => {ω : E → Bool | G.conn ω a c}.indicator 1 (G.avoid W y)
      with hR
    set J : (E → Bool) → ℝ :=
      {ω : E → Bool | ∃ e, ω e = true ∧ a ∈ G.members e ∧ ¬Disjoint (G.members e) W}.indicator 1
      with hJ
    have hgood : ∀ y, (G.conn ((G.avoidExploredEdges {a} {d} x).piecewise x y) a b ↔
          G.conn (G.avoid W y) a b) ∧
        (G.conn ((G.avoidExploredEdges {a} {d} x).piecewise x y) c d ↔
          (∃ e, y e = true ∧ a ∈ G.members e ∧ ¬Disjoint (G.members e) W) ∧
            G.conn (G.avoid W y) a c) ∧
        (G.conn (G.avoid {c} ((G.avoidExploredEdges {a} {d} x).piecewise x y)) a b ↔
          G.conn (G.avoid (insert c W) y) a b) := by
      intro y
      have h := hG.conn_iff_of_good_leaf had (ω := (G.avoidExploredEdges {a} {d} x).piecewise x y)
        (by rw [hF1 y]; exact hb) (by rw [hF1 y]; exact hc)
      rw [hF1 y, hav W y (Finset.Subset.refl W), hav (insert c W) y (Finset.subset_insert c W),
        hjy y] at h
      exact h
    have hcW : ∀ ω : E → Bool, G.avoid {c} (G.avoid W ω) = G.avoid (insert c W) ω := by
      intro ω
      rw [avoid_avoid_eq_union (G := G), Finset.insert_eq]
    have hA' : ∀ y, G.conn (G.avoid (insert c W) y) a b → G.conn (G.avoid W y) a b :=
      fun y h => G.conn_mono (G.avoid_anti (Finset.subset_insert c W) y) h
    have hT' : ∀ y, G.conn (G.avoid W y) a b → ¬G.conn (G.avoid (insert c W) y) a b →
        G.conn (G.avoid W y) a c := fun y h1 h2 =>
      conn_of_not_conn_avoid (G := G) h1 (by rw [hcW]; exact h2)
    have hA : ∀ y, {ω : E → Bool | G.conn ω a b}.indicator (1 : (E → Bool) → ℝ)
        ((G.avoidExploredEdges {a} {d} x).piecewise x y) = P y := by
      intro y
      simp only [hP, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, (hgood y).1]
    have hB : ∀ y, {ω : E → Bool | G.conn ω c d}.indicator (1 : (E → Bool) → ℝ)
        ((G.avoidExploredEdges {a} {d} x).piecewise x y) = J y * R y := by
      intro y
      simp only [hJ, hR, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, (hgood y).2.1]
      exact ite_and_eq_mul
    have hS : ∀ y, S.indicator (1 : (E → Bool) → ℝ)
        ((G.avoidExploredEdges {a} {d} x).piecewise x y) = J y * (P y - Q y) := by
      intro y
      have hiff : (G.conn ((G.avoidExploredEdges {a} {d} x).piecewise x y) a b ∧
          G.conn ((G.avoidExploredEdges {a} {d} x).piecewise x y) c d ∧
          ¬G.conn (G.avoid {c} ((G.avoidExploredEdges {a} {d} x).piecewise x y)) a b ∧
          ¬G.conn (G.avoid {a} ((G.avoidExploredEdges {a} {d} x).piecewise x y)) c d) ↔
          (G.conn (G.avoid W y) a b ∧
            ((∃ e, y e = true ∧ a ∈ G.members e ∧ ¬Disjoint (G.members e) W) ∧
              G.conn (G.avoid W y) a c) ∧ ¬G.conn (G.avoid (insert c W) y) a b) := by
        simp only [(hgood y).1, (hgood y).2.1, (hgood y).2.2, hcd_avoid y hc, not_false_eq_true,
          and_true]
      simp only [hSdef, hJ, hP, hQ, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hiff]
      exact ite_shared_eq (hA' y) (hT' y)
    have hss : Disjoint {e : E | a ∈ G.members e ∧ ¬Disjoint (G.members e) W}
        {e : E | Disjoint (G.members e) W} :=
      Set.disjoint_left.2 fun e h1 h2 => h1.2 h2
    have hj : DependsOn J {e : E | a ∈ G.members e ∧ ¬Disjoint (G.members e) W} := by
      intro x y hxy
      have hiff' : (∃ e, x e = true ∧ a ∈ G.members e ∧ ¬Disjoint (G.members e) W) ↔
          ∃ e, y e = true ∧ a ∈ G.members e ∧ ¬Disjoint (G.members e) W :=
        exists_congr fun e => by
          by_cases h : a ∈ G.members e ∧ ¬Disjoint (G.members e) W
          · rw [hxy e h]
          · exact ⟨fun hx => absurd hx.2 h, fun hy => absurd hy.2 h⟩
      simp only [hJ, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hiff']
    have hf : DependsOn P {e : E | Disjoint (G.members e) W} :=
      fun x y hxy => by
        simp only [hP]
        rw [G.dependsOn_avoid W hxy]
    have hf' : DependsOn Q {e : E | Disjoint (G.members e) W} :=
      DependsOn.mono (s := {e : E | Disjoint (G.members e) (insert c W)})
        (fun e he => Disjoint.mono_right (Finset.subset_insert c W) he) fun x y hxy => by
          simp only [hQ]
          rw [G.dependsOn_avoid (insert c W) hxy]
    have ht : DependsOn R {e : E | Disjoint (G.members e) W} :=
      fun x y hxy => by
        simp only [hR]
        rw [G.dependsOn_avoid W hxy]
    have hj0 : ∀ y : E → Bool, 0 ≤ J y := fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y
    have hf'm : Monotone Q :=
      (G.isUpperSet_setOf_conn a b).monotone_indicator_one.comp (G.avoid_mono (insert c W))
    have htm : Monotone R :=
      (G.isUpperSet_setOf_conn a c).monotone_indicator_one.comp (G.avoid_mono W)
    have hft : ∀ y, (P y - Q y) * R y = P y - Q y := by
      intro y
      simp only [hP, hQ, hR, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      exact ite_sub_mul_eq (hA' y) (hT' y)
    have hff : ∀ y, 0 ≤ P y - Q y := fun y =>
      sub_nonneg.2 ((G.isUpperSet_setOf_conn a b).monotone_indicator_one
        (G.avoid_anti (Finset.subset_insert c W) y))
    have hmain := bernExp_mul_sub_mul_le_bernCov hp hss hj hf hf' ht hj0 hf'm htm hft
    have hT_le : bernExp p R ≤ bernProb p {ω : E → Bool | G.conn ω a c} :=
      bernExp_mono hp fun y => (G.isUpperSet_setOf_conn a c).monotone_indicator_one (G.avoid_le W y)
    have hE : 0 ≤ bernExp p (fun y => J y * (P y - Q y)) :=
      bernExp_nonneg hp fun y => mul_nonneg (hj0 y) (hff y)
    rw [condOn_apply, congrArg (bernExp p) (funext hS), congrArg₂ (bernCov p) (funext hA)
      (funext hB)]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hE)
      ((le_of_eq (mul_comm _ _)).trans hmain)

end Leaf

end Cluster

section Finite

variable [Finite V]

/-- The shared-segment event lies in the oriented deletion event of the terminals `a, c, d, b`. -/
theorem IsBond.sharedSegment_subset (hG : G.IsBond) {a b c d : V} (hac : a ≠ c) :
    {ω | G.conn ω a b ∧ G.conn ω c d ∧ ¬G.conn (G.avoid {c} ω) a b ∧
        ¬G.conn (G.avoid {a} ω) c d} ⊆
      {ω | G.conn ω d b ∧ ¬G.conn (G.avoid {a} ω) d b ∧ ¬G.conn (G.avoid {c} ω) d b} ∩
        {ω | G.conn (G.avoid {c} ω) d a} := by
  rintro ω ⟨h1, h2, h3, h4⟩
  have hi : G.conn (G.avoid {a} ω) c b :=
    hG.conn_avoid_of_not_conn_avoid hac ((G.conn ω).symm' h1)
      (fun h => h3 ((G.conn (G.avoid {c} ω)).symm' h))
      (fun h => h3 ((G.conn (G.avoid {c} ω)).symm' h))
  have hii : G.conn (G.avoid {c} ω) a d :=
    hG.conn_avoid_of_not_conn_avoid (Ne.symm hac) ((G.conn ω).symm' h2)
      (fun h => h4 ((G.conn (G.avoid {a} ω)).symm' h))
      (fun h => h4 ((G.conn (G.avoid {a} ω)).symm' h))
  have hda : G.conn ω d a := (G.conn ω).symm' (G.conn_mono (G.avoid_le {c} ω) hii)
  refine ⟨⟨(G.conn ω).trans' hda h1, fun h => h4 ?_, fun h => h3 ?_⟩,
    (G.conn (G.avoid {c} ω)).symm' hii⟩
  · exact (G.conn (G.avoid {a} ω)).trans' hi ((G.conn (G.avoid {a} ω)).symm' h)
  · exact (G.conn (G.avoid {c} ω)).trans' hii h

variable [Fintype E] [DecidableEq E]

/-! ### The crossing payment -/

/-- **Shared segment, crossing payment**: in bond percolation,
`P(S) P(a ≁ c) ≤ P(a ∼ c) P(ad | bc)`. -/
theorem IsBond.sharedSegment_crossing (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (a b c d : V) :
    bernProb p {ω | G.conn ω a b ∧ G.conn ω c d ∧ ¬G.conn (G.avoid {c} ω) a b ∧
        ¬G.conn (G.avoid {a} ω) c d} * bernProb p {ω | ¬G.conn ω a c} ≤
      bernProb p {ω | G.conn ω a c} *
        bernProb p {ω | G.conn ω a d ∧ G.conn ω b c ∧ ¬G.conn ω a b} := by
  rcases eq_or_ne a c with rfl | hac
  · rw [G.setOf_not_conn_self, bernProb_empty, mul_zero]
    exact mul_nonneg (bernProb_nonneg hp _) (bernProb_nonneg hp _)
  · have hdo := hG.orientedDeletion_left hp a c d b
    have hset : {ω : E → Bool | G.conn ω a d ∧ G.conn ω c b ∧ ¬G.conn ω a c} =
        {ω : E → Bool | G.conn ω a d ∧ G.conn ω b c ∧ ¬G.conn ω a b} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;>
        exact ⟨h1, (G.conn ω).symm' h2, fun h => h3 ((G.conn ω).trans' h ((G.conn ω).symm' h2))⟩
    have hS := bernProb_mono hp (hG.sharedSegment_subset (b := b) (d := d) hac)
    have hnn := bernProb_nonneg hp {ω : E → Bool | ¬G.conn ω a c}
    refine le_trans (mul_le_mul_of_nonneg_right hS hnn)
      (le_trans (le_of_eq (mul_comm _ _)) (le_trans hdo (le_of_eq ?_)))
    rw [hset]

/-! ### The covariance -/

/-- The covariance bound when `a` differs from `c` and from `d`. -/
theorem IsBond.sharedSegment_cov_of_ne (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) {a b c d : V}
    (hac : a ≠ c) (had : a ≠ d) :
    bernProb p {ω | G.conn ω a b ∧ G.conn ω c d ∧ ¬G.conn (G.avoid {c} ω) a b ∧
        ¬G.conn (G.avoid {a} ω) c d} * bernProb p {ω | ¬G.conn ω a c} ≤
      bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  set S : Set (E → Bool) := {ω | G.conn ω a b ∧ G.conn ω c d ∧ ¬G.conn (G.avoid {c} ω) a b ∧
    ¬G.conn (G.avoid {a} ω) c d} with hSdef
  have h := (isDecisionTree_avoidExploredEdges G {a} {d}).bernExp_bernCov_le hp
    (f := {ω : E → Bool | G.conn ω a b}.indicator (1 : (E → Bool) → ℝ))
    (g := {ω : E → Bool | G.conn ω c d}.indicator (1 : (E → Bool) → ℝ))
    (G.isUpperSet_setOf_conn a b).monotone_indicator_one
    (G.isUpperSet_setOf_conn c d).monotone_indicator_one
  have htow : bernProb p S = bernExp p (fun x => condOn p (G.avoidExploredEdges {a} {d} x)
      (S.indicator (1 : (E → Bool) → ℝ)) x) :=
    bernExp_stoppingSet p (G.isStoppingSet_avoidExploredEdges {a} {d})
      (fun _ => S.indicator (1 : (E → Bool) → ℝ))
  have hcompl : bernProb p {ω : E → Bool | ¬G.conn ω a c} =
      1 - bernProb p {ω : E → Bool | G.conn ω a c} :=
    bernProb_compl p {ω : E → Bool | G.conn ω a c}
  rw [hcompl, mul_comm, htow, ← bernExp_const_mul]
  exact le_trans (bernExp_mono hp fun x => hG.sharedSegment_leaf hp hac had x) h

/-- **Shared segment, covariance**: in bond percolation, `P(S) P(a ≁ c) ≤ v`. -/
theorem IsBond.sharedSegment_cov (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (a b c d : V) :
    bernProb p {ω | G.conn ω a b ∧ G.conn ω c d ∧ ¬G.conn (G.avoid {c} ω) a b ∧
        ¬G.conn (G.avoid {a} ω) c d} * bernProb p {ω | ¬G.conn ω a c} ≤
      bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) := by
  rcases eq_or_ne a c with rfl | hac
  · rw [G.setOf_not_conn_self, bernProb_empty, mul_zero]
    exact bernCov_nonneg hp (G.isUpperSet_setOf_conn _ _).monotone_indicator_one
      (G.isUpperSet_setOf_conn _ _).monotone_indicator_one
  rcases eq_or_ne a d with had | had
  · rcases eq_or_ne c b with hcb | hcb
    · subst hcb
      subst had
      have hS : {ω : E → Bool | G.conn ω a c ∧ G.conn ω c a ∧ ¬G.conn (G.avoid {c} ω) a c ∧
          ¬G.conn (G.avoid {a} ω) c a} = {ω : E → Bool | G.conn ω a c} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        refine ⟨fun h => h.1, fun h => ⟨h, (G.conn ω).symm' h, fun h' => ?_, fun h' => ?_⟩⟩
        · exact hac (conn_avoid_singleton_left.1 ((G.conn (G.avoid {c} ω)).symm' h')).symm
        · exact hac (conn_avoid_singleton_left.1 ((G.conn (G.avoid {a} ω)).symm' h'))
      have hT : {ω : E → Bool | G.conn ω c a} = {ω : E → Bool | G.conn ω a c} :=
        Set.ext fun ω => ⟨fun h => (G.conn ω).symm' h, fun h => (G.conn ω).symm' h⟩
      have hii : (fun x => ({ω : E → Bool | G.conn ω a c}.indicator (1 : (E → Bool) → ℝ) x) *
          {ω : E → Bool | G.conn ω a c}.indicator (1 : (E → Bool) → ℝ) x) =
          {ω : E → Bool | G.conn ω a c}.indicator (1 : (E → Bool) → ℝ) :=
        funext fun x => by by_cases h : G.conn x a c <;> simp [h]
      have hcovT : bernCov p ({ω : E → Bool | G.conn ω a c}.indicator (1 : (E → Bool) → ℝ))
          ({ω : E → Bool | G.conn ω a c}.indicator (1 : (E → Bool) → ℝ)) =
          bernProb p {ω : E → Bool | G.conn ω a c} - bernProb p {ω : E → Bool | G.conn ω a c} *
            bernProb p {ω : E → Bool | G.conn ω a c} := by
        unfold bernCov bernProb
        rw [hii]
      have hc : bernProb p {ω : E → Bool | ¬G.conn ω a c} =
          1 - bernProb p {ω : E → Bool | G.conn ω a c} :=
      bernProb_compl p {ω : E → Bool | G.conn ω a c}
      rw [hS, hc, hT, hcovT]
      exact le_of_eq (by ring)
    · subst had
      have e1 : {ω : E → Bool | G.conn ω a b ∧ G.conn ω c a ∧ ¬G.conn (G.avoid {c} ω) a b ∧
          ¬G.conn (G.avoid {a} ω) c a} = {ω : E → Bool | G.conn ω c a ∧ G.conn ω a b ∧
          ¬G.conn (G.avoid {a} ω) c a ∧ ¬G.conn (G.avoid {c} ω) a b} :=
        Set.ext fun ω => ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h4, h3⟩,
          fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h4, h3⟩⟩
      have e2 : {ω : E → Bool | ¬G.conn ω a c} = {ω : E → Bool | ¬G.conn ω c a} :=
        Set.ext fun ω => not_congr ⟨fun h => (G.conn ω).symm' h, fun h => (G.conn ω).symm' h⟩
      rw [e1, e2, bernCov_comm]
      exact hG.sharedSegment_cov_of_ne hp (Ne.symm hac) hcb
  · exact hG.sharedSegment_cov_of_ne hp hac had

end Finite

end Percolation.Network
