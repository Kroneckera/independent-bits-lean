/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import Percolation.Elimination.Resample

/-!
# Deleting a set of roots

Outline: `GUIDE.md` §7.4. Source: the deletion step of the root covariance bound with the constant
three, for a set of roots.

Let `B` be a set of roots and `a`, `c` vertices of a bond network. Read `B` as one contracted
vertex: `a` and `c` are joined through `B` when they are joined, or when both are joined to `B`.
Put `p = P(a ∼ B)`, `q = P(a ∼ c through B)`, `δ = P(c ∼ B, a ≁ B)`, and let `g` be the probability
that `a ∼ c` after the hyperedges at `B` have been deleted. Then

`(1 - p) (q - g) ≤ p δ`  (`Network.one_sub_mul_sub_le_deletion`).

*Proof.* Let `K` be the cluster of `c` in `ω - B`. A connection that is lost by the deletion uses
an open edge between `B` and `K`, and `a ∉ K`. Given `K`, the event that such an edge is open reads
only the edges between `B` and `K`, while `a ∼ B` off `K` reads only the edges off `K`; for a bond
network these events contain the lost connection, and they are independent given `K`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] [Fintype V] (G : Network V E)

/-! ### Conditioning on the cluster of `c` off `B` -/

variable [Fintype E] [DecidableEq E]

/-- Given the cluster `K` of `c` in `ω - B`, an event that reads only the hyperedges outside
`G.readSet B K` keeps its probability. -/
private theorem bernProb_notMem_cluster_and (p : E → ℝ) (B : Finset V) (a c : V)
    {S : Finset V → Set (E → Bool)} (hS : ∀ W, DependsOn (· ∈ S W) (G.readSet B W)ᶜ) :
    bernProb p {ω | a ∉ G.cluster (G.avoid B ω) {c} ∧ ω ∈ S (G.cluster (G.avoid B ω) {c})} =
      bernExp p fun ω => if a ∈ G.cluster (G.avoid B ω) {c} then 0 else
        bernProb p (S (G.cluster (G.avoid B ω) {c})) := by
  classical
  have h := G.bernExp_cluster_strong p B {c} (fun W _ => if a ∈ W then 0 else 1)
    (fun W => (S W).indicator 1) (fun _ _ _ _ => rfl) fun W => dependsOn_indicator_one (hS W)
  rw [bernProb_def]
  refine Eq.trans (bernExp_congr p fun ω => ?_) (h.trans (bernExp_congr p fun ω => ?_))
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, ite_and, ite_not, ite_mul,
      zero_mul, one_mul]
  · rw [ite_mul, zero_mul, one_mul, bernProb_def]

/-- **Independence given the cluster of `c` off `B`.** The event that `a ∼ B` off the cluster `K`
of `c` in `ω - B`, and that an edge between `B` and `K` is open, has at most the probability of
`a ∼ B` times the probability of the second event. -/
theorem bernProb_bridge_le {p : E → ℝ} (hp : IsBias p) (B : Finset V) (a c : V) :
    bernProb p {ω | a ∉ G.cluster (G.avoid B ω) {c} ∧
        a ∈ G.cluster (G.avoid (G.cluster (G.avoid B ω) {c}) ω) B ∧
        ∃ e, ω e = true ∧ ¬Disjoint (G.members e) B ∧
          ¬Disjoint (G.members e) (G.cluster (G.avoid B ω) {c})} ≤
      bernProb p {ω | a ∈ G.cluster ω B} *
        bernProb p {ω | a ∉ G.cluster (G.avoid B ω) {c} ∧
          ∃ e, ω e = true ∧ ¬Disjoint (G.members e) B ∧
            ¬Disjoint (G.members e) (G.cluster (G.avoid B ω) {c})} := by
  -- the connection `a ∼ B` off `W`, and an open edge between `B` and `W`
  let S₁ : Finset V → Set (E → Bool) := fun W => {ω | a ∈ G.cluster (G.avoid W ω) B}
  let S₂ : Finset V → Set (E → Bool) := fun W =>
    {ω | ∃ e, ω e = true ∧ ¬Disjoint (G.members e) B ∧ ¬Disjoint (G.members e) W}
  have h₁ : ∀ W, DependsOn (· ∈ S₁ W) {e | Disjoint (G.members e) W} := fun W _ _ h => by
    simp only [S₁, Set.mem_ofPred_eq, G.dependsOn_avoid W h]
  have h₂ : ∀ W, DependsOn (· ∈ S₂ W)
      {e | ¬Disjoint (G.members e) B ∧ ¬Disjoint (G.members e) W} := fun W x y h =>
    propext <| exists_congr fun e => and_congr_left fun he => by rw [h e he]
  -- both events, and their intersection, read only the complement of the read set of `W`
  have hR₁ : ∀ W, {e | Disjoint (G.members e) W} ⊆ (G.readSet B W)ᶜ := fun W e he hc =>
    (mem_readSet.1 hc).2 he
  have hR₂ : ∀ W, {e | ¬Disjoint (G.members e) B ∧ ¬Disjoint (G.members e) W} ⊆
      (G.readSet B W)ᶜ := fun W e he hc => he.1 (mem_readSet.1 hc).1
  have hinter : ∀ W, bernProb p (S₁ W ∩ S₂ W) = bernProb p (S₁ W) * bernProb p (S₂ W) := fun W =>
    (bernExp_indicator_mul_indicator p _ _).symm.trans <| bernExp_mul_of_dependsOn p
      (by exact Set.disjoint_left.2 fun _ h h' => h'.2 h) (dependsOn_indicator_one (h₁ W))
      (dependsOn_indicator_one (h₂ W))
  refine (G.bernProb_notMem_cluster_and p B a c (S := fun W => S₁ W ∩ S₂ W)
    fun W x y h => ?_).trans_le ?_
  · exact congrArg₂ And ((h₁ W).mono (hR₁ W) h) ((h₂ W).mono (hR₂ W) h)
  · refine le_of_le_of_eq (bernExp_mono hp fun ω => ?_) ((bernExp_const_mul p _ _).trans
      (congrArg _ (G.bernProb_notMem_cluster_and p B a c fun W => (h₂ W).mono (hR₂ W)).symm))
    split_ifs
    · rw [mul_zero]
    · rw [hinter]
      exact mul_le_mul_of_nonneg_right (bernProb_mono hp fun ω' h =>
        G.cluster_mono (G.avoid_le _ ω') B h) (bernProb_nonneg hp _)

/-! ### The deletion inequality -/

/-- The deletion inequality when `c` is not a root. -/
theorem one_sub_mul_sub_le_deletion_of_notMem (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    {B : Finset V} {a c : V} (hc : c ∉ B) :
    (1 - bernProb p {ω | a ∈ G.cluster ω B}) *
        (bernProb p {ω | a ∈ G.cluster ω {c} ∨ a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B} -
          bernProb p {ω | a ∈ G.cluster (G.avoid B ω) {c}}) ≤
      bernProb p {ω | a ∈ G.cluster ω B} *
        bernProb p {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} := by
  set K := fun ω => G.cluster (G.avoid B ω) {c}
  set Q := {ω | a ∈ G.cluster ω {c} ∨ a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B}
  set L := Q \ {ω | a ∈ K ω}
  set R := {ω | a ∉ K ω ∧ ∃ e, ω e = true ∧ ¬Disjoint (G.members e) B ∧
    ¬Disjoint (G.members e) (K ω)}
  set D := {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B}
  -- the lost connections
  have hQ : bernProb p Q - bernProb p {ω | a ∈ K ω} = bernProb p L := by
    have h := bernProb_inter_add_bernProb_diff p Q {ω | a ∈ K ω}
    have hsub : Q ∩ {ω | a ∈ K ω} = {ω | a ∈ K ω} := Set.inter_eq_right.2 fun ω h =>
      .inl (G.cluster_mono (G.avoid_le B ω) {c} h)
    rw [hsub] at h
    linarith
  -- a lost connection is a bridge with `a ∼ B` off `K`
  have hL : bernProb p L ≤ bernProb p {ω | a ∈ G.cluster ω B} * bernProb p R := by
    refine (bernProb_mono hp fun ω hω => ?_).trans (G.bernProb_bridge_le hp B a c)
    obtain ⟨haB, hbr⟩ := bridge_of_lost hc hω.1 hω.2
    exact ⟨hω.2, mem_cluster_avoid_of_bond hG hc haB hω.2, hbr⟩
  -- a bridge is a lost connection, or `c ∼ B ≁ a`
  have hR : bernProb p R ≤ bernProb p L + bernProb p D := by
    refine (bernProb_mono hp fun ω hω => ?_).trans (bernProb_union_le hp L D)
    have hcB := mem_cluster_of_bridge hω.2
    by_cases haB : a ∈ G.cluster ω B
    · exact .inl ⟨.inr ⟨haB, hcB⟩, hω.1⟩
    · exact .inr ⟨hcB, haB⟩
  rw [hQ]
  linarith [mul_le_mul_of_nonneg_left hR (bernProb_nonneg hp {ω | a ∈ G.cluster ω B})]

/-- The deletion inequality when `c` is a root: then it is an equality, for every `p`. -/
theorem one_sub_mul_sub_le_deletion_of_mem (p : E → ℝ) {B : Finset V}
    {a c : V} (hc : c ∈ B) :
    (1 - bernProb p {ω | a ∈ G.cluster ω B}) *
        (bernProb p {ω | a ∈ G.cluster ω {c} ∨ a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B} -
          bernProb p {ω | a ∈ G.cluster (G.avoid B ω) {c}}) ≤
      bernProb p {ω | a ∈ G.cluster ω B} *
        bernProb p {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} := by
  refine le_of_eq ?_
  by_cases haB : a ∈ B
  · -- `a` is joined to `B`, so the right-hand event is empty and both sides vanish
    have hall : {ω | a ∈ G.cluster ω B} = Set.univ :=
      Set.eq_univ_of_forall fun ω => G.subset_cluster ω B haB
    have hempty : {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun ω hω => hω.2 (G.subset_cluster ω B haB)
    rw [hall, hempty, bernProb_univ, bernProb_empty]
    ring
  · -- the cluster of `c` in `ω - B` is `{c}`, which never contains `a`
    have hK : {ω | a ∈ G.cluster (G.avoid B ω) {c}} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
      have hsub : G.cluster (G.avoid B ω) {c} ⊆ {c} :=
        G.cluster_subset (subset_refl _) fun e he heC =>
          absurd (G.avoid_eq_true.1 he).2 fun hd => heC (hd.mono_right (singleton_subset_iff.2 hc))
      have hac : a = c := mem_singleton.1 (hsub hω)
      exact haB (by rw [hac]; exact hc)
    -- `a` is joined to `c` through `B` exactly when `a` is joined to `B`
    have hQ : {ω | a ∈ G.cluster ω {c} ∨ a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B} =
        {ω | a ∈ G.cluster ω B} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun h => h.elim (fun h' => G.cluster_mono_right ω (singleton_subset_iff.2 hc) h')
        And.left, fun h => Or.inr ⟨h, G.subset_cluster ω B hc⟩⟩
    have hD : {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} = {ω | a ∈ G.cluster ω B}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      exact ⟨fun h => h.2, fun h => ⟨G.subset_cluster ω B hc, h⟩⟩
    rw [hK, hQ, hD, bernProb_empty, bernProb_compl]
    ring

/-- **Deleting a set of roots** in a bond network. Let `p = P(a ∼ B)`, let `q` be the probability
that `a` and `c` are joined through `B` (joined, or both joined to `B`), let `g = P(a ∼ c)` after
the hyperedges at `B` have been deleted, and let `δ = P(c ∼ B, a ≁ B)`. Then
`(1 - p) (q - g) ≤ p δ`. -/
theorem one_sub_mul_sub_le_deletion (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (B : Finset V)
    (a c : V) :
    (1 - bernProb p {ω | a ∈ G.cluster ω B}) *
        (bernProb p {ω | a ∈ G.cluster ω {c} ∨ a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B} -
          bernProb p {ω | a ∈ G.cluster (G.avoid B ω) {c}}) ≤
      bernProb p {ω | a ∈ G.cluster ω B} *
        bernProb p {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} := by
  by_cases hc : c ∈ B
  · exact G.one_sub_mul_sub_le_deletion_of_mem p hc
  · exact G.one_sub_mul_sub_le_deletion_of_notMem hG hp hc

end Percolation.Network
