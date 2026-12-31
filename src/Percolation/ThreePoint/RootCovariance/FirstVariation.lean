/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Tactic.LinearCombination
public import Percolation.ThreePoint.RootCovariance.VertexDeletion

/-!
# The first variation at a set of roots

Outline: `GUIDE.md` §7.4. Source: the first variation of the root covariance bound with the
constant three, proved here directly with three resampled copies, without the rare leaf and its
derivative.

Let `B` be a set of roots and `a`, `c` vertices of a bond network. Put `u = P(a ≁ B)`,
`m = P(a ∼ c, a ≁ B)`, `δ = P(c ∼ B, a ≁ B)` and `s = P(a ∼ B, c ∼ B)`. Then

`u² s ≤ u (2 - u) m + (1 - u²) δ`  (`Network.sq_mul_le_firstVariation`).

*Proof.* Let `X`, `Y` be independent. Let `W₃` be `X` with the hyperedges at `C_B(X)` taken from
`Y`, `W₁` the same off the cluster `C_c(X)`, and `W₂` the same off `C_a(X)`. If `a`, `B`, `c` are
separated in `X` and `B ∼ a` or `B ∼ c` in `W₃`, then `B ∼ a` in `W₁` or `B ∼ c` in `W₂`
(first entry, for a bond network). The resampling of a cluster (`Network.bernExp_resample`)
computes or bounds the three probabilities, and the inequality follows by algebra.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### Resampling off a cluster -/

variable {G} in
/-- If `B ≁ S` in `X`, the cluster of `U` in `X` survives in the configuration resampled off
`C_S(X)`, after the deletion of `C_S(X)`, when it misses `C_B(X)` and `C_S(X)`. -/
theorem cluster_subset_cluster_avoid_resample {S B U : Finset V} {X Y : E → Bool}
    (hB : Disjoint B (G.cluster X S)) (hUB : Disjoint (G.cluster X U) (G.cluster X B))
    (hUS : Disjoint (G.cluster X U) (G.cluster X S)) :
    G.cluster X U ⊆ G.cluster (G.avoid (G.cluster X S) (G.resample (G.cluster X S) B X Y)) U := by
  rw [← cluster_avoid_eq_of_disjoint (disjoint_union_right.2 ⟨hUB, hUS⟩)]
  refine G.cluster_mono (fun f => Bool.le_iff_imp.2 fun hf => ?_) U
  obtain ⟨hXf, hfd⟩ := G.avoid_eq_true.1 hf
  have hfS : Disjoint (G.members f) (G.cluster X S) := hfd.mono_right subset_union_right
  refine G.avoid_eq_true.2 ⟨?_, hfS⟩
  rw [resample_cluster_apply hB hfS, resample_empty_apply_of_disjoint
    (hfd.mono_right subset_union_left)]
  exact hXf

/-! ### First entry into two separated clusters -/

variable {G} in
/-- Off the cluster `C_S(X)`, the configuration resampled off `C_S(X)` lies above the
configuration `W₃` off any set of clusters `K` containing `C_S(X)`, when `B ≁ S` in `X`. -/
private theorem avoid_resample_le {S K B : Finset V} {X Y : E → Bool}
    (hBS : Disjoint B (G.cluster X S)) (hK : G.cluster X S ⊆ K) :
    G.avoid K (G.resample ∅ B X Y) ≤ G.avoid (G.cluster X S) (G.resample (G.cluster X S) B X Y) :=
  fun f => Bool.le_iff_imp.2 fun hf => by
    obtain ⟨hWf, hfd⟩ := G.avoid_eq_true.1 hf
    have hfS : Disjoint (G.members f) (G.cluster X S) := hfd.mono_right hK
    exact G.avoid_eq_true.2 ⟨(resample_cluster_apply hBS hfS).trans hWf, hfS⟩
variable {G} in
/-- **First entry.** Let `a`, `B`, `c` be separated in `X`, and let `B` be joined to `a` or to `c`
after the hyperedges at `C_B(X)` have been resampled. Then `B ∼ a` after the resampling off
`C_c(X)`, or `B ∼ c` after the resampling off `C_a(X)`. -/
theorem mem_or_mem_of_separated (hG : G.IsBond) {B : Finset V} {a c : V} {X Y : E → Bool}
    (haB : a ∉ G.cluster X B) (hcB : c ∉ G.cluster X B) (hac : a ∉ G.cluster X {c})
    (h : a ∈ G.cluster (G.resample ∅ B X Y) B ∨ c ∈ G.cluster (G.resample ∅ B X Y) B) :
    a ∈ G.cluster (G.avoid (G.cluster X {c}) (G.resample (G.cluster X {c}) B X Y)) B ∨
      c ∈ G.cluster (G.avoid (G.cluster X {a}) (G.resample (G.cluster X {a}) B X Y)) B := by
  by_contra hno
  push Not at hno
  obtain ⟨ha₁, hc₂⟩ := hno
  have hBa : Disjoint B (G.cluster X {a}) :=
    G.disjoint_cluster_comm.1 (disjoint_singleton_left.2 haB)
  have hBc : Disjoint B (G.cluster X {c}) :=
    G.disjoint_cluster_comm.1 (disjoint_singleton_left.2 hcB)
  have hKaB : Disjoint (G.cluster X {a}) (G.cluster X B) :=
    G.disjoint_cluster_iff.2 (disjoint_singleton_left.2 haB)
  have hKcB : Disjoint (G.cluster X {c}) (G.cluster X B) :=
    G.disjoint_cluster_iff.2 (disjoint_singleton_left.2 hcB)
  have hKac : Disjoint (G.cluster X {a}) (G.cluster X {c}) :=
    G.disjoint_cluster_iff.2 (disjoint_singleton_left.2 hac)
  -- the clusters of `a` and `c` survive in the configurations resampled off the other one
  have hKa := cluster_subset_cluster_avoid_resample (Y := Y) hBc hKaB hKac
  have hKc := cluster_subset_cluster_avoid_resample (Y := Y) hBa hKcB hKac.symm
  -- the cluster of `B` in `W₃` off both clusters
  have hRd : Disjoint (G.cluster (G.avoid (G.cluster X {a} ∪ G.cluster X {c})
      (G.resample ∅ B X Y)) B) (G.cluster X {a} ∪ G.cluster X {c}) :=
    disjoint_cluster_avoid (disjoint_union_right.2 ⟨hBa, hBc⟩) _
  -- off both clusters, `W₃` is below both resampled configurations
  have hle₁ : G.avoid (G.cluster X {a} ∪ G.cluster X {c}) (G.resample ∅ B X Y) ≤
      G.avoid (G.cluster X {c}) (G.resample (G.cluster X {c}) B X Y) :=
    avoid_resample_le (Y := Y) hBc subset_union_right
  have hle₂ : G.avoid (G.cluster X {a} ∪ G.cluster X {c}) (G.resample ∅ B X Y) ≤
      G.avoid (G.cluster X {a}) (G.resample (G.cluster X {a}) B X Y) :=
    avoid_resample_le (Y := Y) hBa subset_union_left
  -- the cluster of `B` in `W₃` stays off both clusters
  have hR : G.cluster (G.resample ∅ B X Y) B ⊆
      G.cluster (G.avoid (G.cluster X {a} ∪ G.cluster X {c}) (G.resample ∅ B X Y)) B := by
    refine G.cluster_subset (G.subset_cluster _ B) fun e he heR => ?_
    by_cases hd : Disjoint (G.members e) (G.cluster X {a} ∪ G.cluster X {c})
    · exact G.members_subset_cluster (G.avoid_eq_true.2 ⟨he, hd⟩) heR
    exfalso
    obtain ⟨x, hxe, hxR⟩ := not_disjoint_iff.1 heR
    obtain ⟨y, hye, hy⟩ := not_disjoint_iff.1 hd
    have hx : x ∉ G.cluster X {a} ∪ G.cluster X {c} := disjoint_left.1 hRd hxR
    have hxy : x ≠ y := fun h => hx (h ▸ hy)
    have hbond : ∀ z ∈ G.members e, z = x ∨ z = y :=
      fun z hz => hG.eq_or_eq_of_mem hxe hye hxy hz
    rcases mem_union.1 hy with hya | hyc
    · -- the bond `{x, y}` misses `C_c(X)`
      have hec : Disjoint (G.members e) (G.cluster X {c}) := disjoint_left.2 fun z hz hzc => by
        rcases hbond z hz with rfl | rfl
        exacts [hx (mem_union_right _ hzc), disjoint_left.1 hKac hya hzc]
      have hyS := G.members_subset_cluster
        (G.avoid_eq_true.2 ⟨(resample_cluster_apply hBc hec).trans he, hec⟩)
        (not_disjoint_iff.2 ⟨x, hxe, G.cluster_mono hle₁ B hxR⟩) hye
      exact ha₁ (mem_cluster_of_mem_cluster_singleton (G.mem_cluster_comm.1 (hKa hya)) hyS)
    · -- the bond `{x, y}` misses `C_a(X)`
      have hea : Disjoint (G.members e) (G.cluster X {a}) := disjoint_left.2 fun z hz hza => by
        rcases hbond z hz with rfl | rfl
        exacts [hx (mem_union_left _ hza), disjoint_left.1 hKac hza hyc]
      have hyS := G.members_subset_cluster
        (G.avoid_eq_true.2 ⟨(resample_cluster_apply hBa hea).trans he, hea⟩)
        (not_disjoint_iff.2 ⟨x, hxe, G.cluster_mono hle₂ B hxR⟩) hye
      exact hc₂ (mem_cluster_of_mem_cluster_singleton (G.mem_cluster_comm.1 (hKc hyc)) hyS)
  rcases h with h | h
  · exact disjoint_left.1 hRd (hR h)
      (mem_union_left _ (G.subset_cluster X {a} (mem_singleton_self a)))
  · exact disjoint_left.1 hRd (hR h)
      (mem_union_right _ (G.subset_cluster X {c} (mem_singleton_self c)))

variable {G} in
/-- If `c ∼ B ≁ a` after the resampling of the hyperedges at `C_B(X)`, and `a ≁ B` in `X`, then
`c ∼ B` after the resampling off `C_a(X)`. -/
theorem mem_cluster_resample_avoid (B : Finset V) {a c : V} {X Y : E → Bool}
    (haB : a ∉ G.cluster X B) (ha : a ∉ G.cluster (G.resample ∅ B X Y) B)
    (hc : c ∈ G.cluster (G.resample ∅ B X Y) B) :
    c ∈ G.cluster (G.avoid (G.cluster X {a}) (G.resample (G.cluster X {a}) B X Y)) B := by
  have hBa : Disjoint B (G.cluster X {a}) :=
    G.disjoint_cluster_comm.1 (disjoint_singleton_left.2 haB)
  have hKaB : Disjoint (G.cluster X {a}) (G.cluster X B) :=
    G.disjoint_cluster_iff.2 (disjoint_singleton_left.2 haB)
  -- the cluster of `a` in `X` survives in `W₃`
  have hKa : G.cluster X {a} ⊆ G.cluster (G.resample ∅ B X Y) {a} := by
    rw [← cluster_avoid_eq_of_disjoint hKaB]
    refine G.cluster_mono (fun f => Bool.le_iff_imp.2 fun hf => ?_) {a}
    obtain ⟨hXf, hfd⟩ := G.avoid_eq_true.1 hf
    rw [resample_empty_apply_of_disjoint hfd]
    exact hXf
  -- so the cluster of `B` in `W₃` misses `C_a(X)`
  have hSKa : Disjoint (G.cluster (G.resample ∅ B X Y) B) (G.cluster X {a}) :=
    disjoint_left.2 fun y hyS hyKa => ha (by
      obtain ⟨b, hb, hby⟩ := mem_cluster.1 hyS
      have hay : G.conn (G.resample ∅ B X Y) a y := by simpa using hKa hyKa
      exact mem_cluster.2 ⟨b, hb, (G.conn _).trans' hby ((G.conn _).symm' hay)⟩)
  have heq : G.avoid (G.cluster X {a}) (G.resample (G.cluster X {a}) B X Y) =
      G.avoid (G.cluster X {a}) (G.resample ∅ B X Y) := by
    funext f
    by_cases hf : Disjoint (G.members f) (G.cluster X {a})
    · simp only [avoid_apply, resample_cluster_apply hBa hf]
    · simp [avoid_apply, hf]
  rw [heq, cluster_avoid_eq_of_disjoint hSKa]
  exact hc

/-! ### The masses of the partitions of `a`, `B`, `c` -/

section Masses

variable {p : E → ℝ} (B : Finset V) (a c : V)

omit [DecidableEq V] in
/-- `a ≁ B` splits into `a ∼ c`, `c ∼ B`, and the separation of `a`, `B`, `c`. -/
theorem bernProb_notMem_eq (p : E → ℝ) :
    bernProb p {ω | a ∉ G.cluster ω B} =
      bernProb p {ω | a ∉ G.cluster ω B ∧ c ∉ G.cluster ω B ∧ a ∉ G.cluster ω {c}} +
        bernProb p {ω | a ∈ G.cluster ω {c} ∧ a ∉ G.cluster ω B} +
          bernProb p {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} := by
  have hset : {ω | a ∉ G.cluster ω B} =
      ({ω | a ∉ G.cluster ω B ∧ c ∉ G.cluster ω B ∧ a ∉ G.cluster ω {c}} ∪
        {ω | a ∈ G.cluster ω {c} ∧ a ∉ G.cluster ω B}) ∪
        {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} := by
    ext ω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro ha
      by_cases hc : c ∈ G.cluster ω B
      · exact Or.inr ⟨hc, ha⟩
      · by_cases hac : a ∈ G.cluster ω {c}
        · exact Or.inl (Or.inr ⟨hac, ha⟩)
        · exact Or.inl (Or.inl ⟨ha, hc, hac⟩)
    · rintro ((⟨h, -, -⟩ | ⟨-, h⟩) | ⟨-, h⟩) <;> exact h
  have hSM : Disjoint {ω | a ∉ G.cluster ω B ∧ c ∉ G.cluster ω B ∧ a ∉ G.cluster ω {c}}
      {ω | a ∈ G.cluster ω {c} ∧ a ∉ G.cluster ω B} :=
    Set.disjoint_left.mpr fun ω h1 h2 => h1.2.2 h2.1
  have hSMD : Disjoint
      ({ω | a ∉ G.cluster ω B ∧ c ∉ G.cluster ω B ∧ a ∉ G.cluster ω {c}} ∪
        {ω | a ∈ G.cluster ω {c} ∧ a ∉ G.cluster ω B})
      {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} :=
    Set.disjoint_left.mpr fun ω h1 h2 => by
      rcases h1 with h1 | h1
      · exact h1.2.1 h2.1
      · exact h1.2 (mem_cluster_of_mem_cluster_singleton h1.1 h2.1)
  rw [hset, bernProb_union_disjoint p hSMD, bernProb_union_disjoint p hSM]

omit [DecidableEq V] in
/-- The five masses of the partitions of `a`, `B`, `c` add up to one. -/
theorem bernProb_add_eq_one (p : E → ℝ) :
    bernProb p {ω | c ∉ G.cluster ω B ∧ a ∉ G.cluster ω {c}} +
        bernProb p {ω | a ∈ G.cluster ω {c} ∧ a ∉ G.cluster ω B} +
          bernProb p {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} +
            bernProb p {ω | a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B} = 1 := by
  have hset : (Set.univ : Set (E → Bool)) =
      (({ω | c ∉ G.cluster ω B ∧ a ∉ G.cluster ω {c}} ∪
          {ω | a ∈ G.cluster ω {c} ∧ a ∉ G.cluster ω B}) ∪
        {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B}) ∪
        {ω | a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B} := by
    ext ω
    simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
    by_cases hc : c ∈ G.cluster ω B
    · by_cases ha : a ∈ G.cluster ω B
      · exact Or.inr ⟨ha, hc⟩
      · exact Or.inl (Or.inr ⟨hc, ha⟩)
    · by_cases hac : a ∈ G.cluster ω {c}
      · by_cases ha : a ∈ G.cluster ω B
        · exact absurd (mem_cluster_of_mem_cluster_singleton (G.mem_cluster_comm.1 hac) ha) hc
        · exact Or.inl (Or.inl (Or.inr ⟨hac, ha⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨hc, hac⟩))
  have hWM : Disjoint {ω | c ∉ G.cluster ω B ∧ a ∉ G.cluster ω {c}}
      {ω | a ∈ G.cluster ω {c} ∧ a ∉ G.cluster ω B} :=
    Set.disjoint_left.mpr fun ω h1 h2 => h1.2 h2.1
  have hXD : Disjoint
      ({ω | c ∉ G.cluster ω B ∧ a ∉ G.cluster ω {c}} ∪
        {ω | a ∈ G.cluster ω {c} ∧ a ∉ G.cluster ω B})
      {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} :=
    Set.disjoint_left.mpr fun ω h1 h2 => by
      rcases h1 with h1 | h1
      · exact h1.1 h2.1
      · exact h1.2 (mem_cluster_of_mem_cluster_singleton h1.1 h2.1)
  have hXS : Disjoint
      (({ω | c ∉ G.cluster ω B ∧ a ∉ G.cluster ω {c}} ∪
          {ω | a ∈ G.cluster ω {c} ∧ a ∉ G.cluster ω B}) ∪
        {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B})
      {ω | a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B} :=
    Set.disjoint_left.mpr fun ω h1 h2 => by
      rcases h1 with (h1 | h1) | h1
      · exact h1.1 h2.2
      · exact h1.2 h2.1
      · exact h1.2 h2.1
  rw [← bernProb_univ p, hset, bernProb_union_disjoint p hXS, bernProb_union_disjoint p hXD,
    bernProb_union_disjoint p hWM]

omit [DecidableEq V] in
/-- `c ∼ B` splits by `a ∼ B`: `r = s + δ`. -/
theorem bernProb_mem_eq (p : E → ℝ) :
    bernProb p {ω | c ∈ G.cluster ω B} =
      bernProb p {ω | a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B} +
        bernProb p {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} := by
  have h := bernProb_inter_add_bernProb_diff p {ω | c ∈ G.cluster ω B} {ω | a ∈ G.cluster ω B}
  have h1 : {ω | c ∈ G.cluster ω B} ∩ {ω | a ∈ G.cluster ω B} =
      {ω | a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  have h2 : {ω | c ∈ G.cluster ω B} \ {ω | a ∈ G.cluster ω B} =
      {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} := by
    ext ω
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
  rw [h1, h2] at h
  exact h.symm

omit [DecidableEq V] in
/-- The connection of `a` and `c` through `B` splits by `a ∼ B`: `q = s + m`. -/
theorem bernProb_mem_or_eq (p : E → ℝ) :
    bernProb p {ω | a ∈ G.cluster ω {c} ∨ a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B} =
      bernProb p {ω | a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B} +
        bernProb p {ω | a ∈ G.cluster ω {c} ∧ a ∉ G.cluster ω B} := by
  have h := bernProb_inter_add_bernProb_diff p
    {ω | a ∈ G.cluster ω {c} ∨ a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B} {ω | a ∈ G.cluster ω B}
  have h1 : {ω | a ∈ G.cluster ω {c} ∨ a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B} ∩
      {ω | a ∈ G.cluster ω B} = {ω | a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h | h, ha⟩
      · exact ⟨ha, mem_cluster_of_mem_cluster_singleton (G.mem_cluster_comm.1 h) ha⟩
      · exact h
    · rintro ⟨ha, hc⟩
      exact ⟨Or.inr ⟨ha, hc⟩, ha⟩
  have h2 : {ω | a ∈ G.cluster ω {c} ∨ a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B} \
      {ω | a ∈ G.cluster ω B} = {ω | a ∈ G.cluster ω {c} ∧ a ∉ G.cluster ω B} := by
    ext ω
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h | h, ha⟩
      · exact ⟨h, ha⟩
      · exact absurd h.1 ha
    · rintro ⟨h, ha⟩
      exact ⟨Or.inl h, ha⟩
  rw [h1, h2] at h
  exact h.symm

omit [DecidableEq V] in
/-- `P(a ≁ B, c ≁ B) = P(a ≁ B) - P(c ∼ B ≁ a)`. -/
theorem bernProb_notMem_notMem (p : E → ℝ) :
    bernProb p {ω | a ∉ G.cluster ω B ∧ c ∉ G.cluster ω B} =
      bernProb p {ω | a ∉ G.cluster ω B} -
        bernProb p {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} := by
  have h := bernProb_inter_add_bernProb_diff p {ω | a ∉ G.cluster ω B} {ω | c ∈ G.cluster ω B}
  have h1 : {ω | a ∉ G.cluster ω B} ∩ {ω | c ∈ G.cluster ω B} =
      {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  have h2 : {ω | a ∉ G.cluster ω B} \ {ω | c ∈ G.cluster ω B} =
      {ω | a ∉ G.cluster ω B ∧ c ∉ G.cluster ω B} := by
    ext ω
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
  rw [h1, h2] at h
  linarith

end Masses

/-- Constants come out of a Bernoulli mean of `φ · (c t - d)`. -/
private theorem bernExp_mul_sub_affine (p : E → ℝ) (φ t : (E → Bool) → ℝ) (c d : ℝ) :
    bernExp p (fun X => φ X * (c * t X - d)) =
      c * bernExp p (fun X => φ X * t X) - d * bernExp p φ := by
  calc bernExp p (fun X => φ X * (c * t X - d))
      = bernExp p (fun X => c * (φ X * t X) - d * φ X) := bernExp_congr p fun X => by ring
    _ = _ := by rw [bernExp_sub, bernExp_const_mul, bernExp_const_mul]

/-- `2 u t - u² ≤ t²`, since `(t - u)² ≥ 0`. -/
private theorem two_mul_sub_sq_le (u t : ℝ) : 2 * u * t - u ^ 2 ≤ t * t := by
  linarith [sq_nonneg (t - u)]

/-! ### Three resampled copies -/

section Copies

variable {p : E → ℝ} (hp : IsBias p) (B : Finset V) (a c : V)
include hp

/-- **First entry, in probability.** With `o` the probability that `a`, `B`, `c` are separated,
`o ≤ T₃ + (o - T₁) + T₂`, where `T₃`, `T₁`, `T₂` are the probabilities that they are separated in
`X` and that `B ≁ a, c` in `W₃`, `B ≁ a` in `W₁`, and `B ∼ c` in `W₂`. -/
theorem bernProb_separated_le (hG : G.IsBond) :
    bernProb p {ω | a ∉ G.cluster ω B ∧ c ∉ G.cluster ω B ∧ a ∉ G.cluster ω {c}} ≤
      (bernExp p fun X => bernExp p fun Y =>
        (if a ∉ G.cluster X B ∧ c ∉ G.cluster X B ∧ a ∉ G.cluster X {c} then 1 else 0) *
          if a ∉ G.cluster (G.resample ∅ B X Y) B ∧ c ∉ G.cluster (G.resample ∅ B X Y) B
          then 1 else 0) +
        (bernProb p {ω | a ∉ G.cluster ω B ∧ c ∉ G.cluster ω B ∧ a ∉ G.cluster ω {c}} -
          bernExp p fun X => bernExp p fun Y =>
            (if a ∉ G.cluster X B ∧ c ∉ G.cluster X B ∧ a ∉ G.cluster X {c} then 1 else 0) *
              if a ∉ G.cluster (G.avoid (G.cluster X {c})
                (G.resample (G.cluster X {c}) B X Y)) B then 1 else 0) +
        bernExp p fun X => bernExp p fun Y =>
          (if a ∉ G.cluster X B ∧ c ∉ G.cluster X B ∧ a ∉ G.cluster X {c} then 1 else 0) *
            if c ∈ G.cluster (G.avoid (G.cluster X {a}) (G.resample (G.cluster X {a}) B X Y)) B
            then 1 else 0 := by
  have ho : bernProb p {ω | a ∉ G.cluster ω B ∧ c ∉ G.cluster ω B ∧ a ∉ G.cluster ω {c}} =
      bernExp p fun X => bernExp p fun _ =>
        (if a ∉ G.cluster X B ∧ c ∉ G.cluster X B ∧ a ∉ G.cluster X {c} then (1:ℝ) else 0) := by
    simp only [bernExp_const]
    exact (bernExp_ite_one p _).symm
  have hpt : ∀ X Y : E → Bool,
      (if a ∉ G.cluster X B ∧ c ∉ G.cluster X B ∧ a ∉ G.cluster X {c} then (1:ℝ) else 0) ≤
        (if a ∉ G.cluster X B ∧ c ∉ G.cluster X B ∧ a ∉ G.cluster X {c} then (1:ℝ) else 0) *
            (if a ∉ G.cluster (G.resample ∅ B X Y) B ∧ c ∉ G.cluster (G.resample ∅ B X Y) B
              then 1 else 0) +
          ((if a ∉ G.cluster X B ∧ c ∉ G.cluster X B ∧ a ∉ G.cluster X {c} then (1:ℝ) else 0) -
            (if a ∉ G.cluster X B ∧ c ∉ G.cluster X B ∧ a ∉ G.cluster X {c} then (1:ℝ) else 0) *
              (if a ∉ G.cluster (G.avoid (G.cluster X {c})
                (G.resample (G.cluster X {c}) B X Y)) B then 1 else 0)) +
          (if a ∉ G.cluster X B ∧ c ∉ G.cluster X B ∧ a ∉ G.cluster X {c} then (1:ℝ) else 0) *
            (if c ∈ G.cluster (G.avoid (G.cluster X {a}) (G.resample (G.cluster X {a}) B X Y)) B
              then 1 else 0) := by
    intro X Y
    by_cases hs : a ∉ G.cluster X B ∧ c ∉ G.cluster X B ∧ a ∉ G.cluster X {c}
    · by_cases hQ : a ∉ G.cluster (G.resample ∅ B X Y) B ∧ c ∉ G.cluster (G.resample ∅ B X Y) B
      · rw [ite_eq_left hs, ite_eq_left hQ]
        split_ifs <;> norm_num
      · have hor : a ∈ G.cluster (G.resample ∅ B X Y) B ∨ c ∈ G.cluster (G.resample ∅ B X Y) B :=
          (not_and_or.1 hQ).imp (fun h => not_not.1 h) (fun h => not_not.1 h)
        rcases mem_or_mem_of_separated hG hs.1 hs.2.1 hs.2.2 hor with h1 | h1
        · have e1 : (if a ∉ G.cluster (G.avoid (G.cluster X {c})
              (G.resample (G.cluster X {c}) B X Y)) B then (1:ℝ) else 0) = 0 :=
            ite_eq_right (fun h' => h' h1)
          rw [ite_eq_left hs, ite_eq_right hQ, e1]
          split_ifs <;> norm_num
        · have e2 : (if c ∈ G.cluster (G.avoid (G.cluster X {a})
              (G.resample (G.cluster X {a}) B X Y)) B then (1:ℝ) else 0) = 1 :=
            ite_eq_left h1
          rw [ite_eq_left hs, ite_eq_right hQ, e2]
          split_ifs <;> norm_num
    · rw [ite_eq_right hs]
      norm_num
  have hmain := bernExp_mono hp fun X => bernExp_mono hp fun Y => hpt X Y
  simp only [bernExp_add, bernExp_sub] at hmain
  linarith [hmain, ho]

/-- The copy `W₃`: `T₃ ≤ P(a ≁ B, c ≁ B)²`, by the independence of `C_B(X)` and `W₃`. -/
theorem bernExp_resample_empty_le :
    (bernExp p fun X => bernExp p fun Y =>
      (if a ∉ G.cluster X B ∧ c ∉ G.cluster X B ∧ a ∉ G.cluster X {c} then 1 else 0) *
        if a ∉ G.cluster (G.resample ∅ B X Y) B ∧ c ∉ G.cluster (G.resample ∅ B X Y) B
        then 1 else 0) ≤
      bernProb p {ω | a ∉ G.cluster ω B ∧ c ∉ G.cluster ω B} ^ 2 := by
  have hpt : ∀ X Y : E → Bool,
      (if a ∉ G.cluster X B ∧ c ∉ G.cluster X B ∧ a ∉ G.cluster X {c} then (1:ℝ) else 0) *
          (if a ∉ G.cluster (G.resample ∅ B X Y) B ∧ c ∉ G.cluster (G.resample ∅ B X Y) B
            then 1 else 0) ≤
        (if a ∉ G.cluster X B ∧ c ∉ G.cluster X B then (1:ℝ) else 0) *
          (if a ∉ G.cluster (G.resample ∅ B X Y) B ∧ c ∉ G.cluster (G.resample ∅ B X Y) B
            then 1 else 0) := by
    intro X Y
    by_cases hs : a ∉ G.cluster X B ∧ c ∉ G.cluster X B ∧ a ∉ G.cluster X {c}
    · rw [ite_eq_left hs, ite_eq_left (And.intro hs.1 hs.2.1)]
    · rw [ite_eq_right hs, zero_mul]
      split_ifs <;> norm_num
  have h := G.bernExp_resample_cluster p B (fun K => (if a ∉ K ∧ c ∉ K then (1:ℝ) else 0))
    (fun z => if a ∉ G.cluster z B ∧ c ∉ G.cluster z B then (1:ℝ) else 0)
  have e : bernExp p (fun ω => if a ∉ G.cluster ω B ∧ c ∉ G.cluster ω B then (1:ℝ) else 0) =
      bernProb p {ω | a ∉ G.cluster ω B ∧ c ∉ G.cluster ω B} := bernExp_ite_one p _
  refine le_trans (bernExp_mono hp fun X => bernExp_mono hp fun Y => hpt X Y) ?_
  refine le_trans (le_of_eq h) ?_
  rw [e, sq]

/-- The copy `W₁`: given `C_c(X)`, the events `a ≁ B` in `X` and in `W₁` are independent with the
same probability `t`, and `t² ≥ 2 u t - u²` with `u = P(a ≁ B)`. -/
theorem le_bernExp_resample_avoid_c :
    2 * bernProb p {ω | a ∉ G.cluster ω B} *
        bernProb p {ω | a ∉ G.cluster ω B ∧ c ∉ G.cluster ω B ∧ a ∉ G.cluster ω {c}} -
      bernProb p {ω | a ∉ G.cluster ω B} ^ 2 *
        bernProb p {ω | c ∉ G.cluster ω B ∧ a ∉ G.cluster ω {c}} ≤
      bernExp p fun X => bernExp p fun Y =>
        (if a ∉ G.cluster X B ∧ c ∉ G.cluster X B ∧ a ∉ G.cluster X {c} then 1 else 0) *
          if a ∉ G.cluster (G.avoid (G.cluster X {c}) (G.resample (G.cluster X {c}) B X Y)) B
          then 1 else 0 := by
  -- the separation, read off the cluster `W = C_c(X)`
  have hsep : ∀ X : E → Bool,
      (if a ∉ G.cluster X B ∧ c ∉ G.cluster X B ∧ a ∉ G.cluster X {c} then (1 : ℝ) else 0) =
        (if a ∉ G.cluster X {c} ∧ Disjoint B (G.cluster X {c}) then 1 else 0) *
          if a ∉ G.cluster (G.avoid (G.cluster X {c}) X) B then 1 else 0 := fun X => by
    by_cases hB : Disjoint B (G.cluster X {c})
    · have hcB : c ∉ G.cluster X B := disjoint_singleton_left.1 (G.disjoint_cluster_comm.2 hB)
      rw [G.cluster_avoid_cluster B {c} X hB]
      by_cases ha : a ∈ G.cluster X B <;> by_cases hac : a ∈ G.cluster X {c} <;>
        simp [ha, hac, hcB, hB]
    · have hcB : c ∈ G.cluster X B := by
        by_contra h
        exact hB (G.disjoint_cluster_comm.1 (disjoint_singleton_left.2 h))
      simp [hcB, hB]
  have hw : ∀ X : E → Bool,
      (if a ∉ G.cluster X {c} ∧ Disjoint B (G.cluster X {c}) then (1 : ℝ) else 0) =
        if c ∉ G.cluster X B ∧ a ∉ G.cluster X {c} then 1 else 0 := fun X => by
    have : Disjoint B (G.cluster X {c}) ↔ c ∉ G.cluster X B := by
      rw [← G.disjoint_cluster_comm, disjoint_singleton_left]
    simp only [this, and_comm]
  -- `t X`, the conditional probability of `a ≁ B` given `C_c(X)`
  have hres := G.bernExp_resample p {c} B
    (fun W => if a ∉ W ∧ Disjoint B W then 1 else 0) (fun _ K => if a ∉ K then 1 else 0)
    (fun _ z => if a ∉ G.cluster z B then 1 else 0)
  have hfresh := G.bernExp_cluster_fresh p ∅ {c}
    (fun W => if a ∉ W ∧ Disjoint B W then 1 else 0) (fun _ z => if a ∉ G.cluster z B then 1 else 0)
  simp only [avoid_empty] at hfresh
  have hφ : ∀ X : E → Bool,
      0 ≤ (if a ∉ G.cluster X {c} ∧ Disjoint B (G.cluster X {c}) then (1 : ℝ) else 0) :=
    fun X => by positivity
  have hPo : bernProb p {ω | a ∉ G.cluster ω B ∧ c ∉ G.cluster ω B ∧ a ∉ G.cluster ω {c}} =
      bernExp p fun X => (if a ∉ G.cluster X {c} ∧ Disjoint B (G.cluster X {c}) then (1:ℝ) else 0) *
        bernExp p fun ω' => if a ∉ G.cluster (G.avoid (G.cluster X {c}) ω') B then 1 else 0 := by
    rw [← bernExp_ite_one, ← hfresh]
    exact bernExp_congr p fun X => hsep X
  have hPw : bernProb p {ω | c ∉ G.cluster ω B ∧ a ∉ G.cluster ω {c}} =
      bernExp p fun X =>
        if a ∉ G.cluster X {c} ∧ Disjoint B (G.cluster X {c}) then (1:ℝ) else 0 := by
    rw [← bernExp_ite_one]
    exact bernExp_congr p fun X => (hw X).symm
  rw [hPo, hPw, ← bernExp_mul_sub_affine]
  refine le_trans (bernExp_mono hp fun X =>
    mul_le_mul_of_nonneg_left (two_mul_sub_sq_le _ _) (hφ X)) (le_of_eq ?_)
  rw [← hres]
  refine bernExp_congr p fun X => bernExp_congr p fun Y => ?_
  rw [hsep X, mul_assoc]
  rfl

/-- The copy `W₂`: `T₂ ≤ δ - δ²` with `δ = P(c ∼ B ≁ a)`. -/
theorem bernExp_resample_avoid_a_le :
    (bernExp p fun X => bernExp p fun Y =>
      (if a ∉ G.cluster X B ∧ c ∉ G.cluster X B ∧ a ∉ G.cluster X {c} then 1 else 0) *
        if c ∈ G.cluster (G.avoid (G.cluster X {a}) (G.resample (G.cluster X {a}) B X Y)) B
        then 1 else 0) ≤
      bernProb p {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} -
        bernProb p {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} ^ 2 := by
  have hiff : ∀ ω : E → Bool, Disjoint B (G.cluster ω {a}) ↔ a ∉ G.cluster ω B := fun ω => by
    rw [← G.disjoint_cluster_comm, disjoint_singleton_left]
  have hR : ∀ ω : E → Bool, (if a ∉ G.cluster ω B then (1:ℝ) else 0) *
      (if c ∈ G.cluster (G.avoid (G.cluster ω {a}) ω) B then 1 else 0) =
      (if c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B then (1:ℝ) else 0) := by
    intro ω
    by_cases hd : a ∉ G.cluster ω B
    · have hdis : Disjoint B (G.cluster ω {a}) := (hiff ω).2 hd
      rw [G.cluster_avoid_cluster B {a} ω hdis, ite_eq_left hd, one_mul]
      by_cases hc : c ∈ G.cluster ω B
      · rw [ite_eq_left hc, ite_eq_left (And.intro hc hd)]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.1)]
    · rw [ite_eq_right hd, zero_mul, ite_eq_right (fun h => hd h.2)]
  have hA : bernExp p (fun X => bernExp p fun Y => (if a ∉ G.cluster X B then (1:ℝ) else 0) *
      (if c ∈ G.cluster (G.avoid (G.cluster X {a}) (G.resample (G.cluster X {a}) B X Y)) B
        then 1 else 0)) =
      bernProb p {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} := by
    have h := G.bernExp_resample_avoid p {a} B (fun W => if Disjoint B W then (1:ℝ) else 0)
      (fun _ z => if c ∈ G.cluster z B then (1:ℝ) else 0)
    simp only [hiff] at h
    rw [h]
    simp only [hR]
    exact bernExp_ite_one p _
  have hB : bernExp p (fun X => bernExp p fun Y =>
      (if a ∉ G.cluster X B ∧ c ∈ G.cluster X B then (1:ℝ) else 0) *
        (if a ∉ G.cluster (G.resample ∅ B X Y) B ∧ c ∈ G.cluster (G.resample ∅ B X Y) B
          then 1 else 0)) =
      bernProb p {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} *
        bernProb p {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} := by
    have e : bernExp p (fun ω => if a ∉ G.cluster ω B ∧ c ∈ G.cluster ω B then (1:ℝ) else 0) =
        bernProb p {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} := by
      refine (bernExp_congr p fun ω => ?_).trans
        (bernExp_ite_one p (fun ω => c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B))
      simp only [and_comm]
    refine (G.bernExp_resample_cluster p B (fun K => (if a ∉ K ∧ c ∈ K then (1:ℝ) else 0))
      (fun z => if a ∉ G.cluster z B ∧ c ∈ G.cluster z B then (1:ℝ) else 0)).trans ?_
    rw [e]
  have hpt : ∀ X Y : E → Bool,
      (if a ∉ G.cluster X B ∧ c ∉ G.cluster X B ∧ a ∉ G.cluster X {c} then (1:ℝ) else 0) *
          (if c ∈ G.cluster (G.avoid (G.cluster X {a}) (G.resample (G.cluster X {a}) B X Y)) B
            then 1 else 0) ≤
        (if a ∉ G.cluster X B then (1:ℝ) else 0) *
            (if c ∈ G.cluster (G.avoid (G.cluster X {a}) (G.resample (G.cluster X {a}) B X Y)) B
              then 1 else 0) -
          (if a ∉ G.cluster X B ∧ c ∈ G.cluster X B then (1:ℝ) else 0) *
            (if a ∉ G.cluster (G.resample ∅ B X Y) B ∧ c ∈ G.cluster (G.resample ∅ B X Y) B
              then 1 else 0) := by
    intro X Y
    by_cases ha : a ∈ G.cluster X B
    · simp [ha]
    by_cases hc : c ∈ G.cluster X B
    · have h2 : (if a ∉ G.cluster X B ∧ c ∉ G.cluster X B ∧ a ∉ G.cluster X {c} then (1:ℝ)
          else 0) = 0 := ite_eq_right fun h => h.2.1 hc
      have h3 : (if a ∉ G.cluster X B ∧ c ∈ G.cluster X B then (1:ℝ) else 0) = 1 :=
        ite_eq_left ⟨ha, hc⟩
      have h4 : (if a ∉ G.cluster X B then (1:ℝ) else 0) = 1 := ite_eq_left ha
      rw [h2, h3, h4, zero_mul, one_mul]
      by_cases hw : a ∉ G.cluster (G.resample ∅ B X Y) B ∧ c ∈ G.cluster (G.resample ∅ B X Y) B
      · rw [ite_eq_left hw, ite_eq_left (mem_cluster_resample_avoid B ha hw.1 hw.2)]
        norm_num
      · rw [ite_eq_right hw]
        split_ifs <;> norm_num
    · have h3 : (if a ∉ G.cluster X B ∧ c ∈ G.cluster X B then (1:ℝ) else 0) = 0 :=
        ite_eq_right fun h => hc h.2
      have h4 : (if a ∉ G.cluster X B then (1:ℝ) else 0) = 1 := ite_eq_left ha
      rw [h3, h4]
      split_ifs <;> norm_num
  have hsub := bernExp_mono hp fun X => bernExp_mono hp fun Y => hpt X Y
  simp only [bernExp_sub] at hsub
  rw [hA, hB] at hsub
  rw [sq]
  exact hsub

end Copies

/-! ### The first variation -/

omit [DecidableEq V] in
/-- **The first variation at a set of roots.** In a bond network, let `u = P(a ≁ B)`,
`m = P(a ∼ c, a ≁ B)`, `δ = P(c ∼ B, a ≁ B)` and `s = P(a ∼ B, c ∼ B)`. Then
`u² s ≤ u (2 - u) m + (1 - u²) δ`. -/
theorem sq_mul_le_firstVariation (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (B : Finset V)
    (a c : V) :
    bernProb p {ω | a ∉ G.cluster ω B} ^ 2 *
        bernProb p {ω | a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B} ≤
      bernProb p {ω | a ∉ G.cluster ω B} * (2 - bernProb p {ω | a ∉ G.cluster ω B}) *
          bernProb p {ω | a ∈ G.cluster ω {c} ∧ a ∉ G.cluster ω B} +
        (1 - bernProb p {ω | a ∉ G.cluster ω B} ^ 2) *
          bernProb p {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B} := by
  classical
  have hI := G.bernProb_separated_le hp B a c hG
  have h₃ := G.bernExp_resample_empty_le hp B a c
  have h₁ := G.le_bernExp_resample_avoid_c hp B a c
  have h₂ := G.bernExp_resample_avoid_a_le hp B a c
  have hu := G.bernProb_notMem_eq B a c p
  have hw := G.bernProb_add_eq_one B a c p
  have hv := G.bernProb_notMem_notMem B a c p
  set u := bernProb p {ω | a ∉ G.cluster ω B}
  set m := bernProb p {ω | a ∈ G.cluster ω {c} ∧ a ∉ G.cluster ω B}
  set δ := bernProb p {ω | c ∈ G.cluster ω B ∧ a ∉ G.cluster ω B}
  set s := bernProb p {ω | a ∈ G.cluster ω B ∧ c ∈ G.cluster ω B}
  set o := bernProb p {ω | a ∉ G.cluster ω B ∧ c ∉ G.cluster ω B ∧ a ∉ G.cluster ω {c}}
  set w := bernProb p {ω | c ∉ G.cluster ω B ∧ a ∉ G.cluster ω {c}}
  rw [hv] at h₃
  linear_combination hI + h₃ + h₁ + h₂ + (2 * u) * hu + u ^ 2 * hw

end Percolation.Network
