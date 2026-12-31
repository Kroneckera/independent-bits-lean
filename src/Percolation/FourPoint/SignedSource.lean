/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import Percolation.Network.Deletion
public import Percolation.Network.Stage

/-!
# The signed source of the four-point covariance

Outline: `GUIDE.md` §9.1. Source: the near-miss count for four terminals (§1, the identity
`v = E[s]`, and §5, the network coupling).

Let `A` be the event that `a` and `b` are joined and `B` the event that `c` and `d` are joined. On
two independent copies `D = (red, blue)`, let `K` and `L` be the blue clusters of `a` and `b`, and
let `b_W` be the indicator that `c` and `d` are joined in red after the deletion of `W`
(`Network.redJoinedOff`). The signed source is `0` when `a` and `b` are joined in blue, and
`b_∅ - b_K - b_L + b_{K ∪ L}` otherwise (`Network.signedSource`).

* `Network.bernCov_eq_sum_signedSource`: the covariance of `A` and `B` is the mean of the signed
  source, for every real vector `p`.
* `Network.signedSource_eq_one_iff`, `Network.signedSource_eq_neg_one_iff`,
  `Network.signedSource_mem`: the signed source takes the values `-1`, `0`, `1`, and the values
  `±1` are described by the red connections off the blue clusters.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] (G : Network V E)

/-- `c` and `d` are joined in red after the deletion of `W`, and lie outside `W`. -/
def redJoinedOff (c d : V) (W : Finset V) (D : Colouring E) : Prop :=
  c ∉ W ∧ d ∉ W ∧ G.conn (G.avoid W D.1) c d

/-! ### Basic API -/

/-- With nothing deleted, `redJoinedOff` says that `c` and `d` are joined in red. -/
@[simp]
theorem redJoinedOff_empty {c d : V} {D : Colouring E} :
    G.redJoinedOff c d ∅ D ↔ G.conn D.1 c d := by
  rw [redJoinedOff, avoid_empty]
  simp

variable {G} in
/-- Deleting more vertices can only separate `c` from `d`. -/
theorem redJoinedOff.anti {c d : V} {W W' : Finset V} {D : Colouring E} (h : W ⊆ W')
    (h' : G.redJoinedOff c d W' D) : G.redJoinedOff c d W D :=
  ⟨fun hc => h'.1 (h hc), fun hd => h'.2.1 (h hd), G.conn_mono (G.avoid_anti h D.1) h'.2.2⟩

variable [Fintype V]

/-- **The signed source**: `0` if `a` and `b` are joined in blue, and otherwise
`b_∅ - b_K - b_L + b_{K ∪ L}`, where `K`, `L` are the blue clusters of `a`, `b` and `b_W` is the
indicator that `c`, `d` are joined in red after the deletion of `W`. -/
noncomputable def signedSource (a b c d : V) (D : Colouring E) : ℤ :=
  open Classical in
  if G.conn D.2 a b then 0 else
    let bW : Finset V → ℤ := fun W => if G.redJoinedOff c d W D then 1 else 0
    bW ∅ - bW (G.cluster D.2 {a}) - bW (G.cluster D.2 {b}) +
      bW (G.cluster D.2 {a} ∪ G.cluster D.2 {b})

/-- The signed source vanishes when `a` and `b` are joined in blue. -/
theorem signedSource_of_conn {a b c d : V} {D : Colouring E} (h : G.conn D.2 a b) :
    G.signedSource a b c d D = 0 := by
  simp [signedSource, h]

/-! ### The values of the signed source -/

/-- The alternating sum `x₀ - x₁ - x₂ + x₃` of the indicators `xᵢ` of four propositions with
`P₃ → P₁ → P₀` and `P₃ → P₂ → P₀` is `1` exactly when `P₀ ∧ ¬P₁ ∧ ¬P₂`, is `-1` exactly when
`P₁ ∧ P₂ ∧ ¬P₃`, and is `0` otherwise. -/
private theorem altSum_indicator {P₀ P₁ P₂ P₃ : Prop} [Decidable P₀] [Decidable P₁]
    [Decidable P₂] [Decidable P₃] (h₁ : P₁ → P₀) (h₂ : P₂ → P₀) (h₃₁ : P₃ → P₁)
    (h₃₂ : P₃ → P₂) :
    let x : ℤ := (if P₀ then 1 else 0) - (if P₁ then 1 else 0) - (if P₂ then 1 else 0) +
      (if P₃ then 1 else 0)
    (x = 1 ↔ P₀ ∧ ¬P₁ ∧ ¬P₂) ∧ (x = -1 ↔ P₁ ∧ P₂ ∧ ¬P₃) ∧ (x = -1 ∨ x = 0 ∨ x = 1) := by
  by_cases P₀ <;> by_cases P₁ <;> by_cases P₂ <;> by_cases P₃ <;> simp_all

open Classical in
/-- Off a blue connection of `a`, `b`, the signed source is the alternating sum of the four
indicators. -/
private theorem signedSource_of_not_conn {a b c d : V} {D : Colouring E} (h : ¬G.conn D.2 a b) :
    G.signedSource a b c d D = (if G.redJoinedOff c d ∅ D then 1 else 0) -
      (if G.redJoinedOff c d (G.cluster D.2 {a}) D then 1 else 0) -
      (if G.redJoinedOff c d (G.cluster D.2 {b}) D then 1 else 0) +
      (if G.redJoinedOff c d (G.cluster D.2 {a} ∪ G.cluster D.2 {b}) D then 1 else 0) := by
  simp only [signedSource, h, ↓reduceIte]

open Classical in
/-- Off a blue connection of `a`, `b`, the signed source is `1` exactly when `b_∅` holds and
neither `b_K` nor `b_L`, is `-1` exactly when `b_K` and `b_L` hold but not `b_{K ∪ L}`, and is `0`
otherwise. -/
private theorem signedSource_values {a b c d : V} {D : Colouring E} (h : ¬G.conn D.2 a b) :
    (G.signedSource a b c d D = 1 ↔ G.redJoinedOff c d ∅ D ∧
      ¬G.redJoinedOff c d (G.cluster D.2 {a}) D ∧ ¬G.redJoinedOff c d (G.cluster D.2 {b}) D) ∧
    (G.signedSource a b c d D = -1 ↔ G.redJoinedOff c d (G.cluster D.2 {a}) D ∧
      G.redJoinedOff c d (G.cluster D.2 {b}) D ∧
      ¬G.redJoinedOff c d (G.cluster D.2 {a} ∪ G.cluster D.2 {b}) D) ∧
    (G.signedSource a b c d D = -1 ∨ G.signedSource a b c d D = 0 ∨
      G.signedSource a b c d D = 1) := by
  rw [signedSource_of_not_conn G h]
  exact altSum_indicator (fun h => h.anti (empty_subset _)) (fun h => h.anti (empty_subset _))
    (fun h => h.anti subset_union_left) (fun h => h.anti subset_union_right)

/-- The signed source is `1` exactly when `a`, `b` are not joined in blue, `c`, `d` are joined in
red, and neither after the deletion of the blue cluster of `a` nor after that of `b`. -/
theorem signedSource_eq_one_iff (a b c d : V) (D : Colouring E) :
    G.signedSource a b c d D = 1 ↔ ¬G.conn D.2 a b ∧ G.redJoinedOff c d ∅ D ∧
      ¬G.redJoinedOff c d (G.cluster D.2 {a}) D ∧
      ¬G.redJoinedOff c d (G.cluster D.2 {b}) D := by
  by_cases h : G.conn D.2 a b
  · simp [signedSource_of_conn G h, h]
  · simp [h, (G.signedSource_values h).1]

/-- The signed source is `-1` exactly when `a`, `b` are not joined in blue, and `c`, `d` are joined
in red after the deletion of either blue cluster but not after the deletion of both. -/
theorem signedSource_eq_neg_one_iff (a b c d : V) (D : Colouring E) :
    G.signedSource a b c d D = -1 ↔ ¬G.conn D.2 a b ∧
      G.redJoinedOff c d (G.cluster D.2 {a}) D ∧
      G.redJoinedOff c d (G.cluster D.2 {b}) D ∧
      ¬G.redJoinedOff c d (G.cluster D.2 {a} ∪ G.cluster D.2 {b}) D := by
  by_cases h : G.conn D.2 a b
  · simp [signedSource_of_conn G h, h]
  · simp [h, (G.signedSource_values h).2.1]

/-- The signed source takes the values `-1`, `0`, `1`. -/
theorem signedSource_mem (a b c d : V) (D : Colouring E) :
    G.signedSource a b c d D = -1 ∨ G.signedSource a b c d D = 0 ∨
      G.signedSource a b c d D = 1 := by
  by_cases h : G.conn D.2 a b
  · simp [signedSource_of_conn G h]
  · exact (G.signedSource_values h).2.2

open Classical in
/-- The signed source as a real number. -/
theorem signedSource_cast (a b c d : V) (D : Colouring E) :
    (G.signedSource a b c d D : ℝ) = (if G.conn D.2 a b then 0 else 1) *
      ((if G.redJoinedOff c d ∅ D then 1 else 0) -
        (if G.redJoinedOff c d (G.cluster D.2 {a}) D then 1 else 0) -
        (if G.redJoinedOff c d (G.cluster D.2 {b}) D then 1 else 0) +
        (if G.redJoinedOff c d (G.cluster D.2 {a} ∪ G.cluster D.2 {b}) D then 1 else 0)) := by
  by_cases h : G.conn D.2 a b
  · simp [signedSource_of_conn G h, h]
  · simp only [signedSource_of_not_conn G h, h, ↓reduceIte, one_mul]
    split_ifs <;> push_cast <;> ring

/-! ### The covariance as the mean of the signed source -/

open Classical in
/-- A blue path between `c` and `d` lies in one blue cluster: off the blue clusters `K`, `L` of two
vertices that are not joined, `1[c, d ∉ K, c ∼ d] + 1[c, d ∉ L, c ∼ d] - 1[c, d ∉ K ∪ L, c ∼ d]` is
`1[c ∼ d]`. -/
private theorem indicator_off_clusters {ω : E → Bool} {a b c d : V} (h : ¬G.conn ω a b) :
    ((if c ∉ G.cluster ω {a} ∧ d ∉ G.cluster ω {a} ∧ G.conn ω c d then 1 else 0) +
      (if c ∉ G.cluster ω {b} ∧ d ∉ G.cluster ω {b} ∧ G.conn ω c d then 1 else 0) -
      (if c ∉ G.cluster ω {a} ∪ G.cluster ω {b} ∧ d ∉ G.cluster ω {a} ∪ G.cluster ω {b} ∧
        G.conn ω c d then 1 else 0) : ℝ) = if G.conn ω c d then 1 else 0 := by
  by_cases hcd : G.conn ω c d
  · have had : G.conn ω a d ↔ G.conn ω a c :=
      ⟨fun hu => (G.conn ω).trans' hu ((G.conn ω).symm' hcd), fun hu => (G.conn ω).trans' hu hcd⟩
    have hbd : G.conn ω b d ↔ G.conn ω b c :=
      ⟨fun hu => (G.conn ω).trans' hu ((G.conn ω).symm' hcd), fun hu => (G.conn ω).trans' hu hcd⟩
    simp only [mem_cluster_singleton, Finset.mem_union, had, hbd, hcd, and_true, and_self]
    by_cases hac : G.conn ω a c
    · by_cases hbc : G.conn ω b c
      · exact (h ((G.conn ω).trans' hac ((G.conn ω).symm' hbc))).elim
      · simp [hac, hbc]
    · by_cases hbc : G.conn ω b c <;> simp [hac, hbc]
  · simp [hcd]

variable [Fintype E] [DecidableEq E]

open Classical in
/-- **Exchange off one blue cluster.** The stage `(x, blue)` with the classes `{0}` keeps the
blue cluster `K` of `x` and exchanges the colours off `K`. So, against a function of `K`, the event
that `c`, `d` are joined in red off `K` may be replaced by the event that they are joined in blue
and lie outside `K`. -/
theorem sum_pairWeight_redJoinedOff_cluster (p : E → ℝ) (x c d : V) (φ : Finset V → ℝ) :
    ∑ D, pairWeight p D * (φ (G.cluster D.2 {x}) *
        if G.redJoinedOff c d (G.cluster D.2 {x}) D then 1 else 0) =
      ∑ D, pairWeight p D * (φ (G.cluster D.2 {x}) *
        if c ∉ G.cluster D.2 {x} ∧ d ∉ G.cluster D.2 {x} ∧ G.conn D.2 c d then 1 else 0) := by
  refine (G.sum_pairWeight_comp_stage p [(x, false)] {0} _).symm.trans
    (Finset.sum_congr rfl fun D _ => ?_)
  have hK : G.cluster (G.stage [(x, false)] {0} D).2 {x} = G.cluster D.2 {x} := by
    simpa only [explore_singleton, colour_false, List.cons.injEq, and_true] using
      G.explore_stage_singleton_zero [(x, false)] D
  have hW : ∀ Z ∈ G.explore [(x, false)] ∅ D, Z ⊆ G.cluster D.2 {x} := by
    intro Z hZ
    rw [explore_singleton, colour_false, List.mem_singleton] at hZ
    exact hZ.subset
  have hA := G.avoid_stage_singleton_zero_fst hW
  have hiff : G.redJoinedOff c d (G.cluster D.2 {x}) (G.stage [(x, false)] {0} D) ↔
      c ∉ G.cluster D.2 {x} ∧ d ∉ G.cluster D.2 {x} ∧ G.conn D.2 c d := by
    rw [redJoinedOff, hA]
    exact and_congr_right fun hc => and_congr_right fun _ =>
      G.conn_avoid_iff_of_subset_cluster subset_rfl hc
  simp only [hK, hiff]

open Classical in
/-- **Exchange off two blue clusters.** The stage `(a, blue), (b, blue)` with the classes `{0}`
keeps the blue clusters `K`, `L` of `a` and `b` when these are not joined in blue, and exchanges
the colours off `K ∪ L`. -/
theorem sum_pairWeight_redJoinedOff_union (p : E → ℝ) (a b c d : V) :
    ∑ D, pairWeight p D * ((if G.conn D.2 a b then 0 else 1) *
        if G.redJoinedOff c d (G.cluster D.2 {a} ∪ G.cluster D.2 {b}) D then 1 else 0) =
      ∑ D, pairWeight p D * ((if G.conn D.2 a b then 0 else 1) *
        if c ∉ G.cluster D.2 {a} ∪ G.cluster D.2 {b} ∧
          d ∉ G.cluster D.2 {a} ∪ G.cluster D.2 {b} ∧ G.conn D.2 c d then 1 else 0) := by
  refine (G.sum_pairWeight_comp_stage p [(a, false), (b, false)] {0} _).symm.trans
    (Finset.sum_congr rfl fun D _ => ?_)
  have hex := G.explore_stage_singleton_zero [(a, false), (b, false)] D
  simp only [explore_pair, colour_false, List.cons.injEq, and_true] at hex
  obtain ⟨hKa, heT⟩ := hex
  have hconnT : G.conn (G.stage [(a, false), (b, false)] {0} D).2 a b ↔ G.conn D.2 a b := by
    rw [← G.mem_cluster_singleton, ← G.mem_cluster_singleton, hKa]
  by_cases hab : G.conn D.2 a b
  · rw [ite_eq_left (hconnT.2 hab), ite_eq_left hab, zero_mul, zero_mul]
  · have hbK : b ∉ G.cluster D.2 {a} := fun h => hab (G.mem_cluster_singleton.1 h)
    have hL0 := G.cluster_avoid_cluster {b} {a} D.2 (Finset.disjoint_singleton_left.2 hbK)
    have hLb : G.cluster (G.stage [(a, false), (b, false)] {0} D).2 {b} = G.cluster D.2 {b} := by
      have hT := G.cluster_avoid_cluster {b} {a} (G.stage [(a, false), (b, false)] {0} D).2
        (by rw [hKa]; exact Finset.disjoint_singleton_left.2 hbK)
      simp only [hKa] at hT heT
      simp only [hbK, ite_false] at heT
      exact hT.symm.trans (heT.trans hL0)
    have hexp : G.explore [(a, false), (b, false)] ∅ D =
        [G.cluster D.2 {a}, G.cluster D.2 {b}] := by
      rw [explore_pair, colour_false, ite_eq_right hbK, hL0]
    have hW : ∀ Z ∈ G.explore [(a, false), (b, false)] ∅ D,
        Z ⊆ G.cluster D.2 {a} ∪ G.cluster D.2 {b} := by
      intro Z hZ
      rw [hexp, List.mem_cons, List.mem_singleton] at hZ
      rcases hZ with rfl | rfl
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    have hAvoid := G.avoid_stage_singleton_zero_fst hW
    have hcl : G.cluster D.2 ({a} ∪ {b}) = G.cluster D.2 {a} ∪ G.cluster D.2 {b} :=
      Finset.ext fun u => G.mem_cluster_union.trans Finset.mem_union.symm
    have hiff : G.redJoinedOff c d (G.cluster D.2 {a} ∪ G.cluster D.2 {b})
        (G.stage [(a, false), (b, false)] {0} D) ↔
        c ∉ G.cluster D.2 {a} ∪ G.cluster D.2 {b} ∧
          d ∉ G.cluster D.2 {a} ∪ G.cluster D.2 {b} ∧ G.conn D.2 c d := by
      rw [redJoinedOff, hAvoid]
      refine and_congr_right fun hc => and_congr_right fun _ => ?_
      exact G.conn_avoid_iff_of_subset_cluster hcl.symm.subset (by rwa [hcl])
    simp only [hconnT, hab, hKa, hLb, hiff, ↓reduceIte, one_mul]

/-- **The covariance is the mean of the signed source** under two independent copies. -/
theorem bernCov_eq_sum_signedSource (p : E → ℝ) (a b c d : V) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) =
      ∑ D, pairWeight p D * (G.signedSource a b c d D : ℝ) := by
  classical
  set fA : (E → Bool) → ℝ := {ω | G.conn ω a b}.indicator 1 with hfA_def
  set fB : (E → Bool) → ℝ := {ω | G.conn ω c d}.indicator 1 with hfB_def
  have hfA : ∀ ω, fA ω = if G.conn ω a b then 1 else 0 := fun ω => by
    simp [hfA_def, Set.indicator_apply]
  have hfB : ∀ ω, fB ω = if G.conn ω c d then 1 else 0 := fun ω => by
    simp [hfB_def, Set.indicator_apply]
  -- `b_∅` is the red event `c ∼ d`, independent of the blue event `a ≁ b`
  have h0 : ∑ D, pairWeight p D * ((if G.conn D.2 a b then 0 else 1) *
      if G.redJoinedOff c d ∅ D then 1 else 0) = bernExp p fB * (1 - bernExp p fA) := by
    have h := sum_pairWeight_mul p fB fun ω => 1 - fA ω
    rw [bernExp_sub, bernExp_const] at h
    rw [← h]
    refine Finset.sum_congr rfl fun D _ => ?_
    simp only [hfA, hfB, redJoinedOff_empty]
    split_ifs <;> simp
  -- on `a ≁ b` in blue, `1[c ∼ d]` in blue
  have h4 : ∑ D, pairWeight p D * ((if G.conn D.2 a b then 0 else 1) *
      if G.conn D.2 c d then 1 else 0) = bernExp p fB - bernExp p fun ω => fA ω * fB ω := by
    rw [← bernExp_sub, ← sum_pairWeight_snd]
    refine Finset.sum_congr rfl fun D _ => ?_
    simp only [hfA, hfB]
    split_ifs <;> simp
  -- the three exchanges
  have h1 : ∑ D, pairWeight p D * ((if G.conn D.2 a b then 0 else 1) *
        if G.redJoinedOff c d (G.cluster D.2 {a}) D then 1 else 0) =
      ∑ D, pairWeight p D * ((if G.conn D.2 a b then 0 else 1) *
        if c ∉ G.cluster D.2 {a} ∧ d ∉ G.cluster D.2 {a} ∧ G.conn D.2 c d then 1 else 0) := by
    have hN : ∀ D : Colouring E, (if G.conn D.2 a b then (0 : ℝ) else 1) =
        if b ∈ G.cluster D.2 {a} then 0 else 1 := fun D => by simp only [mem_cluster_singleton]
    simp only [hN]
    exact G.sum_pairWeight_redJoinedOff_cluster p a c d fun S => if b ∈ S then 0 else 1
  have h2 : ∑ D, pairWeight p D * ((if G.conn D.2 a b then 0 else 1) *
        if G.redJoinedOff c d (G.cluster D.2 {b}) D then 1 else 0) =
      ∑ D, pairWeight p D * ((if G.conn D.2 a b then 0 else 1) *
        if c ∉ G.cluster D.2 {b} ∧ d ∉ G.cluster D.2 {b} ∧ G.conn D.2 c d then 1 else 0) := by
    have hN : ∀ D : Colouring E, (if G.conn D.2 a b then (0 : ℝ) else 1) =
        if a ∈ G.cluster D.2 {b} then 0 else 1 := fun D => by simp only [mem_cluster_singleton_comm]
    simp only [hN]
    exact G.sum_pairWeight_redJoinedOff_cluster p b c d fun S => if a ∈ S then 0 else 1
  have h3 := G.sum_pairWeight_redJoinedOff_union p a b c d
  -- the signed source is `b_∅ - (b_K + b_L - b_{K ∪ L})` on `a ≁ b` in blue
  have hs : ∑ D, pairWeight p D * (G.signedSource a b c d D : ℝ) =
      ∑ D, pairWeight p D * ((if G.conn D.2 a b then 0 else 1) *
        if G.redJoinedOff c d ∅ D then 1 else 0) -
      (∑ D, pairWeight p D * ((if G.conn D.2 a b then 0 else 1) *
          if G.redJoinedOff c d (G.cluster D.2 {a}) D then 1 else 0) +
        ∑ D, pairWeight p D * ((if G.conn D.2 a b then 0 else 1) *
          if G.redJoinedOff c d (G.cluster D.2 {b}) D then 1 else 0) -
        ∑ D, pairWeight p D * ((if G.conn D.2 a b then 0 else 1) *
          if G.redJoinedOff c d (G.cluster D.2 {a} ∪ G.cluster D.2 {b}) D then 1 else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [signedSource_cast]
    ring
  -- a blue path from `c` to `d` lies in one blue cluster
  have h5 : ∑ D, pairWeight p D * ((if G.conn D.2 a b then 0 else 1) *
          if c ∉ G.cluster D.2 {a} ∧ d ∉ G.cluster D.2 {a} ∧ G.conn D.2 c d then 1 else 0) +
        ∑ D, pairWeight p D * ((if G.conn D.2 a b then 0 else 1) *
          if c ∉ G.cluster D.2 {b} ∧ d ∉ G.cluster D.2 {b} ∧ G.conn D.2 c d then 1 else 0) -
        ∑ D, pairWeight p D * ((if G.conn D.2 a b then 0 else 1) *
          if c ∉ G.cluster D.2 {a} ∪ G.cluster D.2 {b} ∧
            d ∉ G.cluster D.2 {a} ∪ G.cluster D.2 {b} ∧ G.conn D.2 c d then 1 else 0) =
      ∑ D, pairWeight p D * ((if G.conn D.2 a b then 0 else 1) *
        if G.conn D.2 c d then 1 else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun D _ => ?_
    by_cases h : G.conn D.2 a b
    · simp [h]
    · rw [← G.indicator_off_clusters h]
      simp only [h, ↓reduceIte]
      ring
  rw [bernCov, hs, h1, h2, h3, h5, h0, h4]
  ring

end Percolation.Network
