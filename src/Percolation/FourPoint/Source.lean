/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.FourPoint.NearMiss

/-!
# Crossings, sources and near misses

Source: *Monotone Functions of Independent Bits*, the chapter on four points.

Let `a, b, c, d` be vertices of a network. A configuration is a crossing if `a` and `b` lie in
different clusters, and one of these clusters contains `c` and the other one `d` (`IsCrossing`).

* `Network.conn_union_newEdge_iff`, `Network.bernProb_conn_union_newEdge`: a new sure edge between
  `c` and `d` joins `a` and `b` if they were joined or the configuration is a crossing, so the
  probability of the connection grows by the probability of a crossing.
* `Network.IsSource`: for two independent copies, red and blue, the colourings in which `a, b` are
  not joined in blue, and `c, d` are joined in red, but only through both blue clusters.
* `Network.bernCov_le_sum_source`: the covariance of the events that `a, b` are joined and that
  `c, d` are joined is at most the probability of a source.
* `Network.exists_near_miss_of_source`: in a bond network, from a source without a blue crossing one
  stage leads to a colouring in which one or two edges with the wrong colour are missing for a red
  crossing.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} {G : Network V E}

/-! ### A new edge -/

section NewEdge

variable [DecidableEq V]

/-- **A new road**: with a new open edge between `c` and `d`, the vertices `a` and `b` are joined if
and only if they were joined before or the configuration is a crossing. -/
theorem conn_union_newEdge_iff (G : Network V E) (ω : E → Bool) (a b c d : V) :
    (G.union ⟨fun _ : Unit => {c, d}⟩).conn (Sum.elim ω fun _ => true) a b ↔
      G.conn ω a b ∨ IsCrossing (G.conn ω) a b c d := by
  have h : (⟨fun _ : Unit => {c, d}⟩ : Network V Unit).conn (fun _ => true) =
      Setoid.block {c, d} := by
    simp [conn_eq_iSup]
  rw [conn_union]
  change (G.conn ω ⊔ (⟨fun _ : Unit => {c, d}⟩ : Network V Unit).conn fun _ => true) a b ↔ _
  rw [h, Setoid.sup_block_pair_iff', IsCrossing, (G.conn ω).comm' (x := d) (y := b),
    (G.conn ω).comm' (x := c) (y := b)]
  tauto

variable [Fintype E] [DecidableEq E]

/-- **A new road**: a new sure edge between `c` and `d` raises the probability that `a` and `b` are
joined by the probability of a crossing. (A crossing for the pairs `a, b` and `c, d` is one for the
pairs `c, d` and `a, b`, `isCrossing_swap_pairs`.) -/
theorem bernProb_conn_union_newEdge (G : Network V E) (p : E → ℝ) (a b c d : V) :
    bernProb (Sum.elim p fun _ => 1)
        {ω | (G.union ⟨fun _ : Unit => {c, d}⟩).conn ω a b} =
      bernProb p {ω | G.conn ω a b} + bernProb p {ω | IsCrossing (G.conn ω) a b c d} := by
  have hd : Disjoint {ω : E → Bool | G.conn ω a b} {ω | IsCrossing (G.conn ω) a b c d} :=
    Set.disjoint_left.2 fun ω hω hX => hX.1 hω
  rw [bernProb_sumElim_one, ← bernProb_union_disjoint p hd]
  exact congrArg _ (Set.ext fun ω => G.conn_union_newEdge_iff ω a b c d)

end NewEdge

/-! ### Sources -/

section Source

variable [Fintype V] [DecidableEq V]

/-- **A source**: `a` and `b` are not joined in blue, and `c` and `d` are joined in red, but neither
after the deletion of the blue cluster of `a` nor after that of the blue cluster of `b`. -/
def IsSource (G : Network V E) (a b c d : V) (D : Colouring E) : Prop :=
  ¬G.conn D.2 a b ∧ G.conn D.1 c d ∧ ¬G.redJoinedOff c d (G.cluster D.2 {a}) D ∧
    ¬G.redJoinedOff c d (G.cluster D.2 {b}) D

/-- The sources are the colourings whose signed source is `1`. -/
theorem isSource_iff_signedSource_eq_one {a b c d : V} {D : Colouring E} :
    G.IsSource a b c d D ↔ G.signedSource a b c d D = 1 := by
  rw [signedSource_eq_one_iff, redJoinedOff_empty, IsSource]

open Classical in
/-- **Sources pay for the covariance**: the covariance of the events that `a, b` are joined and that
`c, d` are joined is at most the probability of a source, for two independent copies. -/
theorem bernCov_le_sum_source [Fintype E] [DecidableEq E] (G : Network V E) {p : E → ℝ}
    (hp : IsBias p) (a b c d : V) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) ≤
      ∑ D, pairWeight p D * if G.IsSource a b c d D then 1 else 0 := by
  rw [bernCov_eq_sum_signedSource]
  refine sum_le_sum fun D _ => mul_le_mul_of_nonneg_left ?_ (pairWeight_nonneg hp D)
  split_ifs with h
  · rw [isSource_iff_signedSource_eq_one.1 h, Int.cast_one]
  · rcases G.signedSource_mem a b c d D with h2 | h2 | h2
    · rw [h2]; norm_num
    · rw [h2]; norm_num
    · exact absurd (isSource_iff_signedSource_eq_one.2 h2) h

/-- **From a source to a near miss.** Let `D` be a source of a bond network without a blue crossing.
Then `a, b` and `c, d` can be named `x, y` and `z, z'` such that the stage with the steps
`(y, blue)`, `(z', red)`, `(x, blue)` explores three sets `L`, `S`, `M` with the following property.
Exchange the colours of the edges found from `L` and from `M`. In the new colouring `L`, `S`, `M`
are the red clusters of `y`, `z'`, `x`; some blue edge joins `L` and `S`; and either `z ∈ M`, or `z`
lies outside the three sets and some blue edge joins `M` and the red cluster of `z`. -/
theorem exists_near_miss_of_source (hG : G.IsBond) {a b c d : V} {D : Colouring E}
    (h : G.IsSource a b c d D) (hX : ¬IsCrossing (G.conn D.2) a b c d) :
    ∃ x y z z' : V, (x = a ∧ y = b ∨ x = b ∧ y = a) ∧ (z = c ∧ z' = d ∨ z = d ∧ z' = c) ∧
      ∃ L S M : Finset V, G.explore [(y, false), (z', true), (x, false)] ∅ D = [L, S, M] ∧
        ∃ D', D' = G.stage [(y, false), (z', true), (x, false)] {1, 3} D ∧
          G.cluster D'.1 {y} = L ∧ G.cluster D'.1 {z'} = S ∧ G.cluster D'.1 {x} = M ∧
          (∃ e, D'.2 e = true ∧ ¬Disjoint (G.members e) L ∧ ¬Disjoint (G.members e) S) ∧
          (z ∈ M ∨ z ∉ L ∪ S ∪ M ∧ ∃ e, D'.2 e = true ∧ ¬Disjoint (G.members e) M ∧
            ¬Disjoint (G.members e) (G.cluster D'.1 {z})) := by
  -- between different red clusters every open edge is blue
  have hblue {D' : Colouring E} {u w : V} (huw : ¬G.conn D'.1 u w)
      (hadj : G.Adjacent D' (G.cluster D'.1 {u}) (G.cluster D'.1 {w})) :
      ∃ e, D'.2 e = true ∧ ¬Disjoint (G.members e) (G.cluster D'.1 {u}) ∧
        ¬Disjoint (G.members e) (G.cluster D'.1 {w}) := by
    obtain ⟨e, hcol, hu, hw⟩ := hadj
    refine ⟨e, hcol.resolve_left fun h1 => ?_, hu, hw⟩
    obtain ⟨v, hv, hvw⟩ := not_disjoint_iff.1 hw
    exact disjoint_left.1 (disjoint_cluster_singleton.2 huw)
      (G.members_subset_cluster h1 hu hv) hvw
  have key {x y z z' : V} (hR : G.Roles x y z z' D) :
      ∃ L S M : Finset V, G.explore [(y, false), (z', true), (x, false)] ∅ D = [L, S, M] ∧
        ∃ D', D' = G.stage [(y, false), (z', true), (x, false)] {1, 3} D ∧
          G.cluster D'.1 {y} = L ∧ G.cluster D'.1 {z'} = S ∧ G.cluster D'.1 {x} = M ∧
          (∃ e, D'.2 e = true ∧ ¬Disjoint (G.members e) L ∧ ¬Disjoint (G.members e) S) ∧
          (z ∈ M ∨ z ∉ L ∪ S ∪ M ∧ ∃ e, D'.2 e = true ∧ ¬Disjoint (G.members e) M ∧
            ¬Disjoint (G.members e) (G.cluster D'.1 {z})) := by
    have hz' := hR.2.1
    have hx : x ∉ G.cluster D.2 {y} ∪ G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'} :=
      fun hm => (mem_union.1 hm).elim hR.2.2.2.2.1 hR.2.2.2.2.2.1
    have hL := cluster_stage_roles_y hz' hx
    have hS := cluster_stage_roles_z' hz' hx
    have hM := cluster_stage_roles_x hz' hx
    refine ⟨_, _, _, explore_roles hz' hx, _, rfl, hL, hS, hM, ?_, ?_⟩
    · have h' := (nearY_or_nearW_stage_of_roles hR).elim
        (fun hN => hblue (nearY_iff.1 hN).2.2.2.1 (nearY_iff.1 hN).2.2.2.2)
        fun hN => hblue (nearW_iff.1 hN).1.2.2.2.2.1 (nearW_iff.1 hN).2.2
      rwa [hL, hS] at h'
    · rcases nearY_or_nearW_stage_of_roles hR with hN | hN
      · exact .inl (hM ▸ mem_cluster_singleton.2 (nearY_iff.1 hN).1)
      · obtain ⟨⟨-, hxz, -, hyz, -, hzz'⟩, hadj, -⟩ := nearW_iff.1 hN
        have h' := hblue hxz hadj
        rw [hM] at h'
        have hn : z ∉ G.cluster (G.stage [(y, false), (z', true), (x, false)] {1, 3} D).1 {y} ∪
            G.cluster (G.stage [(y, false), (z', true), (x, false)] {1, 3} D).1 {z'} ∪
              G.cluster (G.stage [(y, false), (z', true), (x, false)] {1, 3} D).1 {x} := by
          simp only [mem_union, mem_cluster_singleton, not_or]
          exact ⟨⟨hyz, fun h => hzz' ((G.conn _).symm' h)⟩, hxz⟩
        rw [hL, hS, hM] at hn
        exact .inr ⟨hn, h'⟩
  rcases isSplit_of_signedSource_eq_one hG (isSource_iff_signedSource_eq_one.1 h) hX with
      hs | hs <;>
    rcases roles_of_isSplit hG hs with hR | hR
  · exact ⟨a, b, c, d, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, key hR⟩
  · exact ⟨a, b, d, c, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, key hR⟩
  · exact ⟨b, a, c, d, .inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, key hR⟩
  · exact ⟨b, a, d, c, .inr ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, key hR⟩

end Source

end Percolation.Network
