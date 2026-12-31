/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Reimer
public import Percolation.Giant.PartitionMass
public import Percolation.Tools.Combinatorics.GraphPieces

/-!
# Tightness of the largest cluster

Outline: `GUIDE.md` §8.5.

Let `L₁ = (G.conn ω).nthMass w 1` be the largest mass of an open cluster of a multigraph `G`, for
nonnegative weights `w` on the vertices. The tail of `L₁` is submultiplicative: if `L₁` is at least
`(2k + 1) s`, then the event `L₁ ≥ s` occurs `k + 1` times disjointly, and the inequality of van den
Berg, Kesten and Reimer gives `P(L₁ ≥ (2k + 1) s) ≤ P(L₁ ≥ s) ^ (k + 1)`.

* `Network.mem_boxPow_of_topMass`: the largest open cluster of a bond network, if it is large,
  splits into `k + 1` large pieces with pairwise disjoint sets of edges, by
  `SimpleGraph.exists_disjoint_pieces` of `Tools/Combinatorics/GraphPieces`.
* `Network.bernProb_nthMass_one_ge_le_pow`, `Network.bernProb_nthMass_one_gt_le_pow`: the
  submultiplicative tails `P(L₁ ≥ (2k + 1) s) ≤ P(L₁ ≥ s) ^ (k + 1)` and
  `P(L₁ > (2k + 1) M) ≤ P(L₁ > M) ^ (k + 1)`.
* `Network.one_sub_mul_bernExp_nthMass_one_le`: if `P(L₁ > M) ≤ q`, then
  `(1 - q) E L₁ ≤ (1 + q) M`.
* `Network.bernProb_nthMass_one_lt_le`: the lower tail `P(L₁ < δ E L₁) ≤ 2 δ / (1 + δ)`.
-/

@[expose] public section

open BernoulliCube Finset Function

namespace Percolation.Network

variable {V E : Type*} (G : Network V E)

/-! ### From the open graph to the hyperedges -/

open Classical in
/-- The open hyperedges that carry an edge of `K`: the hyperedges `e` with `ω e = true` whose
members contain both ends of an edge of `K` with two different ends. -/
noncomputable def edgeLabels [Fintype E] (ω : E → Bool) (K : Finset (Sym2 V)) : Finset E :=
  {e | ω e = true ∧ ∃ z ∈ K, ¬z.IsDiag ∧ ∀ v ∈ z, v ∈ G.members e}

variable {G}

/-- Membership in `edgeLabels`. -/
theorem mem_edgeLabels [Fintype E] {ω : E → Bool} {K : Finset (Sym2 V)} {e : E} :
    e ∈ G.edgeLabels ω K ↔ ω e = true ∧ ∃ z ∈ K, ¬z.IsDiag ∧ ∀ v ∈ z, v ∈ G.members e := by
  simp [edgeLabels]

/-- Two pairs with different ends inside a set of at most two points are equal. -/
private theorem sym2_eq_of_card_le_two {M : Finset V} (hM : #M ≤ 2)
    {z z' : Sym2 V} (hz : ¬z.IsDiag) (hzM : ∀ v ∈ z, v ∈ M) (hz' : ¬z'.IsDiag)
    (hz'M : ∀ v ∈ z', v ∈ M) : z = z' := by
  classical
  induction z using Sym2.ind with
  | _ a b =>
  induction z' using Sym2.ind with
  | _ c d =>
  rw [Sym2.mk_isDiag_iff] at hz hz'
  have hab : ({a, b} : Finset V) = M := by
    refine eq_of_subset_of_card_le (fun v hv => ?_) (by rw [card_pair hz]; exact hM)
    rcases mem_insert.1 hv with rfl | hv
    · exact hzM _ (Sym2.mem_mk_left _ _)
    · exact (mem_singleton.1 hv) ▸ hzM _ (Sym2.mem_mk_right _ _)
  have hc : c ∈ ({a, b} : Finset V) := hab ▸ hz'M c (Sym2.mem_mk_left c d)
  have hd : d ∈ ({a, b} : Finset V) := hab ▸ hz'M d (Sym2.mem_mk_right c d)
  simp only [mem_insert, mem_singleton] at hc hd
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · exact absurd rfl hz'
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hz'

/-- In a bond network, disjoint sets of edges are carried by disjoint sets of hyperedges: a
hyperedge with at most two members carries at most one edge. -/
theorem IsBond.disjoint_edgeLabels [Fintype E] (hG : G.IsBond) (ω : E → Bool)
    {K K' : Finset (Sym2 V)} (h : Disjoint K K') :
    Disjoint (G.edgeLabels ω K) (G.edgeLabels ω K') := by
  classical
  refine Finset.disjoint_left.2 fun e he he' => ?_
  obtain ⟨-, z, hz, hzd, hze⟩ := mem_edgeLabels.1 he
  obtain ⟨-, z', hz', hzd', hze'⟩ := mem_edgeLabels.1 he'
  obtain rfl : z = z' := sym2_eq_of_card_le_two (hG e) hzd hze hzd' hze'
  exact Finset.disjoint_left.1 h hz hz'

/-- Two vertices joined by edges of the open graph in `K` are joined by the hyperedges that carry
these edges. -/
theorem conn_edgeLabels_of_reachable [Fintype E] [DecidableEq E] {ω : E → Bool}
    {K : Finset (Sym2 V)}
    (hK : ∀ z ∈ K, z ∈ (G.openGraph ω).edgeSet) {x y : V}
    (h : (SimpleGraph.fromEdgeSet (K : Set (Sym2 V))).Reachable x y) :
    G.conn (fun e => decide (e ∈ G.edgeLabels ω K)) x y := by
  rw [conn_iff_reachable]
  refine h.mono fun a b hab => ?_
  obtain ⟨hzK, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hab
  have hab' := hK _ hzK
  rw [SimpleGraph.mem_edgeSet, openGraph_adj] at hab'
  obtain ⟨-, e, he, ha, hb⟩ := hab'
  refine (openGraph_adj G).2 ⟨hne, e, decide_eq_true (mem_edgeLabels.2 ⟨he, s(a, b), hzK,
    Sym2.mk_isDiag_iff.not.2 hne, fun v hv => ?_⟩), ha, hb⟩
  rcases Sym2.mem_iff.1 hv with rfl | rfl
  · exact ha
  · exact hb

/-- An open cluster induces a connected subgraph of the open graph. -/
theorem connected_induce_cluster [Fintype V] (ω : E → Bool) (u : V) :
    ((G.openGraph ω).induce (G.cluster ω {u} : Set V)).Connected := by
  classical
  refine SimpleGraph.induce_connected_of_patches u
    (mem_cluster.2 ⟨u, mem_singleton_self u, (G.conn ω).refl' u⟩) fun {v} hv => ?_
  obtain ⟨_, hu, huv⟩ := mem_cluster.1 hv
  obtain rfl := mem_singleton.1 hu
  obtain ⟨q⟩ := (conn_iff_reachable G).1 huv
  refine ⟨{x | x ∈ q.support}, fun x hx => mem_cluster.2 ⟨_, mem_singleton_self _,
    (conn_iff_reachable G).2 ⟨q.takeUntil x hx⟩⟩, q.start_mem_support, q.end_mem_support, ?_⟩
  exact q.connected_induce_support.preconnected _ _

/-! ### Disjoint occurrence of large clusters -/

/-- The event that the largest cluster has a mass with the increasing property `P` is
increasing. -/
theorem isUpperSet_setOf_topMass [Fintype V] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {P : ℝ → Prop}
    (hP : Monotone P) : IsUpperSet {ω | P ((G.conn ω).topMass w 1)} :=
  fun _ _ h hω => hP (Setoid.topMass_mono hw (G.conn_mono h) le_rfl) hω

/-- **Disjoint occurrence of large clusters.** Let `P` be an increasing predicate on the reals with
`a ≤ s` whenever `P a` fails. If the largest cluster of a bond network has a mass `L₁` with
`P (L₁ - 2 k s)`, then the event `P (L₁)` occurs `k + 1` times disjointly. -/
theorem mem_boxPow_of_topMass [Fintype V] [Finite E] (hG : G.IsBond)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {P : ℝ → Prop} (hP : Monotone P) {s : ℝ} (hs : 0 ≤ s)
    (hPs : ∀ a, ¬P a → a ≤ s) {k : ℕ} {ω : E → Bool}
    (h : P ((G.conn ω).topMass w 1 - 2 * k * s)) :
    ω ∈ boxPow {ω | P ((G.conn ω).topMass w 1)} (k + 1) := by
  classical
  have := Fintype.ofFinite E
  rw [boxPow, IsUpperSet.mem_boxAll_iff fun _ => G.isUpperSet_setOf_topMass hw hP]
  -- the value of `P` at the configuration with all hyperedges closed
  set L₀ := (G.conn fun _ => false).topMass w 1
  have hL₀ : 0 ≤ L₀ := Setoid.topMass_nonneg 1
  by_cases h0 : P L₀
  · refine ⟨fun _ => ∅, fun i j _ => disjoint_empty_left _, fun i => ⟨by simp, ?_⟩⟩
    have : (fun e => decide (e ∈ (∅ : Finset E))) = fun _ => false := by
      ext e
      simp
    rw [Set.mem_ofPred_eq, this]
    exact h0
  have hP0 : ¬P 0 := fun h => h0 (hP hL₀ h)
  have hwv : ∀ ω' : E → Bool, ∀ v, w v ≤ (G.conn ω').mass w {v} := fun ω' v => by
    rw [Setoid.mass_conn]
    exact single_le_sum (fun x _ => hw x) (subset_cluster G ω' {v} (mem_singleton_self v))
  have hsmall : ∀ v, ¬P (w v) := fun v hv =>
    h0 (hP ((hwv _ v).trans (Setoid.mass_singleton_le_topMass_one v)) hv)
  obtain ⟨U, hU1, hU⟩ := (G.conn ω).exists_mass_eq_topMass w 1
  obtain ⟨u, rfl⟩ : ∃ u, U = {u} := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hU1 with hU0 | hU1
    · rw [card_eq_zero.1 hU0, Setoid.mass_empty] at hU
      rw [← hU] at h
      have : (0 : ℝ) ≤ 2 * k * s := by positivity
      exact absurd (hP (by linarith) h) hP0
    · exact card_eq_one.1 hU1
  rw [← hU, Setoid.mass_conn] at h
  obtain ⟨K, D, hK, -, hKD⟩ := SimpleGraph.exists_disjoint_pieces
    (G.connected_induce_cluster ω u) hw hP hs hPs (fun v _ => hsmall v) k h
  refine ⟨fun i => G.edgeLabels ω (K i), fun i j hij => hG.disjoint_edgeLabels ω (hK hij),
    fun i => ⟨fun e he => (mem_edgeLabels.1 he).1, ?_⟩⟩
  obtain ⟨hKe, -, hPD, hreach⟩ := hKD i
  obtain ⟨x, hx⟩ : (D i).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro hD
    rw [hD, sum_empty] at hPD
    exact hP0 hPD
  refine hP ((sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => hw y).trans
    ((Setoid.mass_conn w G _ {x}).symm.le.trans (Setoid.mass_singleton_le_topMass_one x))) hPD
  exact mem_cluster.2 ⟨x, mem_singleton_self x, conn_edgeLabels_of_reachable
    (fun z hz => (hKe z hz).1) (hreach x hx y hy)⟩

/-! ### Tails and mean of the largest cluster -/

variable [Fintype V] [Fintype E] [DecidableEq E] {p : E → ℝ} {w : V → ℝ}

/-- **Submultiplicative tail of the largest cluster** in a multigraph:
`P(L₁ ≥ (2 k + 1) s) ≤ P(L₁ ≥ s) ^ (k + 1)`. -/
theorem bernProb_nthMass_one_ge_le_pow (hG : G.IsBond) (hp : IsBias p) (hw : ∀ v, 0 ≤ w v)
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    bernProb p {ω | (2 * k + 1) * s ≤ (G.conn ω).nthMass w 1} ≤
      bernProb p {ω | s ≤ (G.conn ω).nthMass w 1} ^ (k + 1) := by
  have hsub : {ω | (2 * k + 1) * s ≤ (G.conn ω).nthMass w 1} ⊆
      boxPow {ω | s ≤ (G.conn ω).topMass w 1} (k + 1) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Setoid.nthMass_one] at hω
    have h2 : s ≤ (G.conn ω).topMass w 1 - 2 * k * s := by linarith
    exact mem_boxPow_of_topMass hG hw (P := (s ≤ ·)) (fun a b hab h => h.trans hab) hs.le
      (fun a h => le_of_lt (not_le.1 h)) h2
  have hset : {ω | s ≤ (G.conn ω).nthMass w 1} = {ω | s ≤ (G.conn ω).topMass w 1} := by
    simp only [Setoid.nthMass_one]
  rw [hset]
  exact (bernProb_mono hp hsub).trans (bernProb_boxPow_le_pow hp _ _)

/-- **Submultiplicative strict tail of the largest cluster** in a multigraph:
`P(L₁ > (2 k + 1) M) ≤ P(L₁ > M) ^ (k + 1)`. -/
theorem bernProb_nthMass_one_gt_le_pow (hG : G.IsBond) (hp : IsBias p) (hw : ∀ v, 0 ≤ w v)
    {M : ℝ} (hM : 0 ≤ M) (k : ℕ) :
    bernProb p {ω | (2 * k + 1) * M < (G.conn ω).nthMass w 1} ≤
      bernProb p {ω | M < (G.conn ω).nthMass w 1} ^ (k + 1) := by
  have hsub : {ω | (2 * k + 1) * M < (G.conn ω).nthMass w 1} ⊆
      boxPow {ω | M < (G.conn ω).topMass w 1} (k + 1) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Setoid.nthMass_one] at hω
    have h2 : M < (G.conn ω).topMass w 1 - 2 * k * M := by linarith
    exact mem_boxPow_of_topMass hG hw (P := (M < ·)) (fun a b hab h => lt_of_lt_of_le h hab)
      hM (fun a h => not_lt.1 h) h2
  have hset : {ω | M < (G.conn ω).nthMass w 1} = {ω | M < (G.conn ω).topMass w 1} := by
    simp only [Setoid.nthMass_one]
  rw [hset]
  exact (bernProb_mono hp hsub).trans (bernProb_boxPow_le_pow hp _ _)

/-- A real `L ≤ (2N + 1) M` is at most `M` plus `2 M` times the number of odd multiples
`(2k + 1) M`, `k < N`, that lie below `L`. -/
private theorem le_add_sum_ite_of_le {M L : ℝ} (N : ℕ) (hM : 0 < M)
    (hL : L ≤ (2 * N + 1) * M) :
    L ≤ M + 2 * M * ∑ k ∈ range N,
      (if (2 * (k : ℝ) + 1) * M < L then (1 : ℝ) else 0) := by
  rw [Finset.sum_boole]
  by_contra hlt
  replace hlt := not_le.1 hlt
  generalize hS : (range N).filter (fun k : ℕ => (2 * (k : ℝ) + 1) * M < L) = S at hlt
  generalize hj' : S.card = j at hlt
  have hj : (2 * (j : ℝ) + 1) * M < L := by linarith
  have hjN : j < N := by
    by_contra h'
    have h'' : (N : ℝ) * M ≤ (j : ℝ) * M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.1 h') hM.le
    linarith
  have hsub : range (j + 1) ⊆ (range N).filter (fun k : ℕ => (2 * (k : ℝ) + 1) * M < L) := by
    intro k hk
    rw [mem_range] at hk
    rw [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    have hkj : (k : ℝ) ≤ j := by exact_mod_cast (by omega : k ≤ j)
    have h'' : (2 * (k : ℝ) + 1) * M ≤ (2 * (j : ℝ) + 1) * M :=
      mul_le_mul_of_nonneg_right (by linarith) hM.le
    linarith
  have hcard := card_le_card hsub
  rw [card_range, hS, hj'] at hcard
  omega

/-- The geometric identity `(1 - q) ∑_{k < N} q ^ (k + 1) = q - q ^ (N + 1)`. -/
private theorem one_sub_mul_sum_pow_succ (q : ℝ) (N : ℕ) :
    (1 - q) * ∑ k ∈ range N, q ^ (k + 1) = q - q ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

/-- **The mean of the largest cluster and a quantile**: if `P(L₁ > M) ≤ q`, then
`(1 - q) E L₁ ≤ (1 + q) M`. -/
theorem one_sub_mul_bernExp_nthMass_one_le (hG : G.IsBond) (hp : IsBias p) (hw : ∀ v, 0 ≤ w v)
    {M q : ℝ} (hM : 0 ≤ M) (hq : bernProb p {ω | M < (G.conn ω).nthMass w 1} ≤ q) :
    (1 - q) * bernExp p (fun ω => (G.conn ω).nthMass w 1) ≤ (1 + q) * M := by
  have hE : 0 ≤ bernExp p (fun ω => (G.conn ω).nthMass w 1) :=
    bernExp_nonneg hp fun ω => Setoid.nthMass_nonneg hw 1
  have hq0 : 0 ≤ q := (bernProb_nonneg hp _).trans hq
  rcases le_or_gt 1 q with h1 | h1
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hE).trans
      (mul_nonneg (by linarith) hM)
  rcases hM.eq_or_lt with hM0 | hMpos
  · subst hM0
    have h2 := bernProb_nthMass_one_gt_le_pow hG hp hw (le_refl (0 : ℝ)) 1
    simp only [mul_zero] at h2
    have h2' : bernProb p {ω | 0 < (G.conn ω).nthMass w 1} ≤
        bernProb p {ω | 0 < (G.conn ω).nthMass w 1} ^ 2 := h2
    have hπ0 : bernProb p {ω | 0 < (G.conn ω).nthMass w 1} = 0 := by
      set π := bernProb p {ω | 0 < (G.conn ω).nthMass w 1}
      refine le_antisymm (not_lt.1 fun hpos => lt_irrefl π ?_) (bernProb_nonneg hp _)
      calc π ≤ π ^ 2 := h2'
        _ = π * π := sq π
        _ < π * 1 := mul_lt_mul_of_pos_left (hq.trans_lt h1) hpos
        _ = π := mul_one π
    have hpt : ∀ ω, (G.conn ω).nthMass w 1 ≤
        (∑ v, w v) * (if 0 < (G.conn ω).nthMass w 1 then (1 : ℝ) else 0) := by
      intro ω
      have hle : (G.conn ω).nthMass w 1 ≤ ∑ v, w v := by
        rw [Setoid.nthMass_one]
        exact Setoid.topMass_le_sum hw 1
      split_ifs with h
      · rw [mul_one]
        exact hle
      · have h' := not_lt.1 h
        rw [mul_zero]
        exact h'
    have hind : bernExp p (fun ω => if 0 < (G.conn ω).nthMass w 1 then (1 : ℝ) else 0) =
        bernProb p {ω | 0 < (G.conn ω).nthMass w 1} := bernExp_ite_one p _
    have hEW := bernExp_mono hp hpt
    rw [bernExp_const_mul, hind, hπ0, mul_zero] at hEW
    rw [mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hEW
  · obtain ⟨N, hN⟩ := exists_nat_ge ((∑ v, w v) / M)
    have hWN : ∑ v, w v ≤ N * M := (div_le_iff₀ hMpos).1 hN
    have hL : ∀ ω, (G.conn ω).nthMass w 1 ≤ (2 * (N : ℝ) + 1) * M := by
      intro ω
      rw [Setoid.nthMass_one]
      have h1' := Setoid.topMass_le_sum (r := G.conn ω) hw 1
      linarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hMpos.le]
    have hpt : ∀ ω, (G.conn ω).nthMass w 1 ≤ M + 2 * M *
        ∑ k ∈ range N,
          (if (2 * (k : ℝ) + 1) * M < (G.conn ω).nthMass w 1 then (1 : ℝ) else 0) :=
      fun ω => le_add_sum_ite_of_le N hMpos (hL ω)
    have hEN := bernExp_mono hp hpt
    have hexp : bernExp p (fun ω => M + 2 * M *
        ∑ k ∈ range N,
          (if (2 * (k : ℝ) + 1) * M < (G.conn ω).nthMass w 1 then (1 : ℝ) else 0))
        = M + 2 * M * ∑ k ∈ range N,
          bernProb p {ω | (2 * (k : ℝ) + 1) * M < (G.conn ω).nthMass w 1} := by
      simp only [bernExp_add, bernExp_const, bernExp_const_mul, bernExp_finset_sum,
        bernExp_ite_one]
    have hsum : ∑ k ∈ range N,
        bernProb p {ω | (2 * (k : ℝ) + 1) * M < (G.conn ω).nthMass w 1}
        ≤ ∑ k ∈ range N, q ^ (k + 1) := by
      apply sum_le_sum
      intro k _
      have h := bernProb_nthMass_one_gt_le_pow hG hp hw hMpos.le k
      exact h.trans (pow_le_pow_left₀ (bernProb_nonneg hp _) hq (k + 1))
    have h3 := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ 2 * M)
    have hEN' : bernExp p (fun ω => (G.conn ω).nthMass w 1) ≤
        M + 2 * M * ∑ k ∈ range N, q ^ (k + 1) := by
      linarith [hEN.trans_eq hexp]
    have hg := one_sub_mul_sum_pow_succ q N
    have hpow : 0 ≤ q ^ (N + 1) := pow_nonneg hq0 _
    have h4 := mul_le_mul_of_nonneg_left hEN' (by linarith : (0 : ℝ) ≤ 1 - q)
    have h5 : (1 - q) * (M + 2 * M * ∑ k ∈ range N, q ^ (k + 1)) =
        (1 + q) * M - 2 * M * q ^ (N + 1) := by
      rw [mul_add, mul_left_comm, hg]
      ring
    linarith [mul_nonneg hMpos.le hpow]

/-- **Lower tail of the largest cluster**: `P(L₁ < δ E L₁) ≤ 2 δ / (1 + δ)` in every multigraph. -/
theorem bernProb_nthMass_one_lt_le (hG : G.IsBond) (hp : IsBias p) (hw : ∀ v, 0 ≤ w v)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    bernProb p {ω | (G.conn ω).nthMass w 1 < δ * bernExp p fun ω => (G.conn ω).nthMass w 1} ≤
      2 * δ / (1 + δ) := by
  rcases le_or_gt 1 δ with h1 | h1
  · have hle : 1 ≤ 2 * δ / (1 + δ) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    exact (bernProb_le_one hp _).trans hle
  obtain ⟨m, hm⟩ : ∃ m, bernExp p (fun ω => (G.conn ω).nthMass w 1) = m := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ bernExp_nonneg hp fun ω => Setoid.nthMass_nonneg hw 1
  rw [hm]
  by_cases hA : ∃ ω, (G.conn ω).nthMass w 1 < δ * m
  swap
  · have hempty : {ω | (G.conn ω).nthMass w 1 < δ * m} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hA ⟨ω, h⟩
    rw [hempty, bernProb_empty]
    exact div_nonneg (by linarith) (by linarith)
  obtain ⟨ω1, hω1⟩ := hA
  have hne : (Finset.univ.filter fun ω : E → Bool =>
      (G.conn ω).nthMass w 1 < δ * m).Nonempty :=
    ⟨ω1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hω1⟩⟩
  obtain ⟨ω0, hω0, hmax⟩ := Finset.exists_max_image _ (fun ω => (G.conn ω).nthMass w 1) hne
  have hω0' : (G.conn ω0).nthMass w 1 < δ * m := (Finset.mem_filter.1 hω0).2
  obtain ⟨M, hMdef⟩ : ∃ M, (G.conn ω0).nthMass w 1 = M := ⟨_, rfl⟩
  have hMnn : 0 ≤ M := hMdef ▸ Setoid.nthMass_nonneg hw 1
  have hMlt : M < δ * m := hMdef ▸ hω0'
  have hmax' : ∀ ω, (G.conn ω).nthMass w 1 < δ * m → (G.conn ω).nthMass w 1 ≤ M :=
    fun ω hc =>
    hMdef ▸ hmax ω (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
  have hset : {ω | M < (G.conn ω).nthMass w 1} = {ω | (G.conn ω).nthMass w 1 < δ * m}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hc
      have := hmax' ω (not_le.1 hc)
      linarith
    · linarith
  have hcompl : bernProb p {ω | M < (G.conn ω).nthMass w 1} =
      1 - bernProb p {ω | (G.conn ω).nthMass w 1 < δ * m} := by
    rw [hset, bernProb_compl]
  have hπ1 : bernProb p {ω | (G.conn ω).nthMass w 1 < δ * m} ≤ 1 := bernProb_le_one hp _
  have h3 := one_sub_mul_bernExp_nthMass_one_le hG hp hw hMnn hcompl.le
  rw [hm] at h3
  obtain ⟨π, hπ⟩ : ∃ π, bernProb p {ω | (G.conn ω).nthMass w 1 < δ * m} = π :=
    ⟨_, rfl⟩
  rw [hπ] at hπ1 hcompl h3 ⊢
  have hmpos : 0 < m := pos_of_mul_pos_right (hMnn.trans_lt hMlt) hδ
  have h4 := mul_le_mul_of_nonneg_left hMlt.le (by linarith : (0 : ℝ) ≤ 2 - π)
  have h5 : π * m ≤ (2 - π) * (δ * m) :=
    calc π * m = (1 - (1 - π)) * m := by ring
      _ ≤ (1 + (1 - π)) * M := h3
      _ = (2 - π) * M := by ring
      _ ≤ _ := h4
  have h6 : π ≤ (2 - π) * δ := le_of_mul_le_mul_right (by linarith [h5]) hmpos
  rw [le_div_iff₀ (by linarith)]
  linarith

end Percolation.Network
