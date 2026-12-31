/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.FourPoint.Separating

/-!
# The near-miss bounds

Outline: `GUIDE.md` §9.2.

Let `a, b, c, d` be vertices of a bond network, `v` the covariance of the connections `a ∼ b` and
`c ∼ d`, `X` the event of a crossing, `ε = P(X)`, and `C(u)` the cluster of `u`. Fewer than `|C(a)|`
edges separate `a` from another vertex of its cluster (`Network.card_separatingEdges_lt`), so the
bounds of `Percolation.FourPoint.Separating` by the numbers of separating edges give bounds by the
sizes of the clusters:

* `Network.bernCov_le_bernExp_crossing`: `v ≤ E[w; X]` with
  `w = 2 |C(a)| |C(b)| - |C(a)| - |C(b)| + 1`;
* `Network.bernExp_crossing_le`: `E[w; X] ≤ n ^ 2 ε / 2` on `n` vertices;
* `Network.bernProb_source_mul_le`: `τ_a τ_b ≤ E[|C(b)| (|C(a)| - 1); X]`, where `τ_z` is the
  probability that `c ∼ d`, but not after the deletion of `z`, and `a ≁ b`: a red source of `a` and
  a blue source of `b` have the roles `(b, a; c, d)` or `(b, a; d, c)`;
* `Network.bernExp_crossing_source_le`: `E[|C(b)| (|C(a)| - 1); X] ≤ n ^ 2 ε / 4`;
* `Network.IsBond.bernCov_le_two_mul_sq_mul`: `v ≤ 2 (m + 2) ^ 2 ε` with `m` random edges, a weaker
  form of `Network.bernCov_le_of_card_randomEdges_le`.

The four vertices need not be distinct.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} {G : Network V E} [Fintype V]

variable (G) in
/-- When `a` and `b` are not joined, their clusters have at least one vertex each and at most `n`
together. -/
theorem card_cluster_bounds {ω : E → Bool} {a b : V} (h : ¬G.conn ω a b) :
    1 ≤ ((G.cluster ω {a}).card : ℝ) ∧ 1 ≤ ((G.cluster ω {b}).card : ℝ) ∧
      ((G.cluster ω {a}).card + (G.cluster ω {b}).card : ℝ) ≤ Fintype.card V := by
  classical
  have hpos : ∀ u : V, 1 ≤ ((G.cluster ω {u}).card : ℝ) := fun u => by
    exact_mod_cast G.card_cluster_singleton_pos ω u
  refine ⟨hpos a, hpos b, ?_⟩
  rw [← Nat.cast_add, ← Finset.card_union_of_disjoint (disjoint_cluster_singleton.2 h)]
  exact_mod_cast Finset.card_le_univ _

variable [Fintype E] [DecidableEq E]

variable (G) in
/-- **Near misses control the covariance**: in bond percolation `v ≤ E[w; X]`, where `X` is the
crossing event and `w = 2 |C(a)| |C(b)| - |C(a)| - |C(b)| + 1`. -/
theorem bernCov_le_bernExp_crossing (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (a b c d : V) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) ≤
      bernExp p ({ω | IsCrossing (G.conn ω) a b c d}.indicator fun ω =>
        2 * ((G.cluster ω {a}).card : ℝ) * (G.cluster ω {b}).card - (G.cluster ω {a}).card -
          (G.cluster ω {b}).card + 1) := by
  refine (bernCov_le_bernExp_separating hG hp a b c d).trans (bernExp_mono hp fun ω => ?_)
  by_cases hX : IsCrossing (G.conn ω) a b c d
  · rw [Set.indicator_of_mem (by exact hX), Set.indicator_of_mem (by exact hX)]
    have ha : (G.sepCount p ω a c d + 1 : ℝ) ≤ #(G.cluster ω {a}) := by
      exact_mod_cast sepCount_lt_card_cluster p (hX.2.imp And.left And.left)
    have hb : (G.sepCount p ω b c d + 1 : ℝ) ≤ #(G.cluster ω {b}) := by
      exact_mod_cast sepCount_lt_card_cluster p (hX.2.symm.imp And.right And.right)
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb),
      (Nat.cast_nonneg (G.sepCount p ω a c d) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (G.sepCount p ω b c d) : (0 : ℝ) ≤ _)]
  · rw [Set.indicator_of_notMem (by exact hX), Set.indicator_of_notMem (by exact hX)]

variable (G) in
/-- On `n` vertices, `E[w; X] ≤ n ^ 2 ε / 2`: on the crossing event the clusters of `a` and `b`
are disjoint, so `w ≤ 2 |C(a)| |C(b)| ≤ (|C(a)| + |C(b)|) ^ 2 / 2 ≤ n ^ 2 / 2`. -/
theorem bernExp_crossing_le {p : E → ℝ} (hp : IsBias p) (a b c d : V) :
    bernExp p ({ω | IsCrossing (G.conn ω) a b c d}.indicator fun ω =>
        2 * ((G.cluster ω {a}).card : ℝ) * (G.cluster ω {b}).card - (G.cluster ω {a}).card -
          (G.cluster ω {b}).card + 1) ≤
      (Fintype.card V : ℝ) ^ 2 / 2 * bernProb p {ω | IsCrossing (G.conn ω) a b c d} := by
  rw [← bernExp_indicator_const]
  refine bernExp_mono hp fun ω => ?_
  by_cases hX : IsCrossing (G.conn ω) a b c d
  · have hXm : ω ∈ {ω | IsCrossing (G.conn ω) a b c d} := hX
    rw [Set.indicator_of_mem hXm, Set.indicator_of_mem hXm]
    obtain ⟨hA, hB, hn⟩ := G.card_cluster_bounds hX.1
    have h1 : ((G.cluster ω {a}).card + (G.cluster ω {b}).card : ℝ) ^ 2 ≤
        (Fintype.card V : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
    nlinarith [sq_nonneg (((G.cluster ω {a}).card : ℝ) - (G.cluster ω {b}).card)]
  · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem hX]

/-- On one configuration, the weights of the roles `(b, a; c, d)` and `(b, a; d, c)` add up to at
most `|C(b)| (|C(a)| - 1)` on the crossing event. -/
private theorem sepWeight_add_sepWeight_le (p : E → ℝ) (a b c d : V) (ω : E → Bool) :
    G.sepWeight p b a c d ω + G.sepWeight p b a d c ω ≤
      {ω | IsCrossing (G.conn ω) a b c d}.indicator (fun ω =>
        (#(G.cluster ω {b}) : ℝ) * (#(G.cluster ω {a}) - 1)) ω := by
  have hs : ∀ {u v : V}, G.conn ω u v → G.conn ω v u := fun h => (G.conn ω).symm' h
  have ht : ∀ {u v w : V}, G.conn ω u v → G.conn ω v w → G.conn ω u w :=
    fun h h' => (G.conn ω).trans' h h'
  -- the weight of one role, when `b ∼ z` and `a ∼ z'`
  have key : ∀ {z z' : V}, G.conn ω b z → G.conn ω a z' →
      (#(G.separatingEdges p ω a z') * (1 + #(G.separatingEdges p ω b z)) : ℝ) ≤
        #(G.cluster ω {b}) * (#(G.cluster ω {a}) - 1) := fun {z z'} hb ha => by
    have h1 : (#(G.separatingEdges p ω a z') + 1 : ℝ) ≤ #(G.cluster ω {a}) := by
      exact_mod_cast card_separatingEdges_lt ha
    have h2 : (#(G.separatingEdges p ω b z) + 1 : ℝ) ≤ #(G.cluster ω {b}) := by
      exact_mod_cast card_separatingEdges_lt hb
    rw [mul_comm, add_comm]
    exact mul_le_mul h2 (le_sub_iff_add_le.2 h1) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  simp only [sepWeight]
  by_cases hX : IsCrossing (G.conn ω) a b c d
  · rw [Set.indicator_of_mem (by exact hX)]
    obtain ⟨hab, ⟨hac, hbd⟩ | ⟨had, hbc⟩⟩ := hX
    · rw [ite_eq_right fun h => hab (ht hac (hs h.1)),
        ite_eq_left ⟨hbd, hac, fun h => hab (hs h)⟩, zero_add]
      exact key hbd hac
    · rw [ite_eq_left ⟨hbc, had, fun h => hab (hs h)⟩,
        ite_eq_right fun h => hab (ht had (hs h.1)), add_zero]
      exact key hbc had
  · rw [Set.indicator_of_notMem (by exact hX),
      ite_eq_right fun h => hX ⟨fun h' => h.2.2 (hs h'), .inr ⟨h.2.1, h.1⟩⟩,
      ite_eq_right fun h => hX ⟨fun h' => h.2.2 (hs h'), .inl ⟨h.2.1, h.1⟩⟩, add_zero]

variable (G) in
/-- **Near misses control the sources**: in bond percolation `τ_a τ_b ≤ E[|C(b)| (|C(a)| - 1); X]`,
where `τ_z` is the probability that `c ∼ d`, but not after the deletion of `z`, and `a ≁ b`. -/
theorem bernProb_source_mul_le [DecidableEq V] (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    (a b c d : V) :
    bernProb p {ω | G.conn ω c d ∧ ¬G.conn (G.avoid {a} ω) c d ∧ ¬G.conn ω a b} *
        bernProb p {ω | G.conn ω c d ∧ ¬G.conn (G.avoid {b} ω) c d ∧ ¬G.conn ω a b} ≤
      bernExp p ({ω | IsCrossing (G.conn ω) a b c d}.indicator fun ω =>
        ((G.cluster ω {b}).card : ℝ) * ((G.cluster ω {a}).card - 1)) := by
  classical
  rw [bernProb_def, bernProb_def, ← sum_pairWeight_mul]
  have hterm : ∀ D : Colouring E,
      {ω | G.conn ω c d ∧ ¬G.conn (G.avoid {a} ω) c d ∧ ¬G.conn ω a b}.indicator
          (1 : (E → Bool) → ℝ) D.1 *
        {ω | G.conn ω c d ∧ ¬G.conn (G.avoid {b} ω) c d ∧ ¬G.conn ω a b}.indicator
          (1 : (E → Bool) → ℝ) D.2 ≤
      (if G.Roles b a c d D then (1 : ℝ) else 0) + (if G.Roles b a d c D then (1 : ℝ) else 0) := by
    intro D
    by_cases hA : D.1 ∈ {ω | G.conn ω c d ∧ ¬G.conn (G.avoid {a} ω) c d ∧ ¬G.conn ω a b}
    · by_cases hB : D.2 ∈ {ω | G.conn ω c d ∧ ¬G.conn (G.avoid {b} ω) c d ∧ ¬G.conn ω a b}
      · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hB]
        obtain ⟨h₁, h₁a, -⟩ := hA
        obtain ⟨h₂, h₂b, h₂ab⟩ := hB
        rcases roles_of_isSplit hG (isSplit_of_source h₁ h₁a h₂ h₂b h₂ab) with h | h <;>
          simp only [Pi.one_apply, mul_one, h, ↓reduceIte] <;> split_ifs <;> norm_num
      · rw [Set.indicator_of_notMem hB, mul_zero]
        split_ifs <;> norm_num
    · rw [Set.indicator_of_notMem hA, zero_mul]
      split_ifs <;> norm_num
  calc _ ≤ ∑ D, pairWeight p D * ((if G.Roles b a c d D then (1 : ℝ) else 0) +
          (if G.Roles b a d c D then (1 : ℝ) else 0)) :=
        sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (hterm D) (pairWeight_nonneg hp D)
    _ = (∑ D, pairWeight p D * (if G.Roles b a c d D then (1 : ℝ) else 0)) +
          ∑ D, pairWeight p D * (if G.Roles b a d c D then (1 : ℝ) else 0) := by
        simp only [mul_add, sum_add_distrib]
    _ ≤ bernExp p (G.sepWeight p b a c d) + bernExp p (G.sepWeight p b a d c) :=
        add_le_add (sum_roles_le_sepWeight hG hp b a c d) (sum_roles_le_sepWeight hG hp b a d c)
    _ ≤ _ := by
        rw [← bernExp_add]
        exact bernExp_mono hp (sepWeight_add_sepWeight_le p a b c d)

variable (G) in
/-- On `n` vertices, `E[|C(b)| (|C(a)| - 1); X] ≤ n ^ 2 ε / 4`. -/
theorem bernExp_crossing_source_le {p : E → ℝ} (hp : IsBias p) (a b c d : V) :
    bernExp p ({ω | IsCrossing (G.conn ω) a b c d}.indicator fun ω =>
        ((G.cluster ω {b}).card : ℝ) * ((G.cluster ω {a}).card - 1)) ≤
      (Fintype.card V : ℝ) ^ 2 / 4 * bernProb p {ω | IsCrossing (G.conn ω) a b c d} := by
  rw [← bernExp_indicator_const]
  refine bernExp_mono hp fun ω => ?_
  by_cases hX : IsCrossing (G.conn ω) a b c d
  · have hXm : ω ∈ {ω | IsCrossing (G.conn ω) a b c d} := hX
    rw [Set.indicator_of_mem hXm, Set.indicator_of_mem hXm]
    obtain ⟨hA, hB, hn⟩ := G.card_cluster_bounds hX.1
    have h1 : ((G.cluster ω {a}).card + (G.cluster ω {b}).card : ℝ) ^ 2 ≤
        (Fintype.card V : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
    nlinarith [sq_nonneg (((G.cluster ω {a}).card : ℝ) - (G.cluster ω {b}).card)]
  · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem hX]

omit [Fintype V] in
/-- **Few random edges**, `v ≤ 2 (m + 2) ^ 2 ε`: in bond percolation with `m` random edges the
covariance of `a ∼ b` and `c ∼ d` is at most `2 (m + 2) ^ 2` times the probability of a crossing.
The factor of `Network.bernCov_le_of_card_randomEdges_le` is smaller. -/
theorem IsBond.bernCov_le_two_mul_sq_mul (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    (a b c d : V) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) ≤
      2 * ((randomEdges p).card + 2 : ℝ) ^ 2 * bernProb p {ω | IsCrossing (G.conn ω) a b c d} :=
  (bernCov_le_of_card_randomEdges_le hG hp a b c d le_rfl).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (bernProb_nonneg hp _))

end Percolation.Network
