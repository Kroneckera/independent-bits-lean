/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.FourPoint.FairRestriction
public import Percolation.Influence.Explicit.Markers
public import Percolation.Influence.Explicit.OneLog

/-!
# The explicit influence bound

Outline: `GUIDE.md` §11.4.

Catalog: `docs/04-four-point-covariance-and-influences.md`, Theorem 4.1 (the explicit weaker
bound).

Let `I` be the sum of the influences of the random hyperedges on the event that two vertices of a
finite hyperedge network are joined, with at most `m` random hyperedges, all fair, and let
`b = ⌊log_{2 ^ 32} m⌋`.

**The parametric bound** (`Network.sq_sum_influence_randomEdges_le_cutDensity`): for `b ≥ 2 ^ 8`
and all cuts `1 ≤ D`, `D + 1 ≤ ρ`, `1 < β` with `ρ β ≤ b`,
`I ^ 2 ≤ 73500 m B / b`, `B = cutDensity b D ρ β`. The terminal arms bound `I` by the density of
the markers on the main scales (`Network.arms_le_half_sqrt`), the levels of
`Network.exists_levels_sum_bernProb_contacts_le` have the density `(3200 / 3) 5 b m B`, and the
reduction to the network core treats pinned hyperedges and hyperedges with many members.

**Three ranges of `m`** give `I ≤ 3000 √(m / ln m) / ln ln m` for every `m ≥ 3`
(`Network.sum_influence_le_three_thousand`):

* for `b < 2 ^ 8` the trivial bound `I ≤ √m` is stronger than `100 √(m / ln m)`;
* for `b ≥ 2 ^ 8` the bound with one logarithm is `I ≤ 100 √(m / ln m)`, and it is stronger than
  the claim as long as `ln ln m ≤ 30` (`Network.sum_influence_le_of_log_log_le`);
* for `ln ln m ≥ 30` the parametric bound applies with the cuts of `le_of_forall_cuts`.

**Consequences.** `Network.sum_influence_le_explicitInfluence`: `I ≤ explicitInfluence m` for every
`m`; `Network.sum_min_mul_influence_le_explicitInfluence`: for arbitrary probabilities `pᵢ`, by the
fair restriction, `∑ᵢ min (pᵢ, 1 - pᵢ) Iᵢ ≤ explicitInfluence m / 2`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

/-! ### The parametric bound for the core network -/

/-- The final arithmetic of the parametric bound: with `X = √(m B / b) ≥ 100` the second moment is
at most `(2385.2 b X) ^ 2`, and the arms give `I ≤ 271.1 X`. -/
private theorem sq_le_of_half_sqrt {I b m B Q : ℝ} (hb : 0 < b) (hI : 0 ≤ I)
    (hB : 10 ^ 4 ≤ m * B / b) (hQ : Q ≤ (3200 / 3) ^ 2 * (1 + 1 / 10 ^ 6) * (5 * b * m * B))
    (h : (1 - 1 / 10 ^ 6) * (5 * b * (22 / 25 * I - 21 / 10)) ≤ √Q / 2) :
    I ^ 2 ≤ 73500 * m * B / b := by
  obtain ⟨X, hX, hX2⟩ : ∃ X : ℝ, 100 ≤ X ∧ X ^ 2 = m * B / b :=
    ⟨√(m * B / b), Real.le_sqrt_of_sq_le (le_trans (by norm_num) hB),
      Real.sq_sqrt (le_trans (by norm_num) hB)⟩
  have hX0 : 0 ≤ X := by linarith
  have hroot : √Q ≤ 2385.2 * b * X := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, hQ.trans ?_⟩
    have e : b * m * B = b ^ 2 * X ^ 2 := by
      rw [hX2]
      field_simp
    calc (3200 / 3) ^ 2 * (1 + 1 / 10 ^ 6) * (5 * b * m * B)
        = (3200 / 3) ^ 2 * (1 + 1 / 10 ^ 6) * 5 * (b ^ 2 * X ^ 2) := by
          rw [← e]
          ring
      _ ≤ 2385.2 ^ 2 * (b ^ 2 * X ^ 2) := by
          gcongr
          norm_num
      _ = (2385.2 * b * X) ^ 2 := by ring
  have h1 : b * ((1 - 1 / 10 ^ 6) * (5 * (22 / 25 * I - 21 / 10))) ≤ b * (1192.6 * X) := by
    linarith only [h, hroot]
  have h2 : I ≤ 271.1 * X := by linarith only [le_of_mul_le_mul_left h1 hb, hX]
  calc I ^ 2 ≤ (271.1 * X) ^ 2 := pow_le_pow_left₀ hI h2 2
    _ = 271.1 ^ 2 * (m * B / b) := by rw [mul_pow, hX2]
    _ ≤ 73500 * (m * B / b) := by
        gcongr
        norm_num
    _ = 73500 * m * B / b := by ring

/-- `10 ^ 4 ≤ m B / b` for the density `B ≥ 3 / ρ ≥ 3 / b` of admissible cuts, since `b ^ 4 ≤ m`. -/
private theorem ten_pow_four_le_mul_cutDensity_div {m : ℕ} (hb : 2 ^ 8 ≤ Nat.log (2 ^ 32) m)
    {D ρ β : ℝ} (hD : 1 ≤ D) (hDρ : D + 1 ≤ ρ) (hβ : 1 < β) (hρβ : ρ * β ≤ Nat.log (2 ^ 32) m) :
    10 ^ 4 ≤ m * cutDensity (Nat.log (2 ^ 32) m) D ρ β / Nat.log (2 ^ 32) m := by
  have hbm : Nat.log (2 ^ 32) m ^ 4 ≤ m :=
    calc Nat.log (2 ^ 32) m ^ 4 ≤ (2 ^ Nat.log (2 ^ 32) m) ^ 4 :=
          Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4
      _ = 16 ^ Nat.log (2 ^ 32) m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ 16 ^ (8 * Nat.log (2 ^ 32) m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ m := sixteen_pow_log_le (pos_of_one_le_log (Nat.one_le_two_pow.trans hb)).ne'
  have hbR : (2 : ℝ) ^ 8 ≤ Nat.log (2 ^ 32) m := by exact_mod_cast hb
  have hbmR : (Nat.log (2 ^ 32) m : ℝ) ^ 4 ≤ m := by exact_mod_cast hbm
  generalize (Nat.log (2 ^ 32) m : ℝ) = b at *
  have hb0 : 0 < b := by linarith
  have hρ : 0 < ρ := by linarith
  have hB : 3 / b ≤ cutDensity b D ρ β :=
    (div_le_div_of_nonneg_left (by norm_num) hρ ((le_mul_of_one_le_right hρ.le hβ.le).trans
      hρβ)).trans (three_div_le_cutDensity hb0.le (by linarith) hβ.le)
  calc (10 : ℝ) ^ 4 ≤ 3 * b ^ 2 := by nlinarith
    _ = b ^ 4 * (3 / b) / b := by field_simp
    _ ≤ m * cutDensity b D ρ β / b := by gcongr

/-- **The two-logarithm bound with free cuts** for the core network. -/
theorem Network.sq_sum_influence_le_cutDensity {V E : Type*} [Finite V] [Fintype E]
    [DecidableEq E] (G : Network V E) {x y : V} {m : ℕ} (hE : Fintype.card E ≤ m)
    (hb : 2 ^ 8 ≤ Nat.log (2 ^ 32) m) (hmem : ∀ i, #(G.members i) ≤ m + 2) {D ρ β : ℝ}
    (hD : 1 ≤ D) (hDρ : D + 1 ≤ ρ) (hβ : 1 < β) (hρβ : ρ * β ≤ Nat.log (2 ^ 32) m) :
    (∑ i, influence (fun _ => 1 / 2) ({ω | G.conn ω x y}.indicator 1) i) ^ 2 ≤
      73500 * m * cutDensity (Nat.log (2 ^ 32) m) D ρ β / Nat.log (2 ^ 32) m := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨u, hu, hd⟩ := G.exists_levels_sum_bernProb_contacts_le x y hE hb hD hDρ hβ hρβ
  refine sq_le_of_half_sqrt (Nat.cast_pos.2 (Nat.one_le_two_pow.trans hb))
    (sum_nonneg fun i _ => influence_nonneg (fun _ => ⟨by norm_num, by norm_num⟩)
      (G.isUpperSet_setOf_conn x y).monotone_indicator_one i)
    (ten_pow_four_le_mul_cutDensity_div hb hD hDρ hβ hρβ) ?_
    (G.arms_le_half_sqrt (x := x) (y := y) hE hb hmem hu)
  calc _ ≤ ∑ j ∈ Ico (2 * Nat.log (2 ^ 32) m) (7 * Nat.log (2 ^ 32) m),
        3200 / 3 * (1 + 1 / 10 ^ 6) * ((4 : ℝ) ^ j * ∑ i, bernProb (fun _ => u j)
          {ω | 2 ≤ G.contacts (terminalMass x y m) 1 (16 ^ j) ω i}) := sum_le_sum fun j hj => ?_
    _ ≤ 3200 / 3 * (1 + 1 / 10 ^ 6) * (3200 / 3 * (5 * Nat.log (2 ^ 32) m * m *
          cutDensity (Nat.log (2 ^ 32) m) D ρ β)) := by
        rw [← mul_sum]
        gcongr
    _ = _ := by ring
  -- the window of the scale `j` has at least the length `3 / (3200 · 4 ^ j)`, and `4 ^ j ≥ 4 ^ 6`
  have hwin : (scaleHigh (1 / 2) j - u j)⁻¹ ≤ 3200 / 3 * 4 ^ j := by
    refine (inv_anti₀ (by positivity) ((scaleHigh_sub_scaleMid (1 / 2) j).symm.le.trans
      (sub_le_sub_left (hu j hj).2 _))).trans_eq ?_
    rw [inv_div]
    ring
  have h4 : (4 : ℝ) ^ 6 ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) (by
    have := (mem_Ico.1 hj).1
    omega)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun i _ => bernProb_nonneg
    (fun _ => ⟨(scaleLow_half_nonneg j).trans (hu j hj).1,
      (hu j hj).2.trans ((scaleMid_lt _ j).le.trans (by norm_num))⟩) _)

/-! ### Fair networks -/

section Fair

variable {V E : Type*} [Finite V] [Fintype E] [DecidableEq E] (G : Network V E)

/-- **The two-logarithm bound with free cuts**: in a finite hyperedge network whose random
hyperedges are fair, at most `m` of them, with `b = ⌊log_{2 ^ 32} m⌋ ≥ 2 ^ 8`, the influences on the
connection of two vertices satisfy `(∑ᵢ Iᵢ) ^ 2 ≤ 73500 m B / b`, `B = cutDensity b D ρ β`, for all
cuts `1 ≤ D`, `D + 1 ≤ ρ`, `1 < β` with `ρ β ≤ b`. -/
theorem Network.sq_sum_influence_randomEdges_le_cutDensity {p : E → ℝ}
    (hp : ∀ e, p e = 0 ∨ p e = 1 / 2 ∨ p e = 1) (x y : V) {m : ℕ} (hcard : #(randomEdges p) ≤ m)
    (hb : 2 ^ 8 ≤ Nat.log (2 ^ 32) m) {D ρ β : ℝ} (hD : 1 ≤ D) (hDρ : D + 1 ≤ ρ) (hβ : 1 < β)
    (hρβ : ρ * β ≤ Nat.log (2 ^ 32) m) :
    (∑ e ∈ randomEdges p, influence p ({ω | G.conn ω x y}.indicator 1) e) ^ 2 ≤
      73500 * m * cutDensity (Nat.log (2 ^ 32) m) D ρ β / Nat.log (2 ^ 32) m := by
  have hX : 0 ≤ 73500 * m * cutDensity (Nat.log (2 ^ 32) m) D ρ β / Nat.log (2 ^ 32) m := by
    have := cutDensity_nonneg (Nat.cast_nonneg (Nat.log (2 ^ 32) m)) (by linarith : 0 ≤ D)
      (by linarith : 0 ≤ ρ) hβ.le
    positivity
  have hpB : IsBias p := fun e => by rcases hp e with h | h | h <;> rw [h] <;> norm_num
  refine (Real.le_sqrt (sum_nonneg fun e _ => influence_nonneg hpB
    (G.isUpperSet_setOf_conn x y).monotone_indicator_one e) hX).1 ?_
  exact G.sum_influence_conn_le_of_core hp (by norm_num) (by norm_num) x y (Real.sqrt_nonneg _)
    fun G' hG' => Real.le_sqrt_of_sq_le <| G'.sq_sum_influence_le_cutDensity
      ((Fintype.card_coe _).trans_le hcard) hb (fun i => (hG' i).2.trans (by omega)) hD hDρ hβ hρβ

/-- **The explicit influence bound** for one network: in a finite hyperedge network whose random
hyperedges are fair, at most `m ≥ 3` of them, the influences on the connection of two vertices sum
to at most `3000 √(m / ln m) / ln ln m`. -/
theorem Network.sum_influence_le_three_thousand {p : E → ℝ}
    (hp : ∀ e, p e = 0 ∨ p e = 1 / 2 ∨ p e = 1) (x y : V) {m : ℕ} (hm : 3 ≤ m)
    (hcard : #(randomEdges p) ≤ m) :
    ∑ e ∈ randomEdges p, influence p ({ω | G.conn ω x y}.indicator 1) e ≤
      3000 * √(m / Real.log m) / Real.log (Real.log m) := by
  rcases le_total (Real.log (Real.log m)) 30 with h | h
  · exact G.sum_influence_le_of_log_log_le hp x y hm h hcard
  · exact le_of_forall_cuts h fun D ρ β h1 h2 h3 h4 =>
      G.sq_sum_influence_randomEdges_le_cutDensity hp x y hcard
        (two_pow_eight_le_natLog ((by norm_num : (9 : ℝ) ≤ 30).trans h)) h1 h2 h3 h4

end Fair

/-! ### Consequences -/

/-- The explicit influence bound as a function of every number `m` of random hyperedges:
`3000 √(m / ln m) / ln ln m` for `m ≥ 3`, and the trivial bound `m` for `m < 3`. -/
noncomputable def explicitInfluence (m : ℕ) : ℝ :=
  if 3 ≤ m then 3000 * √(m / Real.log m) / Real.log (Real.log m) else m

/-- `explicitInfluence m = 3000 √(m / ln m) / ln ln m` for `m ≥ 3`. -/
theorem explicitInfluence_of_le {m : ℕ} (hm : 3 ≤ m) :
    explicitInfluence m = 3000 * √(m / Real.log m) / Real.log (Real.log m) :=
  ite_eq_left hm

/-- `explicitInfluence m = m` for `m < 3`. -/
theorem explicitInfluence_of_lt {m : ℕ} (hm : m < 3) : explicitInfluence m = m :=
  ite_eq_right hm.not_ge

/-- The explicit influence bound is nonnegative. -/
theorem explicitInfluence_nonneg (m : ℕ) : 0 ≤ explicitInfluence m := by
  rcases le_or_gt 3 m with h | h
  · rw [explicitInfluence_of_le h]
    exact div_nonneg (by positivity)
      (Real.log_pos (Real.one_lt_log_of_three_le (Nat.ofNat_le_cast.2 h))).le
  · rw [explicitInfluence_of_lt h]
    exact Nat.cast_nonneg m

section Consequences

variable {V E : Type*} [Finite V] [Fintype E] [DecidableEq E] (G : Network V E)

/-- The influences of the random hyperedges of a fair network on a connection sum to at most
`explicitInfluence m` when there are at most `m` random hyperedges, for every `m`. -/
theorem Network.sum_influence_le_explicitInfluence {p : E → ℝ}
    (hp : ∀ e, p e = 0 ∨ p e = 1 / 2 ∨ p e = 1) (x y : V) {m : ℕ}
    (hcard : #(randomEdges p) ≤ m) :
    ∑ e ∈ randomEdges p, influence p ({ω | G.conn ω x y}.indicator 1) e ≤ explicitInfluence m := by
  rcases le_or_gt 3 m with h | h
  · rw [explicitInfluence_of_le h]
    exact G.sum_influence_le_three_thousand hp x y h hcard
  · rw [explicitInfluence_of_lt h]
    refine (G.sum_influence_le_sqrt hp x y hcard).trans
      ((Real.sqrt_le_left (Nat.cast_nonneg m)).2 ?_)
    exact_mod_cast Nat.le_self_pow two_ne_zero m

/-- **The explicit bound for arbitrary probabilities** (the fair restriction): in a finite hyperedge
network with at most `m` random hyperedges, the influences on the connection of `x` and `y` satisfy
`∑ᵢ min (pᵢ, 1 - pᵢ) Iᵢ ≤ explicitInfluence m / 2`. -/
theorem Network.sum_min_mul_influence_le_explicitInfluence {p : E → ℝ} (hp : IsBias p) (x y : V)
    {m : ℕ} (hcard : #(randomEdges p) ≤ m) :
    ∑ i, min (p i) (1 - p i) * influence p ({ω | G.conn ω x y}.indicator 1) i ≤
      explicitInfluence m / 2 := by
  refine sum_min_mul_influence_le_of_forall_fairBias hp _ fun σ hσ =>
    G.sum_influence_le_explicitInfluence (fairBias_eq σ) x y
      ((card_le_card fun i hi => ?_).trans hcard)
  rw [randomEdges_fairBias] at hi
  exact hσ i (mem_filter.1 hi).2

end Consequences

end Percolation
