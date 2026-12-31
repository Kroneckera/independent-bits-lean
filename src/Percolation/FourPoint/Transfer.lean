/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Percolation.FourPoint.FairRestriction
public import Percolation.FourPoint.NearMissBounds
public import Percolation.Tools.Analysis.SeriesTail

/-!
# From influences to the four-point covariance

Outline: `GUIDE.md` §9.7. Source: the transfer from influences to the covariance in the proof of
the four-point inequality (§§2, 4), with the quadratic along one edge from the folding of
four-terminal maximizers (exact-mean step cost).

Let `v` be the covariance of the connections `0 ∼ 1` and `2 ∼ 3` of a law of four terminals and
`ε` its crossing probability. For a constant `K`, `fourPenalty K = v - K ε`, and `penaltySup K m`
(`S(m)`) is its supremum over the laws `bondLawsLE (Fin 4) m` of bond networks with at most `m`
random edges. No maximizer is needed.

* Along one edge `e`, `v - K ε` is a quadratic in the bias of `e` with leading coefficient
  `-aₑ bₑ`, where `aₑ` and `bₑ` are the influences of `e` on the two connections
  (`BernoulliCube.exists_bernCov_update_bias_eq`, `exists_fourPenalty_termLaw_update`).
* **The step** (`penaltySup_sub_le`): if `FairInfluenceBound M`, then
  `S(m) - S(m - 1) ≤ M(m) ^ 2 / m ^ 2 / 4`. A network `G` with `v - K ε ≥ S(m) - η` has, for each
  random edge, `S(m) - S(m - 1) - η - η / λ < (1 + λ) rₑ ^ 2 aₑ bₑ` with `rₑ = min (pₑ, 1 - pₑ)`:
  compare `G` with the edge moved by `λ rₑ` away from its nearer end, and with the edge moved to
  its nearer end. Square roots, the fair restriction and `η → 0`, `λ → 0` give the step.
* **The transfer** (`fourCov_le_add_tsum_of_fairInfluenceBound`): if `v ≤ K ε` on the laws with
  at most `N` random edges, then telescoping gives `v ≤ K ε + (1 / 4) ∑_{m > N} M(m) ^ 2 / m ^ 2`
  on every law of a bond network, and by continuity on `bondClosure (Fin 4)`.
* With few random edges (`Network.IsBond.bernCov_le_two_mul_sq_mul`), `K = 2 (N + 2) ^ 2`
  (`fourCov_le_add_tsum`).
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-! ### Laws with few random edges -/

section LawsLE

variable {T : Type*}

/-- The laws of the terminal partitions of bond networks on `T ⊕ Fin h` with at most `m` random
edges. -/
def bondLawsLE (T : Type*) (m : ℕ) : Set (Setoid T → ℝ) :=
  {ν | ∃ (h j : ℕ) (G : Network (T ⊕ Fin h) (Fin j)) (p : Fin j → ℝ),
    G.IsBond ∧ IsBias p ∧ (randomEdges p).card ≤ m ∧ ν = G.termLaw Sum.inl p}

/-- Membership in `bondLawsLE`. -/
theorem mem_bondLawsLE_iff {m : ℕ} {ν : Setoid T → ℝ} :
    ν ∈ bondLawsLE T m ↔ ∃ (h j : ℕ) (G : Network (T ⊕ Fin h) (Fin j)) (p : Fin j → ℝ),
      G.IsBond ∧ IsBias p ∧ (randomEdges p).card ≤ m ∧ ν = G.termLaw Sum.inl p :=
  Iff.rfl

/-- The law of a bond network with at most `m` random edges is in `bondLawsLE T m`. -/
theorem termLaw_mem_bondLawsLE {m h j : ℕ} {G : Network (T ⊕ Fin h) (Fin j)} (hG : G.IsBond)
    {p : Fin j → ℝ} (hp : IsBias p) (hm : (randomEdges p).card ≤ m) :
    G.termLaw Sum.inl p ∈ bondLawsLE T m :=
  ⟨h, j, G, p, hG, hp, hm, rfl⟩

/-- More random edges allow more laws. -/
theorem bondLawsLE_mono (T : Type*) : Monotone (bondLawsLE T) :=
  fun _ _ hmn _ ⟨h, j, G, p, hG, hp, hm, hν⟩ => ⟨h, j, G, p, hG, hp, hm.trans hmn, hν⟩

/-- The laws with few random edges are laws of bond networks. -/
theorem bondLawsLE_subset_bondLaws (T : Type*) (m : ℕ) : bondLawsLE T m ⊆ bondLaws T :=
  fun _ ⟨h, j, G, p, hG, hp, _, hν⟩ => ⟨h, j, G, p, hG, hp, hν⟩

/-- Every law of a bond network has some number of random edges. -/
theorem exists_mem_bondLawsLE {ν : Setoid T → ℝ} (hν : ν ∈ bondLaws T) :
    ∃ m, ν ∈ bondLawsLE T m := by
  obtain ⟨h, j, G, p, hG, hp, hν⟩ := hν
  exact ⟨j, h, j, G, p, hG, hp, (Finset.card_le_univ _).trans_eq (Fintype.card_fin j), hν⟩

/-- The network without edges has no random edges. -/
theorem nonempty_bondLawsLE (T : Type*) (m : ℕ) : (bondLawsLE T m).Nonempty := by
  exact ⟨_, 0, 0, ⟨fun e => e.elim0⟩, fun e => e.elim0, fun e => e.elim0, fun e => e.elim0,
    (Finset.card_le_univ _).trans (by simp), rfl⟩

end LawsLE

/-! ### The penalized covariance -/

section Penalty

/-- The covariance of `0 ∼ 1` and `2 ∼ 3` minus `K` times the crossing probability:
`v - K ε`. -/
noncomputable def fourPenalty (K : ℝ) (μ : Setoid (Fin 4) → ℝ) : ℝ :=
  fourCov μ - K * crossProb μ

/-- Unfolding of `fourPenalty`. -/
theorem fourPenalty_def (K : ℝ) (μ : Setoid (Fin 4) → ℝ) :
    fourPenalty K μ = fourCov μ - K * crossProb μ :=
  rfl

/-- The penalized covariance is continuous in the law. -/
theorem continuous_fourPenalty (K : ℝ) : Continuous (fourPenalty K) :=
  continuous_fourCov.sub (continuous_const.mul continuous_crossProb)

/-- The penalized covariance of the law of a network. -/
theorem fourPenalty_termLaw (K : ℝ) {V E : Type*} [Fintype E] [DecidableEq E] (G : Network V E)
    (t : Fin 4 → V) (p : E → ℝ) :
    fourPenalty K (G.termLaw t p) =
      bernCov p ({ω | G.conn ω (t 0) (t 1)}.indicator 1)
          ({ω | G.conn ω (t 2) (t 3)}.indicator 1) -
        K * bernProb p {ω | IsCrossing (G.conn ω) (t 0) (t 1) (t 2) (t 3)} := by
  rw [fourPenalty, fourCov_termLaw, crossProb_termLaw]

/-- On the laws of bond networks, `v - K ε ≤ 1 + |K|`. -/
theorem fourPenalty_le_one_add_abs (K : ℝ) {ν : Setoid (Fin 4) → ℝ} (hν : ν ∈ bondLaws (Fin 4)) :
    fourPenalty K ν ≤ 1 + |K| := by
  have hnn := nonneg_of_mem_bondClosure (bondLaws_subset_bondClosure _ hν)
  have hsum := sum_eq_one_of_mem_bondClosure (bondLaws_subset_bondClosure _ hν)
  have hle1 : ∀ A : Set (Setoid (Fin 4)), lawProb ν A ≤ 1 := fun A =>
    (lawProb_mono hnn (Set.subset_univ A)).trans_eq ((lawProb_univ ν).trans hsum)
  have hc0 : 0 ≤ crossProb ν := lawProb_nonneg hnn _
  have hc1 : crossProb ν ≤ 1 := hle1 _
  have hk0 : 0 ≤ connProb ν 0 1 := lawProb_nonneg hnn _
  have hk1 : 0 ≤ connProb ν 2 3 := lawProb_nonneg hnn _
  have hf : fourCov ν ≤ 1 := by
    rw [fourCov_def]
    linarith [hle1 {π | π 0 1 ∧ π 2 3}, mul_nonneg hk0 hk1]
  rw [fourPenalty_def]
  linarith [mul_le_mul_of_nonneg_right (neg_abs_le K) hc0,
    mul_le_of_le_one_right (abs_nonneg K) hc1]

/-- The supremum `S(m)` of `v - K ε` over the laws of bond networks with at most `m` random
edges. -/
noncomputable def penaltySup (K : ℝ) (m : ℕ) : ℝ :=
  sSup (fourPenalty K '' bondLawsLE (Fin 4) m)

/-- Unfolding of `penaltySup`. -/
theorem penaltySup_def (K : ℝ) (m : ℕ) :
    penaltySup K m = sSup (fourPenalty K '' bondLawsLE (Fin 4) m) :=
  rfl

/-- The values of `v - K ε` with at most `m` random edges are bounded above. -/
theorem bddAbove_fourPenalty_image (K : ℝ) (m : ℕ) :
    BddAbove (fourPenalty K '' bondLawsLE (Fin 4) m) :=
  ⟨1 + |K|, Set.forall_mem_image.2 fun _ hν =>
    fourPenalty_le_one_add_abs K (bondLawsLE_subset_bondLaws _ m hν)⟩

/-- Every law with at most `m` random edges has `v - K ε ≤ S(m)`. -/
theorem fourPenalty_le_penaltySup (K : ℝ) {m : ℕ} {ν : Setoid (Fin 4) → ℝ}
    (hν : ν ∈ bondLawsLE (Fin 4) m) : fourPenalty K ν ≤ penaltySup K m :=
  le_csSup (bddAbove_fourPenalty_image K m) (Set.mem_image_of_mem _ hν)

/-- **Near-maximizers**: some law with at most `m` random edges has `v - K ε > S(m) - η`. -/
theorem exists_lt_fourPenalty (K : ℝ) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ν ∈ bondLawsLE (Fin 4) m, penaltySup K m - η < fourPenalty K ν := by
  obtain ⟨_, ⟨ν, hν, rfl⟩, h⟩ :=
    exists_lt_of_lt_csSup ((nonempty_bondLawsLE _ m).image _) (sub_lt_self (penaltySup K m) hη)
  exact ⟨ν, hν, h⟩

/-- If `v ≤ K ε` on the laws with at most `N` random edges, then `S(N) ≤ 0`. -/
theorem penaltySup_nonpos {K : ℝ} {N : ℕ}
    (h : ∀ ν ∈ bondLawsLE (Fin 4) N, fourCov ν ≤ K * crossProb ν) : penaltySup K N ≤ 0 :=
  csSup_le ((nonempty_bondLawsLE _ N).image _) (Set.forall_mem_image.2 fun ν hν =>
    sub_nonpos.2 (h ν hν))

end Penalty

/-! ### The quadratic along one edge -/

/-- **`v - K ε` along one edge**: moving the bias of `e` by `s` changes `v - K ε` by
`D s - aₑ bₑ s ^ 2`, where `aₑ`, `bₑ` are the influences of `e` on the connections `t 0 ∼ t 1` and
`t 2 ∼ t 3`. -/
theorem exists_fourPenalty_termLaw_update (K : ℝ) {V E : Type*} [Fintype E] [DecidableEq E]
    (G : Network V E) (t : Fin 4 → V) (p : E → ℝ) (e : E) :
    ∃ D : ℝ, ∀ s : ℝ, fourPenalty K (G.termLaw t (Function.update p e (p e + s))) =
      fourPenalty K (G.termLaw t p) + D * s -
        influence p ({ω | G.conn ω (t 0) (t 1)}.indicator 1) e *
          influence p ({ω | G.conn ω (t 2) (t 3)}.indicator 1) e * s ^ 2 := by
  set f : (E → Bool) → ℝ := {ω | G.conn ω (t 0) (t 1)}.indicator 1
  set g : (E → Bool) → ℝ := {ω | G.conn ω (t 2) (t 3)}.indicator 1
  set c : (E → Bool) → ℝ := {ω | IsCrossing (G.conn ω) (t 0) (t 1) (t 2) (t 3)}.indicator 1
  obtain ⟨α, β, hβ⟩ := exists_bernCov_update_bias_eq p f g e
  have hβ0 := hβ (p e)
  have hA : ∀ x : ℝ, bernProb (Function.update p e x)
      {ω | IsCrossing (G.conn ω) (t 0) (t 1) (t 2) (t 3)} =
      bernExp p (fun ω => c (Function.update ω e false)) + x * influence p c e :=
    fun x => bernExp_update_bias_eq p _ e x
  have hA0 := hA (p e)
  rw [Function.update_eq_self] at hβ0 hA0
  refine ⟨β - 2 * p e * (influence p f e * influence p g e) - K * influence p c e,
    fun s => ?_⟩
  rw [fourPenalty_termLaw, fourPenalty_termLaw, hβ, hβ0, hA, hA0]
  ring

/-! ### The step -/

section Step

/-- The arithmetic of one random edge of a near-maximizer: `F > S - η`, moving by `-λ δ` stays
below `S`, and moving by `δ` stays below `S'`. -/
private theorem sub_sub_sub_div_lt {S S' F D c δ η l : ℝ} (hl : 0 < l) (h0 : S - η < F)
    (h1 : F + D * -(l * δ) - c * (-(l * δ)) ^ 2 ≤ S) (h2 : F + D * δ - c * δ ^ 2 ≤ S') :
    S - S' - η - η / l < (1 + l) * δ ^ 2 * c := by
  have hu : l * (η / l) = η := by field_simp
  have h3 : l * -(D * δ) < l * (η / l + c * l * δ ^ 2) := by linarith
  have h4 := lt_of_mul_lt_mul_left h3 hl.le
  linarith

/-- If `d ≤ rₑ ^ 2 aₑ bₑ` for every element of `s`, then `|s| ^ 2 d ≤ (∑ rₑ (aₑ + bₑ)) ^ 2 / 4`. -/
private theorem card_sq_mul_le_sq_sum {α : Type*} {s : Finset α} {r a b : α → ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hr : ∀ e ∈ s, 0 ≤ r e) (ha : ∀ e ∈ s, 0 ≤ a e) (hb : ∀ e ∈ s, 0 ≤ b e)
    (h : ∀ e ∈ s, d ≤ r e ^ 2 * (a e * b e)) :
    (#s : ℝ) ^ 2 * d ≤ (∑ e ∈ s, r e * (a e + b e)) ^ 2 / 4 := by
  -- each edge: `√d ≤ r (a + b) / 2`, since `a b ≤ (a + b) ^ 2 / 4`
  have hpt : ∀ e ∈ s, √d ≤ r e * (a e + b e) / 2 := fun e he => by
    have hab : a e * b e ≤ (a e + b e) ^ 2 / 4 := by
      rw [← sub_nonneg, show (a e + b e) ^ 2 / 4 - a e * b e = (a e - b e) ^ 2 / 4 by ring]
      positivity
    refine Real.sqrt_le_iff.2 ⟨div_nonneg (mul_nonneg (hr e he) (add_nonneg (ha e he) (hb e he)))
      zero_le_two, (h e he).trans ?_⟩
    calc r e ^ 2 * (a e * b e) ≤ r e ^ 2 * ((a e + b e) ^ 2 / 4) := by gcongr
      _ = (r e * (a e + b e) / 2) ^ 2 := by ring
  have hsum : (#s : ℝ) * √d ≤ (∑ e ∈ s, r e * (a e + b e)) / 2 :=
    calc (#s : ℝ) * √d = ∑ _e ∈ s, √d := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ s, r e * (a e + b e) / 2 := sum_le_sum hpt
      _ = (∑ e ∈ s, r e * (a e + b e)) / 2 := by rw [sum_div]
  calc (#s : ℝ) ^ 2 * d = ((#s : ℝ) * √d) ^ 2 := by rw [mul_pow, Real.sq_sqrt hd]
    _ ≤ ((∑ e ∈ s, r e * (a e + b e)) / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsum 2
    _ = (∑ e ∈ s, r e * (a e + b e)) ^ 2 / 4 := by ring

variable {K : ℝ} {m h j : ℕ} {G : Network (Fin 4 ⊕ Fin h) (Fin j)} {p : Fin j → ℝ}

/-- A signed step `δ` of a bias `x ∈ (0, 1)` with `δ² = min (x, 1 - x)²`, moving `x` to `0` or `1`
in one step, and moving it by `-l δ` inside `[0, 1]` for `l ∈ (0, 1]`. -/
private theorem exists_signed_step {x l : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hl0 : 0 < l)
    (hl1 : l ≤ 1) :
    ∃ δ : ℝ, δ ^ 2 = min x (1 - x) ^ 2 ∧ (x + δ = 0 ∨ x + δ = 1) ∧
      0 ≤ x - l * δ ∧ x - l * δ ≤ 1 := by
  rcases le_total x (1 - x) with h | h
  · refine ⟨-x, by rw [min_eq_left h]; ring, Or.inl (by ring), ?_, ?_⟩
    · nlinarith [mul_pos hl0 hx0]
    · nlinarith [mul_nonneg (sub_nonneg.2 hl1) hx0.le]
  · refine ⟨1 - x, by rw [min_eq_right h], Or.inr (by ring), ?_, ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 hx1.le)]
    · nlinarith [mul_nonneg hl0.le (sub_nonneg.2 hx1.le)]

/-- **One random edge of a near-maximizer.** If the law of `G` has `v - K ε > S(m) - η`, then each
random edge `e` has `S(m) - S(m - 1) - η - η / λ < (1 + λ) rₑ ^ 2 aₑ bₑ`, with
`rₑ = min (pₑ, 1 - pₑ)`. -/
theorem penaltySup_sub_lt (hG : G.IsBond) (hp : IsBias p) (hcard : (randomEdges p).card ≤ m)
    {η l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (hη : penaltySup K m - η < fourPenalty K (G.termLaw Sum.inl p)) {e : Fin j}
    (he : e ∈ randomEdges p) :
    penaltySup K m - penaltySup K (m - 1) - η - η / l <
      (1 + l) * min (p e) (1 - p e) ^ 2 *
        (influence p ({ω | G.conn ω (.inl 0) (.inl 1)}.indicator 1) e *
          influence p ({ω | G.conn ω (.inl 2) (.inl 3)}.indicator 1) e) := by
  obtain ⟨hpe0, hpe1⟩ := (mem_randomEdges_iff_of_isBias hp).1 he
  obtain ⟨δ, hδ2, hδs, hδb0, hδb1⟩ := exists_signed_step hpe0 hpe1 hl0 hl1
  have hcardA : (randomEdges (Function.update p e (p e + -(l * δ)))).card ≤ m :=
    (Finset.card_le_card (randomEdges_update_subset p e _)).trans (by
      rw [Finset.insert_eq_of_mem he]; exact hcard)
  have hcardB : (randomEdges (Function.update p e (p e + δ))).card ≤ m - 1 :=
    (Finset.card_le_card (randomEdges_update_subset_erase p e hδs)).trans (by
      rw [Finset.card_erase_of_mem he]; omega)
  obtain ⟨D, hD⟩ := exists_fourPenalty_termLaw_update K G Sum.inl p e
  have hLA := fourPenalty_le_penaltySup K (termLaw_mem_bondLawsLE hG
    (hp.update e ⟨by linarith, by linarith⟩) hcardA)
  have hLB := fourPenalty_le_penaltySup K (termLaw_mem_bondLawsLE hG
    (hp.update e (by rcases hδs with h | h <;> simp [h])) hcardB)
  rw [hD] at hLA hLB
  rw [← hδ2]
  exact sub_sub_sub_div_lt hl0 hη hLA hLB

/-- **The step with slack**: `S(m) - S(m - 1) ≤ η + η / λ + (1 + λ) M(m) ^ 2 / m ^ 2 / 4`. -/
theorem penaltySup_sub_le_add {M : ℕ → ℝ} (hM : FairInfluenceBound M) (K : ℝ) (hm : 1 ≤ m)
    {η l : ℝ} (hη : 0 < η) (hl0 : 0 < l) (hl1 : l ≤ 1) :
    penaltySup K m - penaltySup K (m - 1) ≤
      η + η / l + (1 + l) * (M m ^ 2 / (m : ℝ) ^ 2 / 4) := by
  have hQ : 0 ≤ M m ^ 2 / (m : ℝ) ^ 2 / 4 := by positivity
  have hl1' : 0 < 1 + l := by linarith
  have hηl : 0 ≤ η / l := div_nonneg hη.le hl0.le
  have hlQ : 0 ≤ (1 + l) * (M m ^ 2 / (m : ℝ) ^ 2 / 4) := mul_nonneg hl1'.le hQ
  obtain ⟨_, ⟨h, j, G, p, hG, hp, hcard, rfl⟩, hlt⟩ := exists_lt_fourPenalty K m hη
  -- fewer than `m` random edges: the law has at most `m - 1`
  rcases hcard.lt_or_eq with hlt' | heq
  · have h1 := fourPenalty_le_penaltySup K (termLaw_mem_bondLawsLE (m := m - 1) hG hp
      (Nat.le_sub_one_of_lt hlt'))
    linarith
  -- exactly `m` random edges
  set a := fun e => influence p ({ω | G.conn ω (.inl 0) (.inl 1)}.indicator 1) e
  set b := fun e => influence p ({ω | G.conn ω (.inl 2) (.inl 3)}.indicator 1) e
  set r := fun e => min (p e) (1 - p e)
  rcases le_or_gt (penaltySup K m - penaltySup K (m - 1) - η - η / l) 0 with hD | hD
  · linarith
  set d := (penaltySup K m - penaltySup K (m - 1) - η - η / l) / (1 + l)
  have hd : 0 ≤ d := div_nonneg hD.le hl1'.le
  have hup : ∀ x y, Monotone ({ω | G.conn ω x y}.indicator (1 : (Fin j → Bool) → ℝ)) :=
    fun x y => (G.isUpperSet_setOf_conn x y).monotone_indicator_one
  have ha : ∀ e ∈ randomEdges p, 0 ≤ a e := fun e _ => influence_nonneg hp (hup _ _) e
  have hb : ∀ e ∈ randomEdges p, 0 ≤ b e := fun e _ => influence_nonneg hp (hup _ _) e
  have hr : ∀ e ∈ randomEdges p, 0 ≤ r e := fun e _ =>
    le_min (hp e).1 (sub_nonneg.2 (hp e).2)
  have hedge : ∀ e ∈ randomEdges p, d ≤ r e ^ 2 * (a e * b e) := fun e he => by
    rw [div_le_iff₀ hl1']
    linarith [penaltySup_sub_lt hG hp hcard hl0 hl1 hlt he]
  have hsum := card_sq_mul_le_sq_sum hd hr ha hb hedge
  have hS : ∑ e ∈ randomEdges p, r e * (a e + b e) ≤ M m := by
    have hA := hM.sum_min_mul_influence_le hG hp (.inl 0) (.inl 1) hm hcard
    have hB := hM.sum_min_mul_influence_le hG hp (.inl 2) (.inl 3) hm hcard
    simp only [mul_add, sum_add_distrib]
    linarith
  have hS0 : 0 ≤ ∑ e ∈ randomEdges p, r e * (a e + b e) :=
    sum_nonneg fun e he => mul_nonneg (hr e he) (add_nonneg (ha e he) (hb e he))
  rw [heq] at hsum
  have hdQ : d ≤ M m ^ 2 / (m : ℝ) ^ 2 / 4 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ hS0 hS 2]
  linarith [(div_le_iff₀ hl1').1 hdQ]

/-- **The step** `S(m) - S(m - 1) ≤ M(m) ^ 2 / m ^ 2 / 4`, for every `K`. -/
theorem penaltySup_sub_le {M : ℕ → ℝ} (hM : FairInfluenceBound M) (K : ℝ) (hm : 1 ≤ m) :
    penaltySup K m - penaltySup K (m - 1) ≤ M m ^ 2 / (m : ℝ) ^ 2 / 4 := by
  refine _root_.le_of_forall_pos_le_add fun ε hε => ?_
  -- `λ = min 1 (ε / (2 + Q))` and `η = λ ^ 2` in `penaltySup_sub_le_add`
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = min 1 (ε / (2 + M m ^ 2 / (m : ℝ) ^ 2 / 4)) := ⟨_, rfl⟩
  have hl0 : 0 < l := hl ▸ lt_min one_pos (div_pos hε (by positivity))
  have hl1 : l ≤ 1 := hl ▸ min_le_left _ _
  have hlε : l * (2 + M m ^ 2 / (m : ℝ) ^ 2 / 4) ≤ ε :=
    (le_div_iff₀ (by positivity)).1 (hl ▸ min_le_right _ _)
  have h := penaltySup_sub_le_add hM K hm (η := l ^ 2) (pow_pos hl0 2) hl0 hl1
  have hdiv : l ^ 2 / l = l := by field_simp
  have hsq : l ^ 2 ≤ l := pow_le_of_le_one hl0.le hl1 two_ne_zero
  rw [hdiv] at h
  linarith

end Step

/-! ### The transfer -/

section Transfer

/-- **Telescoping**: `S(L) ≤ S(N) + ∑_{N < m ≤ L} M(m) ^ 2 / m ^ 2 / 4`. -/
theorem penaltySup_le_add_sum {M : ℕ → ℝ} (hM : FairInfluenceBound M) (K : ℝ) {N L : ℕ}
    (hNL : N ≤ L) :
    penaltySup K L ≤ penaltySup K N + ∑ m ∈ Ioc N L, M m ^ 2 / (m : ℝ) ^ 2 / 4 := by
  induction L, hNL using Nat.le_induction with
  | base => rw [Ioc_self, sum_empty, add_zero]
  | succ L hNL ih =>
    have hstep := penaltySup_sub_le hM K (m := L + 1) (by omega)
    rw [Nat.add_sub_cancel] at hstep
    rw [sum_Ioc_succ_top hNL]
    linarith

/-- **From influences to the covariance.** If `FairInfluenceBound M` holds,
`∑ M(m) ^ 2 / m ^ 2` converges, and `v ≤ K ε` on the laws with at most `N` random edges, then
`v ≤ K ε + (1 / 4) ∑_{m > N} M(m) ^ 2 / m ^ 2` on `bondClosure (Fin 4)`. -/
theorem fourCov_le_add_tsum_of_fairInfluenceBound {M : ℕ → ℝ} (hM : FairInfluenceBound M)
    (hs : Summable fun m : ℕ => M m ^ 2 / (m : ℝ) ^ 2) {K : ℝ} {N : ℕ}
    (hN : ∀ ν ∈ bondLawsLE (Fin 4) N, fourCov ν ≤ K * crossProb ν) {μ : Setoid (Fin 4) → ℝ}
    (hμ : μ ∈ bondClosure (Fin 4)) :
    fourCov μ ≤ K * crossProb μ + (∑' m : ℕ, if N < m then M m ^ 2 / (m : ℝ) ^ 2 else 0) / 4 := by
  set τ := (∑' m : ℕ, if N < m then M m ^ 2 / (m : ℝ) ^ 2 else 0) / 4
  have hnet : bondLaws (Fin 4) ⊆ {μ | fourPenalty K μ ≤ τ} := fun ν hν => by
    obtain ⟨L, hL⟩ := exists_mem_bondLawsLE hν
    have htail := sum_Ioc_le_tsum_ite (fun m => by positivity) hs N (max L N)
    calc fourPenalty K ν ≤ penaltySup K (max L N) :=
          fourPenalty_le_penaltySup K (bondLawsLE_mono _ (le_max_left _ _) hL)
      _ ≤ penaltySup K N + ∑ m ∈ Ioc N (max L N), M m ^ 2 / (m : ℝ) ^ 2 / 4 :=
          penaltySup_le_add_sum hM K (le_max_right _ _)
      _ ≤ 0 + τ := by
          rw [← sum_div]
          exact add_le_add (penaltySup_nonpos hN) (div_le_div_of_nonneg_right htail (by norm_num))
      _ = τ := zero_add τ
  have h : fourPenalty K μ ≤ τ :=
    closure_minimal hnet (isClosed_le (continuous_fourPenalty K) continuous_const) hμ
  rw [fourPenalty] at h
  linarith

/-- **Few random edges**: `v ≤ 2 (N + 2) ^ 2 ε` on the laws with at most `N` random edges
(`Network.IsBond.bernCov_le_two_mul_sq_mul`). -/
theorem fourCov_le_of_mem_bondLawsLE {N : ℕ}
    {ν : Setoid (Fin 4) → ℝ} (hν : ν ∈ bondLawsLE (Fin 4) N) :
    fourCov ν ≤ 2 * ((N : ℝ) + 2) ^ 2 * crossProb ν := by
  obtain ⟨h, j, G, p, hG, hp, hcard, rfl⟩ := hν
  have hB' := hG.bernCov_le_two_mul_sq_mul hp (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (Sum.inl 3)
  rw [fourCov_termLaw, crossProb_termLaw]
  refine hB'.trans (mul_le_mul_of_nonneg_right ?_ (bernProb_nonneg hp _))
  gcongr

/-- **From influences to the covariance**: if the influences of the random edges of fair bond
networks with at most `m` random edges sum to at most `M m`, and `∑ M(m) ^ 2 / m ^ 2` converges,
then `v ≤ 2 (N + 2) ^ 2 ε + (1 / 4) ∑_{m > N} M(m) ^ 2 / m ^ 2` on `bondClosure (Fin 4)`, for every
`N`. -/
theorem fourCov_le_add_tsum {M : ℕ → ℝ}
    (hM : FairInfluenceBound M) (hs : Summable fun m : ℕ => M m ^ 2 / (m : ℝ) ^ 2) (N : ℕ)
    {μ : Setoid (Fin 4) → ℝ} (hμ : μ ∈ bondClosure (Fin 4)) :
    fourCov μ ≤ 2 * ((N : ℝ) + 2) ^ 2 * crossProb μ +
      (∑' m : ℕ, if N < m then M m ^ 2 / (m : ℝ) ^ 2 else 0) / 4 :=
  fourCov_le_add_tsum_of_fairInfluenceBound hM hs (fun _ hν => fourCov_le_of_mem_bondLawsLE hν) hμ

end Transfer

end Percolation
