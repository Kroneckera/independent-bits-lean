/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Biases
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Percolation.FourPoint.DoubledLadder.Clusters
public import Percolation.Law.Classes

/-!
# The doubled ladder: a lower bound for the rate of the four-point inequality

Outline: `GUIDE.md` §9.8.

The doubled ladder with `n` cells has the two vertices `(k, false)`, `(k, true)` on every level
`k ≤ n` and the four edges between consecutive levels. With fair edges and the terminals
`a, b = (0, false), (0, true)` and `c, d = (n, false), (n, true)`, the crossing probability is
`ε = 8 ^ (-n)` and the covariance of `a ∼ b` and `c ∼ d` is
`v = 8 ^ (-n) (3 n / 4 + (1 - 8 ^ (-n)) / 4)`. As `ε log (1 / ε) = 3 n log 2 · ε`, this gives
`v ≥ ε log (1 / ε) / (4 log 2)`, so no bound `v ≤ f(ε)` with `f(ε) = o(ε log (1 / ε))` holds; in
particular `v / ε` is unbounded.

* `DoubledLadder.probs_eq`: the closed forms `P(A) = P(B) = (1 - 8 ^ (-n)) / 2`, `ε = 8 ^ (-n)` and
  `P(A ∩ B) = 1 / 4 + 3 n 8 ^ (-n) / 4 - 8 ^ (-n) / 4`, by induction on `n` from the recursions
  over the `16` states of the first cell (`Percolation.FourPoint.DoubledLadder.Clusters`).
* `DoubledLadder.law n`, the law of the four terminals of the fair ladder with `n` cells:
  `DoubledLadder.crossProb_law` (`ε = 8 ^ (-n)`), `DoubledLadder.fourCov_law` (the formula for `v`)
  and `DoubledLadder.crossProb_mul_log_le_fourCov_law` (`ε log (1 / ε) ≤ 4 log 2 · v`).
* `exists_mem_bondLaws_lt_fourCov_of_isLittleO`: for every `f` with `f(ε) = o(ε log (1 / ε))` as
  `ε → 0⁺`, some law of a finite bond network has `0 < ε` and `f(ε) < v`;
  `exists_mem_bondLaws_mul_crossProb_lt_fourCov`: its case `f(ε) = K ε`, no linear bound.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

namespace DoubledLadder

variable {n : ℕ}

/-! ### Recursions -/

/-- **The fair first cell**: an event of the ladder with `n + 1` fair cells has the mean over the
`16` states of the first cell of its probabilities given the state. -/
theorem bernProb_succ (S : Set (Fin (n + 1) × Bool × Bool → Bool)) :
    bernProb (fun _ => 1 / 2) S =
      (∑ σ : Bool × Bool → Bool,
        bernProb (fun _ => 1 / 2) {η | config σ η ∈ S}) / 16 := by
  have hconst : (Sum.elim (fun _ => (1 / 2 : ℝ)) (fun _ => (1 / 2 : ℝ)) :
      (Bool × Bool) ⊕ (Fin n × Bool × Bool) → ℝ) = fun _ => 1 / 2 := by
    funext x
    rcases x with x | x <;> rfl
  have h : bernProb (fun _ => (1 / 2 : ℝ)) S = bernProb (Sum.elim (fun _ => (1 / 2 : ℝ))
      (fun _ => (1 / 2 : ℝ))) {x : (Bool × Bool) ⊕ (Fin n × Bool × Bool) → Bool |
        x ∘ (edgeSplit n).symm ∈ S} := by
    rw [hconst]
    exact (bernProb_comp_equiv (edgeSplit n).symm (fun _ => (1 / 2 : ℝ)) S).symm
  have h16 : (2 : ℝ) ^ Fintype.card (Bool × Bool) = 16 := by
    rw [Fintype.card_prod, Fintype.card_bool]
    norm_num
  rw [h, bernProb_sumElim, bernExp_half, h16]
  rfl

variable (n) in
/-- The probability of `A = {a ∼ b}` in the fair ladder with `n` cells. -/
noncomputable abbrev probA : ℝ :=
  bernProb (fun _ => 1 / 2) {ω | (doubledLadder n).conn ω (0, false) (0, true)}

variable (n) in
/-- The probability of `B = {c ∼ d}` in the fair ladder with `n` cells. -/
noncomputable abbrev probB : ℝ :=
  bernProb (fun _ => 1 / 2)
    {ω | (doubledLadder n).conn ω (Fin.last n, false) (Fin.last n, true)}

variable (n) in
/-- The crossing probability of the fair ladder with `n` cells. -/
noncomputable abbrev probX : ℝ :=
  bernProb (fun _ => 1 / 2) {ω | IsCrossing ((doubledLadder n).conn ω) (0, false) (0, true)
    (Fin.last n, false) (Fin.last n, true)}

variable (n) in
/-- The probability of `A ∩ B` in the fair ladder with `n` cells. -/
noncomputable abbrev probAB : ℝ :=
  bernProb (fun _ => 1 / 2) {ω | (doubledLadder n).conn ω (0, false) (0, true) ∧
    (doubledLadder n).conn ω (Fin.last n, false) (Fin.last n, true)}

/-! #### Counting the states of the first cell -/

/-- A sum over the states of the first cell of a constant on an event counts the event. -/
private theorem sum_ite_eq_card_mul (P : (Bool × Bool → Bool) → Prop) [DecidablePred P]
    (x : ℝ) : ∑ σ, (if P σ then x else 0) = (#{σ | P σ} : ℝ) * x := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- The first cell has `16` states. -/
private theorem card_univ_states : (Finset.univ : Finset (Bool × Bool → Bool)).card = 16 := by
  simp [Finset.card_univ]

/-- In `7` of the `16` states the first cell joins the two vertices of level `0`. -/
private theorem card_cell_bottom :
    #{σ : Bool × Bool → Bool | cell.conn σ (false, false) (false, true)} = 7 := by
  decide

/-- In `7` of the `16` states the first cell joins the two vertices of level `1`. -/
private theorem card_cell_top :
    #{σ : Bool × Bool → Bool | cell.conn σ (true, false) (true, true)} = 7 := by
  decide

/-- In `5` states the first cell joins both pairs. -/
private theorem card_cell_bottom_top :
    #{σ : Bool × Bool → Bool | cell.conn σ (false, false) (false, true) ∧
      cell.conn σ (true, false) (true, true)} = 5 := by
  decide

/-- In `2` states the first cell joins the pair of level `0` but not the pair of level `1`. -/
private theorem card_cell_bottom_not_top :
    #{σ : Bool × Bool → Bool | cell.conn σ (false, false) (false, true) ∧
      ¬cell.conn σ (true, false) (true, true)} = 2 := by
  decide

/-- Two of the `16` states are matchings. -/
private theorem card_cell_matching : #{σ : Bool × Bool → Bool | IsMatching σ} = 2 := by
  decide

/-! #### Events given the state of the first cell -/

/-- A crossing of an event `c ∼ d` is disjoint from it. -/
private theorem disjoint_rel_isCrossing {α ι : Type*} (R : (ι → Bool) → Setoid α) (a b c d : α) :
    Disjoint {η | R η c d} {η | IsCrossing (R η) a b c d} :=
  Set.disjoint_left.2 fun _ h1 h2 => IsCrossing.not_rel_right h2 h1

section Split

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)

/-- The event `M ∧ x` with a constant `M`. -/
private theorem bernProb_const_and (M : Prop) [Decidable M] (x : (ι → Bool) → Prop) :
    bernProb p {η | M ∧ x η} = if M then bernProb p {η | x η} else 0 := by
  by_cases hM : M
  · have hset : {η | M ∧ x η} = {η | x η} := Set.ext fun η => by simp [hM]
    rw [hset]
    simp [hM]
  · have hset : {η | M ∧ x η} = ∅ := Set.ext fun η => by simp [hM]
    rw [hset, bernProb_empty]
    simp [hM]

/-- The event `P ∨ (M ∧ a)` with constants `P` and `M`, where `M` excludes `P`. -/
private theorem bernProb_or_const_and (P M : Prop) [Decidable P] [Decidable M] (hM : M → ¬P)
    (a : (ι → Bool) → Prop) :
    bernProb p {η | P ∨ M ∧ a η} =
      (if P then 1 else 0) + if M then bernProb p {η | a η} else 0 := by
  by_cases hP : P
  · have hset : {η | P ∨ M ∧ a η} = Set.univ := Set.ext fun η => by simp [hP]
    have hM' : ¬M := fun h => hM h hP
    rw [hset, bernProb_univ]
    simp [hP, hM']
  · have hset : {η | P ∨ M ∧ a η} = {η | M ∧ a η} := Set.ext fun η => by simp [hP]
    rw [hset, bernProb_const_and]
    simp [hP]

/-- The event `b ∨ (Q ∧ x)` with a constant `Q`, where `b` and `x` are disjoint. -/
private theorem bernProb_or_const_and_of_disjoint (Q : Prop) [Decidable Q]
    (b x : (ι → Bool) → Prop) (hbx : Disjoint {η | b η} {η | x η}) :
    bernProb p {η | b η ∨ Q ∧ x η} =
      bernProb p {η | b η} + (if Q then bernProb p {η | x η} else 0) := by
  by_cases hQ : Q
  · have hset : {η | b η ∨ Q ∧ x η} = {η | b η} ∪ {η | x η} :=
      Set.ext fun η => by simp [hQ]
    rw [hset, bernProb_union_disjoint p hbx]
    simp [hQ]
  · have hset : {η | b η ∨ Q ∧ x η} = {η | b η} := Set.ext fun η => by simp [hQ]
    rw [hset]
    simp [hQ]

/-- The event after the first cell, split by the three facts about the first cell: `P` (the
bottom pair joined), `Q` (the top pair joined) and `M` (a matching). -/
private theorem bernProb_cell_event (P Q M : Prop) [Decidable P] [Decidable Q] [Decidable M]
    (hM : M → ¬P ∧ ¬Q) (a b x : (ι → Bool) → Prop) (hbx : Disjoint {η | b η} {η | x η}) :
    bernProb p {η | (P ∨ M ∧ a η) ∧ (b η ∨ Q ∧ x η)} =
      (if P ∧ Q then bernProb p {η | b η} + bernProb p {η | x η} else 0) +
        (if P ∧ ¬Q then bernProb p {η | b η} else 0) +
          (if M then bernProb p {η | a η ∧ b η} else 0) := by
  by_cases hMM : M
  · simp [(hM hMM).1, (hM hMM).2, hMM]
  · rw [show {η | (P ∨ M ∧ a η) ∧ (b η ∨ Q ∧ x η)} = {η | P ∧ (b η ∨ Q ∧ x η)} from
        Set.ext fun η => by simp [hMM],
      bernProb_const_and, bernProb_or_const_and_of_disjoint p Q b x hbx]
    by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ, hMM]

end Split

/-- The probability of `A` given the state `σ` of the first cell. -/
private theorem probA_cell (σ : Bool × Bool → Bool) :
    bernProb (fun _ => 1 / 2) {η : Fin n × Bool × Bool → Bool | config σ η ∈
      {ω : Fin (n + 1) × Bool × Bool → Bool |
        (doubledLadder (n + 1)).conn ω (0, false) (0, true)}} =
      (if cell.conn σ (false, false) (false, true) then 1 else 0) +
        if IsMatching σ then probA n else 0 := by
  simp only [Set.mem_ofPred_eq, conn_config_zero_iff]
  exact bernProb_or_const_and _ _ _ (fun h => (not_conn_of_isMatching σ h).1)
    fun η => (doubledLadder n).conn η (0, false) (0, true)

/-- The crossing probability given the state `σ` of the first cell. -/
private theorem probX_cell (σ : Bool × Bool → Bool) :
    bernProb (fun _ => 1 / 2) {η : Fin n × Bool × Bool → Bool | config σ η ∈
      {ω : Fin (n + 1) × Bool × Bool → Bool |
        IsCrossing ((doubledLadder (n + 1)).conn ω) (0, false) (0, true)
          (Fin.last (n + 1), false) (Fin.last (n + 1), true)}} =
      if IsMatching σ then probX n else 0 := by
  simp only [Set.mem_ofPred_eq, isCrossing_config_iff]
  exact bernProb_const_and _ _ fun η =>
    IsCrossing ((doubledLadder n).conn η) (0, false) (0, true) (Fin.last n, false)
      (Fin.last n, true)

/-- The probability of `B` after the first cell, given the state `σ` of the first cell. -/
private theorem probB_cell (σ : Bool × Bool → Bool) :
    bernProb (fun _ => 1 / 2) {η : Fin n × Bool × Bool → Bool | config σ η ∈
      {ω : Fin (n + 1) × Bool × Bool → Bool |
        (doubledLadder (n + 1)).conn ω (Fin.last (n + 1), false) (Fin.last (n + 1), true)}} =
      probB n + (if cell.conn σ (true, false) (true, true) then probX n else 0) := by
  simp only [Set.mem_ofPred_eq, conn_config_last_iff]
  exact bernProb_or_const_and_of_disjoint (fun _ => 1 / 2) (cell.conn σ (true, false) (true, true))
    (fun η => (doubledLadder n).conn η (Fin.last n, false) (Fin.last n, true))
    (fun η => IsCrossing ((doubledLadder n).conn η) (0, false) (0, true) (Fin.last n, false)
      (Fin.last n, true))
    (disjoint_rel_isCrossing (doubledLadder n).conn (0, false) (0, true) (Fin.last n, false)
      (Fin.last n, true))

/-- The probability of `A ∩ B` after the first cell, given the state `σ` of the first cell. -/
private theorem probAB_cell (σ : Bool × Bool → Bool) :
    bernProb (fun _ => 1 / 2) {η : Fin n × Bool × Bool → Bool | config σ η ∈
      {ω : Fin (n + 1) × Bool × Bool → Bool |
        (doubledLadder (n + 1)).conn ω (0, false) (0, true) ∧
          (doubledLadder (n + 1)).conn ω (Fin.last (n + 1), false) (Fin.last (n + 1), true)}} =
      (if cell.conn σ (false, false) (false, true) ∧ cell.conn σ (true, false) (true, true) then
        probB n + probX n else 0) +
      (if cell.conn σ (false, false) (false, true) ∧ ¬cell.conn σ (true, false) (true, true) then
        probB n else 0) +
      (if IsMatching σ then probAB n else 0) := by
  simp only [Set.mem_ofPred_eq, conn_config_zero_iff, conn_config_last_iff]
  exact bernProb_cell_event (fun _ => 1 / 2) _ _ _ (not_conn_of_isMatching σ) _ _ _
    (disjoint_rel_isCrossing (doubledLadder n).conn (0, false) (0, true) (Fin.last n, false)
      (Fin.last n, true))

/-- The recursion for `P(A)`: `P(A_{n+1}) = 7 / 16 + P(A_n) / 8`. -/
theorem probA_succ : probA (n + 1) = 7 / 16 + probA n / 8 := by
  conv_lhs => rw [probA]
  rw [bernProb_succ, Finset.sum_congr rfl fun σ _ => probA_cell σ, Finset.sum_add_distrib,
    sum_ite_eq_card_mul, sum_ite_eq_card_mul, card_cell_bottom, card_cell_matching]
  push_cast
  ring

/-- The recursion for `P(B)`: `P(B_{n+1}) = P(B_n) + 7 ε_n / 16`. -/
theorem probB_succ : probB (n + 1) = probB n + 7 / 16 * probX n := by
  conv_lhs => rw [probB]
  rw [bernProb_succ, Finset.sum_congr rfl fun σ _ => probB_cell σ, Finset.sum_add_distrib,
    Finset.sum_const, card_univ_states, nsmul_eq_mul, sum_ite_eq_card_mul, card_cell_top]
  push_cast
  ring

/-- The recursion for the crossing probability: `ε_{n+1} = ε_n / 8`. -/
theorem probX_succ : probX (n + 1) = probX n / 8 := by
  conv_lhs => rw [probX]
  rw [bernProb_succ, Finset.sum_congr rfl fun σ _ => probX_cell σ, sum_ite_eq_card_mul,
    card_cell_matching]
  push_cast
  ring

/-- The recursion for `P(A ∩ B)`:
`P(A_{n+1} ∩ B_{n+1}) = 7 P(B_n) / 16 + 5 ε_n / 16 + P(A_n ∩ B_n) / 8`. -/
theorem probAB_succ :
    probAB (n + 1) = 7 / 16 * probB n + 5 / 16 * probX n + probAB n / 8 := by
  conv_lhs => rw [probAB]
  rw [bernProb_succ, Finset.sum_congr rfl fun σ _ => probAB_cell σ, Finset.sum_add_distrib,
    Finset.sum_add_distrib, sum_ite_eq_card_mul, sum_ite_eq_card_mul, sum_ite_eq_card_mul,
    card_cell_bottom_top, card_cell_bottom_not_top, card_cell_matching]
  push_cast
  ring

/-- The ladder without cells has no edge. -/
theorem conn_doubledLadder_zero (ω : Fin 0 × Bool × Bool → Bool) :
    (doubledLadder 0).conn ω = ⊥ := by
  rw [show ω = fun _ => false from funext fun e => e.1.elim0, Network.conn_false]

/-- Without cells, `a = c` and `b = d` are not joined. -/
theorem probA_zero : probA 0 = 0 := by
  have hs : {ω : Fin 0 × Bool × Bool → Bool | (doubledLadder 0).conn ω (0, false) (0, true)} =
      ∅ := Set.eq_empty_of_forall_notMem fun ω => by
    rw [Set.mem_ofPred_eq, conn_doubledLadder_zero]
    simp
  rw [probA, hs, bernProb_empty]

/-- Without cells, `c = a` and `d = b` are not joined. -/
theorem probB_zero : probB 0 = 0 :=
  probA_zero

/-- Without cells, the finest partition of `a = c`, `b = d` is a crossing. -/
theorem probX_zero : probX 0 = 1 := by
  have hs : {ω : Fin 0 × Bool × Bool → Bool | IsCrossing ((doubledLadder 0).conn ω) (0, false)
      (0, true) (Fin.last 0, false) (Fin.last 0, true)} = Set.univ :=
    Set.eq_univ_of_forall fun ω => by
      rw [Set.mem_ofPred_eq, conn_doubledLadder_zero]
      simp [IsCrossing, show (Fin.last 0 : Fin 1) = 0 from rfl]
  rw [probX, hs, bernProb_univ]

/-- Without cells, `A ∩ B` is impossible. -/
theorem probAB_zero : probAB 0 = 0 := by
  have hs : {ω : Fin 0 × Bool × Bool → Bool | (doubledLadder 0).conn ω (0, false) (0, true) ∧
      (doubledLadder 0).conn ω (Fin.last 0, false) (Fin.last 0, true)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω => by
      rw [Set.mem_ofPred_eq, conn_doubledLadder_zero]
      simp
  rw [probAB, hs, bernProb_empty]

variable (n) in
/-- **The laws of the doubled ladder** in closed form. -/
theorem probs_eq :
    probA n = (1 - (1 / 8 : ℝ) ^ n) / 2 ∧ probB n = (1 - (1 / 8 : ℝ) ^ n) / 2 ∧
      probX n = (1 / 8 : ℝ) ^ n ∧
        probAB n = 1 / 4 + 3 / 4 * n * (1 / 8 : ℝ) ^ n - (1 / 8 : ℝ) ^ n / 4 := by
  induction n with
  | zero => simp [probA_zero, probB_zero, probX_zero, probAB_zero]
  | succ n ih =>
    obtain ⟨hA, hB, hX, hAB⟩ := ih
    simp only [probA_succ, probB_succ, probX_succ, probAB_succ, hA, hB, hX, hAB, pow_succ]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring

/-! ### The law of the four terminals -/

/-- The law of the four terminals of the doubled ladder with `n` fair cells: `a, b` are the two
vertices of level `0`, and `c, d` the two vertices of the last level. -/
noncomputable def law (n : ℕ) : Setoid (Fin 4) → ℝ :=
  (doubledLadder n).termLaw ![(0, false), (0, true), (Fin.last n, false), (Fin.last n, true)]
    fun _ => 1 / 2

/-- Unfolding `DoubledLadder.law`. -/
theorem law_def (n : ℕ) :
    law n = (doubledLadder n).termLaw
      ![(0, false), (0, true), (Fin.last n, false), (Fin.last n, true)] fun _ => 1 / 2 :=
  rfl

/-- The law of the doubled ladder is the law of a finite bond network. -/
theorem law_mem_bondLaws (n : ℕ) : law n ∈ bondLaws (Fin 4) :=
  (doubledLadder n).termLaw_mem_bondLaws (isBond_doubledLadder n) _ fun _ =>
    ⟨by norm_num, by norm_num⟩

/-- **The crossing probability of the doubled ladder**: `ε = 8 ^ (-n)`. -/
theorem crossProb_law (n : ℕ) : crossProb (law n) = (1 / 8 : ℝ) ^ n :=
  (crossProb_termLaw _ _ _).trans (probs_eq n).2.2.1

/-- **The covariance of the doubled ladder**: `v = 8 ^ (-n) (3 n / 4 + (1 - 8 ^ (-n)) / 4)`. -/
theorem fourCov_law (n : ℕ) :
    fourCov (law n) = (1 / 8 : ℝ) ^ n * (3 * n / 4 + (1 - (1 / 8 : ℝ) ^ n) / 4) := by
  obtain ⟨hA, hB, -, hAB⟩ := probs_eq n
  rw [law_def, fourCov_termLaw, bernCov_indicator_one]
  change probAB n - probA n * probB n = _
  rw [hA, hB, hAB]
  ring

/-- `log (1 / 8 ^ (-n)) = 3 n log 2`. -/
private theorem log_one_div_pow_eighth (n : ℕ) :
    Real.log (1 / (1 / 8 : ℝ) ^ n) = 3 * n * Real.log 2 := by
  rw [one_div_pow, one_div_one_div, Real.log_pow, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
  push_cast
  ring

/-- **The rate of the doubled ladder**: `ε log (1 / ε) ≤ 4 log 2 · v`, that is,
`v ≥ ε log (1 / ε) / (4 log 2)`. As `ε = 8 ^ (-n)`, `ε log (1 / ε) = 3 n log 2 · ε`, while
`v = 3 n ε / 4 + ε (1 - ε) / 4`. -/
theorem crossProb_mul_log_le_fourCov_law (n : ℕ) :
    crossProb (law n) * Real.log (1 / crossProb (law n)) ≤ 4 * Real.log 2 * fourCov (law n) := by
  rw [crossProb_law, fourCov_law, log_one_div_pow_eighth]
  have hx : 0 ≤ (1 / 8 : ℝ) ^ n := by positivity
  have hx1 : (1 / 8 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h : 0 ≤ Real.log 2 * ((1 / 8 : ℝ) ^ n * (1 - (1 / 8 : ℝ) ^ n)) :=
    mul_nonneg (Real.log_nonneg one_le_two) (mul_nonneg hx (sub_nonneg.2 hx1))
  calc (1 / 8 : ℝ) ^ n * (3 * n * Real.log 2)
      = 4 * Real.log 2 * ((1 / 8 : ℝ) ^ n * (3 * n / 4 + (1 - (1 / 8 : ℝ) ^ n) / 4)) -
          Real.log 2 * ((1 / 8 : ℝ) ^ n * (1 - (1 / 8 : ℝ) ^ n)) := by ring
    _ ≤ _ := sub_le_self _ h

end DoubledLadder

open DoubledLadder Filter Topology Asymptotics

/-! ### No rate `o(ε log (1 / ε))` -/

/-- **No bound of order `o(ε log (1 / ε))`**: for every `f` with `f(ε) = o(ε log (1 / ε))` as
`ε → 0⁺`, some law of a finite bond network has `0 < ε` and `f(ε) < v`. The laws of the doubled
ladders have `ε = 8 ^ (-n) → 0` and `v ≥ ε log (1 / ε) / (4 log 2)`, while eventually
`f(ε) ≤ ε log (1 / ε) / (8 log 2)`. -/
theorem exists_mem_bondLaws_lt_fourCov_of_isLittleO {f : ℝ → ℝ}
    (hf : f =o[𝓝[>] 0] fun ε => ε * Real.log (1 / ε)) :
    ∃ μ ∈ bondLaws (Fin 4), 0 < crossProb μ ∧ f (crossProb μ) < fourCov μ := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlim : Tendsto (fun n : ℕ => (1 / 8 : ℝ) ^ n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      .of_forall fun n => pow_pos (by norm_num) n⟩
  obtain ⟨n, hn, hn1⟩ :=
    ((hlim.eventually (hf.def (by positivity : 0 < 1 / (8 * Real.log 2)))).and
      (eventually_ge_atTop 1)).exists
  have hrate := crossProb_mul_log_le_fourCov_law n
  rw [crossProb_law] at hrate
  have hx0 : 0 < (1 / 8 : ℝ) ^ n := by positivity
  have hx1 : (1 / 8 : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hL : 0 < (1 / 8 : ℝ) ^ n * Real.log (1 / (1 / 8 : ℝ) ^ n) :=
    mul_pos hx0 (Real.log_pos (one_lt_one_div hx0 hx1))
  refine ⟨law n, law_mem_bondLaws n, (crossProb_law n).symm ▸ hx0, ?_⟩
  rw [crossProb_law]
  calc f ((1 / 8 : ℝ) ^ n) ≤ ‖f ((1 / 8 : ℝ) ^ n)‖ := Real.le_norm_self _
    _ ≤ 1 / (8 * Real.log 2) * ‖(1 / 8 : ℝ) ^ n * Real.log (1 / (1 / 8 : ℝ) ^ n)‖ := hn
    _ = (1 / 8 : ℝ) ^ n * Real.log (1 / (1 / 8 : ℝ) ^ n) / 2 / (4 * Real.log 2) := by
        rw [Real.norm_of_nonneg hL.le]
        field_simp
        ring
    _ < (1 / 8 : ℝ) ^ n * Real.log (1 / (1 / 8 : ℝ) ^ n) / (4 * Real.log 2) :=
        div_lt_div_of_pos_right (half_lt_self hL) (by positivity)
    _ ≤ fourCov (law n) := by
        rw [div_le_iff₀ (by positivity)]
        linarith

/-- `K ε = o(ε log (1 / ε))` as `ε → 0⁺`. -/
private theorem isLittleO_const_mul_mul_log_one_div (K : ℝ) :
    (fun ε : ℝ => K * ε) =o[𝓝[>] 0] fun ε => ε * Real.log (1 / ε) := by
  have hlog : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Function.comp_def] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hK : (fun _ : ℝ => K) =o[𝓝[>] 0] fun ε => Real.log (1 / ε) :=
    isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp hlog))
  exact ((isBigO_refl (fun ε : ℝ => ε) _).mul_isLittleO hK).congr_left fun ε => mul_comm ε K

/-- **No linear bound**: for every `K` some law of a finite bond network has `0 < ε` and
`K ε < v`; the case `f(ε) = K ε` of `exists_mem_bondLaws_lt_fourCov_of_isLittleO`. -/
theorem exists_mem_bondLaws_mul_crossProb_lt_fourCov (K : ℝ) :
    ∃ μ ∈ bondLaws (Fin 4), 0 < crossProb μ ∧ K * crossProb μ < fourCov μ :=
  exists_mem_bondLaws_lt_fourCov_of_isLittleO (isLittleO_const_mul_mul_log_one_div K)

end Percolation
