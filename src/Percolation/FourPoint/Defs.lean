/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import BernoulliCube.Influence
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Percolation.Law.Probability.Defs

/-!
# Four terminals: definitions

Outline: `GUIDE.md` §9.9.

Let `a, b, c, d` be four vertices, `A` the event that `a` and `b` are joined and `B` the event that
`c` and `d` are joined.

* `IsCrossing π a b c d` says that the partition `π` separates `a` from `b` and joins each of
  them to one of `c`, `d`: on the four points it is `ac | bd` or `ad | bc`. The relation is
  symmetric under the exchange of `a` and `b`, of `c` and `d`, and of the two pairs
  (`IsCrossing.swap_left`, `isCrossing_swap_right`, `isCrossing_swap_pairs`), and it passes to
  traces (`isCrossing_comap`).
* For a law `μ` on the partitions of `Fin 4`, with the terminals `a, b, c, d = 0, 1, 2, 3`,
  `crossProb μ` is the probability of a crossing and `fourCov μ` the covariance of `A` and `B`.
  For the law of a network they are the probability of the crossing event and the covariance of
  the two connection events (`crossProb_termLaw`, `fourCov_termLaw`), and both are continuous in
  `μ`.
* `randomEdges p` is the set of random hyperedges, whose probability is neither `0` nor `1`; for
  probabilities in `[0, 1]` these lie strictly between `0` and `1`
  (`mem_randomEdges_iff_of_isBias`). Changing one bias adds at most that hyperedge, and setting it
  to `0` or `1` removes it (`randomEdges_update_subset`, `randomEdges_update_subset_erase`).
* `FairInfluenceBound M` says that in every bond network whose random edges are fair the total
  influence of the random edges on a connection is at most `M m`, where `m ≥ 1` bounds the number of
  random edges.
* `entropyCap t` is `4 t log (1 / t)` for `t ≤ 1 / e` and `4 / e` beyond: the least nondecreasing
  majorant of `4 t log (1 / t)` on `[0, ∞)`.
* `doubledLadder n` is the chain of `n` four-cycles: the vertices `(k, s)` with `k ≤ n` and `s` a
  side, and the four edges between the levels `k` and `k + 1`.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-! ### Crossing partitions -/

section Crossing

variable {α β : Type*}

/-- The partition `π` separates `a` from `b` and joins each of them to one of `c`, `d`: it induces
`ac | bd` or `ad | bc` on the four points. -/
def IsCrossing (π : Setoid α) (a b c d : α) : Prop :=
  ¬π a b ∧ (π a c ∧ π b d ∨ π a d ∧ π b c)

variable {π : Setoid α} {a b c d : α}

/-- Unfolding of `IsCrossing`. -/
theorem isCrossing_iff :
    IsCrossing π a b c d ↔ ¬π a b ∧ (π a c ∧ π b d ∨ π a d ∧ π b c) :=
  Iff.rfl

/-- A crossing does not join `c` and `d`. -/
theorem IsCrossing.not_rel_right (h : IsCrossing π a b c d) : ¬π c d := by
  obtain ⟨hab, ⟨hac, hbd⟩ | ⟨had, hbc⟩⟩ := h
  · exact fun hcd => hab (π.trans' hac (π.trans' hcd (π.symm' hbd)))
  · exact fun hcd => hab (π.trans' had (π.trans' (π.symm' hcd) (π.symm' hbc)))

/-- Exchanging `a` and `b` preserves a crossing. -/
theorem IsCrossing.swap_left (h : IsCrossing π a b c d) : IsCrossing π b a c d := by
  obtain ⟨hab, ⟨hac, hbd⟩ | ⟨had, hbc⟩⟩ := h
  · exact ⟨fun h => hab (π.symm' h), .inr ⟨hbd, hac⟩⟩
  · exact ⟨fun h => hab (π.symm' h), .inl ⟨hbc, had⟩⟩

/-- A crossing is symmetric in `a` and `b`. -/
theorem isCrossing_swap_left : IsCrossing π b a c d ↔ IsCrossing π a b c d :=
  ⟨IsCrossing.swap_left, IsCrossing.swap_left⟩

/-- A crossing is symmetric in `c` and `d`. -/
theorem isCrossing_swap_right : IsCrossing π a b d c ↔ IsCrossing π a b c d := by
  simp only [IsCrossing, or_comm]

/-- A crossing is symmetric under the exchange of the pairs `a, b` and `c, d`. -/
theorem isCrossing_swap_pairs : IsCrossing π c d a b ↔ IsCrossing π a b c d := by
  have key : ∀ {a b c d : α}, IsCrossing π a b c d → IsCrossing π c d a b := fun h =>
    ⟨h.not_rel_right, by
      obtain ⟨-, ⟨hac, hbd⟩ | ⟨had, hbc⟩⟩ := h
      · exact .inl ⟨π.symm' hac, π.symm' hbd⟩
      · exact .inr ⟨π.symm' hbc, π.symm' had⟩⟩
  exact ⟨key, key⟩

/-- A crossing of a trace is a crossing of the images. -/
theorem isCrossing_comap {π : Setoid β} {f : α → β} :
    IsCrossing (π.comap f) a b c d ↔ IsCrossing π (f a) (f b) (f c) (f d) :=
  Iff.rfl

end Crossing

/-! ### Four-point laws -/

section FourPointLaw

variable (μ : Setoid (Fin 4) → ℝ)

/-- The probability that the law `μ` on the partitions of `Fin 4` gives a crossing of the pairs
`0, 1` and `2, 3`. -/
noncomputable def crossProb : ℝ :=
  lawProb μ {π | IsCrossing π 0 1 2 3}

/-- Unfolding of `crossProb`. -/
theorem crossProb_def : crossProb μ = lawProb μ {π | IsCrossing π 0 1 2 3} :=
  rfl

/-- The covariance of the events that `0, 1` are joined and that `2, 3` are joined, under the law
`μ` on the partitions of `Fin 4`. -/
noncomputable def fourCov : ℝ :=
  lawProb μ {π | π 0 1 ∧ π 2 3} - connProb μ 0 1 * connProb μ 2 3

/-- Unfolding of `fourCov`. -/
theorem fourCov_def :
    fourCov μ = lawProb μ {π | π 0 1 ∧ π 2 3} - connProb μ 0 1 * connProb μ 2 3 :=
  rfl

/-- The crossing probability is continuous in the law. -/
theorem continuous_crossProb : Continuous crossProb :=
  continuous_lawProb _

/-- The four-point covariance is continuous in the law. -/
theorem continuous_fourCov : Continuous fourCov :=
  (continuous_lawProb _).sub ((continuous_connProb 0 1).mul (continuous_connProb 2 3))

variable {V E : Type*} [Fintype E] [DecidableEq E] (G : Network V E) (t : Fin 4 → V)
  (p : E → ℝ)

/-- The crossing probability of the law of a network is the probability of the crossing event. -/
theorem crossProb_termLaw :
    crossProb (G.termLaw t p) = bernProb p {ω | IsCrossing (G.conn ω) (t 0) (t 1) (t 2) (t 3)} :=
  lawProb_termLaw G t p _

/-- The four-point covariance of the law of a network is the covariance of the two connection
events. -/
theorem fourCov_termLaw :
    fourCov (G.termLaw t p) = bernCov p ({ω | G.conn ω (t 0) (t 1)}.indicator 1)
      ({ω | G.conn ω (t 2) (t 3)}.indicator 1) := by
  rw [fourCov, connProb_termLaw, connProb_termLaw, lawProb_termLaw, bernCov,
    show (fun ω => {ω | G.conn ω (t 0) (t 1)}.indicator (1 : (E → Bool) → ℝ) ω *
        {ω | G.conn ω (t 2) (t 3)}.indicator 1 ω) =
      {ω | G.conn ω (t 0) (t 1)}.indicator 1 * {ω | G.conn ω (t 2) (t 3)}.indicator 1 from rfl,
    bernExp_indicator_mul_indicator]
  rfl

end FourPointLaw

/-! ### The closed law space -/

section Closure

variable {μ : Setoid (Fin 4) → ℝ}

/-- The crossing probability of a law of `bondClosure (Fin 4)` is nonnegative. -/
theorem crossProb_nonneg_of_mem_bondClosure (hμ : μ ∈ bondClosure (Fin 4)) : 0 ≤ crossProb μ :=
  lawProb_nonneg (nonneg_of_mem_bondClosure hμ) _

/-- The crossing probability of a law of `bondClosure (Fin 4)` is at most one. -/
theorem crossProb_le_one_of_mem_bondClosure (hμ : μ ∈ bondClosure (Fin 4)) : crossProb μ ≤ 1 := by
  rw [← sum_eq_one_of_mem_bondClosure hμ, ← lawProb_univ]
  exact lawProb_mono (nonneg_of_mem_bondClosure hμ) (Set.subset_univ _)

/-- **Harris' inequality on the closed law space**: the connections `0 ∼ 1` and `2 ∼ 3` are
positively correlated under every law of `bondClosure (Fin 4)`. -/
theorem fourCov_nonneg_of_mem_bondClosure (hμ : μ ∈ bondClosure (Fin 4)) : 0 ≤ fourCov μ := by
  have hnet : bondLaws (Fin 4) ⊆ {μ | 0 ≤ fourCov μ} := fun ν ⟨h, j, G, p, _, hp, hν⟩ => by
    change 0 ≤ fourCov ν
    rw [hν, fourCov_termLaw]
    exact bernCov_nonneg hp (G.isUpperSet_setOf_conn _ _).monotone_indicator_one
      (G.isUpperSet_setOf_conn _ _).monotone_indicator_one
  exact closure_minimal hnet (isClosed_le continuous_const continuous_fourCov) hμ

/-- The four-point covariance of a law of `bondClosure (Fin 4)` is at most `1 / 4`: with
`t = P(0 ∼ 1, 2 ∼ 3)` it is at most `t - t ^ 2`. -/
theorem fourCov_le_one_fourth_of_mem_bondClosure (hμ : μ ∈ bondClosure (Fin 4)) :
    fourCov μ ≤ 1 / 4 := by
  have hnn := nonneg_of_mem_bondClosure hμ
  have ht : 0 ≤ lawProb μ {π | π 0 1 ∧ π 2 3} := lawProb_nonneg hnn _
  have h1 : lawProb μ {π | π 0 1 ∧ π 2 3} ≤ connProb μ 0 1 := lawProb_mono hnn fun _ h => h.1
  have h2 : lawProb μ {π | π 0 1 ∧ π 2 3} ≤ connProb μ 2 3 := lawProb_mono hnn fun _ h => h.2
  rw [fourCov_def]
  generalize lawProb μ {π | π 0 1 ∧ π 2 3} = t at *
  linarith [mul_le_mul h1 h2 ht (ht.trans h1), sq_nonneg (t - 1 / 2)]

end Closure

/-! ### Random edges and influences -/

section Influence

variable {E : Type*} [Fintype E]

/-- The random hyperedges: those whose probability is neither `0` nor `1`. -/
noncomputable def randomEdges (p : E → ℝ) : Finset E :=
  {e | p e ≠ 0 ∧ p e ≠ 1}

/-- Membership in `randomEdges`. -/
@[simp]
theorem mem_randomEdges {p : E → ℝ} {e : E} : e ∈ randomEdges p ↔ p e ≠ 0 ∧ p e ≠ 1 := by
  simp [randomEdges]

/-- For probabilities in `[0, 1]` the random hyperedges are those with probability strictly
between `0` and `1`. -/
theorem mem_randomEdges_iff_of_isBias {p : E → ℝ} (hp : IsBias p) {e : E} :
    e ∈ randomEdges p ↔ 0 < p e ∧ p e < 1 := by
  rw [mem_randomEdges, (hp e).1.lt_iff_ne', (hp e).2.lt_iff_ne]

/-- Changing one bias adds at most that hyperedge to the random hyperedges. -/
theorem randomEdges_update_subset [DecidableEq E] (p : E → ℝ) (e : E) (t : ℝ) :
    randomEdges (Function.update p e t) ⊆ insert e (randomEdges p) := fun x hx => by
  rcases eq_or_ne x e with rfl | hxe
  · exact mem_insert_self x _
  · rw [mem_randomEdges, Function.update_of_ne hxe, ← mem_randomEdges] at hx
    exact mem_insert_of_mem hx

/-- Setting one bias to `0` or `1` removes that hyperedge from the random hyperedges. -/
theorem randomEdges_update_subset_erase [DecidableEq E] (p : E → ℝ) (e : E) {t : ℝ}
    (ht : t = 0 ∨ t = 1) : randomEdges (Function.update p e t) ⊆ (randomEdges p).erase e :=
  fun x hx => by
    rcases eq_or_ne x e with rfl | hxe
    · rcases ht with rfl | rfl <;> simp at hx
    · exact mem_erase.2 ⟨hxe, (mem_insert.1 (randomEdges_update_subset p e t hx)).resolve_left hxe⟩

end Influence

/-- In every bond network whose random edges are fair, the sum of the influences of the random
edges on the connection of two vertices is at most `M m`, when there are at most `m ≥ 1` random
edges. Edges with probability `0` or `1` are allowed in any number. -/
def FairInfluenceBound (M : ℕ → ℝ) : Prop :=
  ∀ (k j : ℕ) (G : Network (Fin k) (Fin j)) (p : Fin j → ℝ), G.IsBond →
    (∀ e, p e = 0 ∨ p e = 1 / 2 ∨ p e = 1) → ∀ (x y : Fin k) (m : ℕ), 1 ≤ m →
      (randomEdges p).card ≤ m →
        ∑ e ∈ randomEdges p, influence p ({ω | G.conn ω x y}.indicator 1) e ≤ M m

/-! ### The entropy cap -/

/-- The function `4 t log (1 / t)` for `t ≤ 1 / e`, continued by its maximum `4 / e` for
`t ≥ 1 / e`. -/
noncomputable def entropyCap (t : ℝ) : ℝ :=
  4 * Real.negMulLog (min t (Real.exp (-1)))

/-- Unfolding of `entropyCap`. -/
theorem entropyCap_def (t : ℝ) : entropyCap t = 4 * Real.negMulLog (min t (Real.exp (-1))) :=
  rfl

/-! ### The doubled ladder -/

/-- The doubled ladder with `n` cells: the vertices `(k, s)` with `k ≤ n` and `s : Bool`, and for
every `k < n` the four edges `(k, s) (k + 1, s')`. -/
def doubledLadder (n : ℕ) : Network (Fin (n + 1) × Bool) (Fin n × Bool × Bool) where
  members e := {(e.1.castSucc, e.2.1), (e.1.succ, e.2.2)}

/-- The members of an edge of the doubled ladder. -/
@[simp]
theorem members_doubledLadder (n : ℕ) (e : Fin n × Bool × Bool) :
    (doubledLadder n).members e = {(e.1.castSucc, e.2.1), (e.1.succ, e.2.2)} :=
  rfl

/-- The doubled ladder is a bond network. -/
theorem isBond_doubledLadder (n : ℕ) : (doubledLadder n).IsBond := fun e =>
  (Finset.card_insert_le _ _).trans (by simp)

end Percolation
