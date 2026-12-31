/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Isolation.Basic

/-!
# The reverse Harris inequality for two far terminals

Outline: `GUIDE.md` §7.2.

Let `x`, `c`, `d` be vertices of a bond network, `Y` the event that `x` is joined to `c` or `d`,
and `U` the event that `c` and `d` are not joined. With `o` the probability that `x`, `c`, `d` are
pairwise disconnected:

* `Network.reverseHarris_refined`: `(2 o) ^ 3 ≤ P(x ≁ c, x ≁ d) (P(U) + o) ^ 3`. It is the weighted
  isolation inequality `o ^ 3 ≤ Iₓ (I_c I_d) ^ (3 / 2)` (`isolProb_weighted` with the weights
  `1, 3 / 2, 3 / 2`) together with `I_c I_d ≤ ((I_c + I_d) / 2) ^ 2` and `I_c + I_d = P(U) + o`.
* `Network.reverseHarris`: `P(Y) P(U) ≤ (3 / 2) P(Y ∩ U)`, from the refined form and the identity
  `3 (u - o) (u + o) ^ 3 - 2 u ((u + o) ^ 3 - 8 o ^ 3) = (u - o) ^ 3 (u + 3 o)`.

The vertices need not be distinct: the inequalities hold for the law of the terminals
`![x, c, d]`.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-- For three terminals, `1` and `2` are not joined exactly in `⊥`, `alone 1`, and `alone 2`. -/
theorem lawProb_not_rel_one_two (μ : Setoid (Fin 3) → ℝ) :
    lawProb μ {π | ¬π 1 2} = μ ⊥ + μ (alone 1) + μ (alone 2) := by
  classical
  rw [lawProb, sum_setoid_fin_three, Fin.sum_univ_three]
  simp [alone_rel, Setoid.top_def]
  ring

/-- Two nonnegative reals satisfy `a ^ (3 / 2) * b ^ (3 / 2) ≤ ((a + b) / 2) ^ 3`. -/
private theorem rpow_three_halves_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (3 / 2 : ℝ) * b ^ (3 / 2 : ℝ) ≤ ((a + b) / 2) ^ 3 := by
  rw [← Real.mul_rpow ha hb]
  have hx : 0 ≤ (a + b) / 2 := by positivity
  have hab : a * b ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  calc (a * b) ^ (3 / 2 : ℝ) ≤ (((a + b) / 2) ^ 2) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hab (by norm_num)
    _ = ((a + b) / 2) ^ 3 := by
        rw [← Real.rpow_natCast ((a + b) / 2) 2, ← Real.rpow_mul hx,
          ← Real.rpow_natCast ((a + b) / 2) 3]
        norm_num

/-- **Refined reverse Harris inequality** in the closed law space of bond percolation, with the
root `0` and the far terminals `1`, `2`. -/
theorem reverseHarris_refined_law {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondClosure (Fin 3)) :
    (2 * μ ⊥) ^ 3 ≤ isolProb μ 0 * (lawProb μ {π | ¬π 1 2} + μ ⊥) ^ 3 := by
  have hI : μ ⊥ ^ ((3 / 2 : ℝ) + 3 / 2) ≤
      isolProb μ 0 ^ (1 : ℝ) * isolProb μ 1 ^ (3 / 2 : ℝ) * isolProb μ 2 ^ (3 / 2 : ℝ) :=
    isolProb_weighted hμ (by decide) (by decide) (by decide) zero_le_one (by norm_num)
      (by norm_num) (by norm_num)
  have hnn : ∀ π, 0 ≤ μ π := fun π => nonneg_of_mem_bondClosure hμ π
  have hA : ∀ i, 0 ≤ isolProb μ i := fun i => by
    rw [isolProb_fin_three]
    exact add_nonneg (hnn _) (hnn _)
  have hL : lawProb μ {π | ¬π 1 2} + μ ⊥ = isolProb μ 1 + isolProb μ 2 := by
    rw [lawProb_not_rel_one_two, isolProb_fin_three, isolProb_fin_three]
    ring
  have e3 : μ ⊥ ^ ((3 / 2 : ℝ) + 3 / 2) = μ ⊥ ^ 3 := by
    rw [show (3 / 2 : ℝ) + 3 / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e3, Real.rpow_one] at hI
  have h1 : μ ⊥ ^ 3 ≤ isolProb μ 0 * ((isolProb μ 1 + isolProb μ 2) / 2) ^ 3 := by
    calc μ ⊥ ^ 3 ≤ isolProb μ 0 * (isolProb μ 1 ^ (3 / 2 : ℝ) * isolProb μ 2 ^ (3 / 2 : ℝ)) := by
          rw [← mul_assoc]; exact hI
      _ ≤ isolProb μ 0 * ((isolProb μ 1 + isolProb μ 2) / 2) ^ 3 :=
          mul_le_mul_of_nonneg_left (rpow_three_halves_mul_le (hA 1) (hA 2)) (hA 0)
  rw [hL]
  have h2 : (2 : ℝ) ^ 3 = 8 := by norm_num
  calc (2 * μ ⊥) ^ 3 = 8 * μ ⊥ ^ 3 := by rw [mul_pow, h2]
    _ ≤ 8 * (isolProb μ 0 * ((isolProb μ 1 + isolProb μ 2) / 2) ^ 3) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = isolProb μ 0 * (isolProb μ 1 + isolProb μ 2) ^ 3 := by ring

/-- The polynomial step from the refined form to the constant `3 / 2`: if
`(2 o) ^ 3 ≤ (1 - y) (u + o) ^ 3` with `0 ≤ o ≤ u`, then `y u ≤ (3 / 2) (u - o)`. -/
theorem mul_le_three_halves_of_refined {o u y : ℝ} (ho : 0 ≤ o) (hou : o ≤ u)
    (h : (2 * o) ^ 3 ≤ (1 - y) * (u + o) ^ 3) : y * u ≤ 3 / 2 * (u - o) := by
  rcases eq_or_lt_of_le (show 0 ≤ u + o by linarith) with hs | hpos
  · have hu : u = 0 := by linarith
    have ho0 : o = 0 := by linarith
    subst hu ho0
    norm_num
  have hS : 0 < (u + o) ^ 3 := pow_pos hpos 3
  have e1 : (2 * o) ^ 3 = 8 * o ^ 3 := by ring
  have e2 : (1 - y) * (u + o) ^ 3 = (u + o) ^ 3 - y * (u + o) ^ 3 := by ring
  rw [e1, e2] at h
  have h' : y * (u + o) ^ 3 ≤ (u + o) ^ 3 - 8 * o ^ 3 := by linarith
  have key : 2 * u * (y * (u + o) ^ 3) ≤ 2 * u * ((u + o) ^ 3 - 8 * o ^ 3) :=
    mul_le_mul_of_nonneg_left h' (by linarith)
  have hid : 3 * (u - o) * (u + o) ^ 3 - 2 * u * ((u + o) ^ 3 - 8 * o ^ 3) =
      (u - o) ^ 3 * (u + 3 * o) := by ring
  have hnn : 0 ≤ (u - o) ^ 3 * (u + 3 * o) :=
    mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)
  have hmain : (y * u) * (2 * (u + o) ^ 3) ≤ (3 / 2 * (u - o)) * (2 * (u + o) ^ 3) := by
    linarith
  exact le_of_mul_le_mul_right hmain (by positivity)

namespace Network

variable {V E : Type*} [Finite V] [Fintype E] [DecidableEq E] (G : Network V E)

/-- **Refined reverse Harris inequality** `(2 o) ^ 3 ≤ P(x ≁ c, x ≁ d) (P(c ≁ d) + o) ^ 3` in bond
percolation, where `o` is the probability that `x`, `c`, `d` are pairwise disconnected. -/
theorem reverseHarris_refined (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (x c d : V) :
    let o := bernProb p {ω | ¬G.conn ω x c ∧ ¬G.conn ω x d ∧ ¬G.conn ω c d}
    (2 * o) ^ 3 ≤ bernProb p {ω | ¬G.conn ω x c ∧ ¬G.conn ω x d} *
      (bernProb p {ω | ¬G.conn ω c d} + o) ^ 3 := by
  intro o
  classical
  have := Fintype.ofFinite V
  have hμ : G.termLaw ![x, c, d] p ∈ bondClosure (Fin 3) :=
    subset_closure (termLaw_mem_bondLaws G hG ![x, c, d] hp)
  have hR := reverseHarris_refined_law hμ
  have hbot : G.termLaw ![x, c, d] p ⊥ =
      bernProb p {ω | ¬G.conn ω x c ∧ ¬G.conn ω x d ∧ ¬G.conn ω c d} := by
    rw [termLaw_bot, separationProb_def]
    refine congrArg (bernProb p) (Set.ext fun ω => ?_)
    simp only [Set.mem_ofPred_eq, Finset.mem_univ, true_implies]
    constructor
    · intro h
      exact ⟨fun hc => absurd (h 0 1 hc) (by decide), fun hc => absurd (h 0 2 hc) (by decide),
        fun hc => absurd (h 1 2 hc) (by decide)⟩
    · rintro ⟨h1, h2, h3⟩ i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact absurd hij h1
        | exact absurd hij h2
        | exact absurd hij h3
        | exact absurd ((G.conn ω).symm hij) h1
        | exact absurd ((G.conn ω).symm hij) h2
        | exact absurd ((G.conn ω).symm hij) h3
  have hI0 : isolProb (G.termLaw ![x, c, d] p) 0 =
      bernProb p {ω | ¬G.conn ω x c ∧ ¬G.conn ω x d} := by
    rw [isolProb_termLaw]
    congr 1
    refine Set.ext fun ω => ?_
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨fun hc => absurd (h 1 hc) (by decide), fun hc => absurd (h 2 hc) (by decide)⟩
    · rintro ⟨h1, h2⟩ j hc
      fin_cases j
      · rfl
      · exact absurd hc h1
      · exact absurd hc h2
  have hL : lawProb (G.termLaw ![x, c, d] p) {π | ¬π 1 2} =
      bernProb p {ω | ¬G.conn ω c d} := by
    rw [lawProb_termLaw]
    congr 1
  rw [hbot, hI0, hL] at hR
  exact hR

/-- **Reverse Harris inequality with the constant `3 / 2`** in bond percolation: the increasing
event that `x` is joined to `c` or `d` and the decreasing event that `c` and `d` are not joined
satisfy `P(Y) P(U) ≤ (3 / 2) P(Y ∩ U)`. -/
theorem reverseHarris (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (x c d : V) :
    bernProb p {ω | G.conn ω x c ∨ G.conn ω x d} * bernProb p {ω | ¬G.conn ω c d} ≤
      3 / 2 * bernProb p {ω | (G.conn ω x c ∨ G.conn ω x d) ∧ ¬G.conn ω c d} := by
  classical
  have hR : (2 * bernProb p {ω | ¬G.conn ω x c ∧ ¬G.conn ω x d ∧ ¬G.conn ω c d}) ^ 3 ≤
      bernProb p {ω | ¬G.conn ω x c ∧ ¬G.conn ω x d} *
        (bernProb p {ω | ¬G.conn ω c d} +
          bernProb p {ω | ¬G.conn ω x c ∧ ¬G.conn ω x d ∧ ¬G.conn ω c d}) ^ 3 :=
    reverseHarris_refined G hG hp x c d
  have hcompl : bernProb p {ω | ¬G.conn ω x c ∧ ¬G.conn ω x d} =
      1 - bernProb p {ω | G.conn ω x c ∨ G.conn ω x d} := by
    rw [← bernProb_compl]
    congr 1
    refine Set.ext fun ω => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_or]
  have hdisj : Disjoint {ω | (G.conn ω x c ∨ G.conn ω x d) ∧ ¬G.conn ω c d}
      {ω | ¬G.conn ω x c ∧ ¬G.conn ω x d ∧ ¬G.conn ω c d} := by
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    rcases h1 with ⟨h1 | h1, -⟩
    · exact h2.1 h1
    · exact h2.2.1 h1
  have hsplit : bernProb p {ω | (G.conn ω x c ∨ G.conn ω x d) ∧ ¬G.conn ω c d} +
      bernProb p {ω | ¬G.conn ω x c ∧ ¬G.conn ω x d ∧ ¬G.conn ω c d} =
        bernProb p {ω | ¬G.conn ω c d} := by
    rw [← bernProb_union_disjoint p hdisj]
    congr 1
    refine Set.ext fun ω => ?_
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have ho0 : 0 ≤ bernProb p {ω | ¬G.conn ω x c ∧ ¬G.conn ω x d ∧ ¬G.conn ω c d} :=
    bernProb_nonneg hp _
  have hou : bernProb p {ω | ¬G.conn ω x c ∧ ¬G.conn ω x d ∧ ¬G.conn ω c d} ≤
      bernProb p {ω | ¬G.conn ω c d} :=
    bernProb_mono hp fun ω h => h.2.2
  rw [hcompl] at hR
  have key := mul_le_three_halves_of_refined ho0 hou hR
  have hZ : bernProb p {ω | (G.conn ω x c ∨ G.conn ω x d) ∧ ¬G.conn ω c d} =
      bernProb p {ω | ¬G.conn ω c d} -
        bernProb p {ω | ¬G.conn ω x c ∧ ¬G.conn ω x d ∧ ¬G.conn ω c d} := by
    linarith
  rw [hZ]
  exact key

end Network

end Percolation
