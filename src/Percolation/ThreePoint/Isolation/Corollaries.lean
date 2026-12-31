/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.HyperedgeRank
public import Percolation.ThreePoint.Laws.GraphCubic
public import Percolation.ThreePoint.Laws.SiteLaws

/-!
# Consequences of inequalities for isolation probabilities

Write `o` for the probability that the terminals of a bond network are pairwise separated, `w` for
the probability that they are all joined, and `Iᵢ` for the probability that the terminal `i` is
joined to no other terminal.

* `sum_mul_card_joined_le`: **how many terminals have company**. The mean number of the terminals
  that are joined to another terminal is at most `φ ^ 2 * log (1 / o)`, for any number of terminals.
* `lawJoin_triangleLaw_hyperedgeLaw_notMem_bondClosure`: **roads and one ferry**. The law of a
  triangle of three edges of probability `p` together with a hyperedge on the three terminals of
  probability `u > p` is not a limit of laws of bond networks.
* `isolProb_mul_le_of_mem_bondClosure`: **intermediate states**. For three terminals
  `I * (1 - I)` is at most the probability `1 - o - w` that exactly two of them are joined
  (`isolProb_mul_le_of_mem_closure_rankLaws`). Hence `max o w ≤ (1 - min o w) ^ 2`
  (`max_le_of_mem_bondClosure`) and `min o w ≤ (3 - √5) / 2 < 0.382` (`min_le_of_mem_bondClosure`).
  So the law of a hyperedge on three terminals with probability `1 / 2` is not a limit of laws of
  bond networks.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions goldenRatio

namespace Percolation

/-! ### Terminals with company -/

/-- **How many terminals have company.** Let `μ` be the law of the terminal partition of a bond
network, or a limit of such laws, with `μ ⊥ > 0`. The mean number of the terminals that are joined
to at least one other terminal is at most `φ ^ 2 * log (1 / μ ⊥)`. -/
theorem sum_mul_card_joined_le {T : Type*} [Fintype T] {μ : Setoid T → ℝ} (hμ : μ ∈ bondClosure T)
    (ho : 0 < μ ⊥) [∀ π : Setoid T, DecidablePred fun i => ∃ j, j ≠ i ∧ π i j] :
    ∑ π, μ π * #{i | ∃ j, j ≠ i ∧ π i j} ≤ φ ^ 2 * Real.log (1 / μ ⊥) := by
  have hnn : ∀ π, 0 ≤ μ π := nonneg_of_mem_bondClosure hμ
  -- the mean is the sum of the probabilities `1 - Iᵢ`
  have hsum : ∑ π, μ π * (#{i | ∃ j, j ≠ i ∧ π i j} : ℝ) = ∑ i, (1 - isolProb μ i) := by
    have h1 : ∀ i, 1 - isolProb μ i = ∑ π, if ∃ j, j ≠ i ∧ π i j then μ π else 0 := fun i => by
      classical
      rw [isolProb_def, lawProb_def, ← sum_eq_one_of_mem_bondClosure hμ, ← sum_sub_distrib]
      refine sum_congr rfl fun π _ => ?_
      by_cases h : ∃ j, j ≠ i ∧ π i j
      · have h' : π ∉ {π : Setoid T | ∀ j, π i j → j = i} := fun h' =>
          let ⟨j, hj, hij⟩ := h
          hj (h' j hij)
        rw [ite_eq_left h, Set.indicator_of_notMem h', sub_zero]
      · have h' : π ∈ {π : Setoid T | ∀ j, π i j → j = i} := fun j hij => by
          by_contra hj
          exact h ⟨j, hj, hij⟩
        rw [ite_eq_right h, Set.indicator_of_mem h', sub_self]
    simp only [h1]
    rw [sum_comm]
    refine sum_congr rfl fun π _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have h := isolProb_goldenRatio hμ
  have hpos : 0 < ∏ i, isolProb μ i := (Real.rpow_pos_of_pos ho _).trans_le h
  have hi : ∀ i, 0 < isolProb μ i := fun i => (lawProb_nonneg hnn _).lt_of_ne fun h0 =>
    hpos.ne' (prod_eq_zero (mem_univ i) h0.symm)
  have hl := Real.log_le_log (Real.rpow_pos_of_pos ho _) h
  rw [Real.log_rpow ho, Real.log_prod fun i _ => (hi i).ne'] at hl
  have hle : ∑ i, (1 - isolProb μ i) ≤ ∑ i, -Real.log (isolProb μ i) :=
    sum_le_sum fun i _ => by linarith [Real.log_le_sub_one_of_pos (hi i)]
  rw [sum_neg_distrib] at hle
  rw [hsum, one_div, Real.log_inv]
  linarith

/-! ### Roads and one ferry -/

/-- The arithmetic of roads and one ferry: `a` and `b` are the probabilities that a road and the
ferry are closed. -/
private theorem not_rpow_le_of_lt {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    ¬(a * a * a * b) ^ (9 / 4 : ℝ) ≤ a ^ 2 * b * (a ^ 2 * b) * (a ^ 2 * b) := by
  intro h
  have ha : 0 < a := hb.trans hab
  -- take fourth powers
  have h4 := pow_le_pow_left₀ (by positivity) h 4
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show (9 / 4 : ℝ) * (4 : ℕ) = (9 : ℕ) by norm_num, Real.rpow_natCast] at h4
  have h3 : a ^ 24 * b ^ 9 * a ^ 3 ≤ a ^ 24 * b ^ 9 * b ^ 3 := by
    calc a ^ 24 * b ^ 9 * a ^ 3 = (a * a * a * b) ^ 9 := by ring
      _ ≤ (a ^ 2 * b * (a ^ 2 * b) * (a ^ 2 * b)) ^ 4 := h4
      _ = a ^ 24 * b ^ 9 * b ^ 3 := by ring
  have hlt : b ^ 3 < a ^ 3 := pow_lt_pow_left₀ hab hb.le (by norm_num)
  exact absurd (le_of_mul_le_mul_left h3 (by positivity)) (not_le.2 hlt)

/-- **Roads and one ferry.** Let `p < u < 1`. The law of three edges between three terminals, each
open with probability `p`, together with a hyperedge on the three terminals that is open with
probability `u`, is neither the law of a bond network nor a limit of such laws. -/
theorem lawJoin_triangleLaw_hyperedgeLaw_notMem_bondClosure {p u : ℝ} (hpu : p < u) (hu : u < 1) :
    lawJoin (triangleLaw fun _ => p) (hyperedgeLaw univ u) ∉ bondClosure (Fin 3) := by
  intro hμ
  have h := isolProb_isolationExponent hμ
  have hc : 1 < (univ : Finset (Fin 3)).card := by decide
  have h1p : 0 < 1 - p := by linarith
  have h1u : 0 < 1 - u := by linarith
  have hT : ∀ i, isolProb (triangleLaw fun _ => p) i = (1 - p) ^ 2 := fun i => by
    have h := isolProb_triangleLaw_mul (fun _ => p) i
    rw [triangleLaw_bot] at h
    simp only [Fin.prod_univ_three] at h
    exact mul_right_cancel₀ h1p.ne' (h.trans (by ring))
  simp only [Fintype.card_fin, isolationExponent_three, isolProb_lawJoin, lawJoin_apply_bot, hT,
    hyperedgeLaw_bot hc, triangleLaw_bot, Fin.prod_univ_three,
    isolProb_hyperedgeLaw_of_mem hc (mem_univ _)] at h
  exact not_rpow_le_of_lt h1u (by linarith) h

/-! ### Isolation and intermediate states -/

/-- **Ordinary roads can do less.** In a limit `μ` of laws of bond networks with three terminals the
probability `I` that a given terminal is isolated satisfies
`I * (1 - I) ≤ x₀ + x₁ + x₂`, where `xⱼ = μ (alone j)`. -/
theorem isolProb_mul_le_of_mem_bondClosure {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondClosure (Fin 3))
    (i : Fin 3) : isolProb μ i * (1 - isolProb μ i) ≤ ∑ j, μ (alone j) := by
  have h := isolProb_mul_le_of_mem_closure_rankLaws (T := Fin 3) (by simp)
    (by simpa [rankLaws_two, bondClosure_def] using hμ) i
  have hsum := sum_eq_one_of_mem_bondClosure hμ
  rw [sum_setoid_fin_three] at hsum
  rw [Fintype.card_fin] at h
  norm_num at h
  linarith

/-- For a limit of laws of bond networks with three terminals, with `o = μ ⊥` and `w = μ ⊤`, one has
`max o w ≤ (1 - min o w) ^ 2`. -/
theorem max_le_of_mem_bondClosure {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondClosure (Fin 3)) :
    max (μ ⊥) (μ ⊤) ≤ (1 - min (μ ⊥) (μ ⊤)) ^ 2 := by
  have h := isolProb_mul_le_of_mem_bondClosure hμ 0
  have hnn := nonneg_of_mem_bondClosure hμ
  have hsum := sum_eq_one_of_mem_bondClosure hμ
  rw [sum_setoid_fin_three] at hsum
  have h0 := single_le_sum (f := fun j => μ (alone j)) (fun j _ => hnn _) (mem_univ 0)
  rw [isolProb_fin_three] at h
  -- `m ≤ I ≤ 1 - m` for `m = min o w`
  set S := ∑ j, μ (alone j)
  set m := min (μ ⊥) (μ ⊤) with hm
  have hmM : m + max (μ ⊥) (μ ⊤) = μ ⊥ + μ ⊤ := min_add_max _ _
  have h1 : m ≤ μ ⊥ + μ (alone 0) := (min_le_left _ _).trans (le_add_of_nonneg_right (hnn _))
  have h2 : μ ⊥ + μ (alone 0) ≤ 1 - m := by linarith [min_le_right (μ ⊥) (μ ⊤)]
  have h3 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  nlinarith

/-- For a limit of laws of bond networks with three terminals, `min (μ ⊥) (μ ⊤)` is at most
`(3 - √5) / 2`. -/
theorem min_le_of_mem_bondClosure {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondClosure (Fin 3)) :
    min (μ ⊥) (μ ⊤) ≤ (3 - √5) / 2 := by
  have h := max_le_of_mem_bondClosure hμ
  have hnn := nonneg_of_mem_bondClosure hμ
  have hsum := sum_eq_one_of_mem_bondClosure hμ
  rw [sum_setoid_fin_three] at hsum
  have h0 : 0 ≤ ∑ j, μ (alone j) := sum_nonneg fun j _ => hnn _
  set m := min (μ ⊥) (μ ⊤) with hm
  have hle : m ≤ max (μ ⊥) (μ ⊤) := min_le_max
  have hmM : m + max (μ ⊥) (μ ⊤) = μ ⊥ + μ ⊤ := min_add_max _ _
  -- `m ^ 2 - 3 m + 1 ≥ 0` and `m ≤ 1 / 2`
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h5' := Real.sqrt_nonneg 5
  by_contra! hlt
  nlinarith

end Percolation
