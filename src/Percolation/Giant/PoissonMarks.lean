/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.PoissonOccupancy
public import BernoulliCube.Variance
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Percolation.Giant.Defs
public import Percolation.Giant.MarkedClusters
public import Percolation.Tools.Order.ClassSum

/-!
# Poisson marks on the clusters

See `GUIDE.md` §8. With intensity `μ` on the vertices, the conditional mean `Z` of the
number of marked clusters is the sum of `1 - exp (-m)` over clusters of intensity `m`.
The mean is a Poisson mixture of fixed lists of marks. To bound its variance it suffices to
average `2 Cov(Z, H) ≤ Var Z + Var H` over the lists, where `H` counts the clusters hit by
one list. This only requires passing a linear functional through the series.
-/

@[expose] public section

open BernoulliCube Finset ProbabilityTheory

variable {V E : Type*}

section Mixture

variable [Fintype V]

namespace Setoid

/-- Count the classes met by a list of marks by subtracting each class's avoidance indicator. -/
private theorem card_range_mk_eq_sum (r : Setoid V) {n : ℕ} (v : Fin n → V) :
    open Classical in
    (Nat.card (Set.range fun i => (⟦v i⟧ : Quotient r)) : ℝ) =
      ∑ q : Quotient r,
        (1 - if ∀ i, v i ∉ univ.filter (fun x => Quotient.mk r x = q) then 1 else 0) := by
  classical
  simp only [mem_filter_univ, ← not_exists, ite_not, sub_ite, sub_zero, sub_self, sum_boole]
  rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  congr 2
  ext q
  rw [Set.mem_range, mem_coe, mem_filter_univ]

/-- The Poisson expansion of the class sum. Each list contributes its number of distinct
classes, weighted by the product of the intensities at its entries. -/
theorem hasSum_card_range_mk (r : Setoid V) (μ : V → ℝ) :
    HasSum (fun n : ℕ => Real.exp (-∑ x, μ x) / n.factorial *
      ∑ v : Fin n → V, (∏ i, μ (v i)) *
        (Nat.card (Set.range fun i => (⟦v i⟧ : Quotient r)) : ℝ))
      (r.classSum μ fun m => 1 - Real.exp (-m)) := by
  classical
  let K (q : Quotient r) := univ.filter fun x => Quotient.mk r x = q
  have hall : HasSum (fun n : ℕ => Real.exp (-∑ x, μ x) / n.factorial *
      ∑ v : Fin n → V, ∏ i, μ (v i)) 1 := by
    simpa using hasSum_avoid μ ∅
  have hq (q : Quotient r) :
      HasSum (fun n : ℕ => Real.exp (-∑ x, μ x) / n.factorial *
        ∑ v : Fin n → V, (∏ i, μ (v i)) * (1 - if ∀ i, v i ∉ K q then 1 else 0))
        (1 - Real.exp (-∑ x ∈ K q, μ x)) := by
    have hmiss := hasSum_avoid μ (K q)
    rw [← Real.exp_sum, sum_neg_distrib] at hmiss
    simpa only [mul_sub, mul_one, sum_sub_distrib] using hall.sub hmiss
  convert hasSum_sum (s := univ) (fun q _ => hq q) using 1
  · funext n
    simp only [card_range_mk_eq_sum, K, mul_sum]
    exact sum_comm
  · rw [classSum]

end Setoid

namespace Percolation.Network

/-- The covariance with a fixed test function is linear in the Poisson mixture. -/
private theorem hasSum_bernCov_card_range_mk [Fintype E] [DecidableEq E]
    (G : Network V E) (p : E → ℝ) (μ : V → ℝ)
    (Z : (E → Bool) → ℝ) :
    HasSum (fun n : ℕ => Real.exp (-∑ x, μ x) / n.factorial *
      ∑ v : Fin n → V, (∏ i, μ (v i)) *
        bernCov p Z (fun ω => (Nat.card (Set.range fun i => (⟦v i⟧ : Quotient (G.conn ω))) : ℝ)))
      (bernCov p Z fun ω => (G.conn ω).classSum μ fun m => 1 - Real.exp (-m)) := by
  simp_rw [← bernCov_const_mul_right, ← bernCov_finset_sum_right, ← bernCov_const_mul_right]
  simp only [bernCov_eq_bernExp_sub_mul, bernExp]
  exact hasSum_sum (s := univ) fun ω _ =>
    (((G.conn ω).hasSum_card_range_mk μ).mul_left (Z ω - bernExp p Z)).mul_left (bernWeight p ω)

/-- Average the affine bound for the covariance over all lists of Poisson marks. -/
private theorem hasSum_mark_cost {μ : V → ℝ} (hμ : 0 ≤ μ) (C : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-∑ x, μ x) / n.factorial *
      ∑ v : Fin n → V, (∏ i, μ (v i)) * (2 * (n : ℝ) + C)) (2 * (∑ x, μ x) + C) := by
  let M := ∑ x, μ x
  let P (n : ℕ) := Real.exp (-M) * M ^ n / n.factorial
  have hP : HasSum P 1 := hasSum_one_poissonMeasure ⟨M, sum_nonneg fun x _ => hμ x⟩
  have hmean : HasSum (fun n : ℕ => P n * n) M := by
    rw [← hasSum_nat_add_iff' 1, sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
    convert hP.mul_right M using 1
    · funext n
      simp only [P, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field_simp
    · rw [one_mul]
  have hs := (hmean.mul_left 2).add (hP.mul_right C)
  rw [one_mul] at hs
  convert hs using 1
  funext n
  rw [← sum_mul, ← Fintype.sum_pow, ← mul_assoc, div_mul_eq_mul_div, mul_add, mul_left_comm _ 2]

end Percolation.Network

end Mixture

namespace Percolation.Network

/-- For independent bonds and a probability weight `w`, the sum of `1 - exp (-h m)` over
clusters of mass `m` has variance at most `2 h`. -/
theorem IsBond.bernCov_classSum_one_sub_exp_le [Fintype V] [Fintype E] [DecidableEq E]
    {G : Network V E} (hG : G.IsBond)
    {p : E → ℝ} (hp : IsBias p) {w : V → ℝ} (hw : IsProbWeight w) {h : ℝ} (hh : 0 ≤ h) :
    bernCov p (fun ω => (G.conn ω).classSum w fun m => 1 - Real.exp (-(h * m)))
      (fun ω => (G.conn ω).classSum w fun m => 1 - Real.exp (-(h * m))) ≤ 2 * h := by
  classical
  let μ (x : V) := h * w x
  have hμ : 0 ≤ μ := fun x => mul_nonneg hh (hw.nonneg x)
  let Z (ω : E → Bool) := (G.conn ω).classSum μ fun m => 1 - Real.exp (-m)
  have hbound : 2 * bernCov p Z Z ≤ 2 * (∑ x, μ x) + bernCov p Z Z := by
    refine hasSum_le (fun n => ?_) ((G.hasSum_bernCov_card_range_mk p μ Z).mul_left 2)
      (hasSum_mark_cost hμ (bernCov p Z Z))
    rw [mul_left_comm, mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => ?_) (by positivity)
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hμ (v i))
    let H (ω : E → Bool) := (Nat.card (Set.range fun i => (⟦v i⟧ : Quotient (G.conn ω))) : ℝ)
    have hv : bernCov p H H ≤ 2 * n := by
      simpa only [Fintype.card_fin] using hG.bernCov_card_range_mk_le hp v
    have hdiff := bernCov_self_nonneg hp (fun ω => Z ω - H ω)
    rw [bernCov_sub_left, bernCov_sub_right, bernCov_sub_right, bernCov_comm p H Z] at hdiff
    change 2 * bernCov p Z H ≤ _
    linarith only [hdiff, hv]
  rw [two_mul, add_le_add_iff_right] at hbound
  simpa only [Z, μ, Setoid.classSum, ← mul_sum, hw.sum_eq_one, mul_one] using hbound

end Percolation.Network
