/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.LayerExpansion
public import Percolation.Undecidability.Chain.NormBounds

/-!
# Uniform bounds from the break generating weights

Evaluating at the reciprocal break scale bounds every tail at once. Telescoping the
two products at this value and at one controls the errors on the individual layers.

See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

variable {C : SerialChain (Fin 6)} {h ρ K t : ℝ}

private theorem tensor_difference (hh : 0 < h)
    (f g : Fin C.len → StageOutcome (Fin 6) → ℝ) (u : Fin C.len → ℝ)
    (hu : ∀ z, 1 ≤ u z) (hf : ∀ z, stageHNorm h (f z) ≤ u z)
    (hg : ∀ z, stageHNorm h (g z) ≤ u z) :
    chainHNorm C h (recordProduct C f - recordProduct C g) ≤
      (∏ z, u z) * ∑ z, stageHNorm h (f z - g z) := by
  let F (i z : Fin C.len) := if z = i then f z - g z else if z < i then f z else g z
  have he (r : Fin C.len → StageOutcome (Fin 6)) :
      (recordProduct C f - recordProduct C g) r = ∑ i, recordProduct C (F i) r := by
    have ht := prod_add_ordered univ (fun z => g z (r z)) (fun z => f z (r z) - g z (r z))
    simp only [add_sub_cancel] at ht
    rw [Pi.sub_apply, recordProduct, ht, recordProduct, add_sub_cancel_left]
    refine sum_congr rfl fun i _ => ?_
    have hlt : (univ.erase i).filter (· < i) = univ.filter (· < i) := by
      ext z; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
      exact and_iff_right_of_imp fun h => h.ne
    have hgt : (univ.erase i).filter (fun z => ¬z < i) = univ.filter (i < ·) := by
      ext z; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, not_lt]
      exact ⟨fun h => h.2.lt_of_ne h.1.symm, fun h => ⟨h.ne', h.le⟩⟩
    rw [recordProduct, ← mul_prod_erase univ _ (mem_univ i), mul_assoc]
    refine congrArg₂ (· * ·) (by simp [F]) ?_
    rw [← hlt, ← hgt, ← Finset.prod_ite]
    refine prod_congr rfl fun z hz => ?_
    simp only [F, (mem_erase.mp hz).1, ↓reduceIte]; split <;> rfl
  have hterm (i : Fin C.len) : chainHNorm C h (recordProduct C (F i)) ≤
      (∏ z, u z) * stageHNorm h (f i - g i) := by
    unfold recordProduct
    rw [chainHNorm_prod, ← mul_prod_erase univ _ (mem_univ i), mul_comm]
    have hfi : F i i = f i - g i := by simp [F]
    rw [hfi]
    refine mul_le_mul_of_nonneg_right ?_ (stageHNorm_nonneg hh _)
    refine le_trans ?_ (prod_le_prod_of_subset_of_one_le₀ (subset_univ (univ.erase i))
      (fun z _ => zero_le_one.trans (hu z)) (fun z _ _ => hu z))
    refine prod_le_prod₀ (fun _ _ => stageHNorm_nonneg hh _) fun z hz => ?_
    simp only [F, (mem_erase.mp hz).1, ↓reduceIte]; split
    · exact hf z
    · exact hg z
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => hterm i)
  simp only [chainHNorm, he]
  rw [sum_comm (s := univ) (t := univ) (f := fun i r =>
    h ^ (-(recordWeakCount C r : ℤ)) * |recordProduct C (F i) r|)]
  exact sum_le_sum fun r _ => by
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (zpow_nonneg hh.le _)

private theorem envelope_product {n : ℕ} (a e : Fin n → ℝ) (ha : ∀ z, 1 ≤ a z)
    (he : ∀ z, 0 ≤ e z) (hprod : ∏ z, a z ≤ K) (hs : ∑ z, e z ≤ 2 * K) :
    ∏ z, (a z + e z) ≤ K * Real.exp (2 * K) := by
  have h0 (z) := zero_le_one.trans (ha z)
  refine le_trans (b := ∏ z, (a z * Real.exp (e z)))
    (prod_le_prod₀ (fun z _ => add_nonneg (h0 z) (he z)) fun z _ => ?_) ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (h0 z))
    rw [mul_add, mul_one, add_comm]; exact add_le_add (le_mul_of_one_le_left (he z) (ha z)) le_rfl
  · rw [prod_mul_distrib, ← Real.exp_sum]
    exact mul_le_mul hprod (Real.exp_le_exp.mpr hs) (Real.exp_pos _).le
      ((prod_nonneg fun z _ => h0 z).trans hprod)

private theorem marked_bounds (B : StageNormBounds C h ρ K) (hh : 0 < h)
    (hr1 : ρ ≤ 1) (hk : 0 < K) (ht : 0 ≤ t) (htρ : t * ρ ≤ 1) :
    let M := K * Real.exp (2 * K)
    let f := recordProduct C (trueFactor C t)
    let g := recordProduct C (compFactor C t)
    chainHNorm C h f ≤ M ∧ chainHNorm C h g ≤ M ∧
      chainHNorm C h (f - g) ≤ M * (K * ρ + t * (K * ρ ^ (7 / 4 : ℝ))) := by
  intro M f g
  let a (z) := stageHNorm h (C.stages z).compIntactWeight
  let d (z) := stageHNorm h ((C.stages z).trueIntactWeight - (C.stages z).compIntactWeight)
  let b (z) := stageHNorm h (C.stages z).trueBreakWeight + stageHNorm h (C.stages z).compBreakWeight
  let e (z) := d z + t * b z
  let u (z) := a z + e z
  have hd (z) : 0 ≤ d z := stageHNorm_nonneg hh _
  have hb (z) : 0 ≤ b z := add_nonneg (stageHNorm_nonneg hh _) (stageHNorm_nonneg hh _)
  have he (z) : 0 ≤ e z := add_nonneg (hd z) (mul_nonneg ht (hb z))
  have hu (z) : 1 ≤ u z := (B.one_le z).trans (le_add_of_nonneg_right (he z))
  have hp : ∏ z, u z ≤ M := by
    apply envelope_product a e B.one_le he B.prod_le
    unfold e; rw [sum_add_distrib, ← mul_sum, two_mul]
    refine add_le_add (B.intact_error.trans (mul_le_of_le_one_right hk.le hr1))
      ((mul_le_mul_of_nonneg_left B.breaks ht).trans ?_)
    rw [mul_left_comm]; exact mul_le_of_le_one_right hk.le htρ
  have hf (z) : stageHNorm h (trueFactor C t z) ≤ u z := by
    refine (stageHNorm_add_le hh _ _).trans ?_
    rw [stageHNorm_smul _ ht]
    unfold u e; rw [← add_assoc]
    exact add_le_add (stageHNorm_le_add_sub hh _ _) (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (stageHNorm_nonneg hh _)) ht)
  have hg (z) : stageHNorm h (compFactor C t z) ≤ u z := by
    refine (stageHNorm_add_le hh _ _).trans ?_
    rw [stageHNorm_smul _ ht]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (stageHNorm_nonneg hh (C.stages z).trueBreakWeight)) ht).trans
      (le_add_of_nonneg_left (hd z)))
  have hdiff : ∑ z, stageHNorm h (trueFactor C t z - compFactor C t z) ≤
      K * ρ + t * (K * ρ ^ (7 / 4 : ℝ)) := by
    refine le_trans ?_ (add_le_add B.intact_error (mul_le_mul_of_nonneg_left B.break_error ht))
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    rw [trueFactor, compFactor, add_sub_add_comm, ← smul_sub, ← stageHNorm_smul h ht]
    exact stageHNorm_add_le hh _ _
  refine ⟨?_, ?_, (tensor_difference hh _ _ u hu hf hg).trans (mul_le_mul hp hdiff
    (sum_nonneg fun _ _ => stageHNorm_nonneg hh _) (by unfold M; positivity))⟩
  · unfold f recordProduct; rw [chainHNorm_prod]
    exact (prod_le_prod₀ (fun z _ => stageHNorm_nonneg hh _) fun z _ => hf z).trans hp
  · unfold g recordProduct; rw [chainHNorm_prod]
    exact (prod_le_prod₀ (fun z _ => stageHNorm_nonneg hh _) fun z _ => hg z).trans hp

/-- Length-independent layer estimates; the tail bound holds at every order. -/
structure LayerBounds (C : SerialChain (Fin 6)) (h ρ K : ℝ) : Prop where
  /-- Error on the intact layer. -/
  zero : chainHNorm C h (C.trueLayer 0 - C.compLayer 0) ≤ K * ρ
  /-- Error on the one-break layer. -/
  one : chainHNorm C h (C.trueLayer 1 - C.compLayer 1) ≤ K * ρ ^ (7 / 4 : ℝ)
  /-- Error on the two-break layer. -/
  two : chainHNorm C h (C.trueLayer 2 - C.compLayer 2) ≤ K * ρ ^ (11 / 4 : ℝ)
  /-- Both laws have geometrically decreasing tails. -/
  tail : ∀ k, ∑ l ∈ Ico k (C.len + 1),
    (chainHNorm C h (C.trueLayer l) + chainHNorm C h (C.compLayer l)) ≤ K * ρ ^ k

/-- Evaluate the product at one for the intact layer and at the reciprocal ratio for all
positive orders. -/
theorem StageNormBounds.layers (B : StageNormBounds C h ρ K) (hh : 0 < h) (hr : 0 < ρ)
    (hr1 : ρ ≤ 1) (hk : 0 < K) : LayerBounds C h ρ (2 * (K * Real.exp (2 * K)) * (1 + K)) := by
  let M := K * Real.exp (2 * K)
  have hm : 0 < M := by unfold M; positivity
  have h₀ := (marked_bounds B hh hr1 hk zero_le_one (by rwa [one_mul])).2.2
  obtain ⟨ht, hc, hd⟩ := marked_bounds B hh hr1 hk (inv_pos.mpr hr).le
    (inv_mul_cancel₀ hr.ne').le
  have hρ : ρ ^ (7 / 4 : ℝ) ≤ ρ := by
    conv_rhs => rw [← Real.rpow_one ρ]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)
  have hs : ρ ≤ ρ ^ (3 / 4 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one ρ]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)
  have he : ρ ^ (7 / 4 : ℝ) = ρ * ρ ^ (3 / 4 : ℝ) := by
    rw [show (7 / 4 : ℝ) = 1 + 3 / 4 by norm_num, Real.rpow_add hr, Real.rpow_one]
  have hb : 2 * M * K ≤ 2 * M * (1 + K) := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hpos (l : ℕ) : chainHNorm C h (C.trueLayer l - C.compLayer l) ≤
      2 * M * (1 + K) * (ρ ^ l * ρ ^ (3 / 4 : ℝ)) := by
    have hd' := (marked_layer_error C hh (inv_pos.mpr hr).le l).trans hd
    rw [inv_pow, inv_mul_eq_div, div_le_iff₀ (pow_pos hr _), he, mul_left_comm K ρ,
      inv_mul_cancel_left₀ hr.ne'] at hd'
    refine hd'.trans ?_
    have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hk.le) hm.le
    have hstep' := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hr.le (3 / 4 : ℝ))
    rw [mul_left_comm (2 * M * (1 + K)), mul_comm (ρ ^ l)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hstep, hstep']) (pow_nonneg hr.le _)
  constructor
  · have h0 := (marked_layer_error C hh zero_le_one 0).trans h₀
    rw [pow_zero, one_mul, one_mul] at h0
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ hk.le) hm.le
    linarith only [h0, h1, mul_le_mul_of_nonneg_right hb hr.le]
  · simpa only [pow_one, ← he] using hpos 1
  · have h2 : ρ ^ 2 * ρ ^ (3 / 4 : ℝ) = ρ ^ (11 / 4 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hr]; congr 1; norm_num
    simpa only [h2] using hpos 2
  · intro k
    refine (marked_layer_tail C hh hr hr1 k).trans ?_
    rw [mul_comm (ρ ^ k)]
    refine mul_le_mul_of_nonneg_right ((add_le_add ht hc).trans ?_) (pow_nonneg hr.le _)
    rw [← two_mul]; exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hk.le)

end Percolation.BondChain
