/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.MarkedPoisson.Scale

/-!
# Linear growth and limits of mark-free placement expectations

See `GUIDE.md` §11.6.
-/

@[expose] public section

open Finset Filter Topology

namespace ProbabilityTheory

variable {E : Type*} [Fintype E] {r : E → ℝ} {F H : ∀ m : ℕ, (Fin m → E) → ℝ}

private theorem freeTerm_mono (hr : ∀ e, 0 ≤ r e) {m : ℕ} (h : ∀ π, F m π ≤ H m π) :
    poissonTerm r (fun n π _ _ => F n π) m ≤ poissonTerm r (fun n π _ _ => H n π) m := by
  rw [split_poissonTerm_free, split_poissonTerm_free]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun π _ => mul_le_mul_of_nonneg_left
    (h π) (prod_nonneg fun j _ => hr (π j))) (by positivity)

private theorem freeTerm_nonneg (hr : ∀ e, 0 ≤ r e) (h : ∀ m π, 0 ≤ F m π) (m : ℕ) :
    0 ≤ poissonTerm r (fun n π _ _ => F n π) m := by
  rw [split_poissonTerm_free]
  exact mul_nonneg (by positivity) (sum_nonneg fun π _ =>
    mul_nonneg (prod_nonneg fun j _ => hr (π j)) (h m π))

/-- Nonnegative placement tests growing at most linearly in the number of atoms have
summable Poisson terms. The majorant uses the exponential series at double intensity. -/
theorem summable_poissonTerm_linear (hr : ∀ e, 0 ≤ r e) {C : ℝ}
    (h : ∀ m π, 0 ≤ F m π ∧ F m π ≤ C * (m + 1 : ℝ)) :
    Summable (fun m => poissonTerm r (fun n π _ _ => F n π) m) := by
  have hC : 0 ≤ C := by
    have h₀ := h 0 Fin.elim0
    simpa using h₀.1.trans h₀.2
  refine Summable.of_nonneg_of_le (freeTerm_nonneg hr fun m π => (h m π).1) (fun m => ?_)
    ((Real.summable_pow_div_factorial (2 * ∑ e, r e)).mul_left (Real.exp (-∑ e, r e) * C))
  have hn : (m : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
  rw [split_poissonTerm_free, mul_pow, Fintype.sum_pow r m]
  calc
    _ ≤ Real.exp (-∑ e, r e) / (m.factorial : ℝ) *
        ∑ π : Fin m → E, (∏ j, r (π j)) * (C * 2 ^ m) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun π _ => ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left ((h m π).2.trans (mul_le_mul_of_nonneg_left hn hC))
        (prod_nonneg fun j _ => hr _)
    _ = _ := by rw [← sum_mul]; ring

/-- The sum of bounded, nonnegative payments over the atoms has summable terms. -/
theorem summable_poissonTerm_atomSum (hr : ∀ e, 0 ≤ r e)
    {f : ∀ m : ℕ, (Fin m → E) → Fin m → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ m π j, 0 ≤ f m π j ∧ f m π j ≤ C) :
    Summable fun m => poissonTerm r (fun n π _ _ => ∑ j : Fin n, f n π j) m := by
  refine summable_poissonTerm_linear hr (C := C) fun m π =>
    ⟨sum_nonneg fun j _ => (hf m π j).1, ?_⟩
  refine (sum_le_sum fun j _ => (hf m π j).2).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hC

/-- Mark-free comparison with a nonnegative, integrable majorant. -/
theorem markedPoissonExp_le_of_summable (hr : ∀ e, 0 ≤ r e)
    (hF : ∀ m π, 0 ≤ F m π) (hle : ∀ m π, F m π ≤ H m π)
    (hH : Summable fun m => poissonTerm r (fun n π _ _ => H n π) m) :
    markedPoissonExp r (fun m π _ _ => F m π) ≤ markedPoissonExp r (fun m π _ _ => H m π) := by
  have h := fun m => freeTerm_mono (F := F) (H := H) hr (hle m)
  exact (Summable.of_nonneg_of_le (freeTerm_nonneg hr hF) h hH).tsum_le_tsum h hH

/-- Addition under a mark-free expectation, with summability on each side. -/
theorem markedPoissonExp_add_of_summable
    (hF : Summable fun m => poissonTerm r (fun n π _ _ => F n π) m)
    (hH : Summable fun m => poissonTerm r (fun n π _ _ => H n π) m) :
    markedPoissonExp r (fun m π _ _ => F m π + H m π) =
      markedPoissonExp r (fun m π _ _ => F m π) + markedPoissonExp r (fun m π _ _ => H m π) := by
  unfold markedPoissonExp
  rw [← hF.tsum_add hH]
  exact tsum_congr fun n => by simp only [split_poissonTerm_free, mul_add, sum_add_distrib]

/-- Mark-free integration of a finite weighted sum, with summability for each test. -/
theorem markedPoissonExp_sum_of_summable {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    {f : ι → ∀ m : ℕ, (Fin m → E) → ℝ}
    (hf : ∀ i ∈ I, Summable fun m => poissonTerm r (fun n π _ _ => f i n π) m) :
    markedPoissonExp r (fun m π _ _ => ∑ i ∈ I, w i * f i m π) =
      ∑ i ∈ I, w i * markedPoissonExp r (fun m π _ _ => f i m π) := by
  unfold markedPoissonExp
  simp only [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun i hi => (hf i hi).mul_left (w i))]
  refine tsum_congr fun n => ?_
  simp only [split_poissonTerm_free, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun π _ => by ring

/-- A uniform upper bound passes to the pointwise limit of nonnegative tests. -/
theorem markedPoissonExp_le_of_tendsto (hr : ∀ e, 0 ≤ r e)
    {f : ℕ → ∀ m : ℕ, (Fin m → E) → ℝ} {B : ℝ}
    (h : ∀ m π, Tendsto (fun i => f i m π) atTop (𝓝 (F m π)))
    (h0 : ∀ i m π, 0 ≤ f i m π)
    (hs : ∀ i, Summable fun m => poissonTerm r (fun n π _ _ => f i n π) m)
    (hB : ∀ i, markedPoissonExp r (fun m π _ _ => f i m π) ≤ B) :
    markedPoissonExp r (fun m π _ _ => F m π) ≤ B := by
  refine Real.tsum_le_of_sum_range_le (freeTerm_nonneg hr fun m π =>
    ge_of_tendsto (h m π) (Eventually.of_forall fun i => h0 i m π)) (fun N => ?_)
  have ht (m : ℕ) : Tendsto (fun i => poissonTerm r (fun n π _ _ => f i n π) m)
      atTop (𝓝 (poissonTerm r (fun n π _ _ => F n π) m)) := by
    simp only [split_poissonTerm_free]
    exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun π _ => tendsto_const_nhds.mul (h m π))
  refine le_of_tendsto (tendsto_finsetSum (range N) fun m _ => ht m) (Eventually.of_forall ?_)
  exact fun i => ((hs i).sum_le_tsum (range N) fun m _ => freeTerm_nonneg hr (h0 i) m).trans
    (hB i)

end ProbabilityTheory
