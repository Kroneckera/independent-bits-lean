/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Analysis.PowEstimates
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Tails of series

Outline: `GUIDE.md` §9.7.

* `Percolation.tsum_ite_rpow_le`: the tail of a `p`-series, `∑_{m > N} m ^ (-s - 1) ≤ N ^ (-s) / s`
  for `s > 0` and `N ≥ 1`, from the mean value inequality
  `s (x + 1) ^ (-s - 1) ≤ x ^ (-s) - (x + 1) ^ (-s)`
  (`PosetLaws.Tools.mul_rpow_neg_one_sub_le_sub`), without integrals.
* `Percolation.sum_Ioc_le_tsum_ite`: a finite sum of nonnegative terms beyond `N` is at most the
  tail sum.
* `Percolation.le_add_sum_Ioc_of_le_succ`: telescoping, `f N ≤ f M + ∑_{N < m ≤ M} c m` when each
  step loses at most `c (m + 1)`.
* `Percolation.le_tsum_ite_of_step_of_frequently_lt`: if moreover `f` is frequently small and `c`
  is summable, then `f N ≤ ∑_{m > N} c m`.
* `Percolation.le_of_step_of_frequently_lt` (used in `GUIDE.md` §10.3): if
  `f m ≤ f (m + 1) + c (m + 1) ^ (2 γ - 2)` with `γ < 1 / 2` and `f` is frequently small, then
  `f N ≤ c N ^ (2 γ - 1) / (1 - 2 γ)`.
-/

@[expose] public section

open Finset

namespace Percolation

/-- **The tail of a `p`-series**: for `s > 0` and `N ≥ 1`,
`∑_{m > N} m ^ (-s - 1) ≤ N ^ (-s) / s`. -/
theorem tsum_ite_rpow_le {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 1 ≤ N) :
    ∑' m : ℕ, (if N < m then (m : ℝ) ^ (-s - 1) else 0) ≤ (N : ℝ) ^ (-s) / s := by
  -- partial sums up to `n` telescope to `(N ^ (-s) - n ^ (-s)) / s`
  have hQ : ∀ n, N ≤ n → ∑ m ∈ range (n + 1), (if N < m then (m : ℝ) ^ (-s - 1) else 0)
      ≤ ((N : ℝ) ^ (-s) - (n : ℝ) ^ (-s)) / s := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [sum_eq_zero fun m hm => ite_eq_right (by have := mem_range.1 hm; omega), sub_self,
        zero_div]
    | succ n hn ih =>
      rw [sum_range_succ, ite_eq_left (by omega : N < n + 1)]
      have hle := PosetLaws.Tools.mul_rpow_neg_one_sub_le_sub hs
        (show (0 : ℝ) < n by exact_mod_cast (show 0 < n by omega))
      rw [show -1 - s = -s - 1 by ring, ← le_div_iff₀' hs] at hle
      push_cast
      calc _ ≤ ((N : ℝ) ^ (-s) - (n : ℝ) ^ (-s)) / s +
            ((n : ℝ) ^ (-s) - ((n : ℝ) + 1) ^ (-s)) / s := add_le_add ih hle
        _ = _ := by ring
  refine Real.tsum_le_of_sum_range_le (fun m => ?_) (fun n => ?_)
  · split_ifs
    · exact Real.rpow_nonneg (Nat.cast_nonneg m) _
    · exact le_rfl
  · by_cases hn : n ≤ N + 1
    · rw [sum_eq_zero fun m hm => ite_eq_right (by have := mem_range.1 hm; omega)]
      exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) hs.le
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hk : (0 : ℝ) ≤ (k : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg k) _
      calc _ ≤ _ := hQ k (by omega)
        _ ≤ (N : ℝ) ^ (-s) / s := by rw [sub_div]; linarith [div_nonneg hk hs.le]

/-- A finite sum of nonnegative terms beyond `N` is at most the tail sum. -/
theorem sum_Ioc_le_tsum_ite {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (hs : Summable f) (N L : ℕ) :
    ∑ m ∈ Ioc N L, f m ≤ ∑' m, if N < m then f m else 0 := by
  have hsum : Summable fun m => if N < m then f m else 0 :=
    Summable.of_nonneg_of_le (fun m => by split_ifs <;> simp [hf m]) (fun m => by
      split_ifs <;> simp [hf m]) hs
  calc ∑ m ∈ Ioc N L, f m = ∑ m ∈ Ioc N L, if N < m then f m else 0 :=
        Finset.sum_congr rfl fun m hm => by simp [(Finset.mem_Ioc.1 hm).1]
    _ ≤ ∑' m, if N < m then f m else 0 :=
        hsum.sum_le_tsum _ fun m _ => by split_ifs <;> simp [hf m]

/-- **Telescoping**: if `f m ≤ f (m + 1) + c (m + 1)` for every `m`, then
`f N ≤ f M + ∑_{N < m ≤ M} c m` for `N ≤ M`. -/
theorem le_add_sum_Ioc_of_le_succ {f c : ℕ → ℝ} (h : ∀ m, f m ≤ f (m + 1) + c (m + 1)) {N M : ℕ}
    (hNM : N ≤ M) : f N ≤ f M + ∑ m ∈ Ioc N M, c m := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
    rw [sum_Ioc_succ_top hNM]
    linarith [h M]

/-- **The tail from the steps**: if `f m ≤ f (m + 1) + c (m + 1)` for a summable `c ≥ 0`, and `f`
takes values below every `ε > 0` beyond every `N`, then `f N ≤ ∑_{m > N} c m`. -/
theorem le_tsum_ite_of_step_of_frequently_lt {f c : ℕ → ℝ} (hc : ∀ m, 0 ≤ c m)
    (hs : Summable c) (hstep : ∀ m, f m ≤ f (m + 1) + c (m + 1))
    (hlim : ∀ ε > 0, ∀ N, ∃ M, N ≤ M ∧ f M < ε) (N : ℕ) :
    f N ≤ ∑' m, if N < m then c m else 0 := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨M, hNM, hM⟩ := hlim ε hε N
  linarith [le_add_sum_Ioc_of_le_succ hstep hNM, sum_Ioc_le_tsum_ite hc hs N M]

/-- **The rate from the steps**: if `f m ≤ f (m + 1) + c (m + 1) ^ (2 γ - 2)` with `c ≥ 0` and
`γ < 1 / 2`, and `f` takes values below every `ε > 0` beyond every `N`, then
`f N ≤ c N ^ (2 γ - 1) / (1 - 2 γ)` for `N ≥ 1`. -/
theorem le_of_step_of_frequently_lt {f : ℕ → ℝ} {c γ : ℝ} (hγ : γ < 1 / 2) (hc : 0 ≤ c)
    (hstep : ∀ m, f m ≤ f (m + 1) + c * ((m + 1 : ℕ) : ℝ) ^ (2 * γ - 2))
    (hlim : ∀ ε > 0, ∀ N, ∃ M, N ≤ M ∧ f M < ε) {N : ℕ} (hN : 0 < N) :
    f N ≤ c * (N : ℝ) ^ (2 * γ - 1) / (1 - 2 * γ) := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨M, hNM, hM⟩ := hlim ε hε N
  have h1 := le_add_sum_Ioc_of_le_succ (c := fun m => c * (m : ℝ) ^ (2 * γ - 2)) hstep hNM
  have h2 : ∑ m ∈ Ioc N M, (m : ℝ) ^ (2 * γ - 2) ≤ (N : ℝ) ^ (2 * γ - 1) / (1 - 2 * γ) := by
    have h := tsum_ite_rpow_le (s := 1 - 2 * γ) (by linarith) hN
    rw [show -(1 - 2 * γ) - 1 = 2 * γ - 2 by ring, show -(1 - 2 * γ) = 2 * γ - 1 by ring] at h
    exact (sum_Ioc_le_tsum_ite (fun m => by positivity) (Real.summable_nat_rpow.2 (by linarith))
      N M).trans h
  rw [← mul_sum] at h1
  rw [mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left h2 hc]

end Percolation
