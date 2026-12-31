/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Convolution.Basic

/-!
# Renewal equations with a height, solved by a series

Let `r` be an additive height on a commutative group, let the kernel `f` live at heights at least
`1`, and let `P` and `H` live at positive heights. Then the renewal equation `H = P + f ⋆ H` has the
solution `H = ∑ₖ f^{⋆k} ⋆ P`. At every point the sum is finite: `f^{⋆k} ⋆ P` lives at heights larger
than `k`. No bound for the mass of `f` is needed.

* `Percolation.Renewal.convPow_succ_le`: if `0 ≤ f ≤ c P`, then `f^{⋆(k+1)} ≤ c (f^{⋆k} ⋆ P)`.
* `Percolation.Renewal.convPow_conv_eq_zero`: `f^{⋆k} ⋆ P` vanishes at heights at most `k`.
* `Percolation.Renewal.eq_sum_convPow_conv`: the finite sum.
* `Percolation.Renewal.hasSum_convPow_conv`, `Percolation.Renewal.hasSum_conv_convPow_conv`: the
  series for `H`, and for `E ⋆ H` with a kernel `E` at positive heights.
-/

@[expose] public section

open DiscreteConvolution

namespace Percolation.Renewal

variable {M : Type*} [AddCommGroup M] [DecidableEq M] {r : M →+ ℝ} {f P H E : M → ℝ}

/-- The next term of the series: `f^{⋆(k+1)} ⋆ P = f ⋆ (f^{⋆k} ⋆ P)`. -/
theorem convPow_succ_conv (hf : Summable fun v => ‖f v‖) (hP : Summable fun v => ‖P v‖) (k : ℕ) :
    convPow f (k + 1) ⋆ᵣ₊ P = f ⋆ᵣ₊ (convPow f k ⋆ᵣ₊ P) := by
  rw [convPow_succ, addRingConvolution_assoc hf (summable_norm_convPow hf k) hP]

/-- If `0 ≤ f ≤ c P`, then `f^{⋆(k+1)} ≤ c (f^{⋆k} ⋆ P)`: the last factor is replaced. -/
theorem convPow_succ_le (hf : Summable fun v => ‖f v‖) (hP : Summable fun v => ‖P v‖)
    (hf0 : ∀ v, 0 ≤ f v) {c : ℝ} (hle : ∀ v, f v ≤ c * P v) (k : ℕ) (v : M) :
    convPow f (k + 1) v ≤ c * (convPow f k ⋆ᵣ₊ P) v := by
  induction k generalizing v with
  | zero =>
    rw [convPow_succ, convPow_zero, addRingConvolution_single, single_addRingConvolution]
    exact hle v
  | succ k ih =>
    have hs {g : M → ℝ} (hg : Summable fun v => ‖g v‖) : Summable fun z => f z * g (v - z) :=
      ((Summable.mul_norm hf hg).comp_injective (i := fun z => (z, v - z))
        fun a b h => (Prod.ext_iff.1 h).1).of_norm
    have hG := summable_norm_addRingConvolution (summable_norm_convPow hf k) hP
    rw [convPow_succ, convPow_succ_conv hf hP, addRingConvolution_eq_tsum_sub,
      addRingConvolution_eq_tsum_sub, ← tsum_mul_left]
    refine (hs (summable_norm_convPow hf (k + 1))).tsum_le_tsum (fun z => ?_)
      ((hs hG).mul_left c)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih _) (hf0 z)

/-- If `f` lives at heights at least `1` and `P` at positive heights, then `f^{⋆k} ⋆ P` lives at
heights larger than `k`. -/
theorem convPow_conv_eq_zero (hf : Summable fun v => ‖f v‖) (hP : Summable fun v => ‖P v‖)
    (hf1 : ∀ v, r v < 1 → f v = 0) (hP0 : ∀ v, r v ≤ 0 → P v = 0) (k : ℕ) {v : M} (hv : r v ≤ k) :
    (convPow f k ⋆ᵣ₊ P) v = 0 := by
  induction k generalizing v with
  | zero =>
    rw [convPow_zero, single_addRingConvolution]
    exact hP0 v (by simpa using hv)
  | succ k ih =>
    rw [convPow_succ_conv hf hP, addRingConvolution_eq_tsum_sub]
    refine (tsum_congr fun z => ?_).trans tsum_zero
    rcases lt_or_ge (r z) 1 with hz | hz
    · rw [hf1 z hz, zero_mul]
    · rw [ih (by push_cast at hv; rw [map_sub]; linarith), mul_zero]

omit [DecidableEq M] in
/-- The sum over `z` of `g z` times a finite sum of kernels at `v - z`. -/
private theorem tsum_mul_sum_sub {g : M → ℝ} (hg : Summable fun v => ‖g v‖) {G : ℕ → M → ℝ}
    (hG : ∀ k, Summable fun v => ‖G k v‖) (n : ℕ) (v : M) :
    ∑' z, g z * ∑ k ∈ Finset.range n, G k (v - z) = ∑ k ∈ Finset.range n, (g ⋆ᵣ₊ G k) v := by
  have hs (k : ℕ) : Summable fun z => g z * G k (v - z) :=
    ((Summable.mul_norm hg (hG k)).comp_injective (i := fun z => (z, v - z))
      fun a b h => (Prod.ext_iff.1 h).1).of_norm
  simp only [Finset.mul_sum, addRingConvolution_eq_tsum_sub]
  exact Summable.tsum_finsetSum fun k _ => hs k

/-- **The solution of a renewal equation, at a given height.** Let `f` live at heights at least `1`,
and let `P` and `H` live at positive heights. If `H = P + f ⋆ H`, then `H` is the sum of
`f^{⋆k} ⋆ P` over `k < n` at the heights at most `n`. -/
theorem eq_sum_convPow_conv (hf : Summable fun v => ‖f v‖) (hP : Summable fun v => ‖P v‖)
    (hf1 : ∀ v, r v < 1 → f v = 0) (hH0 : ∀ v, r v ≤ 0 → H v = 0) (hH : H = P + f ⋆ᵣ₊ H) (n : ℕ)
    {v : M} (hv : r v ≤ n) : H v = ∑ k ∈ Finset.range n, (convPow f k ⋆ᵣ₊ P) v := by
  induction n generalizing v with
  | zero => simpa using hH0 v (by simpa using hv)
  | succ n ih =>
    have h1 : (f ⋆ᵣ₊ H) v = ∑' z, f z * ∑ k ∈ Finset.range n, (convPow f k ⋆ᵣ₊ P) (v - z) := by
      rw [addRingConvolution_eq_tsum_sub]
      refine tsum_congr fun z => ?_
      rcases lt_or_ge (r z) 1 with hz | hz
      · rw [hf1 z hz, zero_mul, zero_mul]
      · rw [ih (by push_cast at hv; rw [map_sub]; linarith)]
    rw [hH, Pi.add_apply, h1, tsum_mul_sum_sub hf fun k =>
      summable_norm_addRingConvolution (summable_norm_convPow hf k) hP, Finset.sum_range_succ']
    simp only [← convPow_succ_conv hf hP, convPow_zero, single_addRingConvolution]
    exact add_comm _ _

variable (hf : Summable fun v => ‖f v‖) (hP : Summable fun v => ‖P v‖)
  (hf1 : ∀ v, r v < 1 → f v = 0) (hP0 : ∀ v, r v ≤ 0 → P v = 0) (hH0 : ∀ v, r v ≤ 0 → H v = 0)
  (hH : H = P + f ⋆ᵣ₊ H)

include hf hP hf1 hP0 hH0 hH

/-- **The solution of a renewal equation**: `H = ∑ₖ f^{⋆k} ⋆ P`. -/
theorem hasSum_convPow_conv (v : M) : HasSum (fun k => (convPow f k ⋆ᵣ₊ P) v) (H v) := by
  rw [eq_sum_convPow_conv hf hP hf1 hH0 hH ⌈r v⌉₊ (Nat.le_ceil _)]
  refine hasSum_sum_of_ne_finset_zero fun k hk => convPow_conv_eq_zero hf hP hf1 hP0 k ?_
  exact Nat.ceil_le.1 (not_lt.1 fun h => hk (Finset.mem_range.2 h))

/-- **The solution of a renewal equation with a first piece**: `E ⋆ H = ∑ₖ E ⋆ (f^{⋆k} ⋆ P)` for a
kernel `E` at positive heights. -/
theorem hasSum_conv_convPow_conv (hE : Summable fun v => ‖E v‖) (hE0 : ∀ v, r v ≤ 0 → E v = 0)
    (v : M) : HasSum (fun k => (E ⋆ᵣ₊ (convPow f k ⋆ᵣ₊ P)) v) ((E ⋆ᵣ₊ H) v) := by
  have h1 : (E ⋆ᵣ₊ H) v = ∑ k ∈ Finset.range ⌈r v⌉₊, (E ⋆ᵣ₊ (convPow f k ⋆ᵣ₊ P)) v := by
    rw [← tsum_mul_sum_sub hE fun k =>
      summable_norm_addRingConvolution (summable_norm_convPow hf k) hP,
      addRingConvolution_eq_tsum_sub]
    refine tsum_congr fun z => ?_
    rcases le_or_gt (r z) 0 with hz | hz
    · rw [hE0 z hz, zero_mul, zero_mul]
    · rw [eq_sum_convPow_conv hf hP hf1 hH0 hH ⌈r v⌉₊
        (by rw [map_sub]; linarith [Nat.le_ceil (r v)])]
  rw [h1]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  rw [addRingConvolution_eq_tsum_sub]
  refine (tsum_congr fun z => ?_).trans tsum_zero
  have hvk : r v ≤ k := Nat.ceil_le.1 (not_lt.1 fun h => hk (Finset.mem_range.2 h))
  rcases le_or_gt (r z) 0 with hz | hz
  · rw [hE0 z hz, zero_mul]
  · rw [convPow_conv_eq_zero hf hP hf1 hP0 k (by rw [map_sub]; linarith), mul_zero]

end Percolation.Renewal
