/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Phase.ShortChain.Bound

/-!
# A test of the correlation length with a short chain of sites

Outline: `GUIDE.md` §12.15a.

In the subcritical phase of `ℤ^d`, `d ≥ 2`, a chain of `m + 1` sites, `m = 8 d (d - 1) + 2`, whose
ends are joined with a much smaller probability than the links suggest, gives an explicit lower
bound for the distance of `p` from both ends of the phase and for the inverse correlation length.
Such chains exist for every `p`. The test does not recognize the phase: it assumes `p < p_c`.

* `Lattice.shortChainScale`: the bound, a product of the links.
* `Lattice.shortChain_scaleTest_sound`, `Lattice.shortChain_scaleTest_complete`: the test bounds the
  scale `2 + 1 / p + 1 / (1 - p) + 1 / λ(p)`, and equally spaced sites on an axis pass it.
-/

@[expose] public section

open Filter Finset Topology

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval}

/-- The number `w = c ∏ τ_p(U i, U (i + 1)) ^ 5` of the short chain test. -/
noncomputable def shortChainScale (d : ℕ) (p : unitInterval) (U : ℕ → Site d) : ℝ :=
  (shortChainConst d : ℝ) * ∏ i ∈ range (shortChainLen d), twoPoint p (U i) (U (i + 1)) ^ 5

/-- Unfolding of `Lattice.shortChainScale`. -/
theorem shortChainScale_def (d : ℕ) (p : unitInterval) (U : ℕ → Site d) : shortChainScale d p U =
    (shortChainConst d : ℝ) * ∏ i ∈ range (shortChainLen d), twoPoint p (U i) (U (i + 1)) ^ 5 :=
  rfl

/-- A product of factors in `[0, 1]` raised to the fifth power is at most the fifth power of any
of its factors. -/
private theorem prod_pow_five_le_of_mem {s : Finset ℕ} {f : ℕ → ℝ} {j : ℕ}
    (hj : j ∈ s) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ^ 5 ≤ f j ^ 5 := by
  have key : f j ^ 5 * ∏ i ∈ s.erase j, f i ^ 5 = ∏ i ∈ s, f i ^ 5 :=
    Finset.mul_prod_erase s (fun i => f i ^ 5) hj
  have hrest : ∏ i ∈ s.erase j, f i ^ 5 ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi => pow_nonneg (h0 i (Finset.mem_of_mem_erase hi)) 5)
      (fun i hi => pow_le_one₀ (h0 i (Finset.mem_of_mem_erase hi))
        (h1 i (Finset.mem_of_mem_erase hi)))
  rw [← key]
  exact mul_le_of_le_one_right (pow_nonneg (h0 j hj) 5) hrest

/-- **Scale test with a short chain (soundness).** Let `d ≥ 2` and `0 < p < p_c(ℤ^d)`, and let
`m = 8 d (d - 1) + 2`. If `τ_p(U 0, U m) < c τ_p(U i, U (i + 1)) ^ (m - ε)` for every `i < m`, then
`w = c ∏ τ_p(U i, U (i + 1)) ^ 5` satisfies `0 < w < 1 / 2` and
`2 + 1 / p + 1 / (1 - p) + 1 / λ(p) ≤ 1 / w`. -/
theorem shortChain_scaleTest_sound (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d)
    (U : ℕ → Site d)
    (h : ∀ i < shortChainLen d, twoPoint p (U 0) (U (shortChainLen d)) <
      (shortChainConst d : ℝ) *
        twoPoint p (U i) (U (i + 1)) ^ ((shortChainLen d : ℝ) - shortChainEps d)) :
    0 < shortChainScale d p U ∧ shortChainScale d p U < 1 / 2 ∧
      fullSubcriticalScale d p ≤ 1 / shortChainScale d p U := by
  have hne : (Finset.range (shortChainLen d)).Nonempty :=
    Finset.nonempty_range_iff.2 (shortChainLen_pos d).ne'
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image (Finset.range (shortChainLen d))
    (fun i => twoPoint p (U i) (U (i + 1))) hne
  have hjlt : j < shortChainLen d := Finset.mem_range.1 hj
  have ht : 0 < twoPoint p (U j) (U (j + 1)) := twoPoint_pos hp _ _
  have hmin : ∀ i < shortChainLen d,
      twoPoint p (U j) (U (j + 1)) ≤ twoPoint p (U i) (U (i + 1)) :=
    fun i hi => hjmin i (Finset.mem_range.2 hi)
  have hscale := fullSubcriticalScale_le_of_chain hd hp hpc ht hmin (h j hjlt)
  have hprod : ∏ i ∈ Finset.range (shortChainLen d), twoPoint p (U i) (U (i + 1)) ^ 5 ≤
      twoPoint p (U j) (U (j + 1)) ^ 5 :=
    prod_pow_five_le_of_mem hj (fun i _ => twoPoint_nonneg p _ _)
      (fun i _ => twoPoint_le_one p _ _)
  have hprod1 : ∏ i ∈ Finset.range (shortChainLen d), twoPoint p (U i) (U (i + 1)) ^ 5 ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => pow_nonneg (twoPoint_nonneg p _ _) 5)
      (fun i _ => pow_le_one₀ (twoPoint_nonneg p _ _) (twoPoint_le_one p _ _))
  have hprod0 : 0 < ∏ i ∈ Finset.range (shortChainLen d), twoPoint p (U i) (U (i + 1)) ^ 5 :=
    Finset.prod_pos fun i _ => pow_pos (twoPoint_pos hp _ _) 5
  have hc0 : (0 : ℝ) < shortChainConst d := Rat.cast_pos.2 (shortChainConst_bounds hd).1
  have hc2 : (shortChainConst d : ℝ) < 1 / 2 := by
    have h : ((shortChainConst d : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) :=
      Rat.cast_lt.2 (shortChainConst_bounds hd).2
    push_cast at h
    exact h
  have hw : shortChainScale d p U = (shortChainConst d : ℝ) *
      ∏ i ∈ Finset.range (shortChainLen d), twoPoint p (U i) (U (i + 1)) ^ 5 :=
    shortChainScale_def d p U
  have hpos : 0 < shortChainScale d p U := by rw [hw]; exact mul_pos hc0 hprod0
  have hle : shortChainScale d p U ≤
      (shortChainConst d : ℝ) * twoPoint p (U j) (U (j + 1)) ^ 5 := by
    rw [hw]; exact mul_le_mul_of_nonneg_left hprod hc0.le
  refine ⟨hpos, ?_, hscale.trans (one_div_le_one_div_of_le hpos hle)⟩
  rw [hw]
  exact (mul_le_of_le_one_right hc0.le hprod1).trans_lt hc2

/-- The two-point function of the block `[j n, (j + 1) n] eᵢ` is `τ(0, n eᵢ)`. -/
private theorem twoPoint_block (p : unitInterval) (j n : ℕ) (i : Fin d) :
    twoPoint p ((j * n) • step i) (((j + 1) * n) • step i) = twoPoint p 0 (n • step i) := by
  rw [twoPoint_eq_zero_sub, add_mul, one_mul, add_nsmul, add_sub_cancel_left]

/-- For the chain `U k = (k n) eᵢ` the scale is `c (τ(0, n eᵢ) ^ 5) ^ m`. -/
private theorem shortChainScale_axis_eq (p : unitInterval) (n : ℕ) (i : Fin d) :
    shortChainScale d p (fun k => (k * n) • step i) =
      (shortChainConst d : ℝ) * (twoPoint p 0 (n • step i) ^ 5) ^ shortChainLen d := by
  rw [shortChainScale_def]
  simp only [twoPoint_block, Finset.prod_const, Finset.card_range]

/-- **Scale test with a short chain (completeness).** For `d ≥ 2` and `0 < p < p_c(ℤ^d)` the chain
`U k = k n eᵢ` passes the test for all large `n`, and `w` tends to `0`. -/
theorem shortChain_scaleTest_complete (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d)
    (i : Fin d) :
    (∀ j < shortChainLen d,
      Tendsto (fun n : ℕ => twoPoint p ((0 * n) • step i) ((shortChainLen d * n) • step i) /
        ((shortChainConst d : ℝ) * twoPoint p ((j * n) • step i) (((j + 1) * n) • step i) ^
          ((shortChainLen d : ℝ) - shortChainEps d))) atTop (𝓝 0)) ∧
      Tendsto (fun n : ℕ => shortChainScale d p fun k => (k * n) • step i) atTop (𝓝 0) := by
  have hc : (0 : ℝ) < shortChainConst d := Rat.cast_pos.2 (shortChainConst_bounds hd).1
  have hε : (0 : ℝ) < shortChainEps d := Rat.cast_pos.2 (shortChainEps_bounds hd).1
  have hm : shortChainLen d ≠ 0 := (shortChainLen_pos d).ne'
  refine ⟨fun j _ => ?_, ?_⟩
  · have hs : (shortChainLen d : ℝ) - shortChainEps d < shortChainLen d := by linarith
    have key := tendsto_twoPoint_mul_nsmul_step_div hp hpc i (m := shortChainLen d) hs hc
    simp only [zero_mul, zero_nsmul, twoPoint_block]
    exact key
  · have h := ((((tendsto_twoPoint_nsmul_step hp hpc i).pow 5).pow (shortChainLen d)).const_mul
      (shortChainConst d : ℝ))
    rw [zero_pow (by norm_num : (5 : ℕ) ≠ 0), zero_pow hm, mul_zero] at h
    exact h.congr fun n => (shortChainScale_axis_eq p n i).symm

end Percolation.Lattice
