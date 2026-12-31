/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.LogConvex

/-!
# Convexity of a ratio of powers up to a zero of its base

Let `0 ≤ ξ ≤ 1`, `0 ≤ εⱼ`, `∑ εⱼ ≤ ξ`, and `0 ≤ cⱼ < s`. Suppose that the quadratic form
`(s X - ∑ cⱼ Eⱼ) ^ 2 - s X ^ 2 + ∑ cⱼ Eⱼ ^ 2` is nonnegative whenever `Eⱼ ≥ 0` and `∑ Eⱼ ≤ X`.
Then `g t = (1 - t ξ) ^ s * ∏ⱼ (1 - t εⱼ) ^ (-cⱼ)` is convex and continuous on `[0, 1]`
(`convexOn_rpow_mul_prod_rpow_of_le_one`, `continuousOn_rpow_mul_prod_rpow`). For `ξ < 1` the
convexity is `convexOn_rpow_mul_prod_rpow`. For `ξ = 1` the first factor vanishes at `t = 1`, some
of the others may be infinite there, and `g 1 = 0` is the limit of `g t` for `t → 1`.
-/

@[expose] public section

open Filter Set Topology

namespace Percolation

variable {ι : Type*} (J : Finset ι) {s ξ : ℝ} {c ε : ι → ℝ}

/-- A finite family of numbers in `[0, s)` has an upper bound in `[0, s)`. -/
private theorem exists_uniform_lt (hs : 0 < s) (hc : ∀ j ∈ J, c j < s) :
    ∃ m, 0 ≤ m ∧ m < s ∧ ∀ j ∈ J, c j ≤ m := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, hs, by simp⟩
  | insert a J ha ih =>
    obtain ⟨m, h0, hm, h⟩ := ih fun j hj => hc j (Finset.mem_insert_of_mem hj)
    refine ⟨max m (c a), le_max_of_le_left h0, max_lt hm (hc a (Finset.mem_insert_self a J)), ?_⟩
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    exacts [le_max_right _ _, (h j hj).trans (le_max_left _ _)]

/-- The upper bound for the ratio near the zero of its base. -/
private theorem rpow_mul_prod_rpow_le (hε : ∀ j ∈ J, 0 ≤ ε j) (hsum : ∑ j ∈ J, ε j ≤ 1) {m : ℝ}
    (hm : 0 ≤ m) (hcm : ∀ j ∈ J, c j ≤ m) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) ^ s * ∏ j ∈ J, (1 - t * ε j) ^ (-c j) ≤ (1 - t) ^ (s - m) := by
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have hε1 : ∀ j ∈ J, ε j ≤ 1 := fun j hj => (Finset.single_le_sum hε hj).trans hsum
  have hpos : ∀ j ∈ J, 0 < 1 - t * ε j := fun j hj => by
    have := mul_le_of_le_one_right ht0 (hε1 j hj)
    linarith
  have hle1 : ∀ j ∈ J, 1 - t * ε j ≤ 1 := fun j hj => by
    have := mul_nonneg ht0 (hε j hj)
    linarith
  -- the product of the bases is at least `1 - t`
  have hprod : 1 - t ≤ ∏ j ∈ J, (1 - t * ε j) := by
    have h := prod_one_sub_ge_one_sub_sum J (fun j => t * ε j)
      (fun j hj => mul_nonneg ht0 (hε j hj)) fun j hj => sub_nonneg.1 (hpos j hj).le
    have := mul_le_mul_of_nonneg_left hsum ht0
    rw [Finset.mul_sum, mul_one] at this
    linarith
  calc (1 - t) ^ s * ∏ j ∈ J, (1 - t * ε j) ^ (-c j)
      ≤ (1 - t) ^ s * ∏ j ∈ J, (1 - t * ε j) ^ (-m) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
          (fun j hj => Real.rpow_nonneg (hpos j hj).le _) fun j hj => ?_)
          (Real.rpow_nonneg h1t.le _)
        exact Real.rpow_le_rpow_of_exponent_ge (hpos j hj) (hle1 j hj) (neg_le_neg (hcm j hj))
    _ = (1 - t) ^ s * (∏ j ∈ J, (1 - t * ε j)) ^ (-m) := by
        rw [Real.finsetProd_rpow _ _ fun j hj => (hpos j hj).le]
    _ ≤ (1 - t) ^ s * (1 - t) ^ (-m) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h1t.le _)
        exact Real.rpow_le_rpow_of_nonpos h1t hprod (neg_nonpos.2 hm)
    _ = (1 - t) ^ (s - m) := by rw [← Real.rpow_add h1t, ← sub_eq_add_neg]

/-- The ratio of powers is continuous on `[0, 1]`, also when its first base vanishes at `1`. -/
theorem continuousOn_rpow_mul_prod_rpow (hs : 0 < s) (hc : ∀ j ∈ J, c j < s)
    (hε : ∀ j ∈ J, 0 ≤ ε j) (hεξ : ∑ j ∈ J, ε j ≤ ξ) (hξ : ξ ≤ 1) :
    ContinuousOn (fun t => (1 - t * ξ) ^ s * ∏ j ∈ J, (1 - t * ε j) ^ (-c j)) (Icc 0 1) := by
  have hξ0 : 0 ≤ ξ := (Finset.sum_nonneg hε).trans hεξ
  have hεj : ∀ j ∈ J, ε j ≤ ξ := fun j hj => (Finset.single_le_sum hε hj).trans hεξ
  -- where the first base is positive all bases are
  have hgood : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t * ξ →
      ContinuousAt (fun t => (1 - t * ξ) ^ s * ∏ j ∈ J, (1 - t * ε j) ^ (-c j)) t := by
    intro t ht hpos
    refine ContinuousAt.mul (ContinuousAt.rpow_const (by fun_prop) (.inl hpos.ne'))
      (tendsto_finsetProd _ fun j hj => ContinuousAt.rpow_const (by fun_prop) (.inl ?_))
    have := mul_le_mul_of_nonneg_left (hεj j hj) ht.1
    linarith
  intro t ht
  rcases (sub_nonneg.2 ((mul_le_of_le_one_left hξ0 ht.2).trans hξ)).eq_or_lt with h0 | hpos
  swap
  · exact (hgood t ht hpos).continuousWithinAt
  -- the first base vanishes only for `t = ξ = 1`
  obtain ⟨rfl, rfl⟩ : t = 1 ∧ ξ = 1 := by
    have h1 : t * ξ = 1 := by linarith
    have h2 := mul_le_of_le_one_right ht.1 hξ
    have h3 := mul_le_of_le_one_left hξ0 ht.2
    exact ⟨by linarith [ht.2], by linarith⟩
  obtain ⟨m, hm0, hms, hcm⟩ := exists_uniform_lt J hs hc
  have hlim : Tendsto (fun t : ℝ => (1 - t) ^ (s - m)) (𝓝[Icc 0 1] 1) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => (1 - t) ^ (s - m)) 1 :=
      ContinuousAt.rpow_const (by fun_prop) (.inr (sub_pos.2 hms).le)
    have h' := h.tendsto
    simp only [sub_self, Real.zero_rpow (sub_pos.2 hms).ne'] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  have h1 : (1 - 1 * 1 : ℝ) ^ s * ∏ j ∈ J, (1 - 1 * ε j) ^ (-c j) = 0 := by
    rw [one_mul, sub_self, Real.zero_rpow hs.ne', zero_mul]
  rw [ContinuousWithinAt, h1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    refine mul_nonneg (Real.rpow_nonneg (by linarith [hx.2]) _) (Finset.prod_nonneg fun j hj =>
      Real.rpow_nonneg ?_ _)
    have := (mul_le_of_le_one_left (hε j hj) hx.2).trans (hεj j hj)
    linarith
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rcases hx.2.eq_or_lt with rfl | hx1
    · rw [h1]
      exact Real.rpow_nonneg (by simp) _
    · simpa using rpow_mul_prod_rpow_le J hε hεξ hm0 hcm hx.1 hx1

/-- **Convexity of a ratio of powers up to a zero of its base.** Let `0 ≤ εⱼ`, `∑ εⱼ ≤ ξ ≤ 1`,
`cⱼ < s` and `0 < s`. If the quadratic form `(s X - ∑ cⱼ Eⱼ) ^ 2 - s X ^ 2 + ∑ cⱼ Eⱼ ^ 2` is
nonnegative whenever `Eⱼ ≥ 0` and `∑ Eⱼ ≤ X`, then
`t ↦ (1 - t ξ) ^ s * ∏ⱼ (1 - t εⱼ) ^ (-cⱼ)` is convex on `[0, 1]`. -/
theorem convexOn_rpow_mul_prod_rpow_of_le_one (hs : 0 < s) (hc : ∀ j ∈ J, c j < s)
    (hε : ∀ j ∈ J, 0 ≤ ε j) (hεξ : ∑ j ∈ J, ε j ≤ ξ) (hξ : ξ ≤ 1)
    (hQ : ∀ (X : ℝ) (E : ι → ℝ), (∀ j ∈ J, 0 ≤ E j) → ∑ j ∈ J, E j ≤ X →
      0 ≤ (s * X - ∑ j ∈ J, c j * E j) ^ 2 - s * X ^ 2 + ∑ j ∈ J, c j * E j ^ 2) :
    ConvexOn ℝ (Icc 0 1) fun t => (1 - t * ξ) ^ s * ∏ j ∈ J, (1 - t * ε j) ^ (-c j) := by
  set g : ℝ → ℝ := fun t => (1 - t * ξ) ^ s * ∏ j ∈ J, (1 - t * ε j) ^ (-c j) with hg
  have hξ0 : 0 ≤ ξ := (Finset.sum_nonneg hε).trans hεξ
  have hcont : ContinuousOn g (Icc 0 1) := continuousOn_rpow_mul_prod_rpow J hs hc hε hεξ hξ
  -- for `θ < 1` the function `t ↦ g (θ t)` is convex on `[0, 1]`
  have hconv : ∀ θ ∈ Ico (0 : ℝ) 1, ConvexOn ℝ (Icc 0 1) fun t => g (θ * t) := by
    intro θ hθ
    have h := convexOn_rpow_mul_prod_rpow J (s := s) (ξ := θ * ξ) (c := c)
      (ε := fun j => θ * ε j) (fun j hj => mul_nonneg hθ.1 (hε j hj))
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hεξ hθ.1)
      ((mul_le_of_le_one_right hθ.1 hξ).trans_lt hθ.2) hQ
    refine h.congr fun t _ => ?_
    simp only [hg, mul_assoc, mul_left_comm t θ]
  -- let `θ` tend to `1`
  have hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun θ => g (θ * t)) (𝓝[Ico 0 1] 1) (𝓝 (g t)) := by
    intro t ht
    refine (hcont t ht).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h : Tendsto (fun θ : ℝ => θ * t) (𝓝 1) (𝓝 (1 * t)) := tendsto_id.mul_const t
      rw [one_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact ⟨mul_nonneg hθ.1 ht.1, (mul_le_of_le_one_left ht.1 hθ.2.le).trans ht.2⟩
  have hne : (𝓝[Ico (0 : ℝ) 1] 1).NeBot := right_nhdsWithin_Ico_neBot zero_lt_one
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  refine le_of_tendsto_of_tendsto (hlim _ (convex_Icc 0 1 hx hy ha hb hab))
    (((hlim x hx).const_smul a).add ((hlim y hy).const_smul b)) ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  exact (hconv θ hθ).2 hx hy ha hb hab

end Percolation
