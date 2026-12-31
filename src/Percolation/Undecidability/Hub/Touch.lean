/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Hub.Counting

/-!
# Equality only at whole numbers

Let finitely many hubs have slopes `a h i ≥ 0` to four terminals. The slopes of `k` equal hubs with
slope `s = 1 / k` have the moments `m_B = s ^ (|B| - 1)`, `|B| ≥ 2`, and the coefficient of `t ^ 5`
in the covariance of the pairs `01` and `23` is `8 s ^ 3 (1 - s)`. The right sides make sense for
every real `s`.

* `registerCoeff_eq_sum_ne`: the coefficient as the sum over the bridge `z` and two different hubs.
* `registerCoeff_eq_of_slopeMoment_eq`: if the moments are those of `1 / s` equal hubs, then the
  coefficient is `8 s ^ 3 (1 - s) - 2 Δ` with the weighted variance `Δ ≥ 0` of the slopes.
* `card_eq_inv_of_registerCoeff_eq`: if the coefficient is `8 s ^ 3 (1 - s)` as well, then `1 / s`
  is a whole number: the number of the hubs whose four slopes are all equal to `s`.
-/

@[expose] public section

open Finset

namespace Percolation

variable {H : Type*} [Fintype H]

/-- The weighted variance `Δ = ∑_z ∑_h (∏_{i ≠ z} a_i^h) (a_z^h - s) ^ 2` of the slopes. -/
noncomputable def slopeVariance (a : H → Fin 4 → ℝ) (s : ℝ) : ℝ :=
  ∑ z, ∑ h, (∏ i ∈ univ.erase z, a h i) * (a h z - s) ^ 2

/-- Unfolding of `slopeVariance`. -/
theorem slopeVariance_def (a : H → Fin 4 → ℝ) (s : ℝ) :
    slopeVariance a s = ∑ z, ∑ h, (∏ i ∈ univ.erase z, a h i) * (a h z - s) ^ 2 :=
  rfl

/-- For nonnegative slopes the weighted variance is nonnegative. -/
theorem slopeVariance_nonneg {a : H → Fin 4 → ℝ} (ha : ∀ h i, 0 ≤ a h i) (s : ℝ) :
    0 ≤ slopeVariance a s :=
  sum_nonneg fun _ _ => sum_nonneg fun h _ =>
    mul_nonneg (prod_nonneg fun i _ => ha h i) (sq_nonneg _)

/-- **The coefficient of the covariance as a sum over bridges**: the bridge `z` has arms at two
different hubs `h` and `g`, the terminals `x` and `y` of the other pair use `h` and `g`, and the
partner `z'` of `z` uses one of the two hubs. -/
theorem registerCoeff_eq_sum_ne [DecidableEq H] (a : H → Fin 4 → ℝ) :
    registerCoeff a = ∑ z : Fin 4, ∑ h, ∑ g ∈ univ.erase h,
      a h z * a g z * (a h (![2, 2, 0, 0] z) * a g (![3, 3, 1, 1] z)) *
        (a h (![1, 0, 3, 2] z) + a g (![1, 0, 3, 2] z)) := by
  have hpairs : registerPairs =
      {(0, 2), (0, 3), (1, 2), (1, 3), (2, 0), (2, 1), (3, 0), (3, 1)} := by
    decide
  -- the moments of two and of three slopes
  have h2 {i j : Fin 4} (hij : i ≠ j) : slopeMoment a {i, j} = ∑ h, a h i * a h j :=
    sum_congr rfl fun h _ => prod_pair hij
  have h3 {i j k l : Fin 4} (hl : univ.erase l = {i, j, k}) (hi : i ∉ ({j, k} : Finset (Fin 4)))
      (hjk : j ≠ k) : slopeMoment a (univ.erase l) = ∑ h, a h i * (a h j * a h k) := by
    rw [hl]
    exact sum_congr rfl fun h _ => by rw [prod_insert hi, prod_pair hjk]
  -- the sum over two different hubs is the sum over all pairs of hubs, minus the diagonal
  have key (z x y w : Fin 4) : ∑ h, ∑ g ∈ univ.erase h,
      a h z * a g z * (a h x * a g y) * (a h w + a g w) =
        (∑ h, a h z * (a h w * a h x)) * (∑ g, a g z * a g y) +
          (∑ h, a h z * a h x) * (∑ g, a g z * (a g w * a g y)) -
            2 * ∑ h, a h z * (a h z * a h w * (a h x * a h y)) := by
    have hdiag (h : H) : ∑ g ∈ univ.erase h, a h z * a g z * (a h x * a g y) * (a h w + a g w) =
        ∑ g, a h z * a g z * (a h x * a g y) * (a h w + a g w) -
          2 * (a h z * (a h z * a h w * (a h x * a h y))) := by
      rw [← sum_erase_add _ _ (mem_univ h)]
      ring
    rw [sum_mul_sum, sum_mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun h _ => ?_
    rw [hdiag, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun g _ => by ring
  have hz (z x y w : Fin 4) (hy : univ.erase y = {z, w, x}) (hx : univ.erase x = {z, w, y})
      (hzwx : z ∉ ({w, x} : Finset (Fin 4))) (hzwy : z ∉ ({w, y} : Finset (Fin 4)))
      (hwx : w ≠ x) (hwy : w ≠ y) :
      ∑ h, ∑ g ∈ univ.erase h, a h z * a g z * (a h x * a g y) * (a h w + a g w) =
        slopeMoment a (univ.erase y) * slopeMoment a {z, y} +
          slopeMoment a (univ.erase x) * slopeMoment a {z, x} - 2 * slopeL a z := by
    have hprod (h : H) : ∏ i, a h i = a h z * a h w * (a h x * a h y) := by
      rw [← prod_erase_mul univ (a h) (mem_univ y), hy, prod_insert hzwx, prod_pair hwx]
      ring
    have hzx : z ≠ x := fun h => hzwx (by simp [h])
    have hzy : z ≠ y := fun h => hzwy (by simp [h])
    rw [key, h3 hy hzwx hwx, h3 hx hzwy hwy, h2 hzy, h2 hzx, slopeL]
    simp only [hprod]
    ring
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val]
  rw [hz 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hz 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hz 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hz 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    registerCoeff, hpairs, Fin.sum_univ_four]
  iterate 7 rw [sum_insert (by decide)]
  rw [sum_singleton]
  ring

/-- **The covariance and the variance of the slopes**: if the moments of the slopes are those of
`1 / s` equal hubs, then the coefficient of the covariance is `8 s ^ 3 (1 - s) - 2 Δ`. -/
theorem registerCoeff_eq_of_slopeMoment_eq (a : H → Fin 4 → ℝ) {s : ℝ}
    (hM : ∀ B : Finset (Fin 4), 2 ≤ B.card → slopeMoment a B = s ^ (B.card - 1)) :
    registerCoeff a = 8 * s ^ 3 * (1 - s) - 2 * slopeVariance a s := by
  have hthree (z : Fin 4) : slopeMoment a (univ.erase z) = s ^ 2 := by
    have hc : (univ.erase z : Finset (Fin 4)).card = 3 := by simp [card_erase_of_mem]
    rw [hM _ (by omega), hc]
  have hfour : slopeMoment a univ = s ^ 3 := hM univ (by simp)
  have hpairs : ∑ zw ∈ registerPairs, slopeMoment a (univ.erase zw.2) * slopeMoment a {zw.1, zw.2} =
      8 * s ^ 3 := by
    have h (zw) (hzw : zw ∈ registerPairs) :
        slopeMoment a (univ.erase zw.2) * slopeMoment a {zw.1, zw.2} = s ^ 3 := by
      have hc := card_pair (ne_of_mem_registerPairs hzw)
      rw [hthree, hM _ hc.ge, hc]
      ring
    rw [sum_congr rfl h, sum_const, card_registerPairs, nsmul_eq_mul]
    norm_num
  rw [registerCoeff, hpairs, slopeVariance, sum_sum_weight_mul_sq_eq, hfour]
  simp only [hthree, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- The coefficient of the covariance is at most that of `1 / s` equal hubs. -/
theorem registerCoeff_le_of_slopeMoment_eq {a : H → Fin 4 → ℝ} (ha : ∀ h i, 0 ≤ a h i) {s : ℝ}
    (hM : ∀ B : Finset (Fin 4), 2 ≤ B.card → slopeMoment a B = s ^ (B.card - 1)) :
    registerCoeff a ≤ 8 * s ^ 3 * (1 - s) := by
  rw [registerCoeff_eq_of_slopeMoment_eq a hM]
  linarith [slopeVariance_nonneg ha s]

open scoped Classical in
/-- **Equality only at whole numbers**: if the moments of the slopes and the coefficient of the
covariance are those of `1 / s` equal hubs, then `1 / s` is a whole number. It is the number of the
hubs whose four slopes are all equal to `s`. -/
theorem card_eq_inv_of_registerCoeff_eq {a : H → Fin 4 → ℝ} (ha : ∀ h i, 0 ≤ a h i) {s : ℝ}
    (hs : 0 < s) (hM : ∀ B : Finset (Fin 4), 2 ≤ B.card → slopeMoment a B = s ^ (B.card - 1))
    (hC : registerCoeff a = 8 * s ^ 3 * (1 - s)) : (#{h | ∀ i, a h i = s} : ℝ) = s⁻¹ := by
  have hΔ : slopeVariance a s = 0 := by
    have := registerCoeff_eq_of_slopeMoment_eq a hM
    linarith
  have hterm (h : H) (z : Fin 4) : (∏ i ∈ univ.erase z, a h i) * (a h z - s) ^ 2 = 0 := by
    have h₀ (z : Fin 4) (h : H) : 0 ≤ (∏ i ∈ univ.erase z, a h i) * (a h z - s) ^ 2 :=
      mul_nonneg (prod_nonneg fun i _ => ha h i) (sq_nonneg _)
    have h₁ := (sum_eq_zero_iff_of_nonneg fun z _ => sum_nonneg fun h _ => h₀ z h).1 hΔ z
      (mem_univ z)
    exact (sum_eq_zero_iff_of_nonneg fun h _ => h₀ z h).1 h₁ h (mem_univ h)
  -- the weight of a hub is `s ^ 4` if its four slopes are equal to `s`, and zero otherwise
  have hweight (h : H) : ∏ i, a h i = if ∀ i, a h i = s then s ^ 4 else 0 := by
    split_ifs with hh
    · simp [hh]
    · by_contra h0
      have hne (i : Fin 4) : a h i ≠ 0 := prod_ne_zero_iff.1 h0 i (mem_univ i)
      refine hh fun z => ?_
      have := (mul_eq_zero.1 (hterm h z)).resolve_left
        (prod_ne_zero_iff.2 fun i _ => hne i)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have hsum : (#{h | ∀ i, a h i = s} : ℝ) * s ^ 4 = s ^ 3 := by
    have h4 : slopeMoment a univ = s ^ 3 := hM univ (by simp)
    rw [slopeMoment, sum_congr rfl fun h _ => hweight h, ← sum_filter, sum_const,
      nsmul_eq_mul] at h4
    exact h4
  have h3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs.ne'
  refine eq_inv_of_mul_eq_one_left (mul_right_cancel₀ h3 ?_)
  rw [one_mul, mul_assoc, ← pow_succ', hsum]

end Percolation
