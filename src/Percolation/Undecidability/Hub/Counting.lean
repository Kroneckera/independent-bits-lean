/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Percolation.Undecidability.Hub.Covariance

/-!
# Counting hubs by a weighted variance

Outline: `GUIDE.md` §10.5. Source: the hub undecidability theorem, proof §2 ("Counting by a
weighted variance"), catalog `docs/06-law-spaces-computability-and-undecidability.md`, §6.4.

Finite families of four nonnegative slopes `a h : Fin 4 → ℝ`, one per hub. Write
`w_h = ∏_i a h i`, `w_{-z,h} = ∏_{i ≠ z} a h i`, `M_B = ∑_h ∏_{i ∈ B} a h i` and
`L_z = ∑_h a h z w_h`. If the moments are within `δ ≤ 1` of `s ^ (|B| - 1)` and the coefficient
`registerCoeff a` of the covariance of two pairs within `δ` of `8 s ^ 3 (1 - s)`, then:

* `∑_z L_z = 4 s ^ 4 + O(δ)` (`abs_sum_slopeL_sub_le`);
* the weighted variance
  `∑_{z,h} w_{-z,h} (a_z^h - s) ^ 2 = ∑_z (L_z - 2 s M_[4] + s ^ 2 M_{[4] \ z})`
  (`sum_sum_weight_mul_sq_eq`) is `O(δ)`;
* telescoping at a good hub, one with all four slopes within `s / 2` of `s`: its product is within
  `54 / s · w_h ∑_z |a_z^h - s|` of `s ^ 4` (`abs_prod_sub_pow_le`);
* counting (`exists_nat_abs_mul_pow_sub_le`): some natural number `k` satisfies
  `|k s ^ 4 - s ^ 3| ≤ 20000 √δ / s`. The proof takes for `k` the number of good hubs: by
  Cauchy–Schwarz and telescoping their products are close to `s ^ 4`, and the other hubs carry
  little `w`-mass, by the weighted variance.
-/

@[expose] public section

open Finset

namespace Percolation

/-! ### Counting by a weighted variance -/

section Counting

variable {H : Type*} [Fintype H]

/-- `s ^ 2 ≤ 4` for `0 ≤ s ≤ 2`. -/
private theorem sq_le_four {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) : s ^ 2 ≤ 4 :=
  calc s ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hs0 hs2 2
    _ = 4 := by norm_num

/-- `s ^ 4 ≤ 16` for `0 ≤ s ≤ 2`. -/
private theorem pow_four_le_sixteen {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) : s ^ 4 ≤ 16 :=
  calc s ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ hs0 hs2 4
    _ = 16 := by norm_num

/-- A product `x y` with `|x - s ^ 2| ≤ δ` and `|y - s| ≤ δ` is within `7 δ` of `s ^ 3`. -/
private theorem abs_mul_sub_pow_three_le {x y s δ : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hx : |x - s ^ 2| ≤ δ) (hy : |y - s| ≤ δ) :
    |x * y - s ^ 3| ≤ 7 * δ := by
  have h := abs_mul_sub_mul_le_add_mul x y (s ^ 2) s
  rw [show s ^ 2 * s = s ^ 3 by ring] at h
  have hy' : |y| ≤ s + δ := by
    have h1 := abs_sub_abs_le_abs_sub y s
    rw [abs_of_pos hs0] at h1
    linarith only [h1, hy]
  have t1 : |x - s ^ 2| * |y| ≤ δ * (s + δ) := mul_le_mul hx hy' (abs_nonneg _) hδ0
  have t2 : |s ^ 2| * |y - s| ≤ 4 * δ := by
    rw [abs_of_nonneg (sq_nonneg s)]
    exact mul_le_mul (sq_le_four hs0.le hs2) hy (abs_nonneg _) (by norm_num)
  have t3 : δ * (s + δ) ≤ δ * 3 := mul_le_mul_of_nonneg_left (by linarith only [hs2, hδ1]) hδ0
  linarith only [h, t1, t2, t3]

/-- The moments of the slopes at a three-element block and at a two-element block: the product is
within `7 δ` of `s ^ 3`. -/
private theorem abs_moment_mul_le {a : H → Fin 4 → ℝ} {s δ : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hM : ∀ B : Finset (Fin 4), 2 ≤ B.card → |slopeMoment a B - s ^ (B.card - 1)| ≤ δ)
    (B C : Finset (Fin 4)) (hB : B.card = 3) (hC : C.card = 2) :
    |slopeMoment a B * slopeMoment a C - s ^ 3| ≤ 7 * δ := by
  have hx : |slopeMoment a B - s ^ 2| ≤ δ := by
    have h := hM B (by omega)
    rwa [hB, show (3 : ℕ) - 1 = 2 from rfl] at h
  have hy : |slopeMoment a C - s| ≤ δ := by
    have h := hM C (by omega)
    rwa [hC, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h
  exact abs_mul_sub_pow_three_le hs0 hs2 hδ0 hδ1 hx hy

/-- **The fifth moments** (source (3)): if the moments are within `δ ≤ 1` of `s ^ (|B| - 1)` and
the coefficient of the covariance within `δ` of `8 s ^ 3 (1 - s)`, then
`∑_z L_z = 4 s ^ 4 + O(δ)`. -/
theorem abs_sum_slopeL_sub_le (a : H → Fin 4 → ℝ) {s δ : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hM : ∀ B : Finset (Fin 4), 2 ≤ B.card → |slopeMoment a B - s ^ (B.card - 1)| ≤ δ)
    (hC : |registerCoeff a - 8 * s ^ 3 * (1 - s)| ≤ δ) :
    |∑ z, slopeL a z - 4 * s ^ 4| ≤ 29 * δ := by
  have hP : |∑ zw ∈ registerPairs,
      (slopeMoment a (univ.erase zw.2) * slopeMoment a {zw.1, zw.2} - s ^ 3)| ≤ 56 * δ :=
    calc _ ≤ ∑ _zw ∈ registerPairs, 7 * δ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum
          fun zw hzw => abs_moment_mul_le hs0 hs2 hδ0 hδ1 hM _ _ (by simp)
            (card_pair (ne_of_mem_registerPairs hzw)))
      _ = 56 * δ := by rw [sum_const, card_registerPairs, nsmul_eq_mul]; ring
  have hid : ∑ z, slopeL a z - 4 * s ^ 4 = ((∑ zw ∈ registerPairs,
      (slopeMoment a (univ.erase zw.2) * slopeMoment a {zw.1, zw.2} - s ^ 3)) -
        (registerCoeff a - 8 * s ^ 3 * (1 - s))) / 2 := by
    rw [registerCoeff, sum_sub_distrib, sum_const, card_registerPairs, nsmul_eq_mul]
    ring
  rw [hid, abs_div, abs_two, div_le_iff₀ two_pos]
  calc _ ≤ 56 * δ + δ := (abs_sub _ _).trans (add_le_add hP hC)
    _ ≤ 29 * δ * 2 := by linarith only [hδ0]

/-- **The weighted variance** (source (4)):
`∑_{z,h} w_{-z,h} (a_z^h - s) ^ 2 = ∑_z (L_z - 2 s M_[4] + s ^ 2 M_{[4] \ z})`. -/
theorem sum_sum_weight_mul_sq_eq (a : H → Fin 4 → ℝ) (s : ℝ) :
    ∑ z, ∑ h, (∏ i ∈ univ.erase z, a h i) * (a h z - s) ^ 2 =
      ∑ z, (slopeL a z - 2 * s * slopeMoment a univ + s ^ 2 * slopeMoment a (univ.erase z)) := by
  refine Finset.sum_congr rfl fun z _ => ?_
  have hh : ∀ h, (∏ i ∈ univ.erase z, a h i) * (a h z - s) ^ 2 =
      a h z * (∏ i, a h i) - 2 * s * (∏ i, a h i) + s ^ 2 * (∏ i ∈ univ.erase z, a h i) := by
    intro h
    rw [← Finset.mul_prod_erase univ (a h) (mem_univ z)]
    ring
  simp only [hh, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [slopeL, slopeMoment]

/-- Away from `s`, a real number is at most `6 (x - s) ^ 2 / s`. -/
private theorem le_six_mul_sq_div_of_le_abs_sub {x s : ℝ} (hs : 0 < s)
    (h : s / 2 ≤ |x - s|) : x ≤ 6 * (x - s) ^ 2 / s := by
  rw [le_div_iff₀ hs]
  rcases le_total (x - s) 0 with h0 | h0
  · rw [abs_of_nonpos h0] at h
    have h3 : 0 ≤ 3 * (s - x) - s := by linarith only [h, hs]
    have h4 : 0 ≤ 2 * (s - x) + s := by linarith only [h, hs]
    linarith only [mul_nonneg h3 h4]
  · rw [abs_of_nonneg h0] at h
    have h3 : 0 ≤ 2 * (x - s) - s := by linarith only [h, hs]
    have h4 : 0 ≤ 3 * (x - s) + s := by linarith only [h0, hs]
    linarith only [mul_nonneg h3 h4]

/-- **Telescoping at a good hub**: if all four slopes are within `s / 2` of `s`, their product is
within `54 / s` times itself times `∑_z |a_z - s|` of `s ^ 4`. -/
theorem abs_prod_sub_pow_le (x : Fin 4 → ℝ) {s : ℝ} (hs : 0 < s) (hx : ∀ z, |x z - s| < s / 2) :
    |∏ i, x i - s ^ 4| ≤ 54 / s * (∏ i, x i) * ∑ z, |x z - s| := by
  have hlow (z : Fin 4) : s / 2 ≤ x z := by linarith only [(abs_lt.1 (hx z)).1]
  have h := abs_prod_sub_prod_le univ (f := x) (g := fun _ => s) (B := 3 * s / 2)
    (fun z _ => abs_le.2 ⟨by linarith only [hlow z, hs], by linarith only [(abs_lt.1 (hx z)).2]⟩)
    fun _ _ => by rw [abs_of_pos hs]; linarith only [hs]
  rw [prod_const, card_univ, Fintype.card_fin] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => abs_nonneg _))
  calc (3 * s / 2) ^ (4 - 1) = 54 / s * ∏ _i : Fin 4, s / 2 := by
        rw [prod_const, card_univ, Fintype.card_fin]
        field_simp
        ring
    _ ≤ 54 / s * ∏ i, x i := mul_le_mul_of_nonneg_left
        (prod_le_prod₀ (fun _ _ => (half_pos hs).le) fun i _ => hlow i)
        (div_pos (by norm_num) hs).le

/-- Cauchy-Schwarz for one terminal `z`: the weighted sum of `w_h |a_z - s|` is at most
`L_z` times the variance `∑_h w_{-z,h} (a_z^h - s) ^ 2`, after squaring. -/
private theorem sq_sum_abs_le (a : H → Fin 4 → ℝ) (ha : ∀ h i, 0 ≤ a h i) (s : ℝ) (z : Fin 4) :
    (∑ h, (∏ i, a h i) * |a h z - s|) ^ 2 ≤
      slopeL a z * ∑ h, (∏ i ∈ univ.erase z, a h i) * (a h z - s) ^ 2 := by
  have hw (h : H) : ∏ i, a h i = a h z * ∏ i ∈ univ.erase z, a h i :=
    (mul_prod_erase univ (a h) (mem_univ z)).symm
  have hv (h : H) : 0 ≤ ∏ i ∈ univ.erase z, a h i := prod_nonneg fun i _ => ha h i
  have hL : slopeL a z = ∑ h, (∏ i ∈ univ.erase z, a h i) * a h z ^ 2 :=
    sum_congr rfl fun h _ => by rw [hw h]; ring
  rw [hL]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun h _ => mul_nonneg (hv h) (sq_nonneg _))
    (fun h _ => mul_nonneg (hv h) (sq_nonneg _)) fun h _ => le_of_eq ?_
  rw [hw h, mul_pow, mul_pow, sq_abs]
  ring

/-- The card of `univ.erase z` in `Fin 4` is `3`. -/
private theorem card_univ_erase_fin4 (z : Fin 4) : (univ.erase z).card = 3 := by
  rw [Finset.card_erase_of_mem (mem_univ z), Finset.card_fin 4]

/-- The weighted variance, expanded with the moments:
`V = ∑_z L_z - 8 s M_[4] + s ^ 2 ∑_z M_{[4]∖z}`. -/
private theorem variance_eq_moments (a : H → Fin 4 → ℝ) (s : ℝ) :
    ∑ z, ∑ h, (∏ i ∈ univ.erase z, a h i) * (a h z - s) ^ 2 =
      (∑ z, slopeL a z) - 8 * s * slopeMoment a univ +
        s ^ 2 * ∑ z, slopeMoment a (univ.erase z) := by
  rw [sum_sum_weight_mul_sq_eq]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The full moment `M_[4]` is within `δ` of `s ^ 3`. -/
private theorem abs_moment_univ_le (a : H → Fin 4 → ℝ) {s δ : ℝ}
    (hM : ∀ B : Finset (Fin 4), 2 ≤ B.card → |slopeMoment a B - s ^ (B.card - 1)| ≤ δ) :
    |slopeMoment a univ - s ^ 3| ≤ δ := by
  have h := hM univ (by rw [Finset.card_fin 4]; norm_num)
  rwa [Finset.card_fin 4, show (4 : ℕ) - 1 = 3 from rfl] at h

/-- The weighted variance is at most `61 δ`: the slope sum and the moments are within `29 δ`,
`16 δ`, `16 δ` of their targets. -/
private theorem sum_sum_weight_mul_sq_le (a : H → Fin 4 → ℝ) {s δ : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hM : ∀ B : Finset (Fin 4), 2 ≤ B.card → |slopeMoment a B - s ^ (B.card - 1)| ≤ δ)
    (hC : |registerCoeff a - 8 * s ^ 3 * (1 - s)| ≤ δ) :
    ∑ z, ∑ h, (∏ i ∈ univ.erase z, a h i) * (a h z - s) ^ 2 ≤ 61 * δ := by
  have hX := abs_sum_slopeL_sub_le a hs0 hs2 hδ0 hδ1 hM hC
  have hMu := abs_moment_univ_le a hM
  have hMz : ∀ z, |slopeMoment a (univ.erase z) - s ^ 2| ≤ δ := fun z => by
    have h := hM (univ.erase z) (by rw [card_univ_erase_fin4 z]; norm_num)
    rwa [card_univ_erase_fin4 z, show (3 : ℕ) - 1 = 2 from rfl] at h
  have hE : |∑ z, slopeMoment a (univ.erase z) - 4 * s ^ 2| ≤ 4 * δ := by
    have e : ∑ z, slopeMoment a (univ.erase z) - 4 * s ^ 2 =
        ∑ z, (slopeMoment a (univ.erase z) - s ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num
    rw [e]
    calc |∑ z, (slopeMoment a (univ.erase z) - s ^ 2)|
        ≤ ∑ z, |slopeMoment a (univ.erase z) - s ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _z : Fin 4, δ := Finset.sum_le_sum fun z _ => hMz z
      _ = 4 * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
  have hY : |8 * s * (slopeMoment a univ - s ^ 3)| ≤ 16 * δ := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8), abs_of_pos hs0]
    calc 8 * s * |slopeMoment a univ - s ^ 3| ≤ 8 * 2 * δ :=
          mul_le_mul (by linarith only [hs2]) hMu (abs_nonneg _) (by norm_num)
      _ = 16 * δ := by ring
  have hZ : |s ^ 2 * (∑ z, slopeMoment a (univ.erase z) - 4 * s ^ 2)| ≤ 16 * δ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    calc s ^ 2 * |∑ z, slopeMoment a (univ.erase z) - 4 * s ^ 2|
        ≤ 4 * (4 * δ) := mul_le_mul (sq_le_four hs0.le hs2) hE (abs_nonneg _) (by norm_num)
      _ = 16 * δ := by ring
  have key : (∑ z, slopeL a z) - 8 * s * slopeMoment a univ +
      s ^ 2 * ∑ z, slopeMoment a (univ.erase z) =
      ((∑ z, slopeL a z) - 4 * s ^ 4) - 8 * s * (slopeMoment a univ - s ^ 3) +
        s ^ 2 * (∑ z, slopeMoment a (univ.erase z) - 4 * s ^ 2) := by ring
  rw [variance_eq_moments, key]
  linarith only [(abs_le.mp hX).2, (abs_le.mp hY).1, (abs_le.mp hZ).2]

/-- The slope sum is at most `93`. -/
private theorem sum_slopeL_le (a : H → Fin 4 → ℝ) {s δ : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hM : ∀ B : Finset (Fin 4), 2 ≤ B.card → |slopeMoment a B - s ^ (B.card - 1)| ≤ δ)
    (hC : |registerCoeff a - 8 * s ^ 3 * (1 - s)| ≤ δ) :
    ∑ z, slopeL a z ≤ 93 := by
  have h := (abs_le.mp (abs_sum_slopeL_sub_le a hs0 hs2 hδ0 hδ1 hM hC)).2
  linarith only [h, pow_four_le_sixteen hs0.le hs2, hδ1]

/-- One terminal: the weighted sum of `w_h |a_z - s|` is at most `76 √δ`, from the Cauchy-Schwarz
bound `(∑ w_h |a_z - s|) ^ 2 ≤ L_z · V_z ≤ 93 · 61 δ ≤ (76 √δ) ^ 2`. -/
private theorem sum_prod_mul_abs_sub_le (a : H → Fin 4 → ℝ) (ha : ∀ h i, 0 ≤ a h i) {s δ : ℝ}
    (hδ0 : 0 ≤ δ) (z : Fin 4) (hL : slopeL a z ≤ 93)
    (hV : ∑ h, (∏ i ∈ univ.erase z, a h i) * (a h z - s) ^ 2 ≤ 61 * δ) :
    ∑ h, (∏ i, a h i) * |a h z - s| ≤ 76 * √δ := by
  have hV0 : 0 ≤ ∑ h, (∏ i ∈ univ.erase z, a h i) * (a h z - s) ^ 2 :=
    Finset.sum_nonneg fun h _ => mul_nonneg (Finset.prod_nonneg fun i _ => ha h i) (sq_nonneg _)
  have hT0 : 0 ≤ ∑ h, (∏ i, a h i) * |a h z - s| :=
    Finset.sum_nonneg fun h _ => mul_nonneg (Finset.prod_nonneg fun i _ => ha h i) (abs_nonneg _)
  have hLV : slopeL a z * ∑ h, (∏ i ∈ univ.erase z, a h i) * (a h z - s) ^ 2 ≤
      93 * (61 * δ) := mul_le_mul hL hV hV0 (by norm_num)
  have h76 : 0 ≤ 76 * √δ := by positivity
  refine (pow_le_pow_iff_left₀ hT0 h76 two_ne_zero).1 ?_
  calc (∑ h, (∏ i, a h i) * |a h z - s|) ^ 2
      ≤ slopeL a z * ∑ h, (∏ i ∈ univ.erase z, a h i) * (a h z - s) ^ 2 :=
        sq_sum_abs_le a ha s z
    _ ≤ 93 * (61 * δ) := hLV
    _ ≤ (76 * √δ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hδ0]
        linarith only [hδ0]

/-- **The good hubs**, with all four slopes within `s / 2` of `s`: their products are within
`54 / s ∑_z ∑_h w_h |a_z^h - s|` of `s ^ 4` in total. -/
private theorem sum_good_abs_sub_le (a : H → Fin 4 → ℝ) (ha : ∀ h i, 0 ≤ a h i) {s : ℝ}
    (hs0 : 0 < s) :
    ∑ h ∈ univ.filter (fun h : H => ∀ z, |a h z - s| < s / 2), |s ^ 4 - ∏ i, a h i| ≤
      54 / s * ∑ z, ∑ h, (∏ i, a h i) * |a h z - s| := by
  calc _ ≤ ∑ h ∈ univ.filter (fun h : H => ∀ z, |a h z - s| < s / 2),
          54 / s * ((∏ i, a h i) * ∑ z, |a h z - s|) :=
        sum_le_sum fun h hh => by
          rw [abs_sub_comm, ← mul_assoc]
          exact abs_prod_sub_pow_le (a h) hs0 (mem_filter.1 hh).2
    _ ≤ ∑ h, 54 / s * ((∏ i, a h i) * ∑ z, |a h z - s|) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun h _ _ =>
          mul_nonneg (div_nonneg (by norm_num) hs0.le)
            (mul_nonneg (prod_nonneg fun i _ => ha h i) (sum_nonneg fun z _ => abs_nonneg _))
    _ = 54 / s * ∑ z, ∑ h, (∏ i, a h i) * |a h z - s| := by
        simp only [mul_sum]
        exact sum_comm

/-- **The bad hubs**, with a slope at least `s / 2` away from `s`: their products add up to at
most `6 / s` times the weighted variance. -/
private theorem sum_bad_prod_le (a : H → Fin 4 → ℝ) (ha : ∀ h i, 0 ≤ a h i) {s : ℝ}
    (hs0 : 0 < s) :
    ∑ h ∈ univ.filter (fun h : H => ¬ ∀ z, |a h z - s| < s / 2), ∏ i, a h i ≤
      6 / s * ∑ z, ∑ h, (∏ i ∈ univ.erase z, a h i) * (a h z - s) ^ 2 := by
  have hv (h : H) (z : Fin 4) : 0 ≤ ∏ i ∈ univ.erase z, a h i := prod_nonneg fun i _ => ha h i
  have h6 : (0 : ℝ) ≤ 6 / s := div_nonneg (by norm_num) hs0.le
  rw [sum_comm, mul_sum]
  refine (sum_le_sum fun h hh => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun h _ _ => mul_nonneg h6 (sum_nonneg fun z _ => mul_nonneg (hv h z) (sq_nonneg _)))
  obtain ⟨z, hz⟩ := not_forall.1 (mem_filter.1 hh).2
  calc ∏ i, a h i = a h z * ∏ i ∈ univ.erase z, a h i :=
        (mul_prod_erase univ (a h) (mem_univ z)).symm
    _ ≤ 6 * (a h z - s) ^ 2 / s * ∏ i ∈ univ.erase z, a h i :=
        mul_le_mul_of_nonneg_right (le_six_mul_sq_div_of_le_abs_sub hs0 (not_lt.1 hz)) (hv h z)
    _ = 6 / s * ((∏ i ∈ univ.erase z, a h i) * (a h z - s) ^ 2) := by ring
    _ ≤ 6 / s * ∑ z', (∏ i ∈ univ.erase z', a h i) * (a h z' - s) ^ 2 :=
        mul_le_mul_of_nonneg_left (single_le_sum (f := fun z' =>
          (∏ i ∈ univ.erase z', a h i) * (a h z' - s) ^ 2)
          (fun z' _ => mul_nonneg (hv h z') (sq_nonneg _)) (mem_univ z)) h6

/-- **Counting, for the good hubs** (source §2): if the moments of the slopes are within `δ ≤ 1` of
`s ^ (|B| - 1)` and the coefficient of the covariance within `δ` of `8 s ^ 3 (1 - s)`, then the
number `k` of the hubs whose four slopes are within `s / 2` of `s` satisfies
`|k s ^ 4 - s ^ 3| ≤ 20000 √δ / s`. -/
theorem abs_card_mul_pow_sub_le (a : H → Fin 4 → ℝ) (ha : ∀ h i, 0 ≤ a h i) {s δ : ℝ}
    (hs0 : 0 < s) (hs2 : s ≤ 2) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hM : ∀ B : Finset (Fin 4), 2 ≤ B.card → |slopeMoment a B - s ^ (B.card - 1)| ≤ δ)
    (hC : |registerCoeff a - 8 * s ^ 3 * (1 - s)| ≤ δ) :
    |((univ.filter fun h : H => ∀ z, |a h z - s| < s / 2).card : ℝ) * s ^ 4 - s ^ 3| ≤
      20000 * √δ / s := by
  classical
  have hw0 : ∀ h, 0 ≤ ∏ i, a h i := fun h => Finset.prod_nonneg fun i _ => ha h i
  have hv0 : ∀ (h : H) (z : Fin 4), 0 ≤ ∏ i ∈ univ.erase z, a h i := fun h z =>
    Finset.prod_nonneg fun i _ => ha h i
  have hLnn : ∀ z, 0 ≤ slopeL a z := fun z =>
    Finset.sum_nonneg fun h _ => mul_nonneg (ha h z) (hw0 h)
  have hLz : ∀ z, slopeL a z ≤ 93 := fun z =>
    le_trans (Finset.single_le_sum (fun z _ => hLnn z) (mem_univ z))
      (sum_slopeL_le a hs0 hs2 hδ0 hδ1 hM hC)
  have hVz0 : ∀ z, 0 ≤ ∑ h, (∏ i ∈ univ.erase z, a h i) * (a h z - s) ^ 2 := fun z =>
    Finset.sum_nonneg fun h _ => mul_nonneg (hv0 h z) (sq_nonneg _)
  have hVle := sum_sum_weight_mul_sq_le a hs0 hs2 hδ0 hδ1 hM hC
  have hVz : ∀ z, ∑ h, (∏ i ∈ univ.erase z, a h i) * (a h z - s) ^ 2 ≤ 61 * δ := fun z =>
    le_trans (Finset.single_le_sum
      (f := fun z => ∑ h, (∏ i ∈ univ.erase z, a h i) * (a h z - s) ^ 2)
      (fun z _ => hVz0 z) (mem_univ z)) hVle
  -- the terminal sums of `w_h |a_z - s|`
  have hTz : ∀ z, ∑ h, (∏ i, a h i) * |a h z - s| ≤ 76 * √δ := fun z =>
    sum_prod_mul_abs_sub_le a ha hδ0 z (hLz z) (hVz z)
  have hTsum : ∑ z, ∑ h, (∏ i, a h i) * |a h z - s| ≤ 4 * (76 * √δ) := by
    rw [Fin.sum_univ_four]
    linarith only [hTz 0, hTz 1, hTz 2, hTz 3]
  have hGb : ∑ h ∈ univ.filter (fun h : H => ∀ z, |a h z - s| < s / 2), |s ^ 4 - ∏ i, a h i| ≤
      16416 * (√δ / s) :=
    ((sum_good_abs_sub_le a ha hs0).trans (mul_le_mul_of_nonneg_left hTsum
      (div_nonneg (by norm_num) hs0.le))).trans_eq (by ring)
  have hBb : ∑ h ∈ univ.filter (fun h : H => ¬ ∀ z, |a h z - s| < s / 2), ∏ i, a h i ≤
      366 * (δ / s) :=
    ((sum_bad_prod_le a ha hs0).trans (mul_le_mul_of_nonneg_left hVle
      (div_nonneg (by norm_num) hs0.le))).trans_eq (by ring)
  -- the count
  have hsplit := Finset.sum_filter_add_sum_filter_not univ
    (fun h : H => ∀ z, |a h z - s| < s / 2) (fun h => ∏ i, a h i)
  have hkM : ((univ.filter fun h : H => ∀ z, |a h z - s| < s / 2).card : ℝ) * s ^ 4 -
      slopeMoment a univ =
      ∑ h ∈ univ.filter (fun h : H => ∀ z, |a h z - s| < s / 2), (s ^ 4 - ∏ i, a h i) -
        ∑ h ∈ univ.filter (fun h : H => ¬ ∀ z, |a h z - s| < s / 2), ∏ i, a h i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    unfold slopeMoment
    linarith only [hsplit]
  have hBnn : 0 ≤ ∑ h ∈ univ.filter (fun h : H => ¬ ∀ z, |a h z - s| < s / 2), ∏ i, a h i :=
    Finset.sum_nonneg fun h _ => hw0 h
  have hkM' : |((univ.filter fun h : H => ∀ z, |a h z - s| < s / 2).card : ℝ) * s ^ 4 -
      slopeMoment a univ| ≤
      ∑ h ∈ univ.filter (fun h : H => ∀ z, |a h z - s| < s / 2), |s ^ 4 - ∏ i, a h i| +
        ∑ h ∈ univ.filter (fun h : H => ¬ ∀ z, |a h z - s| < s / 2), ∏ i, a h i := by
    rw [hkM]
    refine (abs_sub_le _ 0 _).trans ?_
    rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hBnn]
    exact add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
  -- the final bounds, with `q = √δ / s`
  have hδr : δ ≤ √δ := Real.le_sqrt_self_iff.2 hδ1
  have hq0 : 0 ≤ √δ / s := div_nonneg (Real.sqrt_nonneg _) hs0.le
  have hδq : δ / s ≤ √δ / s := div_le_div_of_nonneg_right hδr hs0.le
  have hδs : δ ≤ 2 * (√δ / s) := by
    rw [← mul_div_assoc, le_div_iff₀ hs0]
    calc δ * s ≤ δ * 2 := mul_le_mul_of_nonneg_left hs2 hδ0
      _ ≤ 2 * √δ := by linarith only [hδr]
  have hfin := abs_sub_le (((univ.filter fun h : H => ∀ z, |a h z - s| < s / 2).card : ℝ) *
    s ^ 4) (slopeMoment a univ) (s ^ 3)
  rw [mul_div_assoc]
  linarith only [hfin, hkM', abs_moment_univ_le a hM, hGb, hBb, hδq, hδs, hq0]

/-- **Counting** (source §2): if the moments of the slopes are within `δ ≤ 1` of `s ^ (|B| - 1)`
and the coefficient of the covariance within `δ` of `8 s ^ 3 (1 - s)`, then some natural number `k`
satisfies `|k s ^ 4 - s ^ 3| ≤ 20000 √δ / s`. -/
theorem exists_nat_abs_mul_pow_sub_le (a : H → Fin 4 → ℝ) (ha : ∀ h i, 0 ≤ a h i) {s δ : ℝ}
    (hs0 : 0 < s) (hs2 : s ≤ 2) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hM : ∀ B : Finset (Fin 4), 2 ≤ B.card → |slopeMoment a B - s ^ (B.card - 1)| ≤ δ)
    (hC : |registerCoeff a - 8 * s ^ 3 * (1 - s)| ≤ δ) :
    ∃ k : ℕ, |k * s ^ 4 - s ^ 3| ≤ 20000 * √δ / s :=
  ⟨_, abs_card_mul_pow_sub_le a ha hs0 hs2 hδ0 hδ1 hM hC⟩

end Counting

end Percolation
