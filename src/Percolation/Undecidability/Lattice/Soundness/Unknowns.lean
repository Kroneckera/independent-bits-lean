/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.Soundness.Extrapolation

/-!
# From the grid of the reader to the labels of the unknowns

Outline: `GUIDE.md` §10.13.

Consider an accepted reader, and let `U` be the invertible integer matrix of the frequent steps of
its grid (`Reader.Accepts.exists_frequentSteps`). At the labels `V_j` of the unknowns the readings
are close to `R_i(O) + (A U⁻¹ (V_j - O))_i`, where `A` is the matrix of the increments of the
readings (`Reader.Accepts.abs_ratio_var_sub_le`).

The labels need not form the standard grid, and `U` need not have determinant `± 1`; it is only
known that `U` is invertible with bounded entries.
-/

@[expose] public section

open Finset MvPolynomial

namespace Percolation.Lattice.Reader

/-! ### Two numerical estimates -/

private theorem fit_numeric {Z ν c : ℝ} {s D κ w ρ b e₁ e₂ n d : ℕ} (hZ : 4 ≤ Z) (hν : 0 ≤ ν)
    (he : b + 4 + e₁ ≤ e₂) (hc : c ≤ Z ^ (b + κ + 1 + d)) :
    s * (Z ^ (κ + 1)) ^ (D + 1) *
          (Z ^ w * (Z ^ (ρ + e₂) * ν) + (1 + Z ^ (b + ρ)) * (Z ^ e₁ * ν)) +
        (1 + c) * (Z ^ (2 * n) * (Z ^ b * ν)) ≤
      Z ^ (s + (κ + 1) * (D + 1) + w + ρ + e₂ + 2 * n + 2 * b + κ + d + 4) * ν := by
  have hZ2 : 2 ≤ Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hsucc : ∀ k : ℕ, 1 + Z ^ k ≤ Z ^ (k + 1) := fun k => by
    simpa [add_comm] using pow_add_pow_le_pow hZ2 k 0
  -- the two summands in the parentheses are at most `X`
  set X := Z ^ (w + ρ + e₂) * ν with hX
  have h1 : (1 + Z ^ (b + ρ)) * (Z ^ e₁ * ν) ≤ X := by
    calc _ ≤ Z ^ (b + ρ + 1) * (Z ^ e₁ * ν) := by
          gcongr
          exact hsucc _
      _ = Z ^ (b + ρ + 1 + e₁) * ν := by ring
      _ ≤ X := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hZ1 (by lia)) hν
  have h2 : Z ^ w * (Z ^ (ρ + e₂) * ν) = X := by ring
  rw [h2]
  calc _ ≤ Z ^ s * (Z ^ (κ + 1)) ^ (D + 1) * (Z * X) +
        Z ^ (b + κ + 1 + d + 1) * (Z ^ (2 * n) * (Z ^ b * ν)) := by
        gcongr
        · linarith [natCast_add_one_le_pow hZ2 s]
        · linarith [mul_le_mul_of_nonneg_right hZ2 (show 0 ≤ X by positivity)]
        · exact (add_le_add_right hc 1).trans (hsucc _)
    _ = (Z ^ (s + (κ + 1) * (D + 1) + w + ρ + e₂ + 1) + Z ^ (2 * n + 2 * b + κ + d + 2)) * ν := by
        rw [hX]
        ring
    _ ≤ Z ^ (s + (κ + 1) * (D + 1) + w + ρ + e₂ + 1 + (2 * n + 2 * b + κ + d + 2) + 1) * ν := by
        gcongr
        exact pow_add_pow_le_pow hZ2 _ _
    _ = _ := by ring

/-- A quotient `N / D` is close to `b + s` if `N` and `D` are close to numbers `P` and `Q` with
`P ≈ (b + s) Q`. -/
private theorem abs_div_sub_le_of_numeric {N D P Q b s W X Y F : ℝ} (hD : 0 < D) (hW : D⁻¹ ≤ W)
    (hN : |N - P| ≤ X) (hQ : |D - Q| ≤ X) (hP : |P - (b + s) * Q| ≤ Y)
    (hF : Y + (1 + |b + s|) * X ≤ F) : |N / D - b - s| ≤ W * F := by
  have h1 : |N - (b + s) * D| ≤ F := by
    have h2 : |(b + s) * (Q - D)| ≤ |b + s| * X := by
      rw [abs_mul, abs_sub_comm Q]
      exact mul_le_mul_of_nonneg_left hQ (abs_nonneg _)
    calc |N - (b + s) * D| = |(N - P) + (P - (b + s) * Q) + (b + s) * (Q - D)| := by ring_nf
      _ ≤ |N - P| + |P - (b + s) * Q| + |(b + s) * (Q - D)| := abs_add_three _ _ _
      _ ≤ F := by linarith
  have h3 : N / D - b - s = D⁻¹ * (N - (b + s) * D) := by
    field_simp
    ring
  rw [h3, abs_mul, abs_of_pos (inv_pos.2 hD)]
  exact mul_le_mul hW h1 (abs_nonneg _) ((inv_pos.2 hD).le.trans hW)

/-! ### The labels of the unknowns -/

variable {d : ℕ} {σ : Type*} {p : unitInterval} {a : Reader d σ} {w : ℝ} {L r H : ℕ} {Z : ℝ}
  [NeZero d]

/-- The distances to the labels of the unknowns. -/
theorem Accepts.supNorm_var_le (hd : 2 ≤ d) (hl : 0 < invCorrLength d p) {m l M : ℕ}
    (h : a.Accepts p w m l M H) (hS : 0 < a.time p) (j : σ) :
    (supNorm (a.var j - a.origin) : ℝ) ≤ subcriticalScale d p * a.time p := by
  refine (supNorm_sub_le_mul_logDist a.origin (a.var j) hl).trans
    (mul_le_mul_of_nonneg_left ((h.logDist_var_lt j).le.trans ?_) (subcriticalScale_pos d p).le)
  exact mul_le_of_le_one_left hS.le (rangeRate_le_one hd)

/-- The coordinates of a label of an unknown in the basis of the columns of `U`. -/
theorem ScaleBounds.abs_inv_mulVec_le (hs : ScaleBounds p a L r H Z)
    {U : Matrix (Fin d) (Fin d) ℤ} (hUL : ∀ i j, |U i j| ≤ L) (hU : U.det ≠ 0) {y : Site d}
    (hy : (supNorm y : ℝ) ≤ subcriticalScale d p * a.time p) (k : Fin d) :
    |(U.map (Int.cast : ℤ → ℝ))⁻¹.mulVec (fun k => (y k : ℝ)) k| ≤ Z ^ (rowConst d L + 1) := by
  have hBS := mul_nonneg (subcriticalScale_pos d p).le hs.time_pos.le
  have hZ0 := hs.pos.le
  have h1 := Matrix.abs_inv_mulVec_le (K := ℝ) hUL hU (y := fun k => (y k : ℝ))
    (B := subcriticalScale d p * a.time p) (fun k => by
      refine le_trans ?_ hy
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast natAbs_le_supNorm y k) k
  have h2 := natCast_add_one_le_pow hs.two_le (rowConst d L)
  rw [Fintype.card_fin] at h1
  rw [rowConst] at h2 ⊢
  push_cast at h2
  refine h1.trans ?_
  rw [pow_succ]
  exact mul_le_mul (by linarith) (by linarith [hs.range_le]) hBS (by positivity)

/-- The size of an affine function with the increments of the readings as slopes. -/
private theorem ScaleBounds.abs_affine_le (hs : ScaleBounds p a L r H Z) (hp : 0 < p) {i : Fin d}
    (hi : supNorm (a.probe' i - a.probe i) ≤ L) {v : Fin d → ℝ} {Λ : ℝ} (hv : ∑ k, |v k| ≤ Λ) :
    |a.ratio p i a.origin + ∑ k, a.slope p i k * v k| ≤ Z ^ (d * L) * (1 + Λ) := by
  have hZ0 := hs.pos.le
  calc |a.ratio p i a.origin + ∑ k, a.slope p i k * v k|
      ≤ |a.ratio p i a.origin| + ∑ k, |a.slope p i k * v k| :=
        (abs_add_le _ _).trans (add_le_add_right (abs_sum_le_sum_abs _ _) _)
    _ ≤ Z ^ (d * L) + ∑ k, Z ^ (d * L) * |v k| := by
        refine add_le_add (hs.abs_ratio_origin_le hp hi) (sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hs.abs_slope_le hp hi k) (abs_nonneg _)
    _ = Z ^ (d * L) * (1 + ∑ k, |v k|) := by rw [← mul_sum, mul_add, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hv 1) (pow_nonneg hZ0 _)

/-- The affine approximation of the interpolation polynomials, in the basis of the frequent
steps. -/
private theorem ScaleBounds.abs_eval_sub_le (hd : 2 ≤ d) (hl : 0 < invCorrLength d p) (hL : 1 ≤ L)
    (hs : ScaleBounds p a L r H Z) {i : Fin d} (hi : supNorm (a.probe' i - a.probe i) ≤ L)
    {t : Fin d → ℝ} (ht : IsSupportingTilt p (a.probe i - a.origin) t)
    {U : Matrix (Fin d) (Fin d) ℤ} (hUL : ∀ i j, |U i j| ≤ L) (hU : U.det ≠ 0)
    (hwalk : ∀ z : Site d, L * oneNorm z ≤ radius d L →
      |a.ratio p i (a.origin + U.mulVec z) - a.ratio p i a.origin - ∑ j, a.slope p i j * z j| ≤
        Z ^ (radius d L + stepExp d L) * Real.exp (-(fitRate d * a.time p)))
    {y : Fin d → ℝ}
    (hy : ∀ k, |(U.map (Int.cast : ℤ → ℝ))⁻¹.mulVec y k| ≤ Z ^ (rowConst d L + 1)) :
    |eval y (tensorInterpolate (order d)
          (tiltedRatio p t (a.probe i - a.origin) (a.probe' i - a.probe i))) -
        (a.ratio p i a.origin + ∑ k, a.slope p i k * (U.map (Int.cast : ℤ → ℝ))⁻¹.mulVec y k) *
          eval y (tensorInterpolate (order d) (tiltedRatio p t (a.probe i - a.origin) 0))| ≤
      samplingConst d (fitDegree d + 1) (fitDegree d + 1) *
        (Z ^ (rowConst d L + 1)) ^ (fitDegree d + 1) *
        (Z ^ boundExp d L *
            (Z ^ (radius d L + stepExp d L) * Real.exp (-(fitRate d * a.time p))) +
          (1 + Z ^ (d * L + radius d L)) *
            (Z ^ interpExp d L * Real.exp (-(fitRate d * a.time p)))) := by
  have hp := pos_of_invCorrLength_pos hl
  have hZ1 := hs.one_le
  refine (hs.nearQuotient hd hl ht hi).abs_eval_sub_le (NeZero.pos d) hU (fun z hz => ?_)
    (one_le_pow₀ hZ1) hy
  have h1 : oneNorm z ≤ d * (fitDegree d + 1) :=
    (oneNorm_le_mul_supNorm z).trans (Nat.mul_le_mul_left d (supNorm_le_iff.2 fun k => by
      have := mem_Icc.1 (hz k)
      lia))
  have h2 : L * oneNorm z ≤ radius d L :=
    calc L * oneNorm z ≤ L * (d * (fitDegree d + 1)) := Nat.mul_le_mul_left L h1
      _ = d * L * (fitDegree d + 1) := by ring
      _ ≤ radius d L := mul_le_radius (by lia)
  have h3 : oneNorm z ≤ radius d L := (Nat.le_mul_of_pos_left _ hL).trans h2
  refine ⟨(supNorm_mulVec_le hUL z).trans h2, ?_, ?_⟩
  · have h4 := natCast_add_one_le_pow hs.two_le (radius d L)
    refine (hs.abs_affine_le hp hi (v := fun k => (z k : ℝ)) (Λ := radius d L) ?_).trans ?_
    · rw [sum_abs_intCast]
      exact_mod_cast h3
    · rw [pow_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hs.pos.le _)
  · rw [← ratio_origin_add hp a i t]
    exact hwalk z h2

/-- The coordinates of a label of an unknown give an affine function of size at most a power of
`Z`. -/
private theorem ScaleBounds.abs_affine_le_pow (hs : ScaleBounds p a L r H Z) (hp : 0 < p)
    {i : Fin d} (hi : supNorm (a.probe' i - a.probe i) ≤ L) {v : Fin d → ℝ}
    (hv : ∀ k, |v k| ≤ Z ^ (rowConst d L + 1)) :
    |a.ratio p i a.origin + ∑ k, a.slope p i k * v k| ≤
      Z ^ (d * L + rowConst d L + 1 + d) := by
  have hZ0 := hs.pos.le
  have h1 := natCast_add_one_le_pow hs.two_le d
  have h2 : 1 ≤ Z ^ (rowConst d L + 1) := one_le_pow₀ hs.one_le
  calc _ ≤ Z ^ (d * L) * (1 + d * Z ^ (rowConst d L + 1)) :=
        hs.abs_affine_le hp hi ((sum_le_sum fun k _ => hv k).trans_eq (by simp))
    _ ≤ Z ^ (d * L) * (Z ^ (rowConst d L + 1) * (d + 1)) := by
        gcongr
        linarith
    _ ≤ Z ^ (d * L) * (Z ^ (rowConst d L + 1) * Z ^ d) := by gcongr
    _ = _ := by ring

/-- The interpolation error at the labels of the unknowns. -/
private theorem ScaleBounds.abs_tiltedRatio_sub_eval_le_of_le (hd : 2 ≤ d)
    (hl : 0 < invCorrLength d p) (hs : ScaleBounds p a L r H Z) {i : Fin d} {t : Fin d → ℝ}
    (ht : IsSupportingTilt p (a.probe i - a.origin) t) {u : Site d} (hu : supNorm u ≤ L)
    {y : Site d} (hy : (supNorm y : ℝ) ≤ subcriticalScale d p * a.time p) :
    |tiltedRatio p t (a.probe i - a.origin) u y - eval (fun k => (y k : ℝ))
        (tensorInterpolate (order d) (tiltedRatio p t (a.probe i - a.origin) u))| ≤
      Z ^ (2 * (d * order d)) * (Z ^ (d * L) * Real.exp (-(fitRate d * a.time p))) := by
  have hB := (subcriticalScale_pos d p).le
  have hBS := mul_nonneg hB hs.time_pos.le
  have h1 : (supNorm y : ℝ) ≤ ⌊subcriticalScale d p * a.time p⌋₊ := by
    exact_mod_cast Nat.le_floor hy
  refine (hs.abs_tiltedRatio_sub_eval_le hd hl ht hu
    (h1.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))) hy).trans ?_
  have h2 : 1 + 2 * (subcriticalScale d p * a.time p) ≤ Z ^ 2 :=
    calc 1 + 2 * (subcriticalScale d p * a.time p) ≤ 2 * Z := by linarith [hs.range_le]
      _ ≤ Z ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right hs.two_le hs.pos.le
  rw [pow_mul Z 2]
  gcongr
  exact hs.scale_le

/-- The denominator of the readings is not too small at the labels of the unknowns. -/
private theorem Accepts.inv_tiltedRatio_var_le {m l M : ℕ} (h : a.Accepts p w m l M H) (hp : 0 < p)
    {x : Site d} {t : Fin d → ℝ} (ht : IsSupportingTilt p x t) (j : σ) :
    (tiltedRatio p t x 0 (a.var j - a.origin))⁻¹ ≤ Real.exp (2 * rangeRate d * a.time p) := by
  rw [inv_le_comm₀ (tiltedRatio_pos hp t x 0 _) (Real.exp_pos _), ← Real.exp_neg]
  refine le_trans ?_ (twoPoint_sq_le_tiltedRatio hp ht _)
  rw [← exp_neg_logDist 0 _ hp, ← Real.exp_natCast_mul, ← logDist_eq_zero_sub]
  refine Real.exp_le_exp.2 ?_
  push_cast
  linarith [h.logDist_var_lt j]

/-- **Extrapolation to the labels of the unknowns.** The readings at the labels `V_j` are close to
the affine function that the frequent steps determine. -/
theorem Accepts.abs_ratio_var_sub_le (hd : 2 ≤ d) (hl : 0 < invCorrLength d p) (hL : 1 ≤ L)
    {M : ℕ} (h : a.Accepts p w (clockSide d) (gridSide d L) M H) (hsh : a.IsShort (gridSide d L) L)
    (hs : ScaleBounds p a L r H Z) {U : Matrix (Fin d) (Fin d) ℤ} (hUL : ∀ i j, |U i j| ≤ L)
    (hU : U.det ≠ 0)
    (hwalk : ∀ z : Site d, L * oneNorm z ≤ radius d L → ∀ i,
      |a.ratio p i (a.origin + U.mulVec z) - a.ratio p i a.origin - ∑ j, a.slope p i j * z j| ≤
        Z ^ (radius d L + stepExp d L) * Real.exp (-(fitRate d * a.time p))) (j : σ) (i : Fin d) :
    |a.ratio p i (a.var j) - a.ratio p i a.origin - ∑ k, a.slope p i k *
        (U.map (Int.cast : ℤ → ℝ))⁻¹.mulVec (fun k => ((a.var j - a.origin) k : ℝ)) k| ≤
      Real.exp (2 * rangeRate d * a.time p) *
        (Z ^ fitExp d L * Real.exp (-(fitRate d * a.time p))) := by
  have hp := pos_of_invCorrLength_pos hl
  have hi := hsh.probe_le i
  obtain ⟨t, ht⟩ := exists_isSupportingTilt p (a.probe i - a.origin)
  have hyBS := h.supNorm_var_le hd hl hs.time_pos j
  have hV : a.var j = a.origin + (a.var j - a.origin) := (add_sub_cancel _ _).symm
  set y := a.var j - a.origin
  have hVΛ := hs.abs_inv_mulVec_le hUL hU hyBS
  have key := hs.abs_eval_sub_le hd hl hL hi ht hUL hU (fun z hz => hwalk z hz i) hVΛ
  have hc := hs.abs_affine_le_pow hp hi hVΛ
  set V := (U.map (Int.cast : ℤ → ℝ))⁻¹.mulVec fun k => (y k : ℝ)
  have hNerr := hs.abs_tiltedRatio_sub_eval_le_of_le hd hl ht hi hyBS
  have hDerr := hs.abs_tiltedRatio_sub_eval_le_of_le hd hl ht (u := 0) (by simp) hyBS
  have hD := tiltedRatio_pos hp t (a.probe i - a.origin) 0 y
  have hDinv := h.inv_tiltedRatio_var_le hp ht j
  rw [hV, ratio_origin_add hp a i t]
  generalize a.ratio p i a.origin = b at *
  generalize tiltedRatio p t (a.probe i - a.origin) (a.probe' i - a.probe i) y = N at *
  generalize tiltedRatio p t (a.probe i - a.origin) 0 y = D at *
  exact abs_div_sub_le_of_numeric hD hDinv hNerr hDerr key
    (fit_numeric (ρ := radius d L) hs.four_le (Real.exp_pos _).le
      (show d * L + 4 + interpExp d L ≤ stepExp d L by rw [stepExp]; lia) hc)

end Percolation.Lattice.Reader
