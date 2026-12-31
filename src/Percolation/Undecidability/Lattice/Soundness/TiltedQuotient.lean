/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Renewal.Smoothness
public import Percolation.Tools.Interpolation.TensorInterpolation
public import Percolation.Undecidability.Lattice.Soundness.FrequentStep
public import Percolation.Undecidability.Lattice.Soundness.Scale

/-!
# The reading of a probe is a quotient of nearly polynomial functions

Outline: `GUIDE.md` §10.13.

Let `t` be a supporting tilt of the decay rate at a site `x`, the position of a probe. For a short
displacement `u` put `G_u(y) = e^{-t ⬝ y} τ(x + u - y) / τ(x)` (`Lattice.tiltedRatio`). The reading
of the probes at `x + v` and `x` is the quotient `G_v(y) / G_0(y)`.

* `twoPoint_sq_le_tiltedRatio`, `tiltedRatio_le_inv_sq`, `tiltedRatio_le_inv_mul`:
  `τ(y)² ≤ G_0(y) ≤ τ(y)⁻²` and `G_v(y) ≤ τ(v)⁻¹ G_0(y)`, by Harris' inequality.
* `abs_fwdDiff_iter_tiltedRatio_le`: the differences of order `k` of `G_u` are small, by the bound
  for the differences of the tilted two-point function.
* `Reader.ScaleBounds.abs_tiltedRatio_sub_eval_le`: for an accepted reader, `G_u` agrees up to
  `(1 + 2 s)^{d k} B^{d L} e^{-J S}` with an interpolation polynomial on the box of radius `s`, for
  all `s` up to the distance of the labels of the unknowns.
* `Reader.ScaleBounds.nearQuotient`: the resulting bounds on the box of radius `Reader.radius d L`.
-/

@[expose] public section

open Finset MvPolynomial
open scoped fwdDiff

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval} {t : Fin d → ℝ} {x : Site d}

/-! ### The tilted two-point function near a distant site -/

/-- The function `G_u(y) = e^{-t ⬝ y} τ(x + u - y) / τ(x)`. -/
noncomputable def tiltedRatio (p : unitInterval) (t : Fin d → ℝ) (x u y : Site d) : ℝ :=
  Real.exp (-∑ j, t j * y j) * twoPoint p 0 (x + u - y) / twoPoint p 0 x

/-- Unfolding of `Lattice.tiltedRatio`. -/
theorem tiltedRatio_def (p : unitInterval) (t : Fin d → ℝ) (x u y : Site d) :
    tiltedRatio p t x u y =
      Real.exp (-∑ j, t j * y j) * twoPoint p 0 (x + u - y) / twoPoint p 0 x :=
  rfl

/-- The functions `G_u` are positive. -/
theorem tiltedRatio_pos (hp : 0 < p) (t : Fin d → ℝ) (x u y : Site d) :
    0 < tiltedRatio p t x u y :=
  div_pos (mul_pos (Real.exp_pos _) (twoPoint_pos hp _ _)) (twoPoint_pos hp _ _)

/-- The quotient of two of the functions `G_u` does not depend on the tilt. -/
theorem tiltedRatio_div (hp : 0 < p) (t : Fin d → ℝ) (x v y : Site d) :
    tiltedRatio p t x v y / tiltedRatio p t x 0 y =
      twoPoint p 0 (x + v - y) / twoPoint p 0 (x - y) := by
  have h1 := (twoPoint_pos hp 0 x).ne'
  have h2 := (twoPoint_pos hp 0 (x - y)).ne'
  rw [tiltedRatio, tiltedRatio, add_zero]
  field_simp

/-- The lower bound `τ(y) ≤ e^{-t ⬝ y}` for a supporting tilt `t`. -/
theorem IsSupportingTilt.twoPoint_le_exp (ht : IsSupportingTilt p x t) (y : Site d) :
    twoPoint p 0 y ≤ Real.exp (-∑ j, t j * y j) :=
  (twoPoint_le_exp_neg_decayRate p y).trans
    (Real.exp_le_exp.2 (neg_le_neg (ht.le_decayRate y)))

/-- The upper bound `e^{-t ⬝ y} ≤ τ(y)⁻¹` for a supporting tilt `t`. -/
theorem IsSupportingTilt.exp_le_inv (hp : 0 < p) (ht : IsSupportingTilt p x t) (y : Site d) :
    Real.exp (-∑ j, t j * y j) ≤ (twoPoint p 0 y)⁻¹ := by
  rw [le_inv_comm₀ (Real.exp_pos _) (twoPoint_pos hp 0 y), ← Real.exp_neg, neg_neg]
  refine (twoPoint_le_exp_neg_decayRate p y).trans (Real.exp_le_exp.2 ?_)
  linarith [(abs_le.1 (ht.abs_sum_le_decayRate y)).1]

/-- The lower bound `τ(y)² ≤ G_0(y)`. -/
theorem twoPoint_sq_le_tiltedRatio (hp : 0 < p) (ht : IsSupportingTilt p x t) (y : Site d) :
    twoPoint p 0 y ^ 2 ≤ tiltedRatio p t x 0 y := by
  have h1 := twoPoint_mul_le p x (-y)
  rw [twoPoint_zero_neg, ← sub_eq_add_neg] at h1
  rw [tiltedRatio, le_div_iff₀ (twoPoint_pos hp 0 x), add_zero, sq, mul_assoc, mul_comm _
    (twoPoint p 0 x)]
  exact mul_le_mul (ht.twoPoint_le_exp y) h1
    (mul_nonneg (twoPoint_nonneg p _ _) (twoPoint_nonneg p _ _)) (Real.exp_pos _).le

/-- The upper bound `G_0(y) ≤ τ(y)⁻²`. -/
theorem tiltedRatio_le_inv_sq (hp : 0 < p) (ht : IsSupportingTilt p x t) (y : Site d) :
    tiltedRatio p t x 0 y ≤ (twoPoint p 0 y ^ 2)⁻¹ := by
  have hy := twoPoint_pos hp 0 y
  have h1 := twoPoint_mul_le p (x - y) y
  rw [sub_add_cancel] at h1
  rw [tiltedRatio, add_zero, div_le_iff₀ (twoPoint_pos hp 0 x)]
  calc Real.exp (-∑ j, t j * y j) * twoPoint p 0 (x - y)
      ≤ (twoPoint p 0 y)⁻¹ * ((twoPoint p 0 y)⁻¹ * twoPoint p 0 x) := by
        refine mul_le_mul (ht.exp_le_inv hp y) ?_ (twoPoint_nonneg p _ _) (inv_pos.2 hy).le
        rwa [← div_eq_inv_mul, le_div_iff₀ hy]
    _ = (twoPoint p 0 y ^ 2)⁻¹ * twoPoint p 0 x := by
        rw [sq, mul_inv, mul_assoc]

/-- The bound `G_v(y) ≤ τ(v)⁻¹ G_0(y)`. -/
theorem tiltedRatio_le_inv_mul (hp : 0 < p) (t : Fin d → ℝ) (x v y : Site d) :
    tiltedRatio p t x v y ≤ (twoPoint p 0 v)⁻¹ * tiltedRatio p t x 0 y := by
  have hv := twoPoint_pos hp 0 v
  have h1 := twoPoint_mul_le p (x + v - y) (-v)
  rw [twoPoint_zero_neg, show x + v - y + -v = x - y by abel] at h1
  rw [tiltedRatio, tiltedRatio, add_zero, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (twoPoint_nonneg p _ _)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rwa [← div_eq_inv_mul, le_div_iff₀ hv]

/-- On a box the two-point function is at least a power of `1 / B`. -/
theorem inv_twoPoint_le_pow (hp : 0 < p) {y : Site d} {n : ℕ} (hy : supNorm y ≤ n) :
    (twoPoint p 0 y)⁻¹ ≤ subcriticalScale d p ^ (d * n) := by
  have hp' : (0 : ℝ) < p := hp
  have hB := two_le_subcriticalScale d p
  have h1 : (p : ℝ)⁻¹ ≤ subcriticalScale d p := by
    rw [← one_div]
    exact one_div_le_subcriticalScale d p
  calc (twoPoint p 0 y)⁻¹ ≤ ((p : ℝ) ^ oneNorm y)⁻¹ :=
        inv_anti₀ (pow_pos hp' _) (pow_oneNorm_le_twoPoint p y)
    _ = (p : ℝ)⁻¹ ^ oneNorm y := (inv_pow _ _).symm
    _ ≤ subcriticalScale d p ^ oneNorm y := by gcongr
    _ ≤ subcriticalScale d p ^ (d * n) := pow_le_pow_right₀ (by linarith)
        ((oneNorm_le_mul_supNorm y).trans (Nat.mul_le_mul_left d hy))

/-- **The differences of `G_u`** are those of the tilted two-point function, up to the factor
`e^{-t ⬝ u} / (e^{ξ(x)} τ(x))`. -/
theorem abs_fwdDiff_iter_tiltedRatio_le {k : ℕ} (hl : 0 < invCorrLength d p) (hx : x ≠ 0)
    (ht : IsSupportingTilt p x t) (i : Fin d) {u y : Site d}
    (hn : Real.exp (subcriticalScale d p ^ smoothExponent d k) ≤ supNorm x)
    (hy : (supNorm (u - y - k • step i) : ℝ) ≤ √(supNorm x)) :
    |Δ_[step i]^[k] (tiltedRatio p t x u) y| ≤ (twoPoint p 0 u)⁻¹ *
      Real.exp (logDist p 0 x - decayRate p x) * (supNorm x : ℝ) ^ (-(k : ℝ) / 5) := by
  have hp := pos_of_invCorrLength_pos hl
  set F : Site d → ℝ := fun z => Real.exp (∑ j, t j * z j) * twoPoint p 0 z
  set c : ℝ := Real.exp (-∑ j, t j * u j) * Real.exp (logDist p 0 x - decayRate p x)
  have hG : tiltedRatio p t x u = c • (F ∘ fun y => x + u - y) := by
    ext z
    have h1 : ∑ j, t j * ((x + u - z) j : ℤ) =
        decayRate p x + ∑ j, t j * u j - ∑ j, t j * z j := by
      rw [← ht.eq_decayRate, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [Pi.sub_apply, Pi.add_apply]
      push_cast
      ring
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, F, c]
    rw [h1, tiltedRatio, ← exp_neg_logDist 0 x hp, div_eq_mul_inv, ← Real.exp_neg, neg_neg,
      ← mul_assoc, ← Real.exp_add, ← Real.exp_add, mul_right_comm, ← Real.exp_add]
    congr 2
    ring
  have hΔ : Δ_[step i]^[k] (tiltedRatio p t x u) y =
      c * ((-1 : ℤ) ^ k • Δ_[step i]^[k] F (x + u - y - k • step i)) := by
    rw [hG, fwdDiff_iter_const_smul, fwdDiff_iter_comp_of_map_add (h' := -step i)
      (fun z => (sub_add_eq_sub_sub _ _ _).trans (sub_eq_add_neg _ _)), Pi.smul_apply,
      Function.comp_apply, fwdDiff_iter_neg_apply, smul_eq_mul]
  have hF : |Δ_[step i]^[k] F (x + u - y - k • step i)| ≤ (supNorm x : ℝ) ^ (-(k : ℝ) / 5) :=
    abs_fwdDiff_iter_tilted_twoPoint_le hl hx ht k i hn
      (by rwa [show x + u - y - k • step i - x = u - y - k • step i by abel])
  have hc : 0 ≤ c := by positivity
  rw [hΔ, abs_mul, abs_of_nonneg hc, zsmul_eq_mul, abs_mul, Int.cast_pow, abs_pow, Int.cast_neg,
    Int.cast_one, abs_neg, abs_one, one_pow, one_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (ht.exp_le_inv hp u) (Real.exp_pos _).le) hF
    (abs_nonneg _) (mul_nonneg (inv_nonneg.2 (twoPoint_nonneg p _ _)) (Real.exp_pos _).le)

namespace Reader

variable {σ : Type*} [NeZero d] {a : Reader d σ} {L r H : ℕ} {Z : ℝ}

/-! ### The readings of an accepted reader -/

omit [NeZero d] in
/-- The reading of a probe in terms of the functions `G_u`. -/
theorem ratio_origin_add (hp : 0 < p) (a : Reader d σ) (i : Fin d) (t : Fin d → ℝ) (y : Site d) :
    a.ratio p i (a.origin + y) =
      tiltedRatio p t (a.probe i - a.origin) (a.probe' i - a.probe i) y /
        tiltedRatio p t (a.probe i - a.origin) 0 y := by
  have h : ∀ V, twoPoint p V (a.origin + y) = twoPoint p 0 (V - a.origin - y) := fun V => by
    rw [twoPoint_comm, twoPoint_eq_zero_sub, sub_sub]
  rw [tiltedRatio_div hp, ratio, h, h, show a.probe i - a.origin + (a.probe' i - a.probe i) - y =
    a.probe' i - a.origin - y by abel]

/-- The radius of the box of the walks is absorbed by the total exponent. -/
theorem radius_add_le_totalExp (d L r : ℕ) [NeZero d] : radius d L + L + 1 ≤ totalExp d L r := by
  have h1 : L ≤ d * L := Nat.le_mul_of_pos_left L (NeZero.pos d)
  rw [totalExp, fitExp, boundExp]
  lia

/-- The constant of the logarithmic correction of the two-point function is smaller than the
constant of the clocks. -/
theorem three_mul_correctionExponent_le (d : ℕ) : 3 * correctionExponent d ≤ 2 * timeConst d := by
  calc 3 * correctionExponent d ≤ 2 * (2 * 2 * (correctionExponent d + 1)) := by lia
    _ ≤ 2 * timeConst d := by
        rw [timeConst]
        gcongr
        exact Nat.le_add_left _ _

omit [NeZero d] in
/-- The rate `J` is at most `12`. -/
theorem fitRate_le (hd : 2 ≤ d) : (fitRate d : ℝ) ≤ 12 := by
  have h : (1 : ℝ) ≤ d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [fitRate]
  push_cast
  exact div_le_self (by norm_num) h

/-- The window: all differences are taken close enough to the probe. -/
private theorem ScaleBounds.window (hs : ScaleBounds p a L r H Z) (i : Fin d) :
    radius d L + L + subcriticalScale d p * a.time p ≤ √(supNorm (a.probe i - a.origin)) := by
  have hZ1 := hs.one_le
  have hBS : 0 ≤ subcriticalScale d p * a.time p :=
    mul_nonneg (subcriticalScale_pos d p).le hs.time_pos.le
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  have hC : (1 : ℝ) ≤ timeConst d := by exact_mod_cast one_le_timeConst d
  have h1 := natCast_add_one_le_pow hs.two_le (radius d L + L)
  push_cast at h1
  calc radius d L + L + subcriticalScale d p * a.time p
      ≤ (radius d L + L + 1) * (1 + subcriticalScale d p * a.time p) := by
        have : 0 ≤ ((radius d L : ℝ) + L) * (subcriticalScale d p * a.time p) := by positivity
        linarith
    _ ≤ Z ^ (radius d L + L) * Z := mul_le_mul h1 hs.range_le (by linarith) (by positivity)
    _ = Z ^ (radius d L + L + 1) := (pow_succ _ _).symm
    _ ≤ Z ^ totalExp d L r := pow_le_pow_right₀ hZ1 (radius_add_le_totalExp d L r)
    _ ≤ Real.exp (a.time p / (4 * timeConst d * d)) := hs.pow_le
    _ ≤ Real.exp (a.time p / (2 * timeConst d) / 2) := by
        rw [div_div]
        exact Real.exp_le_exp.2
          (div_le_div_of_nonneg_left hs.time_pos.le (by positivity) (by
            linarith [le_mul_of_one_le_right (zero_le_one.trans hC) hd1]))
    _ = √(Real.exp (a.time p / (2 * timeConst d))) := Real.exp_half _
    _ ≤ _ := Real.sqrt_le_sqrt (hs.exp_time_le i)

omit [NeZero d] in
/-- The logarithmic correction of the two-point function at a distant site is a power of the
distance. -/
private theorem exp_logDist_sub_decayRate_le (hl : 0 < invCorrLength d p) {x : Site d}
    (hx : subcriticalScale d p ≤ supNorm x) :
    Real.exp (logDist p 0 x - decayRate p x) ≤ (supNorm x : ℝ) ^ (2 * timeConst d) := by
  have hB := two_le_subcriticalScale d p
  have h1 := neg_log_twoPoint_sub_decayRate_le hl x
  set B := subcriticalScale d p
  set n := (supNorm x : ℝ)
  have hn2 : 2 ≤ n := hB.trans hx
  have hn0 : 0 ≤ n := zero_le_two.trans hn2
  have h2 : B * (1 + n) ≤ n ^ 3 := by
    calc B * (1 + n) ≤ n * (n * n) := by
          gcongr
          linarith [mul_le_mul_of_nonneg_right hn2 hn0]
      _ = n ^ 3 := by ring
  calc Real.exp (logDist p 0 x - decayRate p x)
      ≤ Real.exp (correctionExponent d * Real.log (B * (1 + n))) := Real.exp_le_exp.2 h1
    _ = (B * (1 + n)) ^ correctionExponent d := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity), Real.rpow_natCast]
    _ ≤ (n ^ 3) ^ correctionExponent d := by gcongr
    _ = n ^ (3 * correctionExponent d) := (pow_mul _ _ _).symm
    _ ≤ n ^ (2 * timeConst d) :=
        pow_le_pow_right₀ (one_le_two.trans hn2) (three_mul_correctionExponent_le d)

omit [NeZero d] in
/-- The choice of the order of the differences: at a distance `n ≥ e^{S / (2 C₁)}` the decay
`n^{-k / 5}` beats the correction `n^{2 C₁}` by the factor `e^{-J S}`. -/
private theorem pow_mul_rpow_order_le (hd : 2 ≤ d) {n S : ℝ} (hS : 0 ≤ S)
    (hn : Real.exp (S / (2 * timeConst d)) ≤ n) :
    n ^ (2 * timeConst d) * n ^ (-(order d : ℝ) / 5) ≤ Real.exp (-(fitRate d * S)) := by
  have hn0 : 0 < n := (Real.exp_pos _).trans_le hn
  have hC : (0 : ℝ) < timeConst d := Nat.cast_pos.2 (one_le_timeConst d)
  calc n ^ (2 * timeConst d) * n ^ (-(order d : ℝ) / 5) = n ^ (-(24 * timeConst d : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hn0, order]
        congr 1
        push_cast
        ring
    _ ≤ Real.exp (S / (2 * timeConst d)) ^ (-(24 * timeConst d : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hn (neg_nonpos.2 (by positivity))
    _ = Real.exp (-(12 * S)) := by
        rw [← Real.exp_mul]
        congr 1
        field_simp
        ring
    _ ≤ Real.exp (-(fitRate d * S)) := by
        gcongr
        exact fitRate_le hd

/-- The probes are at a distance at least `B` from the origin. -/
private theorem ScaleBounds.subcriticalScale_le (hs : ScaleBounds p a L r H Z) (i : Fin d) :
    subcriticalScale d p ≤ supNorm (a.probe i - a.origin) := by
  refine le_trans ?_ (hs.exp_scale_le i)
  have hA : smoothExponent d (order d) ≠ 0 := by
    rw [smoothExponent]
    positivity
  linarith [le_self_pow₀ (one_le_two.trans (two_le_subcriticalScale d p)) hA,
    Real.add_one_le_exp (subcriticalScale d p ^ smoothExponent d (order d))]

/-- The differences of order `order d` of the functions `G_u` at a probe of an accepted reader. -/
private theorem ScaleBounds.abs_fwdDiff_le (hd : 2 ≤ d) (hl : 0 < invCorrLength d p)
    (hs : ScaleBounds p a L r H Z) {i : Fin d}
    (ht : IsSupportingTilt p (a.probe i - a.origin) t) {u : Site d} (hu : supNorm u ≤ L)
    (j : Fin d) {y : Site d} (hy : (supNorm (u - y - order d • step j) : ℝ) ≤
      radius d L + L + subcriticalScale d p * a.time p) :
    |Δ_[step j]^[order d] (tiltedRatio p t (a.probe i - a.origin) u) y| ≤
      subcriticalScale d p ^ (d * L) * Real.exp (-(fitRate d * a.time p)) := by
  have hB := subcriticalScale_pos d p
  have hBx := hs.subcriticalScale_le i
  have hx : a.probe i - a.origin ≠ 0 := fun h => by
    rw [h, supNorm_zero, Nat.cast_zero] at hBx
    exact hBx.not_gt hB
  refine (abs_fwdDiff_iter_tiltedRatio_le hl hx ht j (hs.exp_scale_le i)
    (hy.trans (hs.window i))).trans ?_
  calc _ ≤ subcriticalScale d p ^ (d * L) *
        (supNorm (a.probe i - a.origin) : ℝ) ^ (2 * timeConst d) *
          (supNorm (a.probe i - a.origin) : ℝ) ^ (-(order d : ℝ) / 5) := by
        gcongr
        · exact inv_twoPoint_le_pow (pos_of_invCorrLength_pos hl) hu
        · exact exp_logDist_sub_decayRate_le hl hBx
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (pow_mul_rpow_order_le hd hs.time_pos.le (hs.exp_time_le i)) (by positivity)

/-- **Interpolation of the functions `G_u`.** At a probe of an accepted reader the function `G_u`,
`‖u‖ ≤ L`, agrees with its interpolation polynomial of degree `order d - 1` in each variable, with
an error that is exponentially small in the time and polynomial in the distance. -/
theorem ScaleBounds.abs_tiltedRatio_sub_eval_le (hd : 2 ≤ d) (hl : 0 < invCorrLength d p)
    (hs : ScaleBounds p a L r H Z) {i : Fin d}
    (ht : IsSupportingTilt p (a.probe i - a.origin) t) {u : Site d} (hu : supNorm u ≤ L)
    {y : Site d} (hy : (supNorm y : ℝ) ≤ radius d L + ⌊subcriticalScale d p * a.time p⌋₊)
    {s : ℝ} (hys : (supNorm y : ℝ) ≤ s) :
    |tiltedRatio p t (a.probe i - a.origin) u y - eval (fun j => (y j : ℝ))
        (tensorInterpolate (order d) (tiltedRatio p t (a.probe i - a.origin) u))| ≤
      (1 + 2 * s) ^ (d * order d) *
        (subcriticalScale d p ^ (d * L) * Real.exp (-(fitRate d * a.time p))) := by
  have hB := subcriticalScale_pos d p
  have hfloor := Nat.floor_le (mul_nonneg hB.le hs.time_pos.le)
  set R := radius d L + ⌊subcriticalScale d p * a.time p⌋₊ with hR
  have hyR : supNorm y ≤ R := by exact_mod_cast hy
  have hmem : ∀ {x : Site d}, x ∈ Set.Icc (fun _ => -(R : ℤ)) (fun _ => (R : ℤ)) ↔
      supNorm x ≤ R := fun {x} => by
    rw [← mem_box, box, Finset.mem_Icc, Set.mem_Icc]
  have hE : 0 ≤ subcriticalScale d p ^ (d * L) * Real.exp (-(fitRate d * a.time p)) := by
    positivity
  have h1 := abs_sub_eval_tensorInterpolate_le (f := tiltedRatio p t (a.probe i - a.origin) u)
    (k := order d) hE (a := fun _ => -(R : ℤ)) (b := fun _ => (R : ℤ)) (fun _ => by simp)
    (fun _ => by
      have : order d ≤ radius d L := Nat.le_add_left _ _
      lia)
    (fun j x hx hxj => hs.abs_fwdDiff_le hd hl ht hu j ?_) (hmem.2 hyR)
  · refine h1.trans (mul_le_mul_of_nonneg_right ?_ hE)
    refine (prod_one_add_two_mul_abs_pow_le (r := s) (fun j => ?_) _).trans_eq ?_
    · refine le_trans ?_ hys
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast natAbs_le_supNorm y j
    · rw [Fintype.card_fin, Nat.mul_comm (order d) d]
  · have h2 : supNorm (x + order d • step j) ≤ R := by
      rw [supNorm_le_iff]
      intro k
      have h3 := supNorm_le_iff.1 (hmem.1 hx) k
      rcases eq_or_ne k j with rfl | hk
      · simp only [Pi.add_apply, Pi.smul_apply, step_self]
        rw [nsmul_one]
        lia
      · simpa [step_of_ne hk] using h3
    have h4 : supNorm (u - x - order d • step j) ≤ L + R := by
      rw [sub_sub]
      exact (supNorm_sub_le _ _).trans (Nat.add_le_add hu h2)
    calc (supNorm (u - x - order d • step j) : ℝ) ≤ (L + R : ℕ) := by exact_mod_cast h4
      _ ≤ _ := by
          rw [hR]
          push_cast
          linarith

/-- The interpolation error on the box of radius `radius d L`. -/
private theorem ScaleBounds.abs_tiltedRatio_sub_eval_le_pow (hd : 2 ≤ d)
    (hl : 0 < invCorrLength d p) (hs : ScaleBounds p a L r H Z) {i : Fin d}
    (ht : IsSupportingTilt p (a.probe i - a.origin) t) {u : Site d} (hu : supNorm u ≤ L)
    {y : Site d} (hy : supNorm y ≤ radius d L) :
    |tiltedRatio p t (a.probe i - a.origin) u y - eval (fun j => (y j : ℝ))
        (tensorInterpolate (order d) (tiltedRatio p t (a.probe i - a.origin) u))| ≤
      Z ^ interpExp d L * Real.exp (-(fitRate d * a.time p)) := by
  have hZ0 := hs.pos
  have hB := (subcriticalScale_pos d p).le
  have hy' : (supNorm y : ℝ) ≤ radius d L := by exact_mod_cast hy
  refine (hs.abs_tiltedRatio_sub_eval_le hd hl ht hu
    (hy'.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) hy').trans ?_
  have h1 := natCast_add_one_le_pow hs.two_le (2 * radius d L)
  push_cast at h1
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc (1 + 2 * (radius d L : ℝ)) ^ (d * order d) * subcriticalScale d p ^ (d * L)
      ≤ (Z ^ (2 * radius d L)) ^ (d * order d) * Z ^ (d * L) := by
        gcongr
        · linarith
        · exact hs.scale_le
    _ = Z ^ interpExp d L := by rw [← pow_mul, ← pow_add, interpExp]

/-- **The reading of a probe as a quotient of nearly polynomial functions** on the box of radius
`radius d L`, with bounds by powers of `Z`. -/
theorem ScaleBounds.nearQuotient (hd : 2 ≤ d) (hl : 0 < invCorrLength d p)
    (hs : ScaleBounds p a L r H Z) {i : Fin d}
    (ht : IsSupportingTilt p (a.probe i - a.origin) t)
    (hL : supNorm (a.probe' i - a.probe i) ≤ L) :
    NearQuotient (tiltedRatio p t (a.probe i - a.origin) (a.probe' i - a.probe i))
      (tiltedRatio p t (a.probe i - a.origin) 0)
      (tensorInterpolate (order d)
        (tiltedRatio p t (a.probe i - a.origin) (a.probe' i - a.probe i)))
      (tensorInterpolate (order d) (tiltedRatio p t (a.probe i - a.origin) 0))
      (fitDegree d) (radius d L) (Z ^ boundExp d L)
      (Z ^ interpExp d L * Real.exp (-(fitRate d * a.time p))) := by
  have hp := pos_of_invCorrLength_pos hl
  have hB := subcriticalScale_pos d p
  have hB1 : 1 ≤ subcriticalScale d p := by linarith [two_le_subcriticalScale d p]
  have hBZ := hs.scale_le
  have hZ1 := hs.one_le
  set x := a.probe i - a.origin
  set v := a.probe' i - a.probe i
  have hinv : ∀ y : Site d, supNorm y ≤ radius d L →
      (twoPoint p 0 y ^ 2)⁻¹ ≤ subcriticalScale d p ^ (2 * d * radius d L) := fun y hy => by
    calc (twoPoint p 0 y ^ 2)⁻¹ = (twoPoint p 0 y)⁻¹ ^ 2 := (inv_pow _ _).symm
      _ ≤ (subcriticalScale d p ^ (d * radius d L)) ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.2 (twoPoint_nonneg p _ _)) (inv_twoPoint_le_pow hp hy) 2
      _ = _ := by rw [← pow_mul]; ring_nf
  have hZbound : ∀ n ≤ boundExp d L, subcriticalScale d p ^ n ≤ Z ^ boundExp d L := fun n hn =>
    (pow_le_pow_right₀ hB1 hn).trans (pow_le_pow_left₀ hB.le hBZ _)
  have hdeg : ∀ f : Site d → ℝ, (tensorInterpolate (order d) f).totalDegree ≤ fitDegree d :=
    fun f => by simpa [fitDegree] using totalDegree_tensorInterpolate_le (order d) f
  refine ⟨hdeg _, hdeg _, fun y _ => tiltedRatio_pos hp t x 0 y, fun y hy => ?_, fun y hy => ?_,
    fun y hy => ?_, fun y hy => hs.abs_tiltedRatio_sub_eval_le_pow hd hl ht hL hy,
    fun y hy => hs.abs_tiltedRatio_sub_eval_le_pow hd hl ht (by simp) hy⟩
  · rw [abs_of_pos (tiltedRatio_pos hp t x _ y)]
    calc _ ≤ (twoPoint p 0 v)⁻¹ * tiltedRatio p t x 0 y := tiltedRatio_le_inv_mul hp t x v y
      _ ≤ subcriticalScale d p ^ (d * L) * subcriticalScale d p ^ (2 * d * radius d L) :=
          mul_le_mul (inv_twoPoint_le_pow hp hL) ((tiltedRatio_le_inv_sq hp ht y).trans (hinv y hy))
            (tiltedRatio_pos hp t x 0 y).le (by positivity)
      _ ≤ _ := by
          rw [← pow_add]
          exact hZbound _ (by rw [boundExp]; lia)
  · exact ((tiltedRatio_le_inv_sq hp ht y).trans (hinv y hy)).trans
      (hZbound _ (by rw [boundExp]; lia))
  · exact ((inv_anti₀ (pow_pos (twoPoint_pos hp 0 y) 2) (twoPoint_sq_le_tiltedRatio hp ht y)).trans
      (hinv y hy)).trans (hZbound _ (by rw [boundExp]; lia))

end Reader

end Percolation.Lattice
