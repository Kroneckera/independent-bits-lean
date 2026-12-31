/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import PosetLaws.Tools.Probability.FactorReplacement
public import PosetLaws.Tools.Probability.IsotonicBounds

/-!
# Isotonic calibration of a masked factor

An increasing `[0, 1]`-valued calibration of the factor `F g / h` against the test `F G / h`
(tool on Mathlib and BernoulliCube). Outline: GUIDE.md §10.5.

Setting: `F`, `G` increasing and nonnegative on a full-support Bernoulli cube, `g = E G`,
`h = E[F G] > 0`; `U = F g / h`, `T = F G / h` (so `E T = 1`) and
`V = isoProj p (U - T + 1)`, the least-squares projection onto the increasing functions.

Statements in words (`exists_isCalibrated`): `V` is increasing with values in `[0, 1]`, and for
every increasing `W`, `0 ≤ E[(U - V) W] ≤ E[T W] - E W` (`IsCalibrated`). The two bounds are the
contraction inequality of the projection with `f = U`, `g = T - 1` (`contraction`), since
`E (T - 1) = 0`. For the range, the bounds of the projection tested on lower and upper sets
(`le_isoProj_of_forall_isLowerSet`, `isoProj_le_of_forall_isUpperSet`): on every lower set `L`
the integrand `U + 1 - T` has nonnegative integral (`U ≥ 0`, and `T` is increasing of mean one,
so its covariance with the indicator of a lower set is nonpositive); on every upper set `U'` the
integral of `U - T` is `-cov(F 1_{U'}, G) / h ≤ 0` (Harris).

The inequality is the contraction property of the isotonic projection, GUIDE.md §6.5.
-/

@[expose] public section

namespace PosetLaws.Tools

open Finset BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lower range bound: for `y = U - T + 1` with `U ≥ 0`, `T` increasing and `E T = 1`, the
projection of `y` is nonnegative: on every lower set `L`, `E[T 1_L] ≤ E T · P(L) = P(L)` by
Harris' inequality. -/
theorem isoProj_calibration_nonneg {p : ι → ℝ} (hp : FullSupport p) {y U T : (ι → Bool) → ℝ}
    (hy : ∀ x, y x = U x - T x + 1) (hU0 : ∀ x, 0 ≤ U x) (hT : Monotone T)
    (hET : bernExp p T = 1) (x₀ : ι → Bool) : 0 ≤ isoProj p y x₀ := by
  refine le_isoProj_of_forall_isLowerSet hp (fun L hL => ?_) x₀
  have hcov := bernCov_nonpos hp.isBias hT hL.antitone_indicator_one
  have hU : 0 ≤ bernExp p (fun x => U x * L.indicator 1 x) :=
    bernExp_nonneg hp.isBias fun x => mul_nonneg (hU0 x)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
  have e : bernExp p (fun x => (y x - 0) * L.indicator 1 x) =
      bernExp p (fun x => U x * L.indicator 1 x) - bernExp p (fun x => T x * L.indicator 1 x) +
        bernExp p (L.indicator 1) := by
    rw [← bernExp_sub, ← bernExp_add]
    exact bernExp_congr p fun x => by rw [hy x]; ring
  rw [e, bernExp_mul_eq_bernCov_add p T, hET, one_mul]
  linarith

/-- Upper range bound: for `y = F g / h - F G / h + 1` with `F, G` increasing, `F` nonnegative,
`E G = g` and `h > 0`, the projection of `y` is at most `1`: on every upper set `U`,
`E[(y - 1) 1_U] = -cov(F 1_U, G) / h ≤ 0` by Harris' inequality. -/
theorem isoProj_calibration_le_one {p : ι → ℝ} (hp : FullSupport p) {F G : (ι → Bool) → ℝ}
    (hF : Monotone F) (hG : Monotone G) (hF0 : ∀ x, 0 ≤ F x) {g h : ℝ}
    (hg : bernExp p G = g) (h0 : 0 < h) {y : (ι → Bool) → ℝ}
    (hy : ∀ x, y x = F x * g / h - F x * G x / h + 1) (x₀ : ι → Bool) :
    isoProj p y x₀ ≤ 1 := by
  refine isoProj_le_of_forall_isUpperSet hp (fun U hU => ?_) x₀
  have hFU : Monotone (fun x => F x * U.indicator 1 x) :=
    hF.mul hU.monotone_indicator_one hF0 fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hcov := bernCov_nonneg hp.isBias hFU hG
  have e : bernExp p (fun x => (y x - 1) * U.indicator 1 x) =
      (g * bernExp p (fun x => F x * U.indicator 1 x) -
        bernExp p (fun x => F x * U.indicator 1 x * G x)) / h := by
    rw [← bernExp_const_mul, ← bernExp_sub, ← bernExp_div_const]
    exact bernExp_congr p fun x => by rw [hy x]; ring
  rw [bernCov, hg] at hcov
  rw [e]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le

/-- The calibrated projection has values in `[0, 1]`. -/
theorem isoProj_calibration_mem_Icc {p : ι → ℝ} (hp : FullSupport p) {F G : (ι → Bool) → ℝ}
    (hF : Monotone F) (hG : Monotone G) (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x) {g h : ℝ}
    (hg : bernExp p G = g) (hh : bernExp p (fun x => F x * G x) = h) (h0 : 0 < h) (x : ι → Bool) :
    0 ≤ isoProj p (fun y => F y * g / h - F y * G y / h + 1) x ∧
      isoProj p (fun y => F y * g / h - F y * G y / h + 1) x ≤ 1 := by
  have hg0 : 0 ≤ g := by
    rw [← hg]
    exact bernExp_nonneg hp.isBias hG0
  have hT : Monotone (fun x => F x * G x / h) := (hF.mul hG hF0 hG0).div_const h0.le
  have hET : bernExp p (fun x => F x * G x / h) = 1 := by
    rw [bernExp_div_const, hh, div_self h0.ne']
  exact ⟨isoProj_calibration_nonneg hp (y := fun y => F y * g / h - F y * G y / h + 1)
      (U := fun x => F x * g / h) (T := fun x => F x * G x / h) (fun x => rfl)
      (fun x => div_nonneg (mul_nonneg (hF0 x) hg0) h0.le) hT hET x,
    isoProj_calibration_le_one hp hF hG hF0 hg h0 (fun x => rfl) x⟩

/-- **Isotonic calibration.** The projection `V = isoProj p (U - T + 1)` of `U = F g / h` is an
increasing `[0, 1]`-valued function calibrated against `T = F G / h`. -/
theorem exists_isCalibrated {p : ι → ℝ} (hp : FullSupport p) {F G : (ι → Bool) → ℝ}
    (hF : Monotone F) (hG : Monotone G) (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x) {g h : ℝ}
    (hg : bernExp p G = g) (hh : bernExp p (fun x => F x * G x) = h) (h0 : 0 < h) :
    ∃ V : (ι → Bool) → ℝ, Monotone V ∧ (∀ x, 0 ≤ V x ∧ V x ≤ 1) ∧
      IsCalibrated p (fun x => F x * g / h) (fun x => F x * G x / h) V := by
  have hg0 : 0 ≤ g := by
    rw [← hg]
    exact bernExp_nonneg hp.isBias hG0
  have hU : Monotone (fun x => F x * g / h) := (hF.mul_const hg0).div_const h0.le
  have hT : Monotone (fun x => F x * G x / h) := (hF.mul hG hF0 hG0).div_const h0.le
  have hTm : Monotone (fun x => F x * G x / h - 1) := fun _ _ hab => sub_le_sub_right (hT hab) 1
  have hET : bernExp p (fun x => F x * G x / h) = 1 := by
    rw [bernExp_div_const, hh, div_self h0.ne']
  have hq : isoProj p (fun y => F y * g / h - F y * G y / h + 1) =
      isoProj p (fun x => F x * g / h - (F x * G x / h - 1)) := by
    congr 1
    funext x
    ring
  have eT1 : bernExp p (fun x => F x * G x / h - 1) = 0 := by
    rw [bernExp_sub, hET, bernExp_const, sub_self]
  refine ⟨isoProj p (fun y => F y * g / h - F y * G y / h + 1), monotone_isoProj hp _,
    fun x => isoProj_calibration_mem_Icc hp hF hG hF0 hG0 hg hh h0 x, ?_⟩
  unfold IsCalibrated
  intro W hW hW0
  beta_reduce
  obtain ⟨-, c2, c3⟩ := contraction hp hU hTm hW
  have ecov : bernCov p (fun x => F x * G x / h - 1) W =
      bernExp p (fun x => F x * G x / h * W x) - bernExp p W := by
    have h1 := bernExp_mul_eq_bernCov_add p (fun x => F x * G x / h - 1) W
    rw [eT1, zero_mul, add_zero] at h1
    rw [← h1, ← bernExp_sub]
    exact bernExp_congr p fun x => by ring
  rw [hq]
  rw [eT1, zero_mul, sub_zero] at c2 c3
  rw [ecov] at c3
  exact ⟨by linarith, by linarith⟩

end PosetLaws.Tools
