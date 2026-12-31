/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Probability.IsotonicProjection

/-!
# The nearest decreasing function

For independent bits with biases in `(0, 1)`, `antiProj p y` is the least-squares projection of
`y` onto the decreasing functions, that is, `-isoProj p (-y)` (`antitone_antiProj`,
`bernExp_sq_sub_antiProj_le`). It keeps the mean (`bernExp_antiProj`). The covariance contraction
for the nearest increasing function gives, for increasing `f, g, u` and `d = antiProj p (f - g)`,
`-Cov(g, u) ≤ Cov(d, u) ≤ Cov(f - g, u)` and `Cov(d, u) ≤ 0`
(`neg_bernCov_le_bernCov_antiProj_sub`, `bernCov_antiProj_le`, `bernCov_antiProj_nonpos`).

Source: *Monotone Functions of Independent Bits*, the chapter on the nearest increasing function.
-/

@[expose] public section

namespace PosetLaws.Tools

open BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

/-- The least-squares projection of `y` onto the cone of decreasing functions. -/
noncomputable def antiProj (p : ι → ℝ) (y : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  -isoProj p (fun x => -y x) x

/-- The nearest decreasing function is decreasing. -/
theorem antitone_antiProj (hp : FullSupport p) (y : (ι → Bool) → ℝ) : Antitone (antiProj p y) :=
  (monotone_isoProj hp _).neg

/-- No decreasing function is nearer to `y` in mean square than `antiProj p y`. -/
theorem bernExp_sq_sub_antiProj_le (hp : FullSupport p) (y : (ι → Bool) → ℝ)
    {w : (ι → Bool) → ℝ} (hw : Antitone w) :
    bernExp p (fun x => (y x - antiProj p y x) ^ 2) ≤ bernExp p fun x => (y x - w x) ^ 2 := by
  have h := (isIsoProj_isoProj hp fun x => -y x).2 _ hw.neg
  refine (bernExp_congr p fun x => ?_).trans_le (h.trans_eq (bernExp_congr p fun x => ?_))
  · rw [antiProj]; ring
  · dsimp only [Pi.neg_apply]; ring

/-- The nearest decreasing function keeps the mean. -/
theorem bernExp_antiProj (hp : FullSupport p) (y : (ι → Bool) → ℝ) :
    bernExp p (antiProj p y) = bernExp p y := by
  unfold antiProj
  rw [bernExp_neg, bernExp_isoProj hp, bernExp_neg, neg_neg]

/-- The covariance of the nearest decreasing function. -/
theorem bernCov_antiProj (p : ι → ℝ) (y u : (ι → Bool) → ℝ) :
    bernCov p (antiProj p y) u = -bernCov p (isoProj p fun x => -y x) u :=
  bernCov_neg_left _ _ _

/-- The nearest decreasing function is not positively correlated with an increasing one. -/
theorem bernCov_antiProj_nonpos (hp : FullSupport p) (y : (ι → Bool) → ℝ) {u : (ι → Bool) → ℝ}
    (hu : Monotone u) : bernCov p (antiProj p y) u ≤ 0 := by
  rw [bernCov_antiProj]
  exact neg_nonpos.2 (bernCov_isoProj_nonneg hp _ hu)

/-- Passing to the nearest decreasing function lowers the covariance with an increasing one. -/
theorem bernCov_antiProj_le (hp : FullSupport p) (y : (ι → Bool) → ℝ) {u : (ι → Bool) → ℝ}
    (hu : Monotone u) : bernCov p (antiProj p y) u ≤ bernCov p y u := by
  have h := bernCov_sub_le_bernCov_isoProj hp (fun x => -y x) hu
  rw [bernCov_neg_left] at h
  rw [bernCov_antiProj]
  linarith

/-- **Contraction for the nearest decreasing function**: for increasing `f, g, u`,
`-Cov(g, u) ≤ Cov(antiProj (f - g), u)`. -/
theorem neg_bernCov_le_bernCov_antiProj_sub (hp : FullSupport p) {f g u : (ι → Bool) → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hu : Monotone u) :
    -bernCov p g u ≤ bernCov p (antiProj p fun x => f x - g x) u := by
  rw [bernCov_antiProj]
  simp only [neg_sub]
  exact neg_le_neg (bernCov_isoProj_sub_le hp hg hf hu)

end PosetLaws.Tools
