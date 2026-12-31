/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ZeroCovariance
public import PosetLaws.Tools.Probability.IsotonicProjection

/-!
# A bit that only harms is forgotten by the isotonic projection

Statement in words: let `f` be a function of independent bits with biases in `(0, 1)`, and let `i`
be a bit that never raises `f`. Then the nearest increasing function `isoProj p f` does not depend
on the bit `i` (`isoProj_update_of_coordDeriv_nonpos`). Consequence: if `f, g, u` are increasing
and `Cov(f, u) = 0`, then no bit matters both for `isoProj p (f - g)` and for `u`
(`coordDeriv_isoProj_sub_eq_zero_or`), so these two functions are independent
(`bernCov_comp_isoProj_sub_eq_zero`). This is the covariance contraction in the case where its
right side is zero.

Source: *Monotone Functions of Independent Bits*, the chapter on the nearest increasing function.
-/

@[expose] public section

namespace PosetLaws.Tools

open Function BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

/-- **A bit that only harms is forgotten**: if raising the bit `i` never raises `f`, then the
nearest increasing function does not depend on `i`. Proof: the mean of `isoProj p f` over the bit
`i` is increasing and at least as near to `f`. -/
theorem isoProj_update_of_coordDeriv_nonpos (hp : FullSupport p) {f : (ι → Bool) → ℝ} {i : ι}
    (hf : ∀ x, coordDeriv f i x ≤ 0) (x : ι → Bool) (b : Bool) :
    isoProj p f (update x i b) = isoProj p f x := by
  set h := isoProj p f with hh
  have hm : Monotone h := monotone_isoProj hp f
  have hp0 := (hp i).1.le
  have hp1 := (sub_pos.2 (hp i).2).le
  -- the mean of `h` over the bit `i`
  set k : (ι → Bool) → ℝ := fun x =>
    p i * h (update x i true) + (1 - p i) * h (update x i false) with hk
  have hup : ∀ c, Monotone fun x => h (update x i c) := fun c x y hxy =>
    hm (update_le_update_iff.2 ⟨le_rfl, fun j _ => hxy j⟩)
  have hkm : Monotone k := fun x y hxy => add_le_add
    (mul_le_mul_of_nonneg_left (hup true hxy) hp0) (mul_le_mul_of_nonneg_left (hup false hxy) hp1)
  have hku : ∀ y c, k (update y i c) = k y := fun y c => by simp [hk]
  have hle : bernExp p (fun x => (f x - k x) ^ 2) ≤ bernExp p fun x => (f x - h x) ^ 2 := by
    rw [bernExp_split p _ i, bernExp_split p (fun x => (f x - h x) ^ 2) i]
    simp only [hku, ← bernExp_const_mul]
    rw [← bernExp_add, ← bernExp_add]
    refine bernExp_mono hp.isBias fun y => ?_
    have h1 : f (update y i true) - f (update y i false) ≤ 0 := hf y
    have h2 : h (update y i false) ≤ h (update y i true) := hm (update_mono (Bool.false_le true))
    have h3 := mul_nonneg (mul_nonneg hp0 hp1) (mul_nonneg (neg_nonneg.2 h1) (sub_nonneg.2 h2))
    have h4 := mul_nonneg (mul_nonneg hp0 hp1)
      (sq_nonneg (h (update y i true) - h (update y i false)))
    simp only [hk]
    linarith
  have he : h = k := isoProj_eq_of_isIsoProj hp
    ⟨hkm, fun w hw => hle.trans ((isIsoProj_isoProj hp f).2 w hw)⟩
  rw [he, hku]

/-- If `f, g, u` are increasing and `f` and `u` are uncorrelated, then no bit matters both for the
projection of `f - g` and for `u`. -/
theorem coordDeriv_isoProj_sub_eq_zero_or (hp : FullSupport p) {f g u : (ι → Bool) → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hu : Monotone u) (h0 : bernCov p f u = 0) (i : ι) :
    (∀ x, coordDeriv (isoProj p fun x => f x - g x) i x = 0) ∨ ∀ x, coordDeriv u i x = 0 := by
  refine ((bernCov_eq_zero_iff_of_monotone hp hf hu).1 h0 i).imp_left fun h x => ?_
  have hfg : ∀ x, coordDeriv (fun x => f x - g x) i x ≤ 0 := fun x => by
    have h1 := h x
    have h2 := coordDeriv_nonneg hg i x
    rw [coordDeriv_apply] at h1 h2 ⊢
    linarith
  rw [coordDeriv_apply, isoProj_update_of_coordDeriv_nonpos hp hfg,
    isoProj_update_of_coordDeriv_nonpos hp hfg, sub_self]

/-- **Independence after the repair**: if `f, g, u` are increasing and `f` and `u` are
uncorrelated, then the projection of `f - g` and `u` are independent: every function of the one is
uncorrelated with every function of the other. -/
theorem bernCov_comp_isoProj_sub_eq_zero (hp : FullSupport p) {f g u : (ι → Bool) → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hu : Monotone u) (h0 : bernCov p f u = 0)
    (φ ψ : ℝ → ℝ) :
    bernCov p (fun x => φ (isoProj p (fun x => f x - g x) x)) (fun x => ψ (u x)) = 0 := by
  refine bernCov_eq_zero_of_forall_coordDeriv p fun i =>
    (coordDeriv_isoProj_sub_eq_zero_or hp hf hg hu h0 i).imp (fun h x => ?_) fun h x => ?_ <;>
  · have h' := h x
    rw [coordDeriv_apply, sub_eq_zero] at h' ⊢
    rw [h']

end PosetLaws.Tools
