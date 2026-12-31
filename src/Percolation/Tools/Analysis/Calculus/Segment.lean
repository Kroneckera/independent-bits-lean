/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Taylor and difference bounds along segments

Outline: `GUIDE.md` §12.14a.

Let `f` be a map between real normed spaces.

* `ContDiffAt.hasDerivAt_iteratedFDeriv_add_smul`: the derivative of `r ↦ D^k f (x + r • h) m`; the
  cases `k = 1, 2` are stated for `fderiv` and for the Hessian.
* `Convex.norm_iteratedFDeriv_sub_le`: on a convex set, `D^k f` is Lipschitz with the bound of
  `D^(k + 1) f`.
* `norm_sub_sum_iteratedFDeriv_le`: Taylor's formula with the remainder `M * ‖h‖ ^ n / n!`, with the
  cases of first and second order `norm_sub_sub_fderiv_le` and `norm_sub_sub_fderiv_sub_hessian_le`.
* `Convex.norm_mixedDiff_le`, `Convex.norm_mixedDiff_sub_hessian_le`: the mixed second difference
  `f (x + a + b) - f (x + a) - f (x + b) + f x` is bounded by the second derivative. It differs
  from `D²f x ![a, b]` by at most `M * (‖a‖ + ‖b‖) * ‖a‖ * ‖b‖`, where `M` bounds `D³f`.
-/

@[expose] public section

open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {s : Set E} {x y h : E} {M : ℝ}

/-! ### Derivatives along a line -/

/-- The derivative of a differentiable map along a line. -/
theorem DifferentiableAt.hasDerivAt_add_smul {t : ℝ} (hf : DifferentiableAt ℝ f (x + t • h)) :
    HasDerivAt (fun r : ℝ => f (x + r • h)) (fderiv ℝ f (x + t • h) h) t :=
  hf.hasFDerivAt.comp_hasDerivAt t
    (by simpa using ((hasDerivAt_id t).smul_const h).const_add x)

/-- The derivative of `D^k f` along a line, at fixed arguments, is `D^(k + 1) f` with the direction
of the line as its first argument. -/
theorem ContDiffAt.hasDerivAt_iteratedFDeriv_add_smul {k : ℕ} {t : ℝ}
    (hf : ContDiffAt ℝ (k + 1) f (x + t • h)) (m : Fin k → E) :
    HasDerivAt (fun r : ℝ => iteratedFDeriv ℝ k f (x + r • h) m)
      (iteratedFDeriv ℝ (k + 1) f (x + t • h) (Fin.cons h m)) t := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (x + t • h) :=
    hf.differentiableAt_iteratedFDeriv (by exact_mod_cast k.lt_succ_self)
  have h1 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) F m).hasFDerivAt.comp_hasDerivAt
    t hd.hasDerivAt_add_smul
  rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
  exact h1

/-- The derivative of `r ↦ Df (x + r • h) w` is the Hessian at `![h, w]`. -/
theorem ContDiffAt.hasDerivAt_fderiv_add_smul {t : ℝ} (hf : ContDiffAt ℝ 2 f (x + t • h)) (w : E) :
    HasDerivAt (fun r : ℝ => fderiv ℝ f (x + r • h) w)
      (iteratedFDeriv ℝ 2 f (x + t • h) ![h, w]) t := by
  have h1 := ContDiffAt.hasDerivAt_iteratedFDeriv_add_smul (k := 1) hf ![w]
  simp only [iteratedFDeriv_one_apply] at h1
  exact h1

/-- The derivative of `r ↦ D²f (x + r • h) ![u, w]` is the third derivative at `![h, u, w]`. -/
theorem ContDiffAt.hasDerivAt_hessian_add_smul {t : ℝ} (hf : ContDiffAt ℝ 3 f (x + t • h))
    (u w : E) :
    HasDerivAt (fun r : ℝ => iteratedFDeriv ℝ 2 f (x + r • h) ![u, w])
      (iteratedFDeriv ℝ 3 f (x + t • h) ![h, u, w]) t :=
  ContDiffAt.hasDerivAt_iteratedFDeriv_add_smul (k := 2) hf ![u, w]

/-! ### Values of the first three derivatives -/

/-- A bound for the first iterated derivative bounds the values of the derivative. -/
theorem norm_fderiv_apply_le_of_norm_iteratedFDeriv_le (hM : ‖iteratedFDeriv ℝ 1 f x‖ ≤ M) (a : E) :
    ‖fderiv ℝ f x a‖ ≤ M * ‖a‖ :=
  (fderiv ℝ f x).le_of_opNorm_le (norm_iteratedFDeriv_one (𝕜 := ℝ) (f := f) ▸ hM) a

/-- A bound for the second derivative bounds its values. -/
theorem norm_iteratedFDeriv_two_apply_le (hM : ‖iteratedFDeriv ℝ 2 f x‖ ≤ M) (a b : E) :
    ‖iteratedFDeriv ℝ 2 f x ![a, b]‖ ≤ M * ‖a‖ * ‖b‖ := by
  simpa [Fin.prod_univ_two, mul_assoc] using
    (iteratedFDeriv ℝ 2 f x).le_of_opNorm_le hM ![a, b]

/-- A bound for the third derivative bounds its values. -/
theorem norm_iteratedFDeriv_three_apply_le (hM : ‖iteratedFDeriv ℝ 3 f x‖ ≤ M) (a b c : E) :
    ‖iteratedFDeriv ℝ 3 f x ![a, b, c]‖ ≤ M * ‖a‖ * ‖b‖ * ‖c‖ := by
  simpa [Fin.prod_univ_three, mul_assoc] using
    (iteratedFDeriv ℝ 3 f x).le_of_opNorm_le hM ![a, b, c]

/-! ### Lipschitz bounds on convex sets -/

/-- On a convex set, `D^k f` is Lipschitz with the bound of `D^(k + 1) f`. -/
theorem Convex.norm_iteratedFDeriv_sub_le {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] [NormedSpace 𝕜 E] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {f : E → G} (hs : Convex ℝ s) {k : ℕ}
    (hf : ∀ z ∈ s, ContDiffAt 𝕜 (k + 1) f z) (hM : ∀ z ∈ s, ‖iteratedFDeriv 𝕜 (k + 1) f z‖ ≤ M)
    (hx : x ∈ s) (hy : y ∈ s) :
    ‖iteratedFDeriv 𝕜 k f y - iteratedFDeriv 𝕜 k f x‖ ≤ M * ‖y - x‖ :=
  hs.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hf z hz).differentiableAt_iteratedFDeriv (by exact_mod_cast k.lt_succ_self))
    (fun z hz => norm_fderiv_iteratedFDeriv.trans_le (hM z hz)) hx hy

/-- On a convex set, a map is Lipschitz with the bound of its derivative. -/
theorem Convex.norm_sub_le_of_norm_iteratedFDeriv_one_le (hs : Convex ℝ s)
    (hf : ∀ z ∈ s, ContDiffAt ℝ 1 f z) (hM : ∀ z ∈ s, ‖iteratedFDeriv ℝ 1 f z‖ ≤ M)
    (hx : x ∈ s) (hy : y ∈ s) : ‖f y - f x‖ ≤ M * ‖y - x‖ :=
  hs.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (hf z hz).differentiableAt one_ne_zero)
    (fun z hz => norm_iteratedFDeriv_one (𝕜 := ℝ) (f := f) ▸ hM z hz) hx hy

/-- The norm of a difference of derivatives is that of the first iterated derivatives. -/
theorem norm_fderiv_sub_fderiv (x y : E) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f y - iteratedFDeriv ℝ 1 f x‖ := by
  have h1 : ∀ z, iteratedFDeriv ℝ 1 f z =
      (continuousMultilinearCurryFin1 ℝ E F).symm (fderiv ℝ f z) := fun z => by
    ext m
    simp [iteratedFDeriv_one_apply]
  rw [h1, h1, ← map_sub, LinearIsometryEquiv.norm_map]

/-- On a convex set, the derivative is Lipschitz with the bound of the second derivative. -/
theorem Convex.norm_fderiv_sub_le (hs : Convex ℝ s) (hf : ∀ z ∈ s, ContDiffAt ℝ 2 f z)
    (hM : ∀ z ∈ s, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M) (hx : x ∈ s) (hy : y ∈ s) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖y - x‖ :=
  (norm_fderiv_sub_fderiv x y).trans_le
    (hs.norm_iteratedFDeriv_sub_le (k := 1) hf hM hx hy)

/-! ### Taylor's formula with a bound for the remainder -/

/-- Taylor's formula along a segment: if `D^(n + 1) f` is bounded by `M` on the segment from `x` to
`x + h`, then the remainder of order `n` is at most `M * ‖h‖ ^ (n + 1) / (n + 1)!`. -/
theorem norm_sub_sum_iteratedFDeriv_le [CompleteSpace F] {n : ℕ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (n + 1) f (x + t • h))
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (n + 1) f (x + t • h)‖ ≤ M) :
    ‖f (x + h) -
        ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f x fun _ => h‖ ≤
      M * ‖h‖ ^ (n + 1) / (n + 1).factorial := by
  have hint : ∫ t in (0 : ℝ)..1, (1 - t) ^ n * (M * ‖h‖ ^ (n + 1)) =
      (n + 1 : ℝ)⁻¹ * (M * ‖h‖ ^ (n + 1)) := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ n) 1, sub_self, sub_zero,
      integral_pow]
    simp
  have hle :
      ‖∫ t in (0 : ℝ)..1, (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (x + t • h) fun _ => h‖ ≤
        ∫ t in (0 : ℝ)..1, (1 - t) ^ n * (M * ‖h‖ ^ (n + 1)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have ht0 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    rw [norm_smul, norm_pow, Real.norm_of_nonneg ht0]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht0 n)
    simpa using (iteratedFDeriv ℝ (n + 1) f (x + t • h)).le_of_opNorm_le (hM t ⟨ht.1.le, ht.2⟩)
      fun _ => h
  rw [map_add_eq_sum_add_integral_iteratedFDeriv hf, add_sub_cancel_left, norm_smul, norm_inv,
    Real.norm_natCast]
  calc (n.factorial : ℝ)⁻¹ * _ ≤ (n.factorial : ℝ)⁻¹ * ((n + 1 : ℝ)⁻¹ * (M * ‖h‖ ^ (n + 1))) :=
        mul_le_mul_of_nonneg_left (hle.trans_eq hint) (by positivity)
    _ = M * ‖h‖ ^ (n + 1) / (n + 1).factorial := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_eq_mul_inv, mul_inv]
        ring

/-- The first-order Taylor formula along a segment. -/
theorem norm_sub_sub_fderiv_le [CompleteSpace F]
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • h))
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 f (x + t • h)‖ ≤ M) :
    ‖f (x + h) - f x - fderiv ℝ f x h‖ ≤ M / 2 * ‖h‖ ^ 2 := by
  have h1 := norm_sub_sum_iteratedFDeriv_le (n := 1) hf hM
  simpa [Finset.sum_range_succ, sub_sub, iteratedFDeriv_one_apply, div_mul_eq_mul_div] using h1

/-- The second-order Taylor formula along a segment. -/
theorem norm_sub_sub_fderiv_sub_hessian_le [CompleteSpace F]
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 f (x + t • h))
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 f (x + t • h)‖ ≤ M) :
    ‖f (x + h) - f x - fderiv ℝ f x h - (2⁻¹ : ℝ) • iteratedFDeriv ℝ 2 f x ![h, h]‖ ≤
      M / 6 * ‖h‖ ^ 3 := by
  have h1 := norm_sub_sum_iteratedFDeriv_le (n := 2) hf hM
  have h2 : (fun _ : Fin 2 => h) = ![h, h] := by
    ext i
    fin_cases i <;> rfl
  simpa [Finset.sum_range_succ, sub_sub, add_assoc, iteratedFDeriv_one_apply, h2,
    div_mul_eq_mul_div, Nat.factorial] using h1

/-! ### Mixed second differences -/

/-- The mixed difference is the increment of `u ↦ f (u + b) - f u` from `x` to `x + a`; it is
compared with a linear map that approximates the derivative of this function. -/
private theorem Convex.norm_mixedDiff_sub_apply_le (hs : Convex ℝ s)
    (hf : ∀ z ∈ s, DifferentiableAt ℝ f z) {a b : E} (hx : x ∈ s) (ha : x + a ∈ s) (hb : x + b ∈ s)
    (hab : x + a + b ∈ s) (φ : E →L[ℝ] F) {C : ℝ}
    (hC : ∀ u ∈ segment ℝ x (x + a), u ∈ s → u + b ∈ s →
      ‖fderiv ℝ f (u + b) - fderiv ℝ f u - φ‖ ≤ C) :
    ‖f (x + a + b) - f (x + a) - f (x + b) + f x - φ a‖ ≤ C * ‖a‖ := by
  have hseg : ∀ u ∈ segment ℝ x (x + a), u ∈ s ∧ u + b ∈ s := fun u hu => by
    refine ⟨hs.segment_subset hx ha hu, hs.segment_subset hb hab ?_⟩
    rw [add_comm x b, add_comm (x + a) b, add_comm u b]
    exact (mem_segment_translate ℝ b).2 hu
  have hd : ∀ u ∈ segment ℝ x (x + a), HasFDerivWithinAt (fun u => f (u + b) - f u)
      (fderiv ℝ f (u + b) - fderiv ℝ f u) (segment ℝ x (x + a)) u := fun u hu =>
    (((hasFDerivAt_comp_add_right b).2 (hf _ (hseg u hu).2).hasFDerivAt).sub
      (hf _ (hseg u hu).1).hasFDerivAt).hasFDerivWithinAt
  have h1 := (convex_segment x (x + a)).norm_image_sub_le_of_norm_hasFDerivWithin_le' hd
    (fun u hu => hC u hu (hseg u hu).1 (hseg u hu).2)
    (left_mem_segment ℝ x _) (right_mem_segment ℝ x _)
  rw [add_sub_cancel_left] at h1
  refine (congrArg norm ?_).trans_le h1
  abel

/-- The mixed second difference on a convex set is bounded by the second derivative. -/
theorem Convex.norm_mixedDiff_le (hs : Convex ℝ s) (hf : ∀ z ∈ s, ContDiffAt ℝ 2 f z)
    (hM : ∀ z ∈ s, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M) {a b : E} (hx : x ∈ s) (ha : x + a ∈ s)
    (hb : x + b ∈ s) (hab : x + a + b ∈ s) :
    ‖f (x + a + b) - f (x + a) - f (x + b) + f x‖ ≤ M * ‖a‖ * ‖b‖ := by
  have h1 := hs.norm_mixedDiff_sub_apply_le (fun z hz => (hf z hz).differentiableAt two_ne_zero)
    hx ha hb hab 0 (C := M * ‖b‖) fun u _ hu hub => by
      simpa using hs.norm_fderiv_sub_le hf hM hu hub
  simpa [mul_right_comm] using h1

/-- On a convex set, the mixed second difference differs from the second derivative at the base
point by at most `M * (‖a‖ + ‖b‖) * ‖a‖ * ‖b‖`, where `M` bounds the third derivative. -/
theorem Convex.norm_mixedDiff_sub_hessian_le (hs : Convex ℝ s) (hf : ∀ z ∈ s, ContDiffAt ℝ 3 f z)
    (hM : ∀ z ∈ s, ‖iteratedFDeriv ℝ 3 f z‖ ≤ M) {a b : E} (hx : x ∈ s) (ha : x + a ∈ s)
    (hb : x + b ∈ s) (hab : x + a + b ∈ s) :
    ‖f (x + a + b) - f (x + a) - f (x + b) + f x - iteratedFDeriv ℝ 2 f x ![a, b]‖ ≤
      M * (‖a‖ + ‖b‖) * ‖a‖ * ‖b‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  have hf' : ∀ z ∈ s, ContDiffAt ℝ 2 (fderiv ℝ f) z := fun z hz =>
    (hf z hz).fderiv_right (by norm_num)
  have hsymm : iteratedFDeriv ℝ 2 f x ![a, b] = fderiv ℝ (fderiv ℝ f) x b a := by
    rw [iteratedFDeriv_two_apply]
    exact ((hf x hx).of_le (by norm_num)).isSymmSndFDerivAt (n := 2) (by simp) a b
  have h1 := hs.norm_mixedDiff_sub_apply_le (fun z hz => (hf z hz).differentiableAt three_ne_zero)
    hx ha hb hab (fderiv ℝ (fderiv ℝ f) x b) (C := M * (‖a‖ + ‖b‖) * ‖b‖) fun u hu hus hub => by
      have h2 := (convex_segment u (u + b)).norm_image_sub_le_of_norm_fderiv_le'
        (φ := fderiv ℝ (fderiv ℝ f) x) (C := M * (‖a‖ + ‖b‖))
        (fun w hw => (hf' w (hs.segment_subset hus hub hw)).differentiableAt two_ne_zero)
        (fun w hw => (hs.norm_fderiv_sub_le hf' (fun z hz => norm_iteratedFDeriv_fderiv.trans_le
          (hM z hz)) hx (hs.segment_subset hus hub hw)).trans
            (mul_le_mul_of_nonneg_left ?_ hM0))
        (left_mem_segment ℝ u _) (right_mem_segment ℝ u _)
      · simpa using h2
      · have hw1 := norm_sub_le_of_mem_segment hw
        have hu1 := norm_sub_le_of_mem_segment hu
        rw [add_sub_cancel_left] at hw1 hu1
        calc ‖w - x‖ = ‖(u - x) + (w - u)‖ := by congr 1; abel
          _ ≤ ‖a‖ + ‖b‖ := (norm_add_le _ _).trans (add_le_add hu1 hw1)
  rw [hsymm]
  exact h1.trans_eq (by ring)
