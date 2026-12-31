/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Percolation.Lattice.Subcritical.Expansion.Scales

/-!
# Local patches and symmetric lattice kernels

Outline: `GUIDE.md` §12.14a. A local patch is centered at a transverse slope. A kernel
expansion supplies compatible coordinate charts with uniform bounds on the derivatives and
transverse curvature. The gap at the origin is separate from the maximum off the origin.
-/

@[expose] public section

open Finset Metric

namespace Percolation.Lattice

variable {d : ℕ}

/-- A symmetric subcritical lattice kernel `K : Site d → ℝ` with an all-direction
Ornstein–Zernike expansion of order `O(scale / n ^ 2)`, a `C^3` strictly curved invariant decay
norm `norm`, `C^2` even amplitude functions `b₀, b₁`, and a positive unit-step gap. -/
structure KernelExpansion (d : ℕ) (K : Site d → ℝ) where
  /-- The inverse correlation norm `ξ` on `ℝ^d`. -/
  norm : Seminorm ℝ (Fin d → ℝ)
  /-- The leading log-amplitude `b₀ i` on the cone of axis `i` (independent of coordinate `i`). -/
  b₀ : Fin d → (Fin d → ℝ) → ℝ
  /-- The subleading `1 / n` amplitude `b₁ i` on the cone of axis `i` (independent of `i`). -/
  b₁ : Fin d → (Fin d → ℝ) → ℝ
  /-- The quantitative scale `E ≥ 1` controlling thresholds, derivatives, curvature, and errors. -/
  scale : ℝ
  /-- Positive lower bound for the gap between `K(±eᵢ)` and all other values of `K`. -/
  unitGap : ℝ
  /-- Exponential decay prefactor in `K x ≤ decayConst * exp (-norm x)`. -/
  decayConst : ℝ
  /-- The scale is at least `1`. -/
  one_le_scale : 1 ≤ scale
  /-- The unit-step gap is positive. -/
  unitGap_pos : 0 < unitGap
  /-- The exponential decay prefactor is positive. -/
  decayConst_pos : 0 < decayConst
  /-- The kernel is strictly positive everywhere. -/
  pos : ∀ x : Site d, 0 < K x
  /-- The kernel takes values at most `1`. -/
  le_one : ∀ x : Site d, K x ≤ 1
  /-- The kernel is invariant under signed coordinate permutations. -/
  signedPerm : ∀ (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (x : Site d),
    K (Lattice.signedPerm σ ε x) = K x
  /-- The origin lies above the nearest-neighbour value by at least the gap. -/
  unit_lt_origin : ∀ i : Fin d, K (step i) + unitGap ≤ K 0
  /-- Nonzero non-unit sites are strictly below the unit-step value by at least `unitGap`. -/
  unit_max : ∀ (i : Fin d) (x : Site d), x ≠ 0 → (∀ j : Fin d, x ≠ step j ∧ x ≠ -step j) →
    K x + unitGap ≤ K (step i)
  /-- The norm is invariant under signed coordinate permutations. -/
  norm_signedPerm : ∀ (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (v : Fin d → ℝ),
    norm (fun i => ((ε i : ℤ) : ℝ) * v (σ.symm i)) = norm v
  /-- The norm is strictly positive on every coordinate axis. -/
  norm_single_pos : ∀ i : Fin d, 0 < norm (Pi.single i 1)
  /-- Pointwise exponential decay bound in terms of the norm. -/
  le_exp_neg_norm : ∀ x : Site d, K x ≤ decayConst * Real.exp (-norm (fun i => (x i : ℝ)))
  /-- The norm is `C^3` away from the origin. -/
  norm_contDiffOn : ContDiffOn ℝ 3 norm {v : Fin d → ℝ | v ≠ 0}
  /-- Explicit bounds `≤ scale` for derivatives of `norm` through order `3` on `1/4 ≤ ‖v‖ ≤ 4`. -/
  norm_iteratedFDeriv_le : ∀ (v : Fin d → ℝ), 1 / 4 ≤ ‖v‖ → ‖v‖ ≤ 4 →
    ∀ k ≤ 3, ‖iteratedFDeriv ℝ k norm v‖ ≤ scale
  /-- Strict transverse curvature: on `1/4 ≤ ‖v‖ ≤ 4`, the Hessian on `v^⊥` is at least
  `scale⁻¹` times the Euclidean quadratic form. -/
  norm_hessian_transverse : ∀ (v : Fin d → ℝ), 1 / 4 ≤ ‖v‖ → ‖v‖ ≤ 4 → ∀ h : Fin d → ℝ,
    ∑ j, v j * h j = 0 →
      scale⁻¹ * ∑ j, h j ^ 2 ≤ iteratedFDeriv ℝ 2 norm v ![h, h]
  /-- `b₀ i` does not depend on coordinate `i`. -/
  b₀_update : ∀ (i : Fin d) (u : Fin d → ℝ) (c : ℝ), b₀ i (Function.update u i c) = b₀ i u
  /-- `b₁ i` does not depend on coordinate `i`. -/
  b₁_update : ∀ (i : Fin d) (u : Fin d → ℝ) (c : ℝ), b₁ i (Function.update u i c) = b₁ i u
  /-- `b₀ i` is even in every coordinate. -/
  b₀_even : ∀ (i j : Fin d) (u : Fin d → ℝ), b₀ i (Function.update u j (-u j)) = b₀ i u
  /-- `b₁ i` is even in every coordinate. -/
  b₁_even : ∀ (i j : Fin d) (u : Fin d → ℝ), b₁ i (Function.update u j (-u j)) = b₁ i u
  /-- `b₀` transforms covariantly under coordinate permutations. -/
  b₀_perm : ∀ (σ : Equiv.Perm (Fin d)) (i : Fin d) (u : Fin d → ℝ),
    b₀ (σ i) (fun j => u (σ.symm j)) = b₀ i u
  /-- `b₁` transforms covariantly under coordinate permutations. -/
  b₁_perm : ∀ (σ : Equiv.Perm (Fin d)) (i : Fin d) (u : Fin d → ℝ),
    b₁ (σ i) (fun j => u (σ.symm j)) = b₁ i u
  /-- `b₀ i` is `C^2` on an open cube containing `[-2, 2]^d`. -/
  b₀_contDiffOn : ∀ i : Fin d, ContDiffOn ℝ 2 (b₀ i) {u : Fin d → ℝ | ‖u‖ < 5 / 2}
  /-- `b₁ i` is `C^2` on an open cube containing `[-2, 2]^d`. -/
  b₁_contDiffOn : ∀ i : Fin d, ContDiffOn ℝ 2 (b₁ i) {u : Fin d → ℝ | ‖u‖ < 5 / 2}
  /-- Derivatives of `b₀ i` through order `2` on `‖u‖ ≤ 2` are bounded by `scale`. -/
  b₀_iteratedFDeriv_le : ∀ (i : Fin d) (u : Fin d → ℝ), ‖u‖ ≤ 2 →
    ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (b₀ i) u‖ ≤ scale
  /-- Derivatives of `b₁ i` through order `2` on `‖u‖ ≤ 2` are bounded by `scale`. -/
  b₁_iteratedFDeriv_le : ∀ (i : Fin d) (u : Fin d → ℝ), ‖u‖ ≤ 2 →
    ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (b₁ i) u‖ ≤ scale
  /-- All-direction Ornstein–Zernike logarithmic expansion on the cone of axis `i`. -/
  log_expansion : ∀ (i : Fin d) (n : ℕ), scale ≤ (n : ℝ) →
    ∀ y : Site d, y i = 0 → supNorm y ≤ 2 * n →
      |Real.log (K (n • step i + y)) + norm (fun j => ((n • step i + y) j : ℝ)) +
        ((d - 1 : ℝ) / 2) * Real.log n -
        b₀ i (fun j => (y j : ℝ) / n) - b₁ i (fun j => (y j : ℝ) / n) / n| ≤
        scale / (n : ℝ) ^ 2

namespace KernelExpansion

variable {K : Site d → ℝ} (E : KernelExpansion d K)

/-- The quantitative scale is positive. -/
theorem scale_pos : 0 < E.scale :=
  zero_lt_one.trans_le E.one_le_scale

/-- The gap separates unit steps from every site other than a signed unit step. -/
theorem unitGap_le (i : Fin d) (x : Site d) (hx : ∀ j, x ≠ step j ∧ x ≠ -step j) :
    E.unitGap ≤ |K x - K (step i)| := by
  by_cases h : x = 0
  · subst x
    exact (le_sub_iff_add_le'.mpr (E.unit_lt_origin i)).trans (le_abs_self _)
  · rw [abs_sub_comm]
    exact (le_sub_iff_add_le'.mpr (E.unit_max i x h hx)).trans (le_abs_self _)

/-- The scale can be enlarged without changing the norm or amplitudes. -/
def monoScale {E' : ℝ} (hE : E.scale ≤ E') : KernelExpansion d K where
  __ := E
  scale := E'
  one_le_scale := E.one_le_scale.trans hE
  norm_iteratedFDeriv_le v hv1 hv2 k hk := (E.norm_iteratedFDeriv_le v hv1 hv2 k hk).trans hE
  norm_hessian_transverse v hv1 hv2 h hvh := by
    have hinv : E'⁻¹ ≤ E.scale⁻¹ := inv_anti₀ E.scale_pos hE
    exact (mul_le_mul_of_nonneg_right hinv (sum_nonneg fun _ _ => sq_nonneg _)).trans
      (E.norm_hessian_transverse v hv1 hv2 h hvh)
  b₀_iteratedFDeriv_le i u hu k hk := (E.b₀_iteratedFDeriv_le i u hu k hk).trans hE
  b₁_iteratedFDeriv_le i u hu k hk := (E.b₁_iteratedFDeriv_le i u hu k hk).trans hE
  log_expansion i n hn y hy hyn :=
    (E.log_expansion i n (hE.trans hn) y hy hyn).trans
      (div_le_div_of_nonneg_right hE (sq_nonneg _))

/-- Enlarging the scale leaves the seminorm unchanged. -/
@[simp] theorem monoScale_norm {A : ℝ} (h : E.scale ≤ A) : (E.monoScale h).norm = E.norm := rfl

/-- The new scale is the chosen upper bound. -/
@[simp] theorem monoScale_scale {A : ℝ} (h : E.scale ≤ A) : (E.monoScale h).scale = A := rfl

/-- Enlarging the scale leaves the decay prefactor unchanged. -/
@[simp] theorem monoScale_decayConst {A : ℝ} (h : E.scale ≤ A) :
    (E.monoScale h).decayConst = E.decayConst := rfl

end KernelExpansion

end Percolation.Lattice

namespace Percolation.Expansion

open Percolation.Lattice

/-- Local analytic expansion patch centered at a transverse slope `s₀ : Fin m → ℝ`. -/
structure LocalPatch (m : ℕ) (p : unitInterval) (s₀ : Fin m → ℝ) where
  /-- Open ball radius around `s₀`. -/
  r : ℝ
  /-- Local supporting tilt `s' ↦ (R(β(s')), β(s'))`. -/
  tLoc : (Fin m → ℝ) → (Fin (m + 1) → ℝ)
  /-- Local leading log-amplitude `b₀`. -/
  b₀Loc : (Fin m → ℝ) → ℝ
  /-- Local subleading `1 / n` amplitude `b₁`. -/
  b₁Loc : (Fin m → ℝ) → ℝ
  hr : 0 < r
  tLoc_smooth : ContDiffOn ℝ ⊤ tLoc (ball s₀ r)
  b₀Loc_smooth : ContDiffOn ℝ 2 b₀Loc (ball s₀ r)
  b₁Loc_smooth : ContDiffOn ℝ 2 b₁Loc (ball s₀ r)
  /-- Local rate `Ξ(s') = tLoc s' · (1, s')` has gradient `Fin.tail (tLoc s')`. -/
  fderiv_rate : ∀ s' ∈ ball s₀ r, ∀ h : Fin m → ℝ,
    fderiv ℝ (fun u : Fin m → ℝ =>
        ∑ i : Fin (m + 1), tLoc u i * (Fin.cons (1 : ℝ) u : Fin (m + 1) → ℝ) i) s' h =
      ∑ j : Fin m, tLoc s' j.succ * h j
  /-- Derivatives of the local rate through order `3` are bounded by `patchScale m p`. -/
  rate_iteratedFDeriv_le : ∀ s' ∈ ball s₀ r, ∀ k ≤ 3,
    ‖iteratedFDeriv ℝ k (fun u : Fin m → ℝ =>
        ∑ i : Fin (m + 1), tLoc u i * (Fin.cons (1 : ℝ) u : Fin (m + 1) → ℝ) i) s'‖ ≤
      patchScale m p
  /-- Strict convexity of the local rate: `D²Ξ(s')[h, h] ≥ (patchScale m p)⁻¹ |h|₂²`. -/
  rate_hessian_ge : ∀ s' ∈ ball s₀ r, ∀ h : Fin m → ℝ,
    (patchScale m p)⁻¹ * ∑ j : Fin m, h j ^ 2 ≤
      iteratedFDeriv ℝ 2 (fun u : Fin m → ℝ =>
        ∑ i : Fin (m + 1), tLoc u i * (Fin.cons (1 : ℝ) u : Fin (m + 1) → ℝ) i) s' ![h, h]
  /-- Derivatives of `b₀Loc` through order `2` are bounded by `patchScale m p`. -/
  b₀Loc_iteratedFDeriv_le : ∀ s' ∈ ball s₀ r, ∀ k ≤ 2,
    ‖iteratedFDeriv ℝ k b₀Loc s'‖ ≤ patchScale m p
  /-- Derivatives of `b₁Loc` through order `2` are bounded by `patchScale m p`. -/
  b₁Loc_iteratedFDeriv_le : ∀ s' ∈ ball s₀ r, ∀ k ≤ 2,
    ‖iteratedFDeriv ℝ k b₁Loc s'‖ ≤ patchScale m p
  /-- Local quantitative `O(patchScale m p / n ^ 2)` expansion for lattice sites with slope in
  `ball s₀ r`. -/
  log_expansion : ∀ (n : ℕ), patchScale m p ≤ (n : ℝ) →
    ∀ k : Fin m → ℤ, (fun j => (k j : ℝ) / n) ∈ ball s₀ r →
      |Real.log (twoPoint p 0 (Fin.cons (n : ℤ) k)) +
        ∑ i : Fin (m + 1), tLoc (fun j => (k j : ℝ) / n) i *
          (((Fin.cons (n : ℤ) k : Site (m + 1)) i : ℤ) : ℝ) +
        ((m : ℝ) / 2) * Real.log n -
        b₀Loc (fun j => (k j : ℝ) / n) - b₁Loc (fun j => (k j : ℝ) / n) / n| ≤
        patchScale m p / (n : ℝ) ^ 2

end Percolation.Expansion
