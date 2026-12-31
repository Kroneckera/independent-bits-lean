/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Interface
public import Percolation.Lattice.Subcritical.Expansion.Surface.Main
public import Percolation.Tools.Analysis.Gaussian.Data

/-!
# Oscillatory data of a tilt surface

Outline: `GUIDE.md` §12.14a. The phase and residue estimates of the surface give the parameters
of the Gaussian expansion, including its admissible transverse radius.
-/

@[expose] public section

open Finset MeasureTheory Metric Set

namespace Percolation.Expansion

open Percolation.Lattice

variable {m : ℕ} {p : unitInterval} {s₀ : Fin m → ℝ}

/-- Package the oscillatory phase, amplitude, and quadratic form of `TiltSurfaceData` as a
`GaussianData` instance. -/
noncomputable def TiltSurfaceData.toGaussianData
    (T : TiltSurfaceData m p s₀) :
    GaussianData m (ofRealVec s₀) ((cutLength (m + 1) p ^ 130)⁻¹)
      ((cutLength (m + 1) p ^ 30)⁻¹) where
  A := T.A
  φ := T.φ
  Q := T.Q
  mA := cutLength (m + 1) p ^ 6
  mφ := cutLength (m + 1) p ^ 43
  cQ := (cutLength (m + 1) p ^ 7)⁻¹
  CQ := cutLength (m + 1) p ^ 25
  cφ := (cutLength (m + 1) p ^ 8)⁻¹
  δ := (cutLength (m + 1) p ^ 52)⁻¹
  aMin := (cutLength (m + 1) p ^ 6)⁻¹
  hr_s := inv_pos.2 (pow_pos (cutLength_pos (m + 1) p) 130)
  hr_θ := inv_pos.2 (pow_pos (cutLength_pos (m + 1) p) 30)
  hMA := one_le_pow₀ (one_lt_cutLength T.rate_pos |>.le)
  hMφ := one_le_pow₀ (one_lt_cutLength T.rate_pos |>.le)
  hcQ := inv_pos.2 (pow_pos (cutLength_pos (m + 1) p) 7)
  hCQ := by
    have hE : (1 : ℝ) ≤ cutLength (m + 1) p := one_lt_cutLength T.rate_pos |>.le
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ hE)).trans (one_le_pow₀ hE)
  hcφ := inv_pos.2 (pow_pos (cutLength_pos (m + 1) p) 8)
  hδ := inv_pos.2 (pow_pos (cutLength_pos (m + 1) p) 52)
  hδr := by
    have hE : (100 : ℝ) ≤ cutLength (m + 1) p := one_hundred_le_cutLength T.rate_pos
    have h1 : 2 * cutLength (m + 1) p ^ 30 < cutLength (m + 1) p ^ 52 := by
      have h30 := pow_pos (cutLength_pos (m + 1) p) 30
      have h2 : (2 : ℝ) < cutLength (m + 1) p ^ 22 :=
        (lt_of_lt_of_le (by norm_num : (2 : ℝ) < 100) hE).trans_le
          (le_self_pow₀ (one_lt_cutLength T.rate_pos).le (by decide))
      calc 2 * cutLength (m + 1) p ^ 30
          < cutLength (m + 1) p ^ 22 * cutLength (m + 1) p ^ 30 := by gcongr
        _ = cutLength (m + 1) p ^ 52 := by rw [← pow_add]
    rw [div_eq_mul_inv, ← mul_inv, mul_comm (cutLength (m + 1) p ^ 30) 2]
    exact inv_strictAnti₀ (by positivity) h1
  ha_min := inv_pos.2 (pow_pos (cutLength_pos (m + 1) p) 6)
  hA_smooth := T.hA_smooth
  hφ_smooth := T.hφ_smooth
  hQ_smooth := T.hQ_smooth
  hQ_smul := T.hQ_smul
  hA_bound := T.hA_bound
  hφ_cubic := T.hφ_cubic
  hQ_re := fun s hs u => T.hQ_re s hs u
  hQ_bound := fun s hs u => T.hQ_bound s hs u
  hreal_A0 := T.hreal_A0
  hreal_Q := T.hreal_Q
  hreal_conj := T.hreal_conj
  hreal_phase := fun sr hsr θ hθ => T.hreal_phase sr hsr θ hθ

/-- The Gaussian amplitude is the residue of the shifted transform. -/
@[simp] theorem TiltSurfaceData.toGaussianData_A (T : TiltSurfaceData m p s₀) :
    T.toGaussianData.A = T.A := rfl

/-- The Gaussian phase is the phase of the tilt surface. -/
@[simp] theorem TiltSurfaceData.toGaussianData_φ (T : TiltSurfaceData m p s₀) :
    T.toGaussianData.φ = T.φ := rfl

/-- The quadratic part is the negative transverse Hessian. -/
@[simp] theorem TiltSurfaceData.toGaussianData_Q (T : TiltSurfaceData m p s₀) :
    T.toGaussianData.Q = T.Q := rfl

/-- The patch exponent absorbs the linear losses in the dimension. -/
theorem le_patchExponent {m k : ℕ} (hk : k ≤ 1000 * m + 8000) : k ≤ patchExponent m := by
  rw [patchExponent]
  have h1 : (m + 2) ^ 3 = m ^ 3 + 6 * m ^ 2 + 12 * m + 8 := by ring
  omega

end Percolation.Expansion
