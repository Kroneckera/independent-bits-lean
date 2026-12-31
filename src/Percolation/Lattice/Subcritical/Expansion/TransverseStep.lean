/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Percolation.Lattice.Subcritical.Expansion.FirstDifference

/-!
# Unit steps of a lattice kernel

Outline: `GUIDE.md` §12.14a.

Let `K` have a `KernelExpansion` with norm `ξ` and scale `E`, and let `ε = ±1`.

* `KernelExpansion.abs_log_transverse_step_add_le`: for a step in a direction `eₖ` that is not the
  dominant one, `log (K (x + ε eₖ) / K x) = -∂ₖ²ξ(x') * (ε * x k + 1 / 2)` up to
  `5 * E * (1 + |x k|) ^ 2 / ‖x‖ ^ 2`, where `x'` is `x` with the `k`-th coordinate set to zero.
* `KernelExpansion.log_div_add_step_le`: a step that does not decrease `|x k|` decreases `K`, with
  the rate `(1 + |x k|) / (320 * E ^ 3 * ‖x‖)`; hence `KernelExpansion.kernel_add_step_lt`, and the
  lower bounds `KernelExpansion.div_le_abs_log_div` and `KernelExpansion.div_le_abs_div_sub_one` for
  the change in every unit step.
* `KernelExpansion.abs_div_transverse_step_sub_one_add_le`,
  `KernelExpansion.exists_transverse_step_bound`: the relative change in a transverse step near a
  reference site `Y`, with the Hessian at `Y`.
-/

@[expose] public section

open Finset Set

/-! ### The exponential near a point -/

/-- The exponential near a point: if `|H| ≤ a` and `|L - H| ≤ b` with `a + b ≤ 1`, then
`exp L - 1` is `H` up to `(a + b) ^ 2 + b`. -/
theorem Real.abs_exp_sub_one_sub_le {L H a b : ℝ} (hH : |H| ≤ a) (hL : |L - H| ≤ b)
    (hab : a + b ≤ 1) : |Real.exp L - 1 - H| ≤ (a + b) ^ 2 + b := by
  have h1 : |L| ≤ a + b := by
    calc |L| = |H + (L - H)| := by rw [add_sub_cancel]
      _ ≤ a + b := (abs_add_le _ _).trans (add_le_add hH hL)
  calc |Real.exp L - 1 - H| = |(Real.exp L - 1 - L) + (L - H)| := by rw [sub_add_sub_cancel]
    _ ≤ |Real.exp L - 1 - L| + |L - H| := abs_add_le _ _
    _ ≤ (a + b) ^ 2 + b := by
      refine add_le_add ((Real.abs_exp_sub_one_sub_id_le (h1.trans hab)).trans ?_) hL
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg L) h1 2

namespace Percolation.Lattice

variable {d : ℕ}

/-! ### Signed unit steps -/

/-- The absolute value of a coordinate of a site is at most the sup norm. -/
theorem abs_apply_le_supNorm (x : Site d) (i : Fin d) : |(x i : ℝ)| ≤ supNorm x := by
  simpa using norm_le_pi_norm (siteVec x) i

/-- The real embedding of a signed unit step. -/
theorem siteVec_unit_smul_step (ε : ℤˣ) (k : Fin d) :
    siteVec (ε • step k) = ((ε : ℤ) : ℝ) • Pi.single k 1 := by
  ext j
  by_cases hj : j = k
  · subst hj
    simp [siteVec_apply, Units.smul_def]
  · simp [siteVec_apply, Units.smul_def, step_of_ne hj, hj]

/-- A signed unit step has sup norm `1`. -/
theorem supNorm_unit_smul_step (ε : ℤˣ) (k : Fin d) : supNorm (ε • step k) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [supNorm_step]

namespace KernelExpansion

variable {K : Site d → ℝ} (E : KernelExpansion d K)

/-! ### Transverse steps -/

/-- The transverse step in the positive direction, for a site with a positive dominant
coordinate. -/
private theorem abs_log_transverse_step_add_le_of_apply_eq {x : Site d} {i k : Fin d} (hik : i ≠ k)
    (hi : siteVec x i = ‖siteVec x‖) (hx : E.scale ≤ supNorm x) :
    |Real.log (K (x + step k) / K x) +
        iteratedFDeriv ℝ 2 E.norm (Function.update (siteVec x) k 0)
          ![Pi.single k 1, Pi.single k 1] * ((x k : ℝ) + 1 / 2)| ≤
      5 * E.scale * (1 + |(x k : ℝ)|) ^ 2 / supNorm x ^ 2 := by
  have hE := E.one_le_scale
  have hxi : (x i : ℝ) = supNorm x := by rw [← siteVec_apply, hi, norm_siteVec]
  have hn : (1 : ℝ) ≤ supNorm x := hE.trans hx
  have hi' : siteVec (x + step k) i = supNorm x := by
    rw [siteVec_apply, Pi.add_apply, step_of_ne hik, add_zero, hxi]
  have hstep : siteVec (x + step k) = siteVec x + Pi.single k 1 := by
    have h1 := siteVec_unit_smul_step 1 k
    rw [one_smul, Units.val_one, Int.cast_one, one_smul] at h1
    rw [siteVec_add, h1]
  have h1 := E.abs_log_add_norm_sub_chartCorr_le (i := i) (hx.trans_eq hxi.symm)
    (by rw [hxi]; linarith)
  have h2 := E.abs_log_add_norm_sub_chartCorr_le (i := i) (x := x + step k)
    (hx.trans_eq hi'.symm) (by
      have h3 : (supNorm (x + step k) : ℝ) ≤ supNorm x + 1 := by
        exact_mod_cast (supNorm_add_le x (step k)).trans_eq (by rw [supNorm_step])
      rw [← siteVec_apply, hi']
      linarith)
  have h3 := E.abs_norm_add_single_sub_sub_le hik hi (norm_pos_iff.1 (by
    rw [norm_siteVec]
    linarith))
  have h4 := abs_comp_slope_add_single_sub_le hik (E.b₀_contDiffOn i) (E.b₀_iteratedFDeriv_le i)
    (E.b₀_even i k) (v := siteVec x) (by rw [hi, norm_siteVec]; exact hn) hi.ge
  have h5 := abs_comp_slope_add_single_sub_le hik (E.b₁_contDiffOn i) (E.b₁_iteratedFDeriv_le i)
    (E.b₁_even i k) (v := siteVec x) (by rw [hi, norm_siteVec]; exact hn) hi.ge
  rw [← siteVec_apply, hi'] at h2
  rw [hxi] at h1
  have hn2 : (0 : ℝ) < (supNorm x : ℝ) ^ 2 := by positivity
  rw [norm_siteVec, siteVec_apply] at h3
  simp only [E.chartCorr_def, hstep] at h1 h2
  rw [hi, norm_siteVec, siteVec_apply] at h4 h5
  have hi2 : (siteVec x + Pi.single k 1 : Fin d → ℝ) i = supNorm x := by rw [← hstep, hi']
  rw [hi2] at h2 h4 h5
  rw [hi, norm_siteVec] at h1
  rw [Real.log_div (E.pos _).ne' (E.pos _).ne']
  set a : ℝ := |(x k : ℝ)| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  have hsq : 1 + a ≤ (1 + a) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  have hP1 : E.scale / (supNorm x : ℝ) ^ 2 ≤ E.scale * (1 + a) ^ 2 / supNorm x ^ 2 := by
    gcongr
    exact le_mul_of_one_le_right E.scale_pos.le (by linarith)
  have hP2 : E.scale * (1 + a) / (supNorm x : ℝ) ^ 2 ≤
      E.scale * (1 + a) ^ 2 / supNorm x ^ 2 := by
    gcongr
  have h6 : |E.b₁ i (fun j => (siteVec x + Pi.single k 1 : Fin d → ℝ) j / supNorm x) / supNorm x -
      E.b₁ i (fun j => siteVec x j / supNorm x) / supNorm x| ≤
        E.scale * (1 + a) / supNorm x ^ 2 := by
    rw [← sub_div, abs_div, Nat.abs_cast]
    exact (div_le_self (abs_nonneg _) hn).trans h5
  have h7 : 5 * E.scale * (1 + a) ^ 2 / (supNorm x : ℝ) ^ 2 =
      5 * (E.scale * (1 + a) ^ 2 / supNorm x ^ 2) := by ring
  rw [h7]
  rw [abs_le] at h1 h2 h3 h4 h6 ⊢
  constructor
  · linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h6.1, h6.2, hP1, hP2]
  · linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h6.1, h6.2, hP1, hP2]

/-- **Transverse unit steps.** If the `k`-th coordinate of `x` is not the dominant one, then
`log (K (x + ε eₖ) / K x)` is `-∂ₖ²ξ(x') * (ε * x k + 1 / 2)` up to
`5 * E * (1 + |x k|) ^ 2 / ‖x‖ ^ 2`, where `x'` is `x` with the `k`-th coordinate set to zero. -/
theorem abs_log_transverse_step_add_le {x : Site d} {k : Fin d} (ε : ℤˣ)
    (hx : E.scale ≤ supNorm x) (hk : |(x k : ℝ)| < supNorm x) :
    |Real.log (K (x + ε • step k) / K x) +
        iteratedFDeriv ℝ 2 E.norm (Function.update (siteVec x) k 0)
          ![Pi.single k 1, Pi.single k 1] * (((ε : ℤ) : ℝ) * x k + 1 / 2)| ≤
      5 * E.scale * (1 + |(x k : ℝ)|) ^ 2 / supNorm x ^ 2 := by
  obtain ⟨i, hi⟩ := exists_natAbs_eq_supNorm k.pos x
  have hik : i ≠ k := by
    rintro rfl
    rw [← hi, Nat.cast_natAbs, Int.cast_abs] at hk
    exact hk.ne rfl
  set η : Fin d → ℤˣ := fun j => if j = k then ε else if 0 ≤ x j then 1 else -1 with hη
  have hηk : η k = ε := by simp [hη]
  have hεε : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or ε with h | h <;> simp [h]
  have hsup : supNorm (Lattice.signedPerm (Equiv.refl _) η x) = supNorm x :=
    supNorm_signedPerm _ η x
  have hxk : ((Lattice.signedPerm (Equiv.refl _) η x k : ℤ) : ℝ) = ((ε : ℤ) : ℝ) * x k := by
    rw [signedPerm_apply, hηk, Int.cast_mul]
    rfl
  have hxi : siteVec (Lattice.signedPerm (Equiv.refl _) η x) i =
      ‖siteVec (Lattice.signedPerm (Equiv.refl _) η x)‖ := by
    rw [norm_siteVec, hsup, ← hi, siteVec_apply, signedPerm_apply, Nat.cast_natAbs]
    congr 1
    change ((η i : ℤˣ) : ℤ) * x i = |x i|
    by_cases h0 : 0 ≤ x i
    · simp [hη, hik, h0, abs_of_nonneg h0]
    · simp [hη, hik, h0, abs_of_neg (not_le.1 h0)]
  have h1 := E.abs_log_transverse_step_add_le_of_apply_eq hik hxi (hsup ▸ hx)
  have hsingle : signedPermLIE (Equiv.refl _) η (((ε : ℤ) : ℝ) • Pi.single k 1) =
      Pi.single k 1 := by
    ext j
    rw [signedPermLIE_apply]
    by_cases hj : j = k
    · subst hj
      simp [hηk, hεε]
    · simp [hj]
  have hstep : Lattice.signedPerm (Equiv.refl _) η (x + ε • step k) =
      Lattice.signedPerm (Equiv.refl _) η x + step k := by
    rw [map_add]
    congr 1
    ext j
    rw [signedPerm_apply]
    by_cases hj : j = k
    · subst hj
      rcases Int.units_eq_one_or ε with h | h <;> simp [hηk, h, step_self]
    · simp [step_of_ne hj]
  have hupd : Function.update (siteVec (Lattice.signedPerm (Equiv.refl _) η x)) k 0 =
      signedPermLIE (Equiv.refl _) η (Function.update (siteVec x) k 0) := by
    ext j
    by_cases hj : j = k
    · subst hj
      simp [signedPermLIE_apply]
    · simp [signedPermLIE_apply, hj]
  have hH : iteratedFDeriv ℝ 2 E.norm
        (Function.update (siteVec (Lattice.signedPerm (Equiv.refl _) η x)) k 0)
        ![Pi.single k 1, Pi.single k 1] =
      iteratedFDeriv ℝ 2 E.norm (Function.update (siteVec x) k 0)
        ![Pi.single k 1, Pi.single k 1] := by
    rw [hupd, ← hsingle, E.norm_hessian_signedPermLIE, E.norm_hessian_smul_smul, hεε, one_mul,
      hsingle]
  rwa [← hstep, E.signedPerm, E.signedPerm, hH, hsup, hxk, abs_mul,
    abs_eq_abs.2 (Int.units_eq_one_or ε |>.imp (fun h => by simp [h]) fun h => by simp [h] :
      ((ε : ℤ) : ℝ) = 1 ∨ ((ε : ℤ) : ℝ) = -1), abs_one, one_mul] at h1

/-! ### Monotonicity in the coordinates -/

/-- The threshold for the monotonicity exceeds `12800 * E`. -/
private theorem scale_le_of_step_threshold_le {n : ℝ}
    (hn : 640 * E.scale ^ 3 * (d + 20 * E.scale) ≤ n) : 12800 * E.scale ≤ n := by
  have hE := E.one_le_scale
  calc 12800 * E.scale ≤ 640 * 1 * (0 + 20 * E.scale) := by linarith
    _ ≤ 640 * E.scale ^ 3 * (d + 20 * E.scale) := by
      gcongr
      · exact one_le_pow₀ hE
      · exact Nat.cast_nonneg d
    _ ≤ n := hn

/-- The numerical part of the transverse case of `log_div_add_step_le`. -/
private theorem le_neg_rate_of_transverse {E n a H L : ℝ} (hE : 1 ≤ E) (hn : 0 < n) (ha : 0 ≤ a)
    (h : 1 + a ≤ n / (20 * E ^ 2)) (hH : (E * n)⁻¹ ≤ H)
    (hL : L + H * (a + 1 / 2) ≤ 5 * E * (1 + a) ^ 2 / n ^ 2) :
    L ≤ -((1 + a) / (320 * E ^ 3 * n)) := by
  have hE0 : 0 < E := by linarith
  have h1 : (1 + a) / n ≤ 1 / (20 * E ^ 2) := by
    rw [div_le_div_iff₀ hn (by positivity), one_mul]
    exact (le_div_iff₀ (by positivity)).1 h
  have h2 : 5 * E * (1 + a) ^ 2 / n ^ 2 ≤ (1 + a) / (4 * E * n) := by
    calc 5 * E * (1 + a) ^ 2 / n ^ 2 = 5 * E * ((1 + a) / n) * ((1 + a) / n) := by ring
      _ ≤ 5 * E * ((1 + a) / n) * (1 / (20 * E ^ 2)) := by gcongr
      _ = (1 + a) / (4 * E * n) := by
        field_simp
        ring
  have hH0 : 0 ≤ H := (by positivity : 0 ≤ (E * n)⁻¹).trans hH
  have h3 : (1 + a) / (2 * E * n) ≤ H * (a + 1 / 2) := by
    calc (1 + a) / (2 * E * n) = (E * n)⁻¹ * ((1 + a) / 2) := by
          field_simp
      _ ≤ H * (a + 1 / 2) := by
        gcongr
        linarith
  have h4 : (1 + a) / (320 * E ^ 3 * n) ≤ (1 + a) / (4 * E * n) := by
    have h5 : E ≤ E ^ 3 := le_self_pow₀ hE three_ne_zero
    gcongr
    norm_num
  have h5 : (1 + a) / (2 * E * n) = 2 * ((1 + a) / (4 * E * n)) := by ring
  linarith

/-- The transverse case of `log_div_add_step_le`: the dominant coordinate is not the `k`-th one,
so the Hessian of the norm in the direction `eₖ` is at least `1 / (E * ‖x‖)`. -/
private theorem log_div_add_step_le_of_transverse {x : Site d} {k : Fin d} {ε : ℤˣ}
    (hx : E.scale ≤ supNorm x) (hε : ((ε : ℤ) : ℝ) * x k = |(x k : ℝ)|)
    (hT : 1 + |(x k : ℝ)| ≤ supNorm x / (20 * E.scale ^ 2)) :
    Real.log (K (x + ε • step k) / K x) ≤
      -((1 + |(x k : ℝ)|) / (320 * E.scale ^ 3 * supNorm x)) := by
  have hE := E.one_le_scale
  have hn : (0 : ℝ) < supNorm x := E.scale_pos.trans_le hx
  have hak : |(x k : ℝ)| < supNorm x := by
    have h1 := hT.trans (div_le_self hn.le
      (by linarith [one_le_pow₀ hE (n := 2)] : 1 ≤ 20 * E.scale ^ 2))
    linarith
  obtain ⟨i, hi⟩ := exists_natAbs_eq_supNorm k.pos x
  have hi' : |siteVec x i| = supNorm x := by
    rw [siteVec_apply, ← hi, Nat.cast_natAbs, Int.cast_abs]
  have hik : i ≠ k := by
    rintro rfl
    exact hak.ne hi'
  have hu : ‖Function.update (siteVec x) k 0‖ = supNorm x := by
    refine le_antisymm ((norm_update_zero_le _ k).trans_eq (norm_siteVec x)) ?_
    have h1 := norm_le_pi_norm (Function.update (siteVec x) k 0) i
    rwa [Function.update_of_ne hik, Real.norm_eq_abs, hi'] at h1
  have hH := E.norm_hessian_ge (norm_pos_iff.1 (hu ▸ hn)) (Pi.single k 1)
  have hsum1 : ∑ j, (Pi.single k (1 : ℝ) : Fin d → ℝ) j ^ 2 = 1 := by simp [Pi.single_apply]
  have hsum2 : ∑ j, Function.update (siteVec x) k 0 j * (Pi.single k (1 : ℝ) : Fin d → ℝ) j =
      0 := by
    simp [Pi.single_apply]
  rw [hu, hsum1, hsum2, zero_pow two_ne_zero, zero_div, sub_zero, mul_one] at hH
  have hL := E.abs_log_transverse_step_add_le ε hx hak
  rw [hε] at hL
  exact le_neg_rate_of_transverse hE hn (abs_nonneg _) hT hH ((le_abs_self _).trans hL)

/-- The numerical part of the large case of `log_div_add_step_le`. -/
private theorem le_neg_rate_of_large {E n a D F L : ℝ} (hE : 1 ≤ E) (hD : 0 ≤ D)
    (hn : 640 * E ^ 3 * (D + 20 * E) ≤ n) (han : a ≤ n) (h : n / (20 * E ^ 2) < 1 + a)
    (hF : a / (2 * E * n) ≤ F) (hL : L + F ≤ (4 * E + (D + 10 * E) + E) / n) :
    L ≤ -((1 + a) / (320 * E ^ 3 * n)) := by
  have hE0 : 0 < E := by linarith
  have hE3 : 1 ≤ E ^ 3 := one_le_pow₀ hE
  have hn1 : 40 * E ^ 2 ≤ n := by
    have h1 : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ hE (by norm_num)
    have h2 : E ^ 3 * 1 ≤ E ^ 3 * (D + 20 * E) := by
      gcongr
      linarith
    linarith
  have hn0 : 0 < n := by linarith [one_le_pow₀ hE (n := 2)]
  have hn2 : 1 ≤ n := by linarith [one_le_pow₀ hE (n := 2)]
  have ha : n ≤ 40 * E ^ 2 * a := by
    rw [div_lt_iff₀ (by positivity)] at h
    linarith
  have h1 : 1 / (80 * E ^ 3) ≤ a / (2 * E * n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * (2 * E * n) ≤ 1 * (2 * E * (40 * E ^ 2 * a)) := by gcongr
      _ = a * (80 * E ^ 3) := by ring
  have h2 : (4 * E + (D + 10 * E) + E) / n ≤ 1 / (640 * E ^ 3) := by
    rw [div_le_div_iff₀ hn0 (by positivity)]
    calc (4 * E + (D + 10 * E) + E) * (640 * E ^ 3) ≤ (D + 20 * E) * (640 * E ^ 3) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 1 * n := by linarith
  have h3 : (1 + a) / (320 * E ^ 3 * n) ≤ 1 / (160 * E ^ 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (1 + a) * (160 * E ^ 3) ≤ (2 * n) * (160 * E ^ 3) := by
          gcongr
          linarith
      _ = 1 * (320 * E ^ 3 * n) := by ring
  have h4 : 1 / (80 * E ^ 3) = 8 * (1 / (640 * E ^ 3)) := by ring
  have h5 : 1 / (160 * E ^ 3) = 4 * (1 / (640 * E ^ 3)) := by ring
  have h6 : 0 < 1 / (640 * E ^ 3) := by positivity
  linarith

/-- The large case of `log_div_add_step_le`: the first difference of the logarithm of the kernel
along the step is governed by the derivative of the norm, which is at least `1 / (80 E ^ 3)`. -/
private theorem log_div_add_step_le_of_large (hd : 2 ≤ d) {x : Site d} {k : Fin d} {ε : ℤˣ}
    (hx : 640 * E.scale ^ 3 * (d + 20 * E.scale) ≤ supNorm x)
    (hε : ((ε : ℤ) : ℝ) * x k = |(x k : ℝ)|)
    (hT : supNorm x / (20 * E.scale ^ 2) < 1 + |(x k : ℝ)|) :
    Real.log (K (x + ε • step k) / K x) ≤
      -((1 + |(x k : ℝ)|) / (320 * E.scale ^ 3 * supNorm x)) := by
  have hE := E.one_le_scale
  have hn := E.scale_le_of_step_threshold_le hx
  have h1 := E.abs_log_sub_log_add_fderiv_le (X := ε • step k) (by linarith)
    (by rw [supNorm_unit_smul_step, Nat.cast_one]; linarith)
  simp only [supNorm_unit_smul_step, Nat.cast_one, siteVec_unit_smul_step, one_pow, mul_one] at h1
  rw [← Real.log_div (E.pos _).ne' (E.pos _).ne'] at h1
  refine le_neg_rate_of_large hE (Nat.cast_nonneg d) hx (abs_apply_le_supNorm x k) hT ?_
    ((le_abs_self _).trans h1)
  have hεε : ((ε : ℤ) : ℝ) = 1 ∨ ((ε : ℤ) : ℝ) = -1 := by
    rcases Int.units_eq_one_or ε with h | h <;> simp [h]
  rw [← norm_siteVec, ← hε, map_smul, smul_eq_mul]
  rcases hεε with h | h
  · rw [h, one_mul, one_mul]
    refine E.div_le_fderiv_norm_single hd (v := siteVec x) (k := k) ?_
    rw [siteVec_apply, ← one_mul (x k : ℝ), ← h, hε]
    exact abs_nonneg _
  · have h2 := E.div_le_fderiv_norm_single hd (v := -siteVec x) (k := k) (by
      rw [Pi.neg_apply, siteVec_apply, ← neg_one_mul, ← h, hε]
      exact abs_nonneg _)
    rw [E.fderiv_norm_neg, neg_apply, norm_neg, Pi.neg_apply, siteVec_apply] at h2
    rwa [h, neg_one_mul, neg_one_mul]

/-- **A unit step away from a coordinate hyperplane decreases the kernel.** For `0 ≤ ε * x k` and
`‖x‖ ≥ 640 * E ^ 3 * (d + 20 * E)`,
`log (K (x + ε eₖ) / K x) ≤ -(1 + |x k|) / (320 * E ^ 3 * ‖x‖)`. -/
theorem log_div_add_step_le (hd : 2 ≤ d) {x : Site d} {k : Fin d} {ε : ℤˣ}
    (hx : 640 * E.scale ^ 3 * (d + 20 * E.scale) ≤ supNorm x) (hε : 0 ≤ (ε : ℤ) * x k) :
    Real.log (K (x + ε • step k) / K x) ≤
      -((1 + |(x k : ℝ)|) / (320 * E.scale ^ 3 * supNorm x)) := by
  have h1 : ((ε : ℤ) : ℝ) * x k = |(x k : ℝ)| := by
    rw [← Int.cast_mul, ← abs_of_nonneg hε, Int.cast_abs, Int.cast_mul, abs_mul]
    rcases Int.units_eq_one_or ε with h | h <;> simp [h]
  rcases le_or_gt (1 + |(x k : ℝ)|) (supNorm x / (20 * E.scale ^ 2)) with hT | hT
  · exact E.log_div_add_step_le_of_transverse
      (by linarith [E.scale_le_of_step_threshold_le hx, E.scale_pos]) h1 hT
  · exact E.log_div_add_step_le_of_large hd hx h1 hT

/-- Far from the origin the kernel is strictly decreasing in the absolute value of every
coordinate. -/
theorem kernel_add_step_lt (hd : 2 ≤ d) {x : Site d} {k : Fin d} {ε : ℤˣ}
    (hx : 640 * E.scale ^ 3 * (d + 20 * E.scale) ≤ supNorm x) (hε : 0 ≤ (ε : ℤ) * x k) :
    K (x + ε • step k) < K x := by
  have hE := E.scale_pos
  have hx0 : (0 : ℝ) < supNorm x := lt_of_lt_of_le (by positivity) hx
  have h1 : Real.log (K (x + ε • step k) / K x) < 0 :=
    (E.log_div_add_step_le hd hx hε).trans_lt (neg_lt_zero.2 (by positivity))
  rw [Real.log_div (E.pos _).ne' (E.pos _).ne', sub_neg] at h1
  exact (Real.log_lt_log_iff (E.pos _) (E.pos _)).1 h1

/-- **The logarithmic change of the kernel in a unit step** is at least
`(1 + |x k|) / (960 * E ^ 3 * ‖x‖)` in absolute value, in both directions. -/
theorem div_le_abs_log_div (hd : 2 ≤ d) {x : Site d} (k : Fin d) (ε : ℤˣ)
    (hx : 640 * E.scale ^ 3 * (d + 20 * E.scale) + 1 ≤ supNorm x) :
    (1 + |(x k : ℝ)|) / (960 * E.scale ^ 3 * supNorm x) ≤
      |Real.log (K (x + ε • step k) / K x)| := by
  have hE0 := E.scale_pos
  have hn : 4 ≤ (supNorm x : ℝ) := by
    linarith [E.scale_le_of_step_threshold_le (n := supNorm x) (by linarith), E.one_le_scale]
  have ha0 : 0 ≤ |(x k : ℝ)| := abs_nonneg _
  rcases le_or_gt 0 ((ε : ℤ) * x k) with hε | hε
  · have h1 := E.log_div_add_step_le hd (by linarith) hε
    refine le_trans ?_ ((le_neg.2 h1).trans (neg_le_abs _))
    gcongr
    norm_num
  · -- The step back from `y = x + ε eₖ` to `x` goes away from the hyperplane.
    set y : Site d := x + ε • step k with hy
    have hback : y + (-ε) • step k = x := by
      rw [hy, Units.neg_smul, add_neg_cancel_right]
    have hyk : (-ε : ℤˣ) * y k = |x k| - 1 := by
      have h1 : y k = x k + (ε : ℤ) := by simp [hy, Units.smul_def, step_self]
      rw [h1]
      rcases Int.units_eq_one_or ε with h | h
      · rw [h] at hε ⊢
        rw [abs_of_neg (by simpa using hε)]
        push_cast
        ring
      · rw [h] at hε ⊢
        rw [abs_of_pos (by simpa using hε)]
        push_cast
        ring
    have hxk : 1 ≤ |x k| := Int.one_le_abs fun h => by simp [h] at hε
    have hyabs : 1 + |(y k : ℝ)| = |(x k : ℝ)| := by
      have h1 : |y k| = |x k| - 1 := by
        rw [← abs_of_nonneg (sub_nonneg.2 hxk), ← hyk, abs_mul]
        rcases Int.units_eq_one_or ε with h | h <;> simp [h]
      rw [← Int.cast_abs, ← Int.cast_abs, h1]
      push_cast
      ring
    have hy1 : (supNorm y : ℝ) ≤ supNorm x + 1 := by
      exact_mod_cast (supNorm_add_le x (ε • step k)).trans_eq (by rw [supNorm_unit_smul_step])
    have hy2 : (supNorm x : ℝ) ≤ supNorm y + 1 := by
      have h1 := supNorm_add_le y ((-ε) • step k)
      rw [hback, supNorm_unit_smul_step] at h1
      exact_mod_cast h1
    have h1 := E.log_div_add_step_le hd (x := y) (k := k) (ε := -ε) (by linarith)
      (by rw [hyk]; exact sub_nonneg.2 hxk)
    rw [hback, hyabs, ← inv_div, Real.log_inv, neg_le_neg_iff] at h1
    have hxk' : (1 : ℝ) ≤ |(x k : ℝ)| := by exact_mod_cast hxk
    have hy0 : (0 : ℝ) < supNorm y := by linarith
    refine le_trans ?_ (h1.trans (le_abs_self _))
    calc (1 + |(x k : ℝ)|) / (960 * E.scale ^ 3 * supNorm x)
        ≤ (3 * |(x k : ℝ)|) / (960 * E.scale ^ 3 * supNorm y) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc (1 + |(x k : ℝ)|) * (960 * E.scale ^ 3 * supNorm y)
              ≤ (2 * |(x k : ℝ)|) * (960 * E.scale ^ 3 * (3 / 2 * supNorm x)) := by
                gcongr <;> linarith
            _ = 3 * |(x k : ℝ)| * (960 * E.scale ^ 3 * supNorm x) := by ring
      _ = |(x k : ℝ)| / (320 * E.scale ^ 3 * supNorm y) := by
          field_simp
          norm_num

/-- A lower bound for the logarithm of a positive number bounds its distance to `1`. -/
private theorem mul_le_abs_sub_one_of_le_abs_log {r δ : ℝ} (hr : 0 < r) (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1 / 4) (h : δ ≤ |Real.log r|) : 3 / 4 * δ ≤ |r - 1| := by
  rcases le_abs.1 h with h2 | h2
  · linarith [Real.log_le_sub_one_of_pos hr, le_abs_self (r - 1)]
  · have h3 : r ≤ Real.exp (-δ) := (Real.log_le_iff_le_exp hr).1 (by linarith)
    have h4 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -δ)
      (by rw [abs_neg, abs_of_nonneg h0]; linarith))).2
    have h5 : δ * δ ≤ 1 / 4 * δ := mul_le_mul_of_nonneg_right h1 h0
    linarith [neg_le_abs (r - 1), neg_sq δ, sq δ]

/-- **The relative change of the kernel in a unit step** is at least
`(1 + |x k|) / (1280 * E ^ 3 * ‖x‖)`, in both directions. -/
theorem div_le_abs_div_sub_one (hd : 2 ≤ d) {x : Site d} (k : Fin d) (ε : ℤˣ)
    (hx : 640 * E.scale ^ 3 * (d + 20 * E.scale) + 1 ≤ supNorm x) :
    (1 + |(x k : ℝ)|) / (1280 * E.scale ^ 3 * supNorm x) ≤ |K (x + ε • step k) / K x - 1| := by
  have hE3 : 1 ≤ E.scale ^ 3 := one_le_pow₀ E.one_le_scale
  have hn : 1 ≤ (supNorm x : ℝ) := by
    linarith [E.scale_le_of_step_threshold_le (n := supNorm x) (by linarith), E.one_le_scale]
  have h1 := mul_le_abs_sub_one_of_le_abs_log (div_pos (E.pos _) (E.pos _)) (by positivity)
    (by
      rw [div_le_iff₀ (by positivity)]
      have h2 : 1 * (supNorm x : ℝ) ≤ E.scale ^ 3 * supNorm x := by gcongr
      linarith [abs_apply_le_supNorm x k]) (E.div_le_abs_log_div hd k ε hx)
  refine le_trans (le_of_eq ?_) h1
  field_simp
  norm_num

/-! ### Transverse steps near a reference site -/

/-- The numerical part of `abs_div_transverse_step_sub_one_add_le`, for the logarithm `L` of the
ratio, the Hessians `H'` near `Z` and `H` at `Y`, `N = ‖Y‖`, `M = ‖Z‖` and `s = 1 + |Y k| + ‖V‖`. -/
private theorem abs_exp_sub_one_add_mul_le {E s N M z L H H' b : ℝ} (hE : 1 ≤ E) (hs : 1 ≤ s)
    (hz0 : 0 ≤ z) (hz : 1 + z ≤ s) (hN : s ≤ N / (16 * E)) (hM : 15 / 16 * N ≤ M)
    (hL : |L + H' * b| ≤ 5 * E * (1 + z) ^ 2 / M ^ 2) (hH' : |H' - H| ≤ 4 * E * s / N ^ 2)
    (hH : |H| ≤ E / N) (hb : |b| ≤ s) :
    |Real.exp L - 1 + H * b| ≤ 14 * E ^ 2 * s ^ 2 / N ^ 2 := by
  have hE0 : 0 < E := by linarith
  have hN16 : s * (16 * E) ≤ N := (le_div_iff₀ (by positivity)).1 hN
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN16
  have hq : 16 * (E * (s / N)) ≤ 1 := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_one hN0]
    linarith
  have hM0 : 0 < M := by linarith
  have h1 : (1 + z) / M ≤ 16 / 15 * (s / N) := by
    calc (1 + z) / M ≤ s / (15 / 16 * N) := by gcongr
      _ = 16 / 15 * (s / N) := by
        field_simp
  set q : ℝ := s / N with hq'
  have hq0 : 0 ≤ q := by positivity
  have h2 : |L + H' * b| ≤ 6 * (E * q ^ 2) := by
    calc |L + H' * b| ≤ 5 * E * ((1 + z) / M) ^ 2 := hL.trans_eq (by ring)
      _ ≤ 5 * E * (16 / 15 * q) ^ 2 := by gcongr
      _ = 256 / 45 * (E * q ^ 2) := by ring
      _ ≤ 6 * (E * q ^ 2) := by
        gcongr
        norm_num
  have h3 : |(H' - H) * b| ≤ 4 * (E * q ^ 2) := by
    rw [abs_mul]
    calc |H' - H| * |b| ≤ 4 * E * s / N ^ 2 * s := by gcongr
      _ = 4 * (E * q ^ 2) := by
        rw [hq']
        ring
  have h4 : |-(H * b)| ≤ E * q := by
    rw [abs_neg, abs_mul]
    calc |H| * |b| ≤ E / N * s := by gcongr
      _ = E * q := by
        rw [hq']
        ring
  have h5 : |L - -(H * b)| ≤ 10 * (E * q ^ 2) := by
    calc |L - -(H * b)| = |(L + H' * b) - (H' - H) * b| := by congr 1; ring
      _ ≤ 10 * (E * q ^ 2) := (abs_sub _ _).trans (by linarith)
  have h6 : E * q ^ 2 ≤ (E * q) ^ 2 := by
    calc E * q ^ 2 ≤ E ^ 2 * q ^ 2 := by
          gcongr
          exact le_self_pow₀ hE two_ne_zero
      _ = (E * q) ^ 2 := by ring
  have h7 : 10 * (E * q ^ 2) ≤ E * q := by
    calc 10 * (E * q ^ 2) ≤ 10 * ((E * q) * (E * q)) := by linarith
      _ ≤ 10 * ((E * q) * (1 / 16)) := by
        gcongr
        linarith
      _ ≤ E * q := by linarith [mul_nonneg hE0.le hq0]
  have h8 := Real.abs_exp_sub_one_sub_le h4 h5 (by linarith)
  rw [sub_neg_eq_add] at h8
  calc |Real.exp L - 1 + H * b| ≤ (E * q + 10 * (E * q ^ 2)) ^ 2 + 10 * (E * q ^ 2) := h8
    _ ≤ (E * q + E * q) ^ 2 + 10 * (E * q) ^ 2 := by gcongr
    _ = 14 * E ^ 2 * s ^ 2 / N ^ 2 := by
      rw [hq']
      ring

/-- **The relative change in a transverse step near a reference site.** Let `s = 1 + |Y k| + ‖V‖` be
at most `‖Y‖ / (16 * E)`. Then `K (Y - V + ε eₖ) / K (Y - V) - 1` is
`-∂ₖ²ξ(Y) * (ε * (Y - V) k + 1 / 2)` up to `14 * E ^ 2 * s ^ 2 / ‖Y‖ ^ 2`. -/
theorem abs_div_transverse_step_sub_one_add_le {Y V : Site d} {k : Fin d} (ε : ℤˣ)
    (hs : 1 + |(Y k : ℝ)| + supNorm V ≤ supNorm Y / (16 * E.scale)) :
    |K (Y - V + ε • step k) / K (Y - V) - 1 +
        iteratedFDeriv ℝ 2 E.norm (siteVec Y) ![Pi.single k 1, Pi.single k 1] *
          (((ε : ℤ) : ℝ) * ((Y - V) k : ℤ) + 1 / 2)| ≤
      14 * E.scale ^ 2 * (1 + |(Y k : ℝ)| + supNorm V) ^ 2 / supNorm Y ^ 2 := by
  have hE := E.one_le_scale
  have hV0 : (0 : ℝ) ≤ supNorm V := Nat.cast_nonneg _
  have hYk0 : 0 ≤ |(Y k : ℝ)| := abs_nonneg _
  have hs1 : 1 ≤ 1 + |(Y k : ℝ)| + supNorm V := by linarith
  have h16 : (1 + |(Y k : ℝ)| + supNorm V) * (16 * E.scale) ≤ supNorm Y :=
    (le_div_iff₀ (by linarith)).1 hs
  have h16s : 16 * (1 + |(Y k : ℝ)| + supNorm V) ≤ supNorm Y := by
    linarith [le_mul_of_one_le_right (zero_le_one.trans hs1) hE]
  have h16E : 16 * E.scale ≤ supNorm Y := by
    linarith [le_mul_of_one_le_left (zero_le_one.trans hE) hs1]
  have hM : (supNorm Y : ℝ) ≤ supNorm (Y - V) + supNorm V := by
    have h1 := supNorm_add_le (Y - V) V
    rw [sub_add_cancel] at h1
    exact_mod_cast h1
  have hZk : |(((Y - V) k : ℤ) : ℝ)| ≤ |(Y k : ℝ)| + supNorm V := by
    rw [Pi.sub_apply, Int.cast_sub]
    exact (abs_sub _ _).trans (add_le_add_right (abs_apply_le_supNorm V k) _)
  have hY0 : siteVec Y ≠ 0 := norm_pos_iff.1 (by rw [norm_siteVec]; linarith)
  have hdist : ‖Function.update (siteVec (Y - V)) k 0 - siteVec Y‖ ≤
      1 + |(Y k : ℝ)| + supNorm V := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => ?_
    by_cases hj : j = k
    · subst hj
      simp only [Pi.sub_apply, Function.update_self, zero_sub, norm_neg, siteVec_apply,
        Real.norm_eq_abs]
      linarith
    · simp only [Pi.sub_apply, Function.update_of_ne hj, siteVec_sub, sub_sub_cancel_left,
        norm_neg, siteVec_apply, Real.norm_eq_abs]
      linarith [abs_apply_le_supNorm V j]
  have hH' := E.abs_hessian_sub_le hY0 (w := Function.update (siteVec (Y - V)) k 0)
    (by rw [norm_siteVec]; linarith) (Pi.single k 1) (Pi.single k 1)
  have hH := norm_iteratedFDeriv_two_apply_le (E.norm_hessian_le hY0) (Pi.single k 1)
    (Pi.single k 1)
  rw [Pi.norm_single, norm_one, mul_one, mul_one, norm_siteVec] at hH hH'
  have hεb : |((ε : ℤ) : ℝ) * ((Y - V) k : ℤ) + 1 / 2| ≤ 1 + |(Y k : ℝ)| + supNorm V := by
    have h1 : |((ε : ℤ) : ℝ) * ((Y - V) k : ℤ)| = |(((Y - V) k : ℤ) : ℝ)| := by
      rw [abs_mul]
      rcases Int.units_eq_one_or ε with h | h <;> simp [h]
    refine (abs_add_le _ _).trans ?_
    rw [h1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hmain := abs_exp_sub_one_add_mul_le hE hs1 (abs_nonneg (((Y - V) k : ℤ) : ℝ))
    (by linarith) hs (by linarith)
    (E.abs_log_transverse_step_add_le ε (x := Y - V) (k := k) (by linarith) (by linarith))
    (hH'.trans (by
      rw [div_mul_eq_mul_div]
      gcongr)) hH hεb
  rwa [Real.exp_log (div_pos (E.pos _) (E.pos _))] at hmain

/-- The relative change in a transverse step for `|Y k| ≤ B * ‖Y‖ ^ (1 / 4)` and
`‖V‖ ≤ B * (1 + log ‖Y‖)`, with an error of order `(1 + ‖V‖) ^ 2 / ‖Y‖ ^ (3 / 2)`. -/
theorem exists_transverse_step_bound {B : ℝ} (hB : 1 ≤ B) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ (k : Fin d) (ε : ℤˣ) (Y V : Site d), C ≤ supNorm Y →
      |(Y k : ℝ)| ≤ B * (supNorm Y : ℝ) ^ (1 / 4 : ℝ) →
      (supNorm V : ℝ) ≤ B * (1 + Real.log (supNorm Y)) →
      |K (Y - V + ε • step k) / K (Y - V) - 1 +
          iteratedFDeriv ℝ 2 E.norm (siteVec Y) ![Pi.single k 1, Pi.single k 1] *
            (((ε : ℤ) : ℝ) * ((Y - V) k : ℤ) + 1 / 2)| ≤
        C * (1 + supNorm V) ^ 2 / (supNorm Y : ℝ) ^ (3 / 2 : ℝ) := by
  have hE := E.one_le_scale
  have hBE : 1 ≤ B * E.scale := one_le_mul_of_one_le_of_one_le hB hE
  refine ⟨max ((112 * (B * E.scale)) ^ 4) (56 * (B * E.scale) ^ 2), le_max_of_le_right (by
    nlinarith), fun k ε Y V hY hYk hV => ?_⟩
  set r : ℝ := (supNorm Y : ℝ) ^ (1 / 4 : ℝ) with hr
  have hn0 : (0 : ℝ) ≤ supNorm Y := Nat.cast_nonneg _
  have hr0 : 0 ≤ r := Real.rpow_nonneg hn0 _
  have hr4 : r ^ 4 = supNorm Y := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0]
    norm_num
  have hr6 : (supNorm Y : ℝ) ^ (3 / 2 : ℝ) = r ^ 6 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0]
    norm_num
  have hrge : 112 * (B * E.scale) ≤ r :=
    le_of_pow_le_pow_left₀ four_ne_zero hr0 (((le_max_left _ _).trans hY).trans_eq hr4.symm)
  have hr1 : 1 ≤ r := by linarith
  have hlog : Real.log (supNorm Y) ≤ 4 * r := by
    have h1 := Real.log_le_rpow_div hn0 (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have hBr : 1 ≤ B * r := one_le_mul_of_one_le_of_one_le hB hr1
  have hV0 : (0 : ℝ) ≤ supNorm V := Nat.cast_nonneg _
  have hs1 : 1 + |(Y k : ℝ)| + supNorm V ≤ 7 * (B * r) := by
    nlinarith [mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ B)]
  have hs2 : 1 + |(Y k : ℝ)| + supNorm V ≤ 2 * (B * r) * (1 + supNorm V) := by
    nlinarith
  have hr3 : r ≤ r ^ 3 := le_self_pow₀ hr1 three_ne_zero
  have hs : 1 + |(Y k : ℝ)| + supNorm V ≤ supNorm Y / (16 * E.scale) := by
    rw [le_div_iff₀ (by linarith), ← hr4]
    calc (1 + |(Y k : ℝ)| + supNorm V) * (16 * E.scale) ≤ 7 * (B * r) * (16 * E.scale) := by gcongr
      _ = 112 * (B * E.scale) * r := by ring
      _ ≤ r ^ 3 * r := by gcongr; exact hrge.trans hr3
      _ = r ^ 4 := by ring
  refine (E.abs_div_transverse_step_sub_one_add_le ε hs).trans ?_
  rw [hr6, ← hr4, div_le_div_iff₀ (by positivity) (by positivity)]
  have hs0 : 0 ≤ 1 + |(Y k : ℝ)| + supNorm V := by positivity
  calc 14 * E.scale ^ 2 * (1 + |(Y k : ℝ)| + supNorm V) ^ 2 * r ^ 6
      ≤ 14 * E.scale ^ 2 * (2 * (B * r) * (1 + supNorm V)) ^ 2 * r ^ 6 := by gcongr
    _ = 56 * (B * E.scale) ^ 2 * (1 + supNorm V) ^ 2 * (r ^ 4) ^ 2 := by ring
    _ ≤ max ((112 * (B * E.scale)) ^ 4) (56 * (B * E.scale) ^ 2) * (1 + supNorm V) ^ 2 *
        (r ^ 4) ^ 2 := by gcongr; exact le_max_right _ _

end KernelExpansion

end Percolation.Lattice
