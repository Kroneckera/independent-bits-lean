/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.LinearAlgebra.Ray
public import Percolation.Lattice.Subcritical.Expansion.Norm.Homogeneity

/-!
# The gradient of the norm of a lattice kernel

Outline: `GUIDE.md` §12.14a.

Let `ξ` be the norm of a `KernelExpansion` with scale `E`.

* `iteratedFDeriv_map_of_comp_eq`: the derivatives of a function that is invariant under a linear
  equivalence are equivariant. For a function that is even in the `k`-th coordinate, the `k`-th
  partial derivative (`fderiv_single_eq_zero_of_even`) and the mixed second derivatives with this
  coordinate (`hessian_single_eq_zero_of_even`) vanish where the `k`-th coordinate is zero.
* `KernelExpansion.div_le_abs_fderiv_norm_single`: the partial derivatives of `ξ` are bounded from
  below, `|v k| / (2 * E * ‖v‖) ≤ |∂ₖ ξ(v)|`, and `∂ₖ ξ(v)` has the sign of `v k`
  (`KernelExpansion.fderiv_norm_single_pos_iff`).
* `KernelExpansion.fderiv_norm_eq_norm_iff`: `ξ` is strictly convex, in the form that
  `Dξ(v) h = ξ(h)` only for `h` on the ray of `v`.
* `KernelExpansion.norm_hessian_ge_of_abs_fderiv_le`: the curvature in the directions in which `ξ`
  is almost stationary.
-/

@[expose] public section

open Finset Set
open scoped Topology

namespace Percolation.Lattice

variable {d : ℕ}

/-! ### Derivatives of invariant functions -/

/-- The derivatives of a function that is invariant under a continuous linear equivalence are
equivariant. -/
theorem iteratedFDeriv_map_of_comp_eq {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : V ≃L[ℝ] V) {f : V → F} (hf : ∀ v, f (e v) = f v)
    (k : ℕ) (v : V) (m : Fin k → V) :
    iteratedFDeriv ℝ k f (e v) (fun i => e (m i)) = iteratedFDeriv ℝ k f v m := by
  have h1 := e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (Set.mem_univ (e v)) k
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ,
    show f ∘ e = f from funext hf] at h1
  exact (congrArg (fun F => F m) h1).symm

/-- The change of sign of the `k`-th coordinate as a signed permutation. -/
theorem signedPermLIE_neg_coord (k : Fin d) (v : Fin d → ℝ) :
    signedPermLIE (Equiv.refl _) (Function.update 1 k (-1)) v = Function.update v k (-v k) := by
  ext j
  by_cases hj : j = k
  · subst hj
    simp [signedPermLIE_apply]
  · simp [signedPermLIE_apply, hj]

/-- The change of sign of the `k`-th coordinate fixes a vector whose `k`-th coordinate is zero. -/
private theorem signedPermLIE_neg_coord_of_eq_zero {k : Fin d} {v : Fin d → ℝ} (hv : v k = 0) :
    signedPermLIE (Equiv.refl _) (Function.update 1 k (-1)) v = v := by
  rw [signedPermLIE_neg_coord, hv, neg_zero, ← hv, Function.update_eq_self]

/-- The change of sign of the `k`-th coordinate maps `eₖ` to `-eₖ`. -/
private theorem signedPermLIE_neg_coord_single (k : Fin d) :
    signedPermLIE (Equiv.refl _) (Function.update 1 k (-1)) (Pi.single k 1) = -Pi.single k 1 := by
  rw [signedPermLIE_neg_coord, Pi.single_eq_same, ← Pi.single_neg, Pi.single, Function.update_idem]
  rfl

/-- A function that is even in the `k`-th coordinate has no `k`-th partial derivative where this
coordinate is zero. -/
theorem fderiv_single_eq_zero_of_even {g : (Fin d → ℝ) → ℝ} {k : Fin d}
    (hg : ∀ v, g (Function.update v k (-v k)) = g v) {v : Fin d → ℝ} (hv : v k = 0) :
    fderiv ℝ g v (Pi.single k 1) = 0 := by
  have h1 := iteratedFDeriv_map_of_comp_eq
    (signedPermLIE (Equiv.refl _) (Function.update 1 k (-1))).toContinuousLinearEquiv
    (f := g) (fun v => by simpa [signedPermLIE_neg_coord] using hg v) 1 v ![Pi.single k 1]
  simp only [iteratedFDeriv_one_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    Matrix.cons_val_fin_one, signedPermLIE_neg_coord_of_eq_zero hv, signedPermLIE_neg_coord_single,
    map_neg] at h1
  linarith

/-- For a function that is even in the `k`-th coordinate, the mixed second derivatives with the
`k`-th coordinate vanish where this coordinate is zero. -/
theorem hessian_single_eq_zero_of_even {g : (Fin d → ℝ) → ℝ} {k l : Fin d} (hkl : k ≠ l)
    (hg : ∀ v, g (Function.update v k (-v k)) = g v) {v : Fin d → ℝ} (hv : v k = 0) :
    iteratedFDeriv ℝ 2 g v ![Pi.single k 1, Pi.single l 1] = 0 := by
  have h1 := iteratedFDeriv_map_of_comp_eq
    (signedPermLIE (Equiv.refl _) (Function.update 1 k (-1))).toContinuousLinearEquiv
    (f := g) (fun v => by simpa [signedPermLIE_neg_coord] using hg v) 2 v
    ![Pi.single k 1, Pi.single l 1]
  have hl : (Pi.single l (1 : ℝ) : Fin d → ℝ) k = 0 := Pi.single_eq_of_ne hkl 1
  simp only [iteratedFDeriv_two_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    signedPermLIE_neg_coord_of_eq_zero hv, signedPermLIE_neg_coord_of_eq_zero hl,
    signedPermLIE_neg_coord_single, map_neg, neg_apply] at h1 ⊢
  linarith

namespace KernelExpansion

variable {K : Site d → ℝ} (E : KernelExpansion d K) {v : Fin d → ℝ}

/-! ### Symmetry -/

include E in
/-- The kernel is even. -/
theorem kernel_neg (x : Site d) : K (-x) = K x := by
  rw [← E.signedPerm (Equiv.refl _) (fun _ => -1) x]
  congr 1
  ext i
  simp

include E in
/-- The kernel takes the same value at all coordinate unit steps. -/
theorem kernel_step_eq (i j : Fin d) : K (step i) = K (step j) := by
  have h1 := E.signedPerm (Equiv.swap i j) 1 (step i)
  rw [signedPerm_step] at h1
  simpa using h1.symm

/-- The norm is even in every coordinate. -/
theorem norm_update_neg (k : Fin d) (v : Fin d → ℝ) :
    E.norm (Function.update v k (-v k)) = E.norm v := by
  rw [← signedPermLIE_neg_coord, E.norm_signedPermLIE]

/-- The gradient of the norm is equivariant under signed permutations. -/
theorem fderiv_norm_signedPermLIE (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (v h : Fin d → ℝ) :
    fderiv ℝ E.norm (signedPermLIE σ ε v) (signedPermLIE σ ε h) = fderiv ℝ E.norm v h := by
  simpa [iteratedFDeriv_one_apply] using iteratedFDeriv_map_of_comp_eq
    (signedPermLIE σ ε).toContinuousLinearEquiv (E.norm_signedPermLIE σ ε) 1 v ![h]

/-- The Hessian of the norm is equivariant under signed permutations. -/
theorem norm_hessian_signedPermLIE (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ)
    (v a b : Fin d → ℝ) :
    iteratedFDeriv ℝ 2 E.norm (signedPermLIE σ ε v) ![signedPermLIE σ ε a, signedPermLIE σ ε b] =
      iteratedFDeriv ℝ 2 E.norm v ![a, b] := by
  simpa [iteratedFDeriv_two_apply] using iteratedFDeriv_map_of_comp_eq
    (signedPermLIE σ ε).toContinuousLinearEquiv (E.norm_signedPermLIE σ ε) 2 v ![a, b]

/-- The gradient of the norm is odd. -/
theorem fderiv_norm_neg (v : Fin d → ℝ) : fderiv ℝ E.norm (-v) = -fderiv ℝ E.norm v := by
  ext h
  have h1 := iteratedFDeriv_map_of_comp_eq (ContinuousLinearEquiv.neg ℝ (M := Fin d → ℝ))
    (f := E.norm) (fun v => map_neg_eq_map E.norm v) 1 v ![-h]
  simpa [iteratedFDeriv_one_apply] using h1

/-- The Hessian of the norm is even. -/
theorem norm_hessian_neg (v : Fin d → ℝ) :
    iteratedFDeriv ℝ 2 E.norm (-v) = iteratedFDeriv ℝ 2 E.norm v := by
  ext m
  have h1 := iteratedFDeriv_map_of_comp_eq (ContinuousLinearEquiv.neg ℝ (M := Fin d → ℝ))
    (f := E.norm) (fun v => map_neg_eq_map E.norm v) 2 v m
  simpa [iteratedFDeriv_two_apply] using h1

/-! ### Euler's identity and tangents -/

/-- **Euler's identity** `Dξ(v) v = ξ(v)`. -/
theorem fderiv_norm_self (hv : v ≠ 0) : fderiv ℝ E.norm v v = E.norm v :=
  E.norm.fderiv_self (E.norm_differentiableAt hv)

/-- The gradient of the norm lies in the dual unit ball: `|Dξ(v) h| ≤ ξ(h)`. -/
theorem abs_fderiv_norm_le_norm (hv : v ≠ 0) (h : Fin d → ℝ) : |fderiv ℝ E.norm v h| ≤ E.norm h :=
  E.norm.abs_fderiv_le_apply (E.norm_differentiableAt hv) h

/-- The norm lies above its tangents: `Dξ(v) h ≤ ξ(v + h) - ξ(v)`. -/
theorem fderiv_norm_le_sub (hv : v ≠ 0) (h : Fin d → ℝ) :
    fderiv ℝ E.norm v h ≤ E.norm (v + h) - E.norm v :=
  E.norm.fderiv_le_sub (E.norm_differentiableAt hv) h

/-! ### Partial derivatives -/

/-- The `k`-th partial derivative of the norm vanishes where the `k`-th coordinate is zero. -/
theorem fderiv_norm_single_eq_zero {k : Fin d} (hv : v k = 0) :
    fderiv ℝ E.norm v (Pi.single k 1) = 0 :=
  fderiv_single_eq_zero_of_even (E.norm_update_neg k) hv

/-- The mixed second derivatives of the norm with the `k`-th coordinate vanish where this coordinate
is zero. -/
theorem norm_hessian_single_eq_zero {k l : Fin d} (hkl : k ≠ l) (hv : v k = 0) :
    iteratedFDeriv ℝ 2 E.norm v ![Pi.single k 1, Pi.single l 1] = 0 :=
  hessian_single_eq_zero_of_even hkl (E.norm_update_neg k) hv

/-- On the segment `u + s eₖ` with `0 ≤ s ≤ r`, where `r = |u i'|` is the largest coordinate of `u`
away from `k`, the second derivative in the direction `eₖ` is at least `1 / (2 * E * r)`. -/
private theorem norm_hessian_single_ge_segment {u : Fin d → ℝ} {k i' : Fin d} {r s : ℝ}
    (hi'k : i' ≠ k) (huk : u k = 0) (hr : r = |u i'|) (hi' : ∀ j, |u j| ≤ r)
    (hs : s ∈ Set.Icc (0 : ℝ) r) (hne : u + s • Pi.single k 1 ≠ 0) :
    (2 * E.scale * r)⁻¹ ≤
      iteratedFDeriv ℝ 2 E.norm (u + s • Pi.single k 1) ![Pi.single k 1, Pi.single k 1] := by
  have hnorm : ‖u + s • Pi.single k 1‖ ≤ r := (pi_norm_le_iff_of_nonneg (hs.1.trans hs.2)).2
    fun j => by
      rw [Real.norm_eq_abs]
      by_cases hj : j = k
      · rw [hj]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, huk, Pi.single_eq_same, zero_add,
          mul_one, abs_of_nonneg hs.1]
        exact hs.2
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hj, mul_zero,
          add_zero]
        exact hi' j
  have hcond : |(u + s • (Pi.single k (1 : ℝ) : Fin d → ℝ)) k| ≤
      |(u + s • (Pi.single k (1 : ℝ) : Fin d → ℝ)) i'| := by
    have hc1 : (u + s • (Pi.single k (1 : ℝ) : Fin d → ℝ)) k = s := by simp [huk]
    have hc2 : (u + s • (Pi.single k (1 : ℝ) : Fin d → ℝ)) i' = u i' := by
      simp [Pi.single_eq_of_ne hi'k]
    rw [hc1, hc2, abs_of_nonneg hs.1, ← hr]
    exact hs.2
  have hw := E.norm_hessian_single_ge hne hi'k hcond
  have hpos : 0 < 2 * E.scale * ‖u + s • Pi.single k 1‖ :=
    mul_pos (mul_pos two_pos E.scale_pos) (norm_pos_iff.2 hne)
  exact le_trans (inv_anti₀ hpos (mul_le_mul_of_nonneg_left hnorm
    (mul_nonneg zero_le_two E.scale_pos.le))) hw

/-- The lower bound for a partial derivative, if `v` is not a multiple of `eₖ`. Up to the smaller of
`v k` and the largest other coordinate, the second derivative is at least `1 / (2 * E * ‖v‖)`. -/
private theorem div_le_fderiv_norm_single_of_ne {i k : Fin d} (hik : i ≠ k) (hi : v i ≠ 0)
    (hk : 0 ≤ v k) :
    v k / (2 * E.scale * ‖v‖) ≤ fderiv ℝ E.norm v (Pi.single k 1) := by
  have : Nonempty (Fin d) := ⟨i⟩
  obtain ⟨u, hu_def⟩ : ∃ u : Fin d → ℝ, u = Function.update v k 0 := ⟨_, rfl⟩
  set e : Fin d → ℝ := Pi.single k 1 with he
  have huk : u k = 0 := by rw [hu_def, Function.update_self]
  have hui : u i = v i := by rw [hu_def, Function.update_of_ne hik]
  have huv : v = u + v k • e := by
    ext j
    by_cases hj : j = k
    · simp [hj, huk, he]
    · simp [hj, hu_def, he]
  have he0 : e k = 1 := by simp [he]
  obtain ⟨i', hi'⟩ := Finite.exists_max (fun j => |u j|)
  have hi'k : i' ≠ k := by
    intro h
    have h1 : |u i| ≤ |u i'| := hi' i
    rw [h, huk, abs_zero, hui] at h1
    exact hi (abs_nonpos_iff.1 h1)
  have hei : e i' = 0 := by simp [he, Pi.single_eq_of_ne hi'k]
  have hej : ∀ j, j ≠ k → e j = 0 := fun j hj => by simp [he, Pi.single_eq_of_ne hj]
  have hu_i' : u i' = v i' := by rw [hu_def, Function.update_of_ne hi'k]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = |u i'| := ⟨_, rfl⟩
  have hri : 0 < r := by
    rw [hr]
    exact lt_of_lt_of_le (abs_pos.2 (by rw [hui]; exact hi)) (hi' i)
  have hui0 : u i' ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hr
    linarith
  have hrv : r ≤ ‖v‖ := by
    have h1 := norm_le_pi_norm v i'
    rw [Real.norm_eq_abs] at h1
    rw [hr, hu_i']
    exact h1
  have hvk : v k ≤ ‖v‖ := by
    have h1 := norm_le_pi_norm v k
    rw [Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  have hne : ∀ t : ℝ, u + t • e ≠ 0 := by
    intro t h0
    apply hui0
    have h1 := congrFun h0 i'
    simpa [hei] using h1
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => fderiv ℝ E.norm (u + s • e) e)
      (iteratedFDeriv ℝ 2 E.norm (u + t • e) ![e, e]) t := fun t =>
    ((E.norm_contDiffAt (hne t)).of_le (by norm_num)).hasDerivAt_fderiv_add_smul e
  have hmono : Monotone (fun s : ℝ => fderiv ℝ E.norm (u + s • e) e) :=
    monotone_of_hasDerivAt_nonneg (fun t => hderiv t) (fun t => E.norm_hessian_nonneg (hne t) e)
  have h0 : fderiv ℝ E.norm (u + (0 : ℝ) • e) e = 0 := by
    rw [zero_smul, add_zero]
    exact E.fderiv_norm_single_eq_zero huk
  have hi'r : ∀ j, |u j| ≤ r := fun j => by rw [hr]; exact hi' j
  have hgeq : ∀ x ∈ interior (Set.Icc (0 : ℝ) r),
      (2 * E.scale * r)⁻¹ ≤ deriv (fun s : ℝ => fderiv ℝ E.norm (u + s • e) e) x := fun x hx => by
    rw [(hderiv x).deriv]
    exact E.norm_hessian_single_ge_segment hi'k huk hr hi'r (interior_subset hx) (hne x)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = min (v k) r := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; exact le_min hk hri.le
  have hTr : T ≤ r := by rw [hT]; exact min_le_right _ _
  have hTv : T ≤ v k := by rw [hT]; exact min_le_left _ _
  have hcm : (2 * E.scale * r)⁻¹ * (T - 0) ≤
      fderiv ℝ E.norm (u + T • e) e - fderiv ℝ E.norm (u + (0 : ℝ) • e) e :=
    (convex_Icc (0 : ℝ) r).mul_sub_le_image_sub_of_le_deriv
      (f := fun s : ℝ => fderiv ℝ E.norm (u + s • e) e)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) hgeq
      0 ⟨le_rfl, hri.le⟩ T ⟨hT0, hTr⟩ hT0
  have hmon : fderiv ℝ E.norm (u + T • e) e ≤ fderiv ℝ E.norm (u + v k • e) e := hmono hTv
  have hpsi : fderiv ℝ E.norm (u + v k • e) e = fderiv ℝ E.norm v e := by rw [← huv]
  have key : v k * r ≤ T * ‖v‖ := by
    rcases le_total (v k) r with h | h
    · rw [hT, min_eq_left h]
      exact mul_le_mul_of_nonneg_left hrv hk
    · rw [hT, min_eq_right h, mul_comm (v k)]
      exact mul_le_mul_of_nonneg_left hvk hri.le
  have hfin : v k / (2 * E.scale * ‖v‖) ≤ (2 * E.scale * r)⁻¹ * (T - 0) := by
    rw [inv_mul_eq_div, div_le_div_iff₀ (mul_pos (mul_pos two_pos E.scale_pos) (hri.trans_le hrv))
      (mul_pos (mul_pos two_pos E.scale_pos) hri)]
    calc v k * (2 * E.scale * r) = (2 * E.scale) * (v k * r) := by ring
      _ ≤ (2 * E.scale) * (T * ‖v‖) :=
        mul_le_mul_of_nonneg_left key (by linarith [E.scale_pos])
      _ = (T - 0) * (2 * E.scale * ‖v‖) := by ring
  linarith [hfin, hcm, hmon, hpsi, h0]

/-- The norm of a unit vector is at least `1 / (2 * E)`. -/
theorem inv_two_mul_scale_le_norm_single (hd : 2 ≤ d) (k : Fin d) :
    (2 * E.scale)⁻¹ ≤ E.norm (Pi.single k 1) := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  obtain ⟨i, hik⟩ := exists_ne k
  set u : Fin d → ℝ := Pi.single k 1 + Pi.single i 1 with hu
  have hui : u i = 1 := by simp [hu, hik]
  have huk : u k = 1 := by simp [hu, hik.symm]
  have hun : ‖u‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_)
      (by simpa [hui] using norm_le_pi_norm u i)
    by_cases hj : j = k
    · rw [hj, huk, norm_one]
    · by_cases hj' : j = i
      · rw [hj', hui, norm_one]
      · simp [hu, hj, hj']
  have hu0 : u ≠ 0 := norm_pos_iff.1 (hun ▸ zero_lt_one)
  have h1 := E.div_le_fderiv_norm_single_of_ne hik (hui ▸ one_ne_zero) (huk ▸ zero_le_one)
  rw [huk, hun, mul_one, one_div] at h1
  exact h1.trans ((le_abs_self _).trans (E.abs_fderiv_norm_le_norm hu0 _))

/-- **Lower bound for the partial derivatives of the norm**: `v k / (2 * E * ‖v‖) ≤ ∂ₖ ξ(v)` for
`v k ≥ 0`. -/
theorem div_le_fderiv_norm_single (hd : 2 ≤ d) {k : Fin d} (hk : 0 ≤ v k) :
    v k / (2 * E.scale * ‖v‖) ≤ fderiv ℝ E.norm v (Pi.single k 1) := by
  rcases hk.eq_or_lt with h0 | h0
  · rw [← h0, zero_div, E.fderiv_norm_single_eq_zero h0.symm]
  by_cases hex : ∃ i, i ≠ k ∧ v i ≠ 0
  · obtain ⟨i, hik, hi⟩ := hex
    exact E.div_le_fderiv_norm_single_of_ne hik hi hk
  · push Not at hex
    have hv : v = v k • Pi.single k (1 : ℝ) := by
      ext j
      by_cases hj : j = k
      · simp [hj]
      · simp [hj, hex j hj]
    have hvn : ‖v‖ = v k := by
      rw [hv, norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_of_nonneg hk]
      simp
    have hs : (Pi.single k (1 : ℝ) : Fin d → ℝ) ≠ 0 := by simp
    rw [hvn, div_mul_cancel_right₀ h0.ne', hv, E.fderiv_norm_smul (by simpa using h0),
      E.fderiv_norm_self hs]
    exact E.inv_two_mul_scale_le_norm_single hd k

/-- The partial derivative `∂ₖ ξ(v)` is positive exactly if `v k` is positive. -/
theorem fderiv_norm_single_pos_iff (hd : 2 ≤ d) {k : Fin d} :
    0 < fderiv ℝ E.norm v (Pi.single k 1) ↔ 0 < v k := by
  have hpos : ∀ u : Fin d → ℝ, 0 < u k → 0 < fderiv ℝ E.norm u (Pi.single k 1) := fun u hu => by
    have hun : 0 < ‖u‖ := norm_pos_iff.2 fun h0 => by simp [h0] at hu
    exact (div_pos hu (mul_pos (mul_pos two_pos E.scale_pos) hun)).trans_le
      (E.div_le_fderiv_norm_single hd hu.le)
  refine ⟨fun h => ?_, hpos v⟩
  by_contra! hv
  rcases hv.eq_or_lt with h0 | h0
  · exact h.ne' (E.fderiv_norm_single_eq_zero h0)
  · have h1 := hpos (-v) (by simpa using h0)
    rw [E.fderiv_norm_neg, neg_apply] at h1
    linarith

/-- The absolute value of a partial derivative is at least `|v k| / (2 * E * ‖v‖)`. -/
theorem div_le_abs_fderiv_norm_single (hd : 2 ≤ d) (k : Fin d) :
    |v k| / (2 * E.scale * ‖v‖) ≤ |fderiv ℝ E.norm v (Pi.single k 1)| := by
  rcases le_total 0 (v k) with h0 | h0
  · rw [abs_of_nonneg h0]
    exact (E.div_le_fderiv_norm_single hd h0).trans (le_abs_self _)
  · have h1 := E.div_le_fderiv_norm_single hd (v := -v) (k := k) (by simpa using h0)
    rw [E.fderiv_norm_neg, neg_apply, norm_neg, Pi.neg_apply] at h1
    rw [abs_of_nonpos h0]
    exact h1.trans (neg_le_abs _)

/-! ### Strict convexity -/

/-- **Strict convexity of the norm**: a vector `h` with `Dξ(v) h = ξ(h)` lies on the ray of `v`. -/
theorem fderiv_norm_eq_norm_iff (hv : v ≠ 0) {h : Fin d → ℝ} :
    fderiv ℝ E.norm v h = E.norm h ↔ SameRay ℝ v h := by
  have hvn : 0 < E.norm v := E.norm_pos_of_ne_zero hv
  have hSpos : 0 < ∑ j, v j ^ 2 := sum_sq_pos_of_ne_zero hv
  constructor
  · intro hf
    have hnonpos : iteratedFDeriv ℝ 2 E.norm v ![h, h] ≤ 0 := by
      have h2 : ContDiffAt ℝ 2 E.norm (v + (0 : ℝ) • h) := by
        rw [zero_smul, add_zero]
        exact (E.norm_contDiffAt hv).of_le (by norm_num)
      have hd := h2.hasDerivAt_fderiv_add_smul h
      rw [zero_smul, add_zero] at hd
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), v + t • h ≠ 0 :=
        (show Continuous fun t : ℝ => v + t • h by fun_prop).continuousAt.eventually_ne
          (by simpa using hv)
      have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), v + t • h ≠ 0 :=
        eventually_nhdsWithin_of_eventually_nhds hev
      refine le_of_tendsto hd.tendsto_slope_zero_right ?_
      filter_upwards [hev', self_mem_nhdsWithin] with t ht htpos
      have htpos' : 0 < t := htpos
      have hle : fderiv ℝ E.norm (v + t • h) h ≤ E.norm h :=
        (le_abs_self _).trans (E.abs_fderiv_norm_le_norm ht h)
      simp only [zero_add, smul_eq_mul, zero_smul, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 htpos'.le) (by linarith [hf])
    have hH := E.norm_hessian_ge hv h
    have hA : 0 < (E.scale * ‖v‖)⁻¹ := inv_pos.2 (mul_pos E.scale_pos (norm_pos_iff.2 hv))
    have hq : ∑ j, h j ^ 2 - (∑ j, v j * h j) ^ 2 / ∑ j, v j ^ 2 ≤ 0 :=
      le_of_mul_le_mul_left (by rw [mul_zero]; exact hH.trans hnonpos) hA
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c * ∑ j, v j ^ 2 = ∑ j, v j * h j :=
      ⟨_, div_mul_cancel₀ _ hSpos.ne'⟩
    have hw0 : ∑ j, (h - c • v) j ^ 2 = 0 :=
      le_antisymm (by rw [sum_sq_sub_smul_eq hv hc]; exact hq)
        (sum_nonneg fun j _ => sq_nonneg _)
    have hhc : h = c • v := by
      refine sub_eq_zero.1 (funext fun j => ?_)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((h - c • v) j))).1
        hw0 j (mem_univ j)
      simpa using hj
    have hc0 : 0 ≤ c := by
      have h1 := hf
      rw [hhc, map_smul, E.fderiv_norm_self hv, smul_eq_mul, map_smul_eq_mul,
        Real.norm_eq_abs] at h1
      have h2 : c = |c| := mul_right_cancel₀ hvn.ne' h1
      linarith [abs_nonneg c]
    rw [hhc]
    exact SameRay.sameRay_nonneg_smul_right v hc0
  · intro hsr
    obtain ⟨c, hc, hhc⟩ := hsr.exists_nonneg_left hv
    rw [← hhc, map_smul, E.fderiv_norm_self hv, smul_eq_mul, map_smul_eq_mul,
      Real.norm_of_nonneg hc]

/-- Two vectors `v ≠ 0` and `h` of the same norm with `Dξ(v) h = ξ(h)` are equal. -/
theorem eq_of_norm_eq_of_fderiv_eq (hv : v ≠ 0) {h : Fin d → ℝ} (hn : E.norm v = E.norm h)
    (hf : fderiv ℝ E.norm v h = E.norm h) : v = h := by
  obtain ⟨c, hc, rfl⟩ := ((E.fderiv_norm_eq_norm_iff hv).1 hf).exists_nonneg_left hv
  rw [map_smul_eq_mul, Real.norm_of_nonneg hc] at hn
  have h1 : c = 1 := mul_right_cancel₀ (E.norm_pos_of_ne_zero hv).ne' (by rw [one_mul, ← hn])
  rw [h1, one_smul]

/-- **Curvature in the almost stationary directions**: if `|Dξ(v) h| ≤ ξ(eᵢ) * ‖h‖ / (4 * d)`, then
`D²ξ(v)[h, h]` is at least `‖h‖ ^ 2 / (16 * d ^ 4 * E * ‖v‖)`. -/
theorem norm_hessian_ge_of_abs_fderiv_le (hv : v ≠ 0) (i : Fin d) {h : Fin d → ℝ}
    (hh : |fderiv ℝ E.norm v h| ≤ E.norm (Pi.single i 1) / (4 * d) * ‖h‖) :
    ‖h‖ ^ 2 / (16 * d ^ 4 * E.scale * ‖v‖) ≤ iteratedFDeriv ℝ 2 E.norm v ![h, h] := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Fin.pos i
  have hdpos : (0 : ℝ) < d := by linarith
  have hdne : (d : ℝ) ≠ 0 := hdpos.ne'
  have hEs : E.scale ≠ 0 := E.scale_pos.ne'
  have hSpos : 0 < ∑ j, v j ^ 2 := sum_sq_pos_of_ne_zero hv
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c * ∑ j, v j ^ 2 = ∑ j, v j * h j :=
    ⟨_, div_mul_cancel₀ _ hSpos.ne'⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin d → ℝ, w = h - c • v := ⟨_, rfl⟩
  have hdec : h = c • v + w := by rw [hw]; abel
  have hsq : ∑ j, w j ^ 2 = ∑ j, h j ^ 2 - (∑ j, v j * h j) ^ 2 / ∑ j, v j ^ 2 := by
    rw [hw]
    exact sum_sq_sub_smul_eq hv hc
  have hwsq : ‖w‖ ^ 2 ≤ ∑ j, w j ^ 2 := by
    have h1 : ‖w‖ ≤ √(∑ j, w j ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
      fun j => by
        rw [Real.norm_eq_abs]
        exact Real.abs_le_sqrt (single_le_sum (f := fun j => w j ^ 2)
          (fun j _ => sq_nonneg (w j)) (mem_univ j))
    calc ‖w‖ ^ 2 ≤ (√(∑ j, w j ^ 2)) ^ 2 := by gcongr
      _ = ∑ j, w j ^ 2 := Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg _)
  have hkey : ‖h‖ / (4 * d ^ 2) ≤ ‖w‖ := by
    by_contra hcon
    push Not at hcon
    have hfd : fderiv ℝ E.norm v h = c * E.norm v + fderiv ℝ E.norm v w := by
      rw [hdec, map_add, map_smul, E.fderiv_norm_self hv, smul_eq_mul]
    have hA2 : |fderiv ℝ E.norm v w| ≤ E.norm w := E.abs_fderiv_norm_le_norm hv w
    have hA3 : E.norm w ≤ d * E.norm (Pi.single i 1) * ‖w‖ := E.norm_le_mul_norm i w
    have hlam : 0 < E.norm (Pi.single i 1) := E.norm_single_pos i
    have hcb : |c| * E.norm v ≤
        E.norm (Pi.single i 1) / (4 * d) * ‖h‖ + d * E.norm (Pi.single i 1) * ‖w‖ := by
      have e1 : c * E.norm v = fderiv ℝ E.norm v h - fderiv ℝ E.norm v w := by linarith
      have e2 : |c| * E.norm v = |c * E.norm v| := by
        rw [abs_mul, abs_of_nonneg (apply_nonneg E.norm v)]
      rw [e2, e1]
      exact (abs_sub _ _).trans (add_le_add hh (hA2.trans hA3))
    have hlv : E.norm (Pi.single i 1) * ‖v‖ ≤ E.norm v := E.mul_norm_le_norm i v
    have hlow : E.norm (Pi.single i 1) * (|c| * ‖v‖) ≤
        E.norm (Pi.single i 1) * (‖h‖ / (4 * d) + d * ‖w‖) := by
      calc E.norm (Pi.single i 1) * (|c| * ‖v‖) = |c| * (E.norm (Pi.single i 1) * ‖v‖) := by
            ring
        _ ≤ |c| * E.norm v := mul_le_mul_of_nonneg_left hlv (abs_nonneg c)
        _ ≤ E.norm (Pi.single i 1) / (4 * d) * ‖h‖ + d * E.norm (Pi.single i 1) * ‖w‖ := hcb
        _ = E.norm (Pi.single i 1) * (‖h‖ / (4 * d) + d * ‖w‖) := by ring
    have hA : |c| * ‖v‖ ≤ ‖h‖ / (4 * d) + d * ‖w‖ := le_of_mul_le_mul_left hlow hlam
    have hN : ‖h‖ ≤ |c| * ‖v‖ + ‖w‖ := by
      calc ‖h‖ = ‖c • v + w‖ := by rw [← hdec]
        _ ≤ ‖c • v‖ + ‖w‖ := norm_add_le _ _
        _ = |c| * ‖v‖ + ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
    have hB' : ‖w‖ * (4 * d ^ 2) < ‖h‖ := (lt_div_iff₀ (by positivity)).1 hcon
    have f2 : d * ‖w‖ < ‖h‖ / (4 * d) := by
      rw [lt_div_iff₀ (by positivity)]
      calc d * ‖w‖ * (4 * d) = ‖w‖ * (4 * d ^ 2) := by ring
        _ < ‖h‖ := hB'
    have h4d : (4 : ℝ) ≤ 4 * d ^ 2 := by nlinarith
    have f3 := mul_le_mul_of_nonneg_left h4d (norm_nonneg w)
    have f4 : ‖h‖ / (4 * d) ≤ ‖h‖ / 4 :=
      div_le_div_of_nonneg_left (norm_nonneg h) (by norm_num) (by linarith)
    linarith [norm_nonneg h]
  have hHess : (E.scale * ‖v‖)⁻¹ * ‖w‖ ^ 2 ≤ iteratedFDeriv ℝ 2 E.norm v ![h, h] := by
    calc (E.scale * ‖v‖)⁻¹ * ‖w‖ ^ 2 ≤ (E.scale * ‖v‖)⁻¹ * ∑ j, w j ^ 2 :=
          mul_le_mul_of_nonneg_left hwsq (inv_nonneg.2 (mul_nonneg E.scale_pos.le hvn.le))
      _ = (E.scale * ‖v‖)⁻¹ * (∑ j, h j ^ 2 - (∑ j, v j * h j) ^ 2 / ∑ j, v j ^ 2) := by
          rw [hsq]
      _ ≤ iteratedFDeriv ℝ 2 E.norm v ![h, h] := E.norm_hessian_ge hv h
  have hsq2 : (‖h‖ / (4 * d ^ 2)) ^ 2 ≤ ‖w‖ ^ 2 := by gcongr
  calc ‖h‖ ^ 2 / (16 * d ^ 4 * E.scale * ‖v‖) = (E.scale * ‖v‖)⁻¹ * (‖h‖ / (4 * d ^ 2)) ^ 2 := by
        rw [div_pow]
        field_simp
        ring
    _ ≤ (E.scale * ‖v‖)⁻¹ * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq2 (inv_nonneg.2 (mul_nonneg E.scale_pos.le hvn.le))
    _ ≤ iteratedFDeriv ℝ 2 E.norm v ![h, h] := hHess

end KernelExpansion

end Percolation.Lattice
