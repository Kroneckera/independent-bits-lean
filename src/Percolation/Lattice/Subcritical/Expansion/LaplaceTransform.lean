/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Percolation.Lattice.Norms
public import Percolation.Tools.Analysis.Complex.RealPoints
public import Percolation.Tools.Convolution.Basic

/-!
# Complex Laplace transforms of kernels on the lattice

Outline: `GUIDE.md` §12.14a. Let `g` be a kernel on `ℤ ^ d` with
`∑ y, exp (‖y‖ / E) |g y| ≤ M`. Its Laplace transform `∑ y, g y exp (ζ · y)` is holomorphic on the
tube `|Re ζ i| < r` as soon as `2 d r ≤ 1 / E`, because there the exponential weighs at most
`exp (‖y‖ / (2 E))`. The second half of the exponential moment pays for the polynomial factors in
the derivatives.

* `Percolation.Expansion.laplaceShift`: the transform.
* `Percolation.Expansion.summable_mul_sum_pow`, `Percolation.Expansion.tsum_mul_sum_mul`: the
  moments of the kernel in a direction.
* `Percolation.Expansion.norm_laplaceShift_le`: the bound `M` on the closed tube.
* `Percolation.Expansion.contDiffOn_laplaceShift`: the transform is analytic on the open tube.
* `Percolation.Expansion.iteratedFDeriv_laplaceShift`: its derivatives of every order.
* `Percolation.Expansion.laplaceShift_periodic`, `Percolation.Expansion.laplaceShift_star`: the
  period `2 π i` in every coordinate, and the symmetry under conjugation.
* `Percolation.Expansion.laplaceShift_addRingConvolution`: convolutions become products.
* `Percolation.Expansion.hasDerivAt_tsum_mul_exp`: the derivative along a real direction.
-/

@[expose] public section

open DiscreteConvolution Finset Metric Set

namespace Percolation.Expansion

open Percolation.Lattice

variable {d : ℕ} {E r M : ℝ} {g : Site d → ℝ} {ζ : Fin d → ℂ}

/-! ### Tubes -/

/-- The open tube of the vectors whose coordinates have real parts of modulus less than `r`. -/
def laplaceTube (d : ℕ) (r : ℝ) : Set (Fin d → ℂ) :=
  {ζ | ∀ i, |(ζ i).re| < r}

/-- The closed tube of the vectors whose coordinates have real parts of modulus at most `r`. -/
def closedLaplaceTube (d : ℕ) (r : ℝ) : Set (Fin d → ℂ) :=
  {ζ | ∀ i, |(ζ i).re| ≤ r}

/-- Membership in the open tube. -/
@[simp]
theorem mem_laplaceTube : ζ ∈ laplaceTube d r ↔ ∀ i, |(ζ i).re| < r :=
  Iff.rfl

/-- Membership in the closed tube. -/
@[simp]
theorem mem_closedLaplaceTube : ζ ∈ closedLaplaceTube d r ↔ ∀ i, |(ζ i).re| ≤ r :=
  Iff.rfl

/-- The open tube is open. -/
theorem isOpen_laplaceTube (d : ℕ) (r : ℝ) : IsOpen (laplaceTube d r) := by
  simp only [laplaceTube, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

/-- The open tube is part of the closed one. -/
theorem laplaceTube_subset_closedLaplaceTube (d : ℕ) (r : ℝ) :
    laplaceTube d r ⊆ closedLaplaceTube d r :=
  fun _ hζ i => (hζ i).le

/-- A closed tube is part of every larger open one. -/
theorem closedLaplaceTube_subset_laplaceTube (d : ℕ) {r r' : ℝ} (h : r < r') :
    closedLaplaceTube d r ⊆ laplaceTube d r' :=
  fun _ hζ i => (hζ i).trans_lt h

/-- The closed tube contains the closed ball of the same radius. -/
theorem mem_closedLaplaceTube_of_norm_le (h : ‖ζ‖ ≤ r) : ζ ∈ closedLaplaceTube d r := fun i =>
  (Complex.abs_re_le_norm (ζ i)).trans ((norm_le_pi_norm ζ i).trans h)

/-- The closed tube is convex. -/
theorem convex_closedLaplaceTube (d : ℕ) (r : ℝ) : Convex ℝ (closedLaplaceTube d r) := by
  have h : closedLaplaceTube d r =
      ⋂ i, (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) i)) ⁻¹'
        Icc (-r) r := by
    ext ζ
    simp [abs_le]
  rw [h]
  exact convex_iInter fun i => (convex_Icc (-r) r).linear_preimage _

/-! ### The transform -/

/-- The Laplace transform `∑ y, g y exp (ζ · y)` of a real kernel on the lattice. -/
noncomputable def laplaceShift (g : Site d → ℝ) (ζ : Fin d → ℂ) : ℂ :=
  ∑' y : Site d, (g y : ℂ) * Complex.exp (∑ i, ζ i * (y i : ℂ))

/-- The defining series of the Laplace transform. -/
theorem laplaceShift_apply (g : Site d → ℝ) (ζ : Fin d → ℂ) :
    laplaceShift g ζ = ∑' y : Site d, (g y : ℂ) * Complex.exp (∑ i, ζ i * (y i : ℂ)) :=
  rfl

/-- On the closed tube of radius `r ≤ 1 / (2 d E)` the exponential weight is at most
`exp (‖y‖ / (2 E))`. -/
theorem norm_exp_sum_le (hr : 2 * (d : ℝ) * r ≤ E⁻¹) (hζ : ζ ∈ closedLaplaceTube d r)
    (y : Site d) :
    ‖Complex.exp (∑ i, ζ i * (y i : ℂ))‖ ≤ Real.exp (supNorm y / (2 * E)) := by
  rw [Complex.norm_exp, Real.exp_le_exp]
  have hterm : ∀ i ∈ Finset.univ, (ζ i * (y i : ℂ)).re ≤ r * supNorm y := fun i _ => by
    have hy : |(y i : ℝ)| ≤ supNorm y := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact Nat.cast_le.2 (natAbs_le_supNorm y i)
    calc (ζ i * (y i : ℂ)).re = (ζ i).re * (y i : ℝ) := by simp
      _ ≤ |(ζ i).re| * |(y i : ℝ)| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ r * supNorm y :=
          mul_le_mul (hζ i) hy (abs_nonneg _) ((abs_nonneg _).trans (hζ i))
  calc (∑ i, ζ i * (y i : ℂ)).re = ∑ i, (ζ i * (y i : ℂ)).re := Complex.re_sum _ _
    _ ≤ d * (r * supNorm y) := by simpa using sum_le_card_nsmul univ _ _ hterm
    _ = 2 * (d : ℝ) * r * (supNorm y / 2) := by ring
    _ ≤ E⁻¹ * (supNorm y / 2) := mul_le_mul_of_nonneg_right hr (by positivity)
    _ = supNorm y / (2 * E) := by rw [mul_comm 2 E, ← div_div, div_eq_inv_mul, div_eq_inv_mul]; ring

/-- An exponential moment pays for a power: `‖y‖ ^ k ≤ k! E ^ k exp (‖y‖ / E)`. -/
theorem pow_supNorm_le_mul_exp (hE : 0 < E) (k : ℕ) (y : Site d) :
    (supNorm y : ℝ) ^ k ≤ k.factorial * E ^ k * Real.exp (supNorm y / E) := by
  have h := Real.pow_div_factorial_le_exp (x := (supNorm y : ℝ) / E) (by positivity) k
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by ring)

/-- A linear form at a site is bounded by the norms of both arguments. -/
theorem abs_sum_mul_le (h : Fin d → ℝ) (y : Site d) :
    |∑ i, h i * (y i : ℝ)| ≤ d * ‖h‖ * supNorm y := by
  have hterm : ∀ i ∈ Finset.univ, |h i * (y i : ℝ)| ≤ ‖h‖ * supNorm y := fun i _ => by
    rw [abs_mul, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact mul_le_mul (norm_le_pi_norm h i) (Nat.cast_le.2 (natAbs_le_supNorm y i))
      (Nat.cast_nonneg _) (norm_nonneg h)
  calc |∑ i, h i * (y i : ℝ)| ≤ ∑ i, |h i * (y i : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ d * (‖h‖ * supNorm y) := by simpa using sum_le_card_nsmul univ _ _ hterm
    _ = d * ‖h‖ * supNorm y := (mul_assoc _ _ _).symm

/-- A kernel with an exponential moment has all moments in every direction. -/
theorem summable_mul_sum_pow (hE : 0 < E)
    (hg : Summable fun y => Real.exp (supNorm y / E) * |g y|) (h : Fin d → ℝ) (k : ℕ) :
    Summable fun y : Site d => g y * (∑ i, h i * (y i : ℝ)) ^ k := by
  refine (hg.mul_left ((d * ‖h‖) ^ k * (k.factorial * E ^ k))).of_norm_bounded fun y => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |g y| * |∑ i, h i * (y i : ℝ)| ^ k
      ≤ |g y| * ((d * ‖h‖) ^ k * (k.factorial * E ^ k * Real.exp (supNorm y / E))) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_mul_le h y) k).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_supNorm_le_mul_exp hE k y) (by positivity)
    _ = _ := by ring

/-- A kernel with an exponential moment has first moments. -/
theorem summable_apply_mul (hE : 0 < E)
    (hg : Summable fun y => Real.exp (supNorm y / E) * |g y|) (i : Fin d) :
    Summable fun y : Site d => (y i : ℝ) * g y := by
  simpa [Pi.single_apply, mul_comm] using summable_mul_sum_pow hE hg (Pi.single i 1) 1

/-- The first moment in the direction `h` in terms of the coordinates. -/
theorem tsum_mul_sum_mul (hE : 0 < E)
    (hg : Summable fun y => Real.exp (supNorm y / E) * |g y|) (h : Fin d → ℝ) :
    ∑' y : Site d, g y * ∑ i, h i * (y i : ℝ) = ∑ i, h i * ∑' y : Site d, (y i : ℝ) * g y := by
  simp only [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun i _ => (summable_apply_mul hE hg i).mul_left (h i)]
  refine tsum_congr fun y => ?_
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- Half of an exponential moment pays for a power. -/
theorem pow_supNorm_mul_exp_half_le (hE : 0 < E) (k : ℕ) (y : Site d) :
    (supNorm y : ℝ) ^ k * Real.exp (supNorm y / (2 * E)) ≤
      k.factorial * (2 * E) ^ k * Real.exp (supNorm y / E) := by
  calc (supNorm y : ℝ) ^ k * Real.exp (supNorm y / (2 * E))
      ≤ k.factorial * (2 * E) ^ k * Real.exp (supNorm y / (2 * E)) *
          Real.exp (supNorm y / (2 * E)) :=
        mul_le_mul_of_nonneg_right (pow_supNorm_le_mul_exp (by positivity) k y)
          (Real.exp_nonneg _)
    _ = k.factorial * (2 * E) ^ k * Real.exp (supNorm y / E) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        field_simp
        norm_num

/-- The terms of the transform on the closed tube are bounded by the exponential moment. -/
theorem norm_mul_exp_sum_le (hE : 0 < E) (hr : 2 * (d : ℝ) * r ≤ E⁻¹)
    (hζ : ζ ∈ closedLaplaceTube d r) (y : Site d) :
    ‖(g y : ℂ) * Complex.exp (∑ i, ζ i * (y i : ℂ))‖ ≤ Real.exp (supNorm y / E) * |g y| := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right ((norm_exp_sum_le hr hζ y).trans ?_) (abs_nonneg _)
  exact Real.exp_le_exp.2 (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hE (by linarith))

/-- The series of the transform converges absolutely on the closed tube. -/
theorem summable_norm_laplaceShift (hE : 0 < E) (hr : 2 * (d : ℝ) * r ≤ E⁻¹)
    (hg : Summable fun y => Real.exp (supNorm y / E) * |g y|) (hζ : ζ ∈ closedLaplaceTube d r) :
    Summable fun y => ‖(g y : ℂ) * Complex.exp (∑ i, ζ i * (y i : ℂ))‖ :=
  hg.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_mul_exp_sum_le hE hr hζ)

/-- The transform on the closed tube is bounded by the exponential moment. -/
theorem norm_laplaceShift_le (hE : 0 < E) (hr : 2 * (d : ℝ) * r ≤ E⁻¹)
    (hg : Summable fun y => Real.exp (supNorm y / E) * |g y|)
    (hM : ∑' y, Real.exp (supNorm y / E) * |g y| ≤ M) (hζ : ζ ∈ closedLaplaceTube d r) :
    ‖laplaceShift g ζ‖ ≤ M := by
  have hs := summable_norm_laplaceShift hE hr hg hζ
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum (norm_mul_exp_sum_le hE hr hζ) hg).trans hM)

/-- At a real point the transform is the real Laplace sum. -/
theorem laplaceShift_ofRealVec (g : Site d → ℝ) (u : Fin d → ℝ) :
    laplaceShift g (ofRealVec u) =
      ((∑' y : Site d, g y * Real.exp (∑ i, u i * (y i : ℝ)) : ℝ) : ℂ) := by
  simp [laplaceShift, Complex.ofReal_tsum]

/-- The value at the origin is the total mass. -/
theorem laplaceShift_zero (g : Site d → ℝ) : laplaceShift g 0 = ((∑' y, g y : ℝ) : ℂ) := by
  simp [laplaceShift, Complex.ofReal_tsum]

/-- The transform of a real kernel commutes with conjugation. -/
theorem laplaceShift_star (g : Site d → ℝ) (ζ : Fin d → ℂ) :
    laplaceShift g (star ζ) = star (laplaceShift g ζ) := by
  rw [laplaceShift, laplaceShift, tsum_star]
  refine tsum_congr fun y => ?_
  simp [← Complex.exp_conj]

/-- The transform has the period `2 π i` in every coordinate. -/
theorem laplaceShift_periodic (g : Site d → ℝ) (ζ : Fin d → ℂ) (j : Fin d) (m : ℤ) :
    laplaceShift g (Function.update ζ j (ζ j + (m : ℂ) * (2 * Real.pi * Complex.I))) =
      laplaceShift g ζ := by
  refine tsum_congr fun y => congrArg ((g y : ℂ) * ·) ?_
  have hsum : ∑ i, Function.update ζ j (ζ j + (m : ℂ) * (2 * Real.pi * Complex.I)) i * (y i : ℂ) =
      (∑ i, ζ i * (y i : ℂ)) + ((m * y j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← add_sum_erase univ _ (mem_univ j),
      ← add_sum_erase univ (fun i => ζ i * (y i : ℂ)) (mem_univ j), Function.update_self,
      sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]]
    push_cast
    ring
  rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### Derivatives -/

/-- The linear form `h ↦ h · y` of a site. -/
private noncomputable def siteForm (y : Site d) : (Fin d → ℂ) →L[ℂ] ℂ :=
  ∑ i, (y i : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i

private theorem siteForm_apply (y : Site d) (h : Fin d → ℂ) :
    siteForm y h = ∑ i, h i * (y i : ℂ) := by
  simp only [siteForm, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, mul_comm]

private theorem norm_siteForm_le (y : Site d) : ‖siteForm y‖ ≤ d * supNorm y := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [siteForm_apply]
  have hterm : ∀ i ∈ Finset.univ, ‖h i * (y i : ℂ)‖ ≤ supNorm y * ‖h‖ := fun i _ => by
    rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, mul_comm]
    exact mul_le_mul (Nat.cast_le.2 (natAbs_le_supNorm y i)) (norm_le_pi_norm h i)
      (norm_nonneg _) (Nat.cast_nonneg _)
  calc ‖∑ i, h i * (y i : ℂ)‖ ≤ ∑ i, ‖h i * (y i : ℂ)‖ := norm_sum_le _ _
    _ ≤ d * (supNorm y * ‖h‖) := by simpa using sum_le_card_nsmul univ _ _ hterm
    _ = d * supNorm y * ‖h‖ := (mul_assoc _ _ _).symm

/-- The contribution of the site `y` to the term of order `k` of the Taylor series at `ζ`. -/
private noncomputable def laplaceTerm (g : Site d → ℝ) (ζ : Fin d → ℂ) (k : ℕ) (y : Site d) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => Fin d → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiRing ℂ (Fin k)
    ((k.factorial : ℂ)⁻¹ * ((g y : ℂ) * Complex.exp (∑ i, ζ i * (y i : ℂ)))))
    |>.compContinuousLinearMap fun _ => siteForm y

private theorem laplaceTerm_apply (g : Site d → ℝ) (ζ : Fin d → ℂ) (k : ℕ) (y : Site d)
    (v : Fin k → Fin d → ℂ) : laplaceTerm g ζ k y v =
      (∏ j, siteForm y (v j)) *
        ((k.factorial : ℂ)⁻¹ * ((g y : ℂ) * Complex.exp (∑ i, ζ i * (y i : ℂ)))) := by
  simp only [laplaceTerm, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul]

private theorem norm_laplaceTerm_le (hE : 0 < E) (hr : 2 * (d : ℝ) * r ≤ E⁻¹)
    (hζ : ζ ∈ closedLaplaceTube d r) (k : ℕ) (y : Site d) :
    ‖laplaceTerm g ζ k y‖ ≤ (2 * (d : ℝ) * E) ^ k * (Real.exp (supNorm y / E) * |g y|) := by
  have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (ContinuousMultilinearMap.mkPiRing ℂ (Fin k)
      ((k.factorial : ℂ)⁻¹ * ((g y : ℂ) * Complex.exp (∑ i, ζ i * (y i : ℂ)))))
    (fun _ : Fin k => siteForm y)
  rw [ContinuousMultilinearMap.norm_mkPiRing, prod_const, card_univ, Fintype.card_fin, norm_mul,
    norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at h1
  calc ‖laplaceTerm g ζ k y‖
      ≤ (k.factorial : ℝ)⁻¹ * (|g y| * ‖Complex.exp (∑ i, ζ i * (y i : ℂ))‖) *
          ‖siteForm y‖ ^ k := h1
    _ ≤ (k.factorial : ℝ)⁻¹ * (|g y| * Real.exp (supNorm y / (2 * E))) *
          ((d : ℝ) * supNorm y) ^ k := by
        gcongr
        exacts [norm_exp_sum_le hr hζ y, norm_siteForm_le y]
    _ = (k.factorial : ℝ)⁻¹ * (d : ℝ) ^ k *
          ((supNorm y : ℝ) ^ k * Real.exp (supNorm y / (2 * E))) * |g y| := by
        rw [mul_pow]; ring
    _ ≤ (k.factorial : ℝ)⁻¹ * (d : ℝ) ^ k *
          (k.factorial * (2 * E) ^ k * Real.exp (supNorm y / E)) * |g y| := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_supNorm_mul_exp_half_le hE k y) (by positivity)) (abs_nonneg _)
    _ = (2 * (d : ℝ) * E) ^ k * (Real.exp (supNorm y / E) * |g y|) := by
        have : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
        rw [mul_pow, mul_pow, mul_pow]
        field_simp

/-- The Taylor series of the transform at `ζ`. -/
private noncomputable def laplaceSeries (g : Site d → ℝ) (ζ : Fin d → ℂ) :
    FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ :=
  fun k => ∑' y : Site d, laplaceTerm g ζ k y

private theorem summable_norm_laplaceTerm (hE : 0 < E) (hr : 2 * (d : ℝ) * r ≤ E⁻¹)
    (hg : Summable fun y => Real.exp (supNorm y / E) * |g y|) (hζ : ζ ∈ closedLaplaceTube d r)
    (k : ℕ) : Summable fun y => ‖laplaceTerm g ζ k y‖ :=
  (hg.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_laplaceTerm_le hE hr hζ k)

private theorem laplaceSeries_apply (hE : 0 < E) (hr : 2 * (d : ℝ) * r ≤ E⁻¹)
    (hg : Summable fun y => Real.exp (supNorm y / E) * |g y|) (hζ : ζ ∈ closedLaplaceTube d r)
    (k : ℕ) (v : Fin k → Fin d → ℂ) :
    laplaceSeries g ζ k v = ∑' y : Site d, laplaceTerm g ζ k y v :=
  (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => Fin d → ℂ) ℂ v).map_tsum
    (summable_norm_laplaceTerm hE hr hg hζ k).of_norm

/-- At a displacement `h` with `4 (d + 1) E ‖h‖ ≤ 1` the Taylor terms of a site add up to its term
in the transform. -/
private theorem hasSum_laplaceTerm (g : Site d → ℝ) (ζ h : Fin d → ℂ) (y : Site d) :
    HasSum (fun k => laplaceTerm g ζ k y fun _ => h)
      ((g y : ℂ) * Complex.exp (∑ i, (ζ i + h i) * (y i : ℂ))) := by
  have hexp : HasSum (fun k : ℕ => siteForm y h ^ k / (k.factorial : ℂ))
      (Complex.exp (siteForm y h)) := by
    simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (siteForm y h)
  have hval : (g y : ℂ) * Complex.exp (∑ i, (ζ i + h i) * (y i : ℂ)) =
      (g y : ℂ) * Complex.exp (∑ i, ζ i * (y i : ℂ)) * Complex.exp (siteForm y h) := by
    rw [siteForm_apply, mul_assoc, ← Complex.exp_add, ← sum_add_distrib]
    simp only [add_mul]
  rw [hval]
  refine (hexp.mul_left _).congr_fun fun k => ?_
  rw [laplaceTerm_apply, prod_const, card_univ, Fintype.card_fin]
  ring

private theorem hasFPowerSeriesOnBall_laplaceShift (hE : 0 < E) (hr : 2 * (d : ℝ) * r ≤ E⁻¹)
    (hg : Summable fun y => Real.exp (supNorm y / E) * |g y|) (hζ : ζ ∈ closedLaplaceTube d r) :
    HasFPowerSeriesOnBall (laplaceShift g) (laplaceSeries g ζ) ζ
      (ENNReal.ofReal (4 * ((d : ℝ) + 1) * E)⁻¹) := by
  set R : ℝ := (4 * ((d : ℝ) + 1) * E)⁻¹ with hR
  have hR0 : 0 < R := by positivity
  have hq : 2 * (d : ℝ) * E * R ≤ 1 / 2 := by
    rw [hR, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have hs := fun k => summable_norm_laplaceTerm hE hr hg hζ k
  have hbound : ∀ k y, ‖laplaceTerm g ζ k y‖ * R ^ k ≤
      (1 / 2) ^ k * (Real.exp (supNorm y / E) * |g y|) := fun k y => by
    calc ‖laplaceTerm g ζ k y‖ * R ^ k
        ≤ (2 * (d : ℝ) * E) ^ k * (Real.exp (supNorm y / E) * |g y|) * R ^ k :=
          mul_le_mul_of_nonneg_right (norm_laplaceTerm_le hE hr hζ k y) (by positivity)
      _ = (2 * (d : ℝ) * E * R) ^ k * (Real.exp (supNorm y / E) * |g y|) := by
          rw [mul_pow _ R]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq k) (by positivity)
  refine ⟨?_, ENNReal.ofReal_pos.2 hR0, fun {h} hh => ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound (r := R.toNNReal) _
      (∑' y, Real.exp (supNorm y / E) * |g y|) fun k => ?_
    rw [Real.coe_toNNReal _ hR0.le]
    calc ‖laplaceSeries g ζ k‖ * R ^ k ≤ (∑' y, ‖laplaceTerm g ζ k y‖) * R ^ k :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hs k)) (by positivity)
      _ = ∑' y, ‖laplaceTerm g ζ k y‖ * R ^ k := tsum_mul_right.symm
      _ ≤ ∑' y, Real.exp (supNorm y / E) * |g y| :=
          ((hs k).mul_right _).tsum_le_tsum (fun y => (hbound k y).trans
            (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))) hg
  · rw [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR0] at hh
    let a : ℕ → Site d → ℂ := fun k y => laplaceTerm g ζ k y fun _ => h
    have ha : Summable (Function.uncurry a) := by
      refine Summable.of_norm_bounded (Summable.mul_of_nonneg summable_geometric_two hg
        (fun _ => by positivity) fun _ => by positivity) fun q => ?_
      refine ((laplaceTerm g ζ q.1 q.2).le_opNorm fun _ => h).trans (le_trans ?_ (hbound q.1 q.2))
      rw [prod_const, card_univ, Fintype.card_fin]
      gcongr
    have hrow : ∀ k, laplaceSeries g ζ k (fun _ => h) = ∑' y, a k y := fun k =>
      laplaceSeries_apply hE hr hg hζ k _
    have hval : ∑' k, ∑' y, a k y = laplaceShift g (ζ + h) :=
      ha.tsum_comm.symm.trans (tsum_congr fun y => (hasSum_laplaceTerm g ζ h y).tsum_eq)
    simp only [hrow, ← hval]
    exact ha.prod.hasSum

/-- **The transform is analytic on the open tube.** -/
theorem contDiffOn_laplaceShift (hE : 0 < E) (hr : 2 * (d : ℝ) * r ≤ E⁻¹)
    (hg : Summable fun y => Real.exp (supNorm y / E) * |g y|) :
    ContDiffOn ℂ ⊤ (laplaceShift g) (laplaceTube d r) := by
  have han : AnalyticOnNhd ℂ (laplaceShift g) (laplaceTube d r) := fun ζ hζ =>
    (hasFPowerSeriesOnBall_laplaceShift hE hr hg
      (laplaceTube_subset_closedLaplaceTube d r hζ)).analyticAt
  exact han.contDiffOn (isOpen_laplaceTube d r).uniqueDiffOn

/-- The transform is analytic at every point of the open tube. -/
theorem contDiffAt_laplaceShift (hE : 0 < E) (hr : 2 * (d : ℝ) * r ≤ E⁻¹)
    (hg : Summable fun y => Real.exp (supNorm y / E) * |g y|) (hζ : ζ ∈ laplaceTube d r) :
    ContDiffAt ℂ ⊤ (laplaceShift g) ζ :=
  (contDiffOn_laplaceShift hE hr hg).contDiffAt ((isOpen_laplaceTube d r).mem_nhds hζ)

/-- **The derivatives of the transform**: differentiation in the directions `v₁, …, vₖ` multiplies
the term of the site `y` by `(v₁ · y) ⋯ (vₖ · y)`. -/
theorem iteratedFDeriv_laplaceShift (hE : 0 < E) (hr : 2 * (d : ℝ) * r ≤ E⁻¹)
    (hg : Summable fun y => Real.exp (supNorm y / E) * |g y|) (hζ : ζ ∈ closedLaplaceTube d r)
    (k : ℕ) (v : Fin k → Fin d → ℂ) :
    iteratedFDeriv ℂ k (laplaceShift g) ζ v =
      ∑' y : Site d, (g y : ℂ) * (∏ j, ∑ i, v j i * (y i : ℂ)) *
        Complex.exp (∑ i, ζ i * (y i : ℂ)) := by
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [(hasFPowerSeriesOnBall_laplaceShift hE hr hg hζ).iteratedFDeriv_eq_sum_of_completeSpace v]
  have hperm : ∀ σ : Equiv.Perm (Fin k),
      laplaceSeries g ζ k (fun i => v (σ i)) = laplaceSeries g ζ k v := fun σ => by
    rw [laplaceSeries_apply hE hr hg hζ, laplaceSeries_apply hE hr hg hζ]
    refine tsum_congr fun y => ?_
    rw [laplaceTerm_apply, laplaceTerm_apply, Equiv.prod_comp σ fun j => siteForm y (v j)]
  rw [sum_congr rfl fun σ _ => hperm σ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, laplaceSeries_apply hE hr hg hζ, ← tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [laplaceTerm_apply]
  simp only [siteForm_apply]
  field_simp

/-- The derivative of the transform. -/
theorem fderiv_laplaceShift (hE : 0 < E) (hr : 2 * (d : ℝ) * r ≤ E⁻¹)
    (hg : Summable fun y => Real.exp (supNorm y / E) * |g y|) (hζ : ζ ∈ closedLaplaceTube d r)
    (h : Fin d → ℂ) :
    fderiv ℂ (laplaceShift g) ζ h =
      ∑' y : Site d, (g y : ℂ) * (∑ i, h i * (y i : ℂ)) *
        Complex.exp (∑ i, ζ i * (y i : ℂ)) := by
  simpa using iteratedFDeriv_laplaceShift hE hr hg hζ 1 fun _ => h

/-- The derivative of the transform of a real kernel commutes with conjugation. -/
theorem fderiv_laplaceShift_star (hE : 0 < E) (hr : 2 * (d : ℝ) * r ≤ E⁻¹)
    (hg : Summable fun y => Real.exp (supNorm y / E) * |g y|) (hζ : ζ ∈ closedLaplaceTube d r)
    (h : Fin d → ℂ) :
    fderiv ℂ (laplaceShift g) (star ζ) (star h) = star (fderiv ℂ (laplaceShift g) ζ h) := by
  have hζs : star ζ ∈ closedLaplaceTube d r := fun i => by simpa using hζ i
  rw [fderiv_laplaceShift hE hr hg hζs, fderiv_laplaceShift hE hr hg hζ, tsum_star]
  refine tsum_congr fun y => ?_
  simp [← Complex.exp_conj]

/-- The Laplace sum along the line through the origin in the real direction `h` has at `0` the
derivative `∑ y, g y (h · y)`. -/
theorem hasDerivAt_tsum_mul_exp (hE : 0 < E)
    (hg : Summable fun y => Real.exp (supNorm y / E) * |g y|) (h : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ => ∑' y : Site d, g y * Real.exp (∑ i, s * h i * (y i : ℝ)))
      (∑' y : Site d, g y * ∑ i, h i * (y i : ℝ)) 0 := by
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ 2 * (d : ℝ) * r ≤ E⁻¹ := by
    refine ⟨(2 * ((d : ℝ) + 1) * E)⁻¹, by positivity, ?_⟩
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    field_simp
    linarith
  have h0 : (0 : Fin d → ℂ) ∈ laplaceTube d r := fun _ => by simpa using hr0
  have hd : HasDerivAt (fun s : ℂ => laplaceShift g (s • ofRealVec h))
      (fderiv ℂ (laplaceShift g) 0 (ofRealVec h)) ((0 : ℝ) : ℂ) := by
    have hF := ((contDiffAt_laplaceShift hE hr hg h0).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℂ => s • ofRealVec h) (ofRealVec h) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (ofRealVec h)
    rw [Complex.ofReal_zero]
    exact HasFDerivAt.comp_hasDerivAt (0 : ℂ) (by simpa using hF) hline
  have hre := hd.real_of_complex
  have hval : (fderiv ℂ (laplaceShift g) 0 (ofRealVec h)).re =
      ∑' y : Site d, g y * ∑ i, h i * (y i : ℝ) := by
    rw [fderiv_laplaceShift hE hr hg (laplaceTube_subset_closedLaplaceTube d r h0),
      ← Complex.ofReal_re (∑' y : Site d, g y * ∑ i, h i * (y i : ℝ)), Complex.ofReal_tsum]
    simp
  rw [hval] at hre
  refine hre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  have hs : (s : ℂ) • ofRealVec h = ofRealVec fun i => s * h i := by ext i; simp
  change _ = (laplaceShift g ((s : ℂ) • ofRealVec h)).re
  rw [hs, laplaceShift_ofRealVec, Complex.ofReal_re]

/-! ### Convolutions -/

/-- The transform turns convolutions into products. -/
theorem laplaceShift_addRingConvolution {f g : Site d → ℝ}
    (hf : Summable fun y => ‖(f y : ℂ) * Complex.exp (∑ i, ζ i * (y i : ℂ))‖)
    (hg : Summable fun y => ‖(g y : ℂ) * Complex.exp (∑ i, ζ i * (y i : ℂ))‖) :
    laplaceShift (f ⋆ᵣ₊ g) ζ = laplaceShift f ζ * laplaceShift g ζ := by
  let φ : Site d → ℂ := fun y => Complex.exp (∑ i, ζ i * (y i : ℂ))
  have hφ : ∀ a b, φ (a + b) = φ a * φ b := fun a b => by
    simp only [φ, ← Complex.exp_add, ← sum_add_distrib, Pi.add_apply, Int.cast_add, mul_add]
  have hform : ∀ k : Site d → ℝ, laplaceShift k ζ = ∑' y, (φ * fun x => (k x : ℂ)) y := fun k =>
    tsum_congr fun y => mul_comm _ _
  have hcast : (fun y => ((f ⋆ᵣ₊ g) y : ℂ)) = (fun x => (f x : ℂ)) ⋆ᵣ₊ fun x => (g x : ℂ) := by
    ext y
    simp only [addRingConvolution_apply, Complex.ofReal_tsum, Complex.ofReal_mul]
  rw [hform, hform f, hform g, hcast, Percolation.mul_addRingConvolution hφ]
  refine (Percolation.hasSum_addRingConvolution ?_ ?_).tsum_eq
  · simpa only [Pi.mul_apply, φ, mul_comm] using hf
  · simpa only [Pi.mul_apply, φ, mul_comm] using hg

end Percolation.Expansion
