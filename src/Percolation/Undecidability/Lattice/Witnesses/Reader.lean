/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Topology.Instances.Matrix
public import Percolation.Undecidability.Lattice.Witnesses.Clock

/-!
# Every integer point has witnesses

Outline: `GUIDE.md` §10.14.

Let `d ≥ 2`, `0 < p < p_c(ℤ^d)` and `k : σ → ℤ`. At the placements `Reader.ofSpacing k h₁ h` with a
fixed spacing `h₁` of the first clock, all tests of `Reader.Accepts` that involve the second clock
hold with room to spare as `h` tends to infinity, and the values read off tend to `k`.

* `Reader.exists_isBigO_ratio_ofSpacing`: the reading of the probe `i` at a fixed site `v` is
  `1 + κ (v_i - 1 / 2) / h⁴ + O(1 / h⁸)` with a constant `κ > 0`. So the readings are affine in `v`
  up to an error much smaller than their increments.
* `Reader.tendsto_exp_mul_inv_slope_ofSpacing`, `Reader.tendsto_exp_mul_ratio_sub_ofSpacing`: the
  inverse of the matrix of the increments has the order `h⁴`, which is small in comparison with
  `e ^ (K S) ≍ h⁵`; the errors of the affine approximation have the order `h⁻⁸`, which is small in
  comparison with `e ^ (-J S) ≍ h⁻⁶`.
* `Reader.tendsto_value_ofSpacing`: the values tend to `k`.

With `Percolation.Undecidability.Lattice.Tests.Complete` it follows that the reader is accepted at
suitable placements.
-/

@[expose] public section

open Asymptotics Filter
open scoped Topology

namespace Percolation.Lattice

variable {d : ℕ} [NeZero d] {σ : Type*} {p : unitInterval}

namespace Reader

variable (k : σ → ℤ) (h₁ : ℕ)

/-! ### Exact facts -/

/-- The labels of the grid of the witnesses are distinct. -/
theorem grid_ofSpacing_injective (h : ℕ) :
    Function.Injective (ofSpacing (d := d) k h₁ h).grid := fun z z' hz =>
  funext fun i => by simpa [ofSpacing] using congrFun hz i

/-- The origin of the witnesses is the site `0`. -/
@[simp]
theorem origin_ofSpacing (h : ℕ) : (ofSpacing (d := d) k h₁ h).origin = 0 := by
  ext i
  simp [origin_def, ofSpacing]

/-- The time of the witnesses is the time of their second clock. -/
theorem time_ofSpacing (h : ℕ) :
    (ofSpacing (d := d) k h₁ h).time p = (Clock.ofSpacing d h).time p :=
  rfl

/-- The grid of the witnesses is the standard one. -/
theorem grid_ofSpacing (h : ℕ) (z : Fin d → ℕ) :
    (ofSpacing (d := d) k h₁ h).grid z = fun i => (z i : ℤ) :=
  rfl

/-- The label of the unknown `j` is the point `k_j` of the first axis. -/
theorem var_ofSpacing (h : ℕ) (j : σ) : (ofSpacing (d := d) k h₁ h).var j = k j • step 0 :=
  rfl

private theorem grid_ofSpacing_add_single (h : ℕ) (z : Fin d → ℕ) (j : Fin d) :
    (ofSpacing (d := d) k h₁ h).grid (z + Pi.single j 1) =
      (ofSpacing (d := d) k h₁ h).grid z + step j := by
  ext i
  rcases eq_or_ne i j with rfl | hij
  · simp [ofSpacing]
  · simp [ofSpacing, step_of_ne hij, hij]

/-- The two probes of a pair are neighbours. -/
theorem twoPoint_probe_ofSpacing (h : ℕ) (i : Fin d) :
    twoPoint p ((ofSpacing (d := d) k h₁ h).probe i) ((ofSpacing (d := d) k h₁ h).probe' i) =
      twoPoint p 0 (step 0 : Site d) := by
  simp only [ofSpacing]
  rw [twoPoint_eq_zero_sub, add_sub_cancel_left, twoPoint_step_eq p i 0]

/-- Adjacent labels of the grid are neighbours. -/
theorem twoPoint_grid_ofSpacing (h : ℕ) (z : Fin d → ℕ) (j : Fin d) :
    twoPoint p ((ofSpacing (d := d) k h₁ h).grid z)
      ((ofSpacing (d := d) k h₁ h).grid (z + Pi.single j 1)) = twoPoint p 0 (step 0 : Site d) := by
  rw [grid_ofSpacing_add_single, twoPoint_eq_zero_sub, add_sub_cancel_left, twoPoint_step_eq p j 0]

/-! ### The scale -/

/-- The time of the second clock exceeds every bound that does not depend on its spacing. -/
theorem tendsto_time_sub_ofSpacing (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) (x : ℝ) :
    Tendsto (fun h => (ofSpacing (d := d) k h₁ h).time p - x) atTop atTop := by
  simpa only [sub_eq_add_neg, time_ofSpacing] using
    tendsto_atTop_add_const_right _ (-x) (Clock.tendsto_time_ofSpacing hd hp hpc)

/-- The probes are much farther from the origin than the distances in the second clock. -/
theorem tendsto_logDist_probe_sub_ofSpacing (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d)
    (i : Fin d) (s : ℤˣ) (z : Fin d → ℕ) (j : Fin d) :
    Tendsto (fun h => logDist p (ofSpacing (d := d) k h₁ h).origin
        ((ofSpacing (d := d) k h₁ h).probe j) -
      logDist p ((ofSpacing (d := d) k h₁ h).clock₂.sensor i s)
        ((ofSpacing (d := d) k h₁ h).clock₂.grid z)) atTop atTop := by
  have hl := invCorrLength_pos (by omega) hp hpc
  set l := invCorrLength d p
  set a := logDist p 0 (step i : Site d)
  set b := logDist p 0 (fun i => (z i : ℤ) : Site d)
  have ha : 0 ≤ a := logDist_nonneg _ _ _
  have hb : 0 ≤ b := logDist_nonneg _ _ _
  have hcast : Tendsto (fun h : ℕ => (h : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun h : ℕ => (l * h - (a + b)) * (h : ℝ) ^ 3) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-(a + b)) (hcast.const_mul_atTop hl)).atTop_mul_atTop₀
      ((tendsto_pow_atTop three_ne_zero).comp hcast)
  refine tendsto_atTop_mono' _ ((eventually_ge_atTop 1).mono fun h hh => ?_) hlim
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  -- the distance to the probe
  have h1 : l * h ^ 4 ≤ logDist p (ofSpacing (d := d) k h₁ h).origin
      ((ofSpacing (d := d) k h₁ h).probe j) := by
    have h := decayRate_sub_le_logDist p (0 : Site d) (h ^ 4 • step (j + 1))
    rw [sub_zero, decayRate_nsmul, decayRate_step] at h
    rw [origin_ofSpacing, mul_comm]
    exact_mod_cast h
  -- the distances in the clock
  have h2 : logDist p ((Clock.ofSpacing d h).sensor i s) 0 ≤ h ^ 3 * a := by
    have h3 : logDist p ((Clock.ofSpacing d h).sensor i s) 0 = logDist p 0 (h ^ 3 • step i) := by
      rw [logDist_eq_zero_sub, zero_sub, logDist, logDist, twoPoint_zero_neg]
      rcases Int.units_eq_one_or s with rfl | rfl
      · rw [← twoPoint_zero_neg p (h ^ 3 • step i)]
        congr 3
        ext j
        simp [Clock.ofSpacing]
      · congr 3
        ext j
        simp [Clock.ofSpacing]
    rw [h3]
    exact_mod_cast logDist_zero_nsmul_le hp (h ^ 3) (step i : Site d)
  have h4 : logDist p 0 ((Clock.ofSpacing d h).grid z) ≤ h * b := by
    rw [Clock.ofSpacing_grid]
    exact logDist_zero_nsmul_le hp h _
  have h5 := logDist_triangle p ((Clock.ofSpacing d h).sensor i s) 0 ((Clock.ofSpacing d h).grid z)
  have h6 : h * b ≤ (h : ℝ) ^ 3 * b :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hh' three_ne_zero) hb
  change _ ≤ _ - logDist p ((Clock.ofSpacing d h).sensor i s) ((Clock.ofSpacing d h).grid z)
  linarith

/-- The labels of the unknowns stay at a bounded distance from the origin. -/
theorem tendsto_mul_time_sub_logDist_var_ofSpacing (hd : 2 ≤ d) (hp : 0 < p)
    (hpc : p < criticalBias d) (j : σ) :
    Tendsto (fun h => rangeRate d * (ofSpacing (d := d) k h₁ h).time p -
      logDist p (ofSpacing (d := d) k h₁ h).origin ((ofSpacing (d := d) k h₁ h).var j))
      atTop atTop := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ : (0 : ℝ) < rangeRate d := by
    rw [rangeRate]
    push_cast
    have : (0 : ℝ) < d - 1 := by linarith
    positivity
  have h := tendsto_atTop_add_const_right _ (-logDist p 0 (k j • step 0 : Site d))
    ((Clock.tendsto_time_ofSpacing hd hp hpc).const_mul_atTop hδ)
  simpa only [sub_eq_add_neg, time_ofSpacing, origin_ofSpacing, var_ofSpacing] using h

/-- The exponentials of the time are powers of the spacing: for a rate `q` with
`q (d - 1) / 2 = n` the quotient `e ^ (q S) / h ^ n` converges, and so does `e ^ (-q S) h ^ n`. -/
private theorem exists_tendsto_exp_mul_time (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d)
    {q : ℝ} {n : ℕ} (hq : q * (((d : ℝ) - 1) / 2) = n) :
    ∃ c : ℝ, Tendsto (fun h : ℕ => Real.exp (q * (ofSpacing (d := d) k h₁ h).time p) *
        ((h : ℝ) ^ n)⁻¹) atTop (𝓝 c) ∧
      Tendsto (fun h : ℕ => Real.exp (-(q * (ofSpacing (d := d) k h₁ h).time p)) * (h : ℝ) ^ n)
        atTop (𝓝 c⁻¹) := by
  obtain ⟨c, hc⟩ := Clock.exists_tendsto_time_sub_ofSpacing hd hp hpc
  have h1 := (Real.continuous_exp.tendsto _).comp (hc.const_mul q)
  have h2 : ∀ h : ℕ, 0 < h → Real.exp (q * ((Clock.ofSpacing d h).time p -
      ((d : ℝ) - 1) / 2 * Real.log h)) =
        Real.exp (q * (ofSpacing (d := d) k h₁ h).time p) * ((h : ℝ) ^ n)⁻¹ := fun h hh => by
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh
    have h3 : (h : ℝ) ^ n = Real.exp (n * Real.log h) := by
      rw [Real.exp_natCast_mul, Real.exp_log hh']
    rw [h3, ← Real.exp_neg, ← Real.exp_add, ← hq, time_ofSpacing]
    congr 1
    ring
  refine ⟨Real.exp (q * c), h1.congr' ((eventually_gt_atTop 0).mono h2),
    (h1.inv₀ (Real.exp_pos _).ne').congr' ((eventually_gt_atTop 0).mono fun h hh => ?_)⟩
  simp only [Function.comp_apply]
  rw [h2 h hh, mul_inv, inv_inv, Real.exp_neg]

/-! ### The readings -/

private theorem ne_add_one (hd : 2 ≤ d) (i : Fin d) : i ≠ i + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  simp

/-- **The readings of the witnesses**: at a fixed site `v` the reading of the probe `i` is
`1 + κ (v_i - 1 / 2) / h⁴ + O(1 / h⁸)`. -/
theorem exists_isBigO_ratio_ofSpacing (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (i : Fin d) (v : Site d),
      (fun h : ℕ => (ofSpacing (d := d) k h₁ h).ratio p i v -
        (1 + κ * ((v i : ℝ) - 1 / 2) / (h : ℝ) ^ 4)) =O[atTop] fun h : ℕ => ((h : ℝ) ^ 8)⁻¹ := by
  obtain ⟨V, hV, hmain⟩ := exists_isBigO_twoPoint_div_sub hd hp hpc
  refine ⟨V⁻¹, inv_pos.2 hV, fun i v => ?_⟩
  have hi := ne_add_one hd i
  have h := (hmain (i + 1) (-v) (step i - v) (by simp [step_of_ne hi.symm])).comp_tendsto
    (tendsto_pow_atTop (α := ℕ) four_ne_zero)
  have hsum : ∑ j, (((-v) j : ℤ) : ℝ) ^ 2 - ∑ j, (((step i - v) j : ℤ) : ℝ) ^ 2 =
      2 * (v i - 1 / 2) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp only [Pi.neg_apply, Pi.sub_apply, step_self]
      push_cast
      ring
    · intro j _ hj
      simp [step_of_ne hj]
    · simp
  rw [hsum] at h
  refine (h.congr_left fun n => ?_).congr_right fun n => ?_
  · simp only [Function.comp_apply, ratio_def, ofSpacing]
    rw [twoPoint_comm p _ v, twoPoint_comm p (n ^ 4 • step (i + 1)) v, twoPoint_eq_zero_sub p v,
      twoPoint_eq_zero_sub p v (n ^ 4 • step (i + 1)), add_sub_assoc, ← sub_eq_add_neg]
    push_cast
    field_simp
  · simp only [Function.comp_apply]
    push_cast
    ring

/-- The increments of the readings are linear in the displacement, up to `O(1 / h⁸)`. -/
private theorem exists_isBigO_ratio_sub (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (i : Fin d) (u v : Site d),
      (fun h : ℕ => (ofSpacing (d := d) k h₁ h).ratio p i u -
        (ofSpacing (d := d) k h₁ h).ratio p i v - κ * ((u i : ℝ) - v i) / (h : ℝ) ^ 4) =O[atTop]
          fun h : ℕ => ((h : ℝ) ^ 8)⁻¹ := by
  obtain ⟨κ, hκ, h⟩ := exists_isBigO_ratio_ofSpacing k h₁ hd hp hpc
  refine ⟨κ, hκ, fun i u v => ((h i u).sub (h i v)).congr_left fun n => ?_⟩
  ring

/-- The increments of the readings on the grid of the witnesses. -/
private theorem slope_ofSpacing (h : ℕ) (i j : Fin d) : (ofSpacing (d := d) k h₁ h).slope p i j =
    (ofSpacing (d := d) k h₁ h).ratio p i (step j) - (ofSpacing (d := d) k h₁ h).ratio p i 0 := by
  rw [slope_apply, origin_ofSpacing]
  congr 2
  ext l
  simp [ofSpacing, step_apply, Pi.single_apply]

/-- The rescaled increments of the readings converge. -/
private theorem exists_tendsto_mul_ratio_sub (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (i : Fin d) (u v : Site d),
      Tendsto (fun h : ℕ => (h : ℝ) ^ 4 * ((ofSpacing (d := d) k h₁ h).ratio p i u -
        (ofSpacing (d := d) k h₁ h).ratio p i v)) atTop (𝓝 (κ * ((u i : ℝ) - v i))) := by
  obtain ⟨κ, hκ, h⟩ := exists_isBigO_ratio_sub k h₁ hd hp hpc
  refine ⟨κ, hκ, fun i u v => ?_⟩
  have h1 := (isBigO_refl (fun h : ℕ => (h : ℝ) ^ 4) atTop).mul (h i u v)
  have h2 : Tendsto (fun h : ℕ => (h : ℝ) ^ 4 * ((h : ℝ) ^ 8)⁻¹) atTop (𝓝 0) := by
    have h3 : Tendsto (fun h : ℕ => ((h : ℝ) ^ 4)⁻¹) atTop (𝓝 0) :=
      ((tendsto_pow_atTop four_ne_zero).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    refine h3.congr' ((eventually_gt_atTop 0).mono fun h hh => ?_)
    have : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
    field_simp
  have h4 := (h1.trans_tendsto h2).add_const (κ * ((u i : ℝ) - v i))
  rw [zero_add] at h4
  refine h4.congr' ((eventually_gt_atTop 0).mono fun h hh => ?_)
  have : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp
  ring

/-- The matrix of the increments, multiplied by `h⁴`, tends to a multiple of the identity, and so
does its inverse. -/
private theorem exists_tendsto_slope (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    ∃ κ : ℝ, 0 < κ ∧ (∀ (i : Fin d) (u v : Site d),
      Tendsto (fun h : ℕ => (h : ℝ) ^ 4 * ((ofSpacing (d := d) k h₁ h).ratio p i u -
        (ofSpacing (d := d) k h₁ h).ratio p i v)) atTop (𝓝 (κ * ((u i : ℝ) - v i)))) ∧
      (∀ᶠ h in atTop, ((ofSpacing (d := d) k h₁ h).slope p).det ≠ 0) ∧
      Tendsto (fun h : ℕ => ((h : ℝ) ^ 4)⁻¹ • ((ofSpacing (d := d) k h₁ h).slope p)⁻¹) atTop
        (𝓝 (κ⁻¹ • 1)) := by
  obtain ⟨κ, hκ, hratio⟩ := exists_tendsto_mul_ratio_sub (p := p) k h₁ hd hp hpc
  have hM : Tendsto (fun h : ℕ => (h : ℝ) ^ 4 • (ofSpacing (d := d) k h₁ h).slope p) atTop
      (𝓝 (κ • 1)) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    convert hratio i (step j) 0 using 2
    · rw [Matrix.smul_apply, slope_ofSpacing, smul_eq_mul]
    · simp [Matrix.one_apply, step_apply]
  have hdet : (κ • (1 : Matrix (Fin d) (Fin d) ℝ)).det ≠ 0 := by
    simp [hκ.ne']
  have h1 : ∀ᶠ h : ℕ in atTop, ((ofSpacing (d := d) k h₁ h).slope p).det ≠ 0 := by
    filter_upwards [((continuous_id.matrix_det.tendsto _).comp hM).eventually_ne hdet] with h hh h0
    exact hh (by simp [h0])
  have h2 : Tendsto (fun h : ℕ => ((h : ℝ) ^ 4 • (ofSpacing (d := d) k h₁ h).slope p)⁻¹) atTop
      (𝓝 (κ • 1)⁻¹) :=
    (continuousAt_matrix_inv _ (by simpa using continuousAt_inv₀ hdet)).tendsto.comp hM
  refine ⟨κ, hκ, hratio, h1, ?_⟩
  have h3 : (κ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = κ⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by simp [hκ.ne'])
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [h1, eventually_gt_atTop 0] with h hh hpos
  have hh4 : (h : ℝ) ^ 4 ≠ 0 := by positivity
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hh4, one_smul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hh)]

/-! ### The limits of the tests -/

/-- The matrix of the increments is eventually invertible. -/
theorem eventually_det_slope_ofSpacing_ne_zero (hd : 2 ≤ d) (hp : 0 < p)
    (hpc : p < criticalBias d) :
    ∀ᶠ h in atTop, ((ofSpacing (d := d) k h₁ h).slope p).det ≠ 0 := by
  obtain ⟨κ, -, -, h, -⟩ := exists_tendsto_slope (p := p) k h₁ hd hp hpc
  exact h

omit [NeZero d] in
private theorem cast_slopeRate_mul (hd : 2 ≤ d) :
    (slopeRate d : ℝ) * (((d : ℝ) - 1) / 2) = (5 : ℕ) := by
  have : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [slopeRate]
  push_cast
  field_simp
  norm_num

omit [NeZero d] in
private theorem cast_fitRate_mul (hd : 2 ≤ d) :
    (fitRate d : ℝ) * (((d : ℝ) - 1) / 2) = (6 : ℕ) := by
  have : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [fitRate]
  push_cast
  field_simp
  norm_num

/-- The inverse of the matrix of the increments is much smaller than `e ^ (K S)`. -/
theorem tendsto_exp_mul_inv_slope_ofSpacing (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d)
    (i j : Fin d) :
    Tendsto (fun h => Real.exp (-(slopeRate d * (ofSpacing (d := d) k h₁ h).time p)) *
      ((ofSpacing (d := d) k h₁ h).slope p)⁻¹ i j) atTop (𝓝 0) := by
  obtain ⟨c, -, hc⟩ := exists_tendsto_exp_mul_time (p := p) k h₁ hd hp hpc (cast_slopeRate_mul hd)
  obtain ⟨κ, -, -, -, h⟩ := exists_tendsto_slope (p := p) k h₁ hd hp hpc
  have h1 := (hc.mul (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j)).mul
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [mul_zero] at h1
  refine h1.congr' ((eventually_gt_atTop 0).mono fun h hh => ?_)
  have : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [Matrix.smul_apply, smul_eq_mul]
  field_simp

/-- The errors of the affine approximation of the readings are `O(1 / h⁸)`. -/
private theorem isBigO_ratio_sub_sum (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d)
    (i : Fin d) (z : Fin d → ℕ) :
    (fun h : ℕ => (ofSpacing (d := d) k h₁ h).ratio p i ((ofSpacing (d := d) k h₁ h).grid z) -
      (ofSpacing (d := d) k h₁ h).ratio p i (ofSpacing (d := d) k h₁ h).origin -
      ∑ j, (ofSpacing (d := d) k h₁ h).slope p i j * z j) =O[atTop]
        fun h : ℕ => ((h : ℝ) ^ 8)⁻¹ := by
  obtain ⟨κ, -, h⟩ := exists_isBigO_ratio_sub (p := p) k h₁ hd hp hpc
  refine ((h i (fun l => z l) 0).sub (IsBigO.fun_sum (s := Finset.univ) fun j _ =>
    (h i (step j) 0).const_mul_left (z j))).congr_left fun n => ?_
  -- the linear parts cancel
  have hlin : ∑ j, (z j : ℝ) * (κ * ((step j : Site d) i : ℝ) / (n : ℝ) ^ 4) =
      κ * z i / (n : ℝ) ^ 4 := by
    rw [Finset.sum_eq_single i]
    · simp
      ring
    · intro j _ hj
      simp [step_of_ne hj.symm]
    · simp
  simp only [mul_sub (z _ : ℝ) (_ - _), Finset.sum_sub_distrib, hlin, slope_ofSpacing,
    origin_ofSpacing, grid_ofSpacing, mul_comm (_ - _) (z _ : ℝ), Pi.zero_apply, Int.cast_zero,
    Int.cast_natCast, sub_zero]
  ring

/-- The errors of the affine approximation of the readings are much smaller than `e ^ (-J S)`. -/
theorem tendsto_exp_mul_ratio_sub_ofSpacing (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d)
    (i : Fin d) (z : Fin d → ℕ) :
    Tendsto (fun h => Real.exp (fitRate d * (ofSpacing (d := d) k h₁ h).time p) *
      ((ofSpacing (d := d) k h₁ h).ratio p i ((ofSpacing (d := d) k h₁ h).grid z) -
        (ofSpacing (d := d) k h₁ h).ratio p i (ofSpacing (d := d) k h₁ h).origin -
        ∑ j, (ofSpacing (d := d) k h₁ h).slope p i j * z j)) atTop (𝓝 0) := by
  obtain ⟨c, hc, -⟩ := exists_tendsto_exp_mul_time (p := p) k h₁ hd hp hpc (cast_fitRate_mul hd)
  have h1 : Tendsto (fun h : ℕ => (h : ℝ) ^ 6 * ((h : ℝ) ^ 8)⁻¹) atTop (𝓝 0) := by
    have h2 : Tendsto (fun h : ℕ => ((h : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    refine h2.congr' ((eventually_gt_atTop 0).mono fun h hh => ?_)
    have : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
    field_simp
  have h3 := hc.mul (((isBigO_refl (fun n : ℕ => (n : ℝ) ^ 6) atTop).mul
    (isBigO_ratio_sub_sum (p := p) k h₁ hd hp hpc i z)).trans_tendsto h1)
  rw [mul_zero] at h3
  refine h3.congr' ((eventually_gt_atTop 0).mono fun h hh => ?_)
  have : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp

/-- **The values of the witnesses tend to the given point.** -/
theorem tendsto_value_ofSpacing (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) (j : σ) :
    Tendsto (fun h => (ofSpacing (d := d) k h₁ h).value p j) atTop (𝓝 (k j)) := by
  obtain ⟨κ, hκ, hratio, -, h⟩ := exists_tendsto_slope (p := p) k h₁ hd hp hpc
  have h1 := tendsto_finsetSum Finset.univ fun i _ =>
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h 0) i).mul (hratio i (k j • step 0) 0)
  have h2 : ∑ i : Fin d, (κ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 i *
      (κ * (((k j • step 0 : Site d) i : ℝ) - ((0 : Site d) i : ℤ))) = k j := by
    rw [Finset.sum_eq_single 0]
    · simp [hκ.ne']
    · intro i _ hi
      simp [Matrix.one_apply_ne hi.symm]
    · simp
  rw [h2] at h1
  refine h1.congr' ((eventually_gt_atTop 0).mono fun h hh => ?_)
  have : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  beta_reduce
  rw [value_def, Matrix.mulVec, dotProduct, origin_ofSpacing, var_ofSpacing]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  field_simp

end Reader

end Percolation.Lattice
