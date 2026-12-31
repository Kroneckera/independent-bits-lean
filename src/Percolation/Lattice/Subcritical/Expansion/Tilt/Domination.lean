/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Gluing.Norm
public import Percolation.Lattice.Subcritical.Expansion.Scales
public import Percolation.Lattice.Subcritical.Halving
public import Percolation.Lattice.Subcritical.Renewal.Mass

/-!
# Renewal estimates for the tilts in all real directions

Outline: `GUIDE.md` §12.14a. A tilt `t` in the Wulff shape supports the decay norm at a real vector
`v` if `t · v = ξ(v)`. The renewal estimates of a tilt that supports the decay rate at a site use
only the lower bound `λ ≤ d ‖t‖`, which holds for `v ≠ 0` too. So the kernels of one step have the
exponential moment on the scale `E = cutLength d p` for the tilts in all real directions, and for
their displacements `t + u` with `|u i| ≤ 1 / (2 d E)`.

If the step kernel of a displaced tilt has mass less than one, the renewal equation bounds the mass
of all clusters. Therefore `(t + u) · w ≤ ξ(w)` for all `w` in the half-space `t · w > 0`.

* `Lattice.invCorrLength_le_mul_norm_of_dot_eq`: the lower bound `λ ≤ d ‖t‖`.
* `Lattice.IsSupportingTilt.tsum_exp_mul_tilted_direct_le`,
  `Lattice.IsSupportingTilt.tsum_exp_mul_renewalStep_le`: the renewal estimate.
* `Lattice.IsSupportingTilt.summable_renewalStep_mul_exp`: the step kernel of a displaced tilt.
* `Lattice.IsSupportingTilt.tsum_tiltWeight_mul_reach_le`: the mass of the rooted clusters.
* `Lattice.IsSupportingTilt.dot_le_decayNorm_of_tsum_lt_one`: the domination by the decay norm.
-/

@[expose] public section

open Filter Finset
open scoped ENNReal Topology

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval} {x : Site d} {t u : Fin d → ℝ}

/-- A tilt that attains the decay norm at a vector `v ≠ 0` has norm at least `λ / d`. -/
theorem invCorrLength_le_mul_norm_of_dot_eq {v : Fin d → ℝ} (hv : v ≠ 0)
    (htv : ∑ i, t i * v i = decayNorm p v) : invCorrLength d p ≤ d * ‖t‖ := by
  have hterm : ∀ i ∈ Finset.univ, t i * v i ≤ ‖t‖ * ‖v‖ := fun i _ =>
    (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul (norm_le_pi_norm t i)
      (norm_le_pi_norm v i) (abs_nonneg _) (norm_nonneg t)))
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hv)
  calc invCorrLength d p * ‖v‖ ≤ ∑ i, t i * v i :=
        (invCorrLength_mul_norm_le_decayNorm p v).trans_eq htv.symm
    _ ≤ d * (‖t‖ * ‖v‖) := by simpa using sum_le_card_nsmul univ _ _ hterm
    _ = d * ‖t‖ * ‖v‖ := (mul_assoc _ _ _).symm

/-- A tilt with `λ ≤ d ‖t‖` does not vanish below criticality. -/
theorem ne_zero_of_invCorrLength_le_mul_norm (hl : 0 < invCorrLength d p)
    (hn : invCorrLength d p ≤ d * ‖t‖) : t ≠ 0 := by
  rintro rfl
  simpa using hl.trans_le hn

/-! ### The multiplicative weight of a tilt -/

/-- The weight `exp (t · y)` of a site, as an extended nonnegative real. -/
noncomputable def tiltWeight (t : Fin d → ℝ) (y : Site d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (∑ i, t i * y i))

/-- The defining formula of `Lattice.tiltWeight`. -/
theorem tiltWeight_apply (t : Fin d → ℝ) (y : Site d) :
    tiltWeight t y = ENNReal.ofReal (Real.exp (∑ i, t i * y i)) :=
  rfl

/-- The weight of a tilt is multiplicative in the site. -/
theorem tiltWeight_add_site (t : Fin d → ℝ) (y z : Site d) :
    tiltWeight t (y + z) = tiltWeight t y * tiltWeight t z := by
  rw [tiltWeight, tiltWeight, tiltWeight, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
    ← sum_add_distrib]
  simp [mul_add]

/-- The weight of a displaced tilt splits into the two exponentials. -/
theorem exp_sum_add_mul (t u : Fin d → ℝ) (y : Site d) :
    Real.exp (∑ i, (t + u) i * y i) =
      Real.exp (∑ i, u i * y i) * Real.exp (∑ i, t i * y i) := by
  rw [← Real.exp_add, ← sum_add_distrib]
  exact congrArg Real.exp (sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring)

/-- The tilted real values of a finite kernel, as extended nonnegative reals. -/
theorem tiltWeight_mul_eq_ofReal {k : Site d → ℝ≥0∞} {y : Site d} (hk : k y ≠ ∞) :
    tiltWeight (t + u) y * k y =
      ENNReal.ofReal (Real.exp (∑ i, u i * y i) * tilted t k y) := by
  rw [tiltWeight, exp_sum_add_mul, tilted, ← mul_assoc,
    ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (∑ i, u i * (y i : ℝ)) * _),
    ENNReal.ofReal_toReal hk]

/-- **One renewal step, summed over the lattice.** If `K ≤ D + a ⋆ H` pointwise, the total masses
satisfy the same inequality with the product of the masses of `a` and `H`. -/
theorem tsum_le_add_mul_tsum {K D a H : Site d → ℝ≥0∞}
    (h : ∀ y, K y ≤ D y + ∑' z, a z * H (y - z)) :
    ∑' y, K y ≤ ∑' y, D y + (∑' z, a z) * ∑' y, H y := by
  refine (tsum_le_tsum h).trans_eq ?_
  rw [tsum_add, tsum_comm, ← ENNReal.tsum_mul_right]
  refine congrArg ((∑' y, D y) + ·) (tsum_congr fun z => ?_)
  rw [ENNReal.tsum_mul_left]
  exact congrArg (a z * ·) ((Equiv.subRight z).tsum_eq H)

/-- A finite mass with `M ≤ a + b M` and `b < 1` is at most `a / (1 - b)`. -/
private theorem le_ofReal_div_one_sub {M : ℝ≥0∞} (hM : M ≠ ∞) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hb1 : b < 1) (h : M ≤ ENNReal.ofReal a + ENNReal.ofReal b * M) :
    M ≤ ENNReal.ofReal (a / (1 - b)) := by
  rw [← ENNReal.ofReal_toReal hM] at h ⊢
  rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add ha (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (sub_pos.2 hb1)).2 (by linarith))

namespace IsSupportingTilt

/-! ### The renewal estimate -/

/-- **The tilted weight of the clusters without a clean site** strictly between `0` and `y` decays
exponentially in `y`. -/
theorem tilted_direct_le_exp (hl : 0 < invCorrLength d p) (ht : IsSupportingTilt p x t)
    (hn : invCorrLength d p ≤ d * ‖t‖) (c : Bool) (y : Site d) :
    tilted t ((tiltHeight t).direct p c) y ≤
      6 * Real.exp (-(supNorm y / decayScale d ⌈subcriticalScale d p⌉₊)) := by
  have hinv := inv_ceil_le_one_div d p
  obtain ⟨i₀, σ, hr⟩ :=
    exists_hasAxis_tiltHeight (ne_zero_of_invCorrLength_le_mul_norm hl hn)
  have h := exp_mul_direct_le hr (four_le_ceil_subcriticalScale hl)
    (hinv.trans (one_div_subcriticalScale_le d (pos_of_invCorrLength_pos hl)))
    (hinv.trans (one_div_subcriticalScale_le_one_sub hl)) (inv_ceil_le_invCorrLength hl)
    ((invCorrLength_le_subcriticalScale d p).trans (Nat.le_ceil _)) ht.norm_le hn
    (fun z => by rw [norm_mul_tiltHeight]; exact ht.exp_sum_mul_twoPoint_le_one z)
    (twoPoint_le_exp_neg_mul_supNorm p) y
  rw [norm_mul_tiltHeight] at h
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((mul_le_mul_right ((tiltHeight t).direct_le_direct_false p c y) _).trans h)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ENNReal.toReal_ofReal (by positivity)] at h'

/-- **The renewal estimate** in `ℝ≥0∞`, on the scale `E = cutLength d p`. -/
theorem tsum_ofReal_exp_mul_tilted_direct_le (hl : 0 < invCorrLength d p)
    (ht : IsSupportingTilt p x t) (hn : invCorrLength d p ≤ d * ‖t‖) (c : Bool) :
    ∑' y, ENNReal.ofReal (Real.exp (supNorm y / cutLength d p) *
      tilted t ((tiltHeight t).direct p c) y) ≤ ENNReal.ofReal (cutLength d p) := by
  obtain ⟨hME, hsum⟩ := two_mul_decayScale_le_cutLength hl
  have hbound := ht.tilted_direct_le_exp hl hn c
  set M : ℝ := ((decayScale d ⌈subcriticalScale d p⌉₊ : ℕ) : ℝ)
  have hM : 0 < M := by
    have h := le_decayScale (dim_pos_of_invCorrLength_pos hl) (four_le_ceil_subcriticalScale hl)
    have h' := pow_pos (show 0 < scaleBase d ⌈subcriticalScale d p⌉₊ by
      have := le_scaleBase (dim_pos_of_invCorrLength_pos hl) (four_le_ceil_subcriticalScale hl)
      omega) 4
    exact Nat.cast_pos.2 (by omega)
  have hterm : ∀ y : Site d, Real.exp (supNorm y / cutLength d p) *
      tilted t ((tiltHeight t).direct p c) y ≤ 6 * Real.exp (-(1 / (2 * M) * supNorm y)) := by
    intro y
    calc Real.exp (supNorm y / cutLength d p) * tilted t ((tiltHeight t).direct p c) y
        ≤ Real.exp (supNorm y / (2 * M)) * (6 * Real.exp (-(supNorm y / M))) :=
          mul_le_mul (Real.exp_le_exp.2 (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
            (by positivity) hME)) (hbound y) (tilted_nonneg t _ y) (Real.exp_nonneg _)
      _ = 6 * Real.exp (-(1 / (2 * M) * supNorm y)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          field_simp
          ring
  refine (tsum_le_tsum fun y => (ENNReal.ofReal_le_ofReal (hterm y)).trans_eq
    (ENNReal.ofReal_mul (by norm_num))).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (tsum_exp_neg_mul_supNorm_le d (by positivity)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ hsum)
  congr 3
  field_simp
  ring

/-- The clusters without a clean site have a finite exponential moment. -/
theorem summable_exp_mul_tilted_direct (hl : 0 < invCorrLength d p) (ht : IsSupportingTilt p x t)
    (hn : invCorrLength d p ≤ d * ‖t‖) (c : Bool) :
    Summable fun y => Real.exp (supNorm y / cutLength d p) *
      tilted t ((tiltHeight t).direct p c) y :=
  (ENNReal.summable_toReal ((ht.tsum_ofReal_exp_mul_tilted_direct_le hl hn c).trans_lt
    ENNReal.ofReal_lt_top).ne).congr fun y =>
      ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _) (tilted_nonneg t _ y))

/-- **The renewal estimate** `∑ exp (‖y‖ / E) exp (t · y) D(y) ≤ E`. -/
theorem tsum_exp_mul_tilted_direct_le (hl : 0 < invCorrLength d p) (ht : IsSupportingTilt p x t)
    (hn : invCorrLength d p ≤ d * ‖t‖) (c : Bool) :
    ∑' y, Real.exp (supNorm y / cutLength d p) * tilted t ((tiltHeight t).direct p c) y ≤
      cutLength d p := by
  have h := ht.tsum_ofReal_exp_mul_tilted_direct_le hl hn c
  rwa [← ENNReal.ofReal_tsum_of_nonneg
    (fun y => mul_nonneg (Real.exp_nonneg _) (tilted_nonneg t _ y))
    (ht.summable_exp_mul_tilted_direct hl hn c),
    ENNReal.ofReal_le_ofReal_iff (cutLength_pos d p).le] at h

/-- The kernel of one step with the exponential weight is dominated by the clusters without a clean
site. -/
private theorem exp_mul_renewalStep_le (t : Fin d → ℝ) (c : Bool) (y : Site d) :
    Real.exp (supNorm y / cutLength d p) * renewalStep p t c y ≤
      ((1 - p : ℝ) ^ (2 * d))⁻¹ * (Real.exp (supNorm y / cutLength d p) *
        tilted t ((tiltHeight t).direct p false) y) :=
  (mul_le_mul_of_nonneg_left (renewalStep_le p t c y) (Real.exp_nonneg _)).trans_eq
    (mul_left_comm _ _ _)

/-- The kernels of one step have a finite exponential moment. -/
theorem summable_exp_mul_renewalStep (hl : 0 < invCorrLength d p) (ht : IsSupportingTilt p x t)
    (hn : invCorrLength d p ≤ d * ‖t‖) (c : Bool) :
    Summable fun y => Real.exp (supNorm y / cutLength d p) * renewalStep p t c y :=
  ((ht.summable_exp_mul_tilted_direct hl hn false).mul_left _).of_nonneg_of_le
    (fun y => mul_nonneg (Real.exp_nonneg _) (renewalStep_nonneg p t c y))
    (exp_mul_renewalStep_le t c)

/-- The exponential moment of the kernels of one step is at most `stepLength d p`. -/
theorem tsum_exp_mul_renewalStep_le (hl : 0 < invCorrLength d p) (ht : IsSupportingTilt p x t)
    (hn : invCorrLength d p ≤ d * ‖t‖) (c : Bool) :
    ∑' y, Real.exp (supNorm y / cutLength d p) * renewalStep p t c y ≤ stepLength d p := by
  refine ((ht.summable_exp_mul_renewalStep hl hn c).tsum_le_tsum (exp_mul_renewalStep_le t c)
    ((ht.summable_exp_mul_tilted_direct hl hn false).mul_left _)).trans ?_
  rw [tsum_mul_left, stepLength]
  exact mul_le_mul (inv_one_sub_pow_le hl) (ht.tsum_exp_mul_tilted_direct_le hl hn false)
    (tsum_nonneg fun y => mul_nonneg (Real.exp_nonneg _) (tilted_nonneg t _ y))
    (pow_nonneg (subcriticalScale_pos d p).le _)

/-- The kernels of one step are summable. -/
theorem summable_renewalStep (hl : 0 < invCorrLength d p) (ht : IsSupportingTilt p x t)
    (hn : invCorrLength d p ≤ d * ‖t‖) (c : Bool) : Summable (renewalStep p t c) :=
  (ht.summable_exp_mul_renewalStep hl hn c).of_nonneg_of_le (renewalStep_nonneg p t c) fun y =>
    le_mul_of_one_le_left (renewalStep_nonneg p t c y) (one_le_cutWeight p y)

/-! ### Displaced tilts -/

/-- A small displacement of the tilt costs at most the exponential weight. -/
private theorem exp_sum_le_exp_supNorm (hd : 0 < d)
    (hu : ∀ i, |u i| ≤ (2 * (d : ℝ) * cutLength d p)⁻¹) (y : Site d) :
    Real.exp (∑ i, u i * y i) ≤ Real.exp (supNorm y / cutLength d p) :=
  Real.exp_le_exp.2 (((le_abs_self _).trans (Expansion.abs_dot_le_div_two_cutLength hd hu y)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (cutLength_pos d p)
      (by linarith [cutLength_pos d p])))

/-- The kernels of one step remain summable under a small displacement of the tilt. -/
theorem summable_renewalStep_mul_exp (hl : 0 < invCorrLength d p) (ht : IsSupportingTilt p x t)
    (hn : invCorrLength d p ≤ d * ‖t‖) (c : Bool)
    (hu : ∀ i, |u i| ≤ (2 * (d : ℝ) * cutLength d p)⁻¹) :
    Summable fun y => renewalStep p t c y * Real.exp (∑ i, u i * y i) :=
  (ht.summable_exp_mul_renewalStep hl hn c).of_nonneg_of_le
    (fun y => mul_nonneg (renewalStep_nonneg p t c y) (Real.exp_nonneg _)) fun y => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (exp_sum_le_exp_supNorm (dim_pos_of_invCorrLength_pos hl) hu y)
        (renewalStep_nonneg p t c y)

/-- The mass of the clusters without a clean site under a small displacement of the tilt. -/
theorem tsum_tiltWeight_mul_direct_le (hl : 0 < invCorrLength d p) (ht : IsSupportingTilt p x t)
    (hn : invCorrLength d p ≤ d * ‖t‖) (c : Bool)
    (hu : ∀ i, |u i| ≤ (2 * (d : ℝ) * cutLength d p)⁻¹) :
    ∑' y, tiltWeight (t + u) y * (tiltHeight t).direct p c y ≤ ENNReal.ofReal (cutLength d p) := by
  refine (tsum_le_tsum fun y => ?_).trans (ht.tsum_ofReal_exp_mul_tilted_direct_le hl hn c)
  rw [tiltWeight_mul_eq_ofReal ((tiltHeight t).direct_ne_top p c y)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (exp_sum_le_exp_supNorm (dim_pos_of_invCorrLength_pos hl) hu y) (tilted_nonneg t _ y))

/-- The mass of the kernel of one step under a small displacement of the tilt. -/
theorem tsum_tiltWeight_mul_segment (hl : 0 < invCorrLength d p) (ht : IsSupportingTilt p x t)
    (hn : invCorrLength d p ≤ d * ‖t‖) (c : Bool)
    (hu : ∀ i, |u i| ≤ (2 * (d : ℝ) * cutLength d p)⁻¹) :
    ∑' z, (ENNReal.ofReal (1 - p) ^ (2 * d))⁻¹ *
        (tiltWeight (t + u) z * (tiltHeight t).segment p c z) =
      ENNReal.ofReal (∑' z, renewalStep p t c z * Real.exp (∑ i, u i * z i)) := by
  have hq : (0 : ℝ) < 1 - p := sub_pos.2 (lt_one_of_invCorrLength_pos hl)
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun z => mul_nonneg (renewalStep_nonneg p t c z) (Real.exp_nonneg _))
    (ht.summable_renewalStep_mul_exp hl hn c hu)]
  refine tsum_congr fun z => ?_
  rw [tiltWeight_mul_eq_ofReal ((tiltHeight t).segment_ne_top p c z), ← ENNReal.ofReal_pow hq.le,
    ← ENNReal.ofReal_inv_of_pos (pow_pos hq _), ← ENNReal.ofReal_mul (by positivity), renewalStep]
  congr 1
  ring

/-- The rooted clusters whose end has height at most `R` have a finite mass under a small
displacement of the tilt: the tilt weighs at most `exp (‖t‖ R)`, and the displacement costs half of
the decay. -/
private theorem tsum_ite_tiltWeight_mul_reach_ne_top (hl : 0 < invCorrLength d p)
    (hu : ∀ i, |u i| ≤ (2 * (d : ℝ) * cutLength d p)⁻¹) (R : ℝ) :
    ∑' y, (if tiltHeight t y ≤ R then tiltWeight (t + u) y * (tiltHeight t).reach p true y
      else 0) ≠ ∞ := by
  have hd := dim_pos_of_invCorrLength_pos hl
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Real.exp (‖t‖ * R)))
    ENNReal.ofReal_ne_top) (le_trans ?_ (mul_le_mul_right
      (tsum_exp_neg_mul_supNorm_le d (half_pos hl)) _))
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun y => ?_
  split_ifs with hy
  swap
  · exact zero_le
  refine (mul_le_mul_right ((tiltHeight t).reach_le_twoPoint p true y) _).trans ?_
  rw [tiltWeight, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
    (twoPoint_le_exp_neg_mul_supNorm p y) (Real.exp_nonneg _)).trans ?_)
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hty : ∑ i, t i * (y i : ℝ) ≤ ‖t‖ * R :=
    (norm_mul_tiltHeight t y).symm.trans_le (mul_le_mul_of_nonneg_left hy (norm_nonneg t))
  have huy : ∑ i, u i * (y i : ℝ) ≤ invCorrLength d p / 2 * supNorm y :=
    calc ∑ i, u i * (y i : ℝ) ≤ supNorm y / (2 * cutLength d p) :=
          (le_abs_self _).trans (Expansion.abs_dot_le_div_two_cutLength hd hu y)
      _ = (2 * cutLength d p)⁻¹ * supNorm y := div_eq_inv_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (Expansion.inv_two_mul_cutLength_le hl)
          (Nat.cast_nonneg _)
  simp only [Pi.add_apply, add_mul, sum_add_distrib]
  linarith

/-- The renewal equation with the multiplicative weight of a tilt. -/
private theorem tiltWeight_mul_reach_eq (hp1 : p < 1) (s : Fin d → ℝ) (r : Height d) (c : Bool)
    (y : Site d) : tiltWeight s y * r.reach p c y = tiltWeight s y * r.direct p c y +
      ∑' z, (ENNReal.ofReal (1 - p) ^ (2 * d))⁻¹ * (tiltWeight s z * r.segment p c z) *
        (tiltWeight s (y - z) * r.reach p true (y - z)) := by
  rw [r.reach_eq hp1 c y, mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine congrArg (tiltWeight s y * r.direct p c y + ·) (tsum_congr fun z => ?_)
  rw [show tiltWeight s y = tiltWeight s z * tiltWeight s (y - z) by
    rw [← tiltWeight_add_site, add_sub_cancel]]
  ring

/-- **The mass of the rooted clusters.** If the kernel of one step of the displaced tilt has mass
`F < 1`, all rooted clusters together have mass at most `E / (1 - F)`. -/
theorem tsum_tiltWeight_mul_reach_le (hl : 0 < invCorrLength d p) (ht : IsSupportingTilt p x t)
    (hn : invCorrLength d p ≤ d * ‖t‖) (hu : ∀ i, |u i| ≤ (2 * (d : ℝ) * cutLength d p)⁻¹)
    (hF : ∑' y, renewalStep p t true y * Real.exp (∑ i, u i * y i) < 1) :
    ∑' y, tiltWeight (t + u) y * (tiltHeight t).reach p true y ≤
      ENNReal.ofReal (cutLength d p /
        (1 - ∑' y, renewalStep p t true y * Real.exp (∑ i, u i * y i))) := by
  set r := tiltHeight t
  set F := ∑' y, renewalStep p t true y * Real.exp (∑ i, u i * y i)
  have hF0 : 0 ≤ F := tsum_nonneg fun y =>
    mul_nonneg (renewalStep_nonneg p t true y) (Real.exp_nonneg _)
  let H : ℝ → Site d → ℝ≥0∞ := fun R y =>
    if r y ≤ R then tiltWeight (t + u) y * r.reach p true y else 0
  have hstep : ∀ R y, H R y ≤ tiltWeight (t + u) y * r.direct p true y +
      ∑' z, (ENNReal.ofReal (1 - p) ^ (2 * d))⁻¹ * (tiltWeight (t + u) z * r.segment p true z) *
        H R (y - z) := fun R y => by
    simp only [H]
    split_ifs with hy
    swap
    · exact zero_le
    rw [tiltWeight_mul_reach_eq (lt_one_of_invCorrLength_pos hl)]
    refine add_le_add_right (tsum_le_tsum fun z => ?_) _
    rcases le_or_gt (r z) 0 with hz | hz
    · have h0 : r.segment p true z = 0 := le_antisymm ((r.segment_le_direct p true z).trans
        ((r.direct_le_reach p true z).trans_eq (r.reach_eq_zero p true hz))) zero_le
      simp [h0]
    · rw [ite_eq_left (show r (y - z) ≤ R by rw [map_sub]; linarith)]
  have hbound : ∀ R, ∑' y, H R y ≤ ENNReal.ofReal (cutLength d p / (1 - F)) := fun R => by
    refine le_ofReal_div_one_sub (tsum_ite_tiltWeight_mul_reach_ne_top hl hu R)
      (cutLength_pos d p).le hF0 hF ((tsum_le_add_mul_tsum (hstep R)).trans ?_)
    rw [ht.tsum_tiltWeight_mul_segment hl hn true hu]
    exact add_le_add_left (ht.tsum_tiltWeight_mul_direct_le hl hn true hu) _
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => le_trans ?_ (hbound (∑ y ∈ s, |r y|))
  refine le_trans (sum_le_sum fun y hy => ?_) (sum_le_tsum s)
  exact (ite_eq_left ((le_abs_self (r y)).trans
    (single_le_sum (f := fun z => |r z|) (fun z _ => abs_nonneg _) hy))).ge

/-- If the kernel of one step of a displaced tilt has mass less than one, the displaced tilt keeps
the two-point function bounded on the sites of positive height. -/
theorem exists_exp_mul_twoPoint_le (hl : 0 < invCorrLength d p) (ht : IsSupportingTilt p x t)
    (hn : invCorrLength d p ≤ d * ‖t‖) (hu : ∀ i, |u i| ≤ (2 * (d : ℝ) * cutLength d p)⁻¹)
    (hF : ∑' y, renewalStep p t true y * Real.exp (∑ i, u i * y i) < 1) :
    ∃ C : ℝ, ∀ y : Site d, 0 < tiltHeight t y →
      Real.exp (∑ i, (t + u) i * y i) * twoPoint p 0 y ≤ C := by
  have hmass : ∑' y, tiltWeight (t + u) y * (tiltHeight t).reach p false y ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_add_mul_tsum
      (D := fun y => tiltWeight (t + u) y * (tiltHeight t).direct p false y)
      (a := fun z => (ENNReal.ofReal (1 - p) ^ (2 * d))⁻¹ *
        (tiltWeight (t + u) z * (tiltHeight t).segment p false z))
      (H := fun y => tiltWeight (t + u) y * (tiltHeight t).reach p true y) fun y =>
      (tiltWeight_mul_reach_eq (lt_one_of_invCorrLength_pos hl) (t + u) (tiltHeight t) false y).le)
    rw [ht.tsum_tiltWeight_mul_segment hl hn false hu]
    exact ENNReal.add_ne_top.2
      ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht.tsum_tiltWeight_mul_direct_le hl hn false hu),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (ht.tsum_tiltWeight_mul_reach_le hl hn hu hF))⟩
  have hfin : law d p {ω | (cluster ω (0 : Site d)).Infinite} = 0 :=
    (MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)).1
      (percProb_eq_zero_of_lt
        ((invCorrLength_pos_iff (dim_pos_of_invCorrLength_pos hl)).1 hl).2)
  refine ⟨(∑' y, tiltWeight (t + u) y * (tiltHeight t).reach p false y).toReal, fun y hy => ?_⟩
  have hle := ENNReal.toReal_mono hmass (le_tsum
    (f := fun z => tiltWeight (t + u) z * (tiltHeight t).reach p false z) y)
  rwa [Height.reach_false_of_pos _ hy, clusterMass_mem_clusterSites hfin, tiltWeight,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _) (twoPoint_nonneg p 0 y))] at hle

/-! ### Domination by the decay norm -/

/-- If the kernel of one step of the displaced tilt `t + u` has mass less than one, then `t + u` is
dominated by the rate of decay at the sites of positive height. -/
theorem dot_le_decayRate_of_tsum_lt_one (hl : 0 < invCorrLength d p) (ht : IsSupportingTilt p x t)
    (hn : invCorrLength d p ≤ d * ‖t‖) (hu : ∀ i, |u i| ≤ (2 * (d : ℝ) * cutLength d p)⁻¹)
    (hF : ∑' y, renewalStep p t true y * Real.exp (∑ i, u i * y i) < 1) {y : Site d}
    (hy : 0 < ∑ i, t i * (y i : ℝ)) : ∑ i, (t + u) i * (y i : ℝ) ≤ decayRate p y := by
  obtain ⟨C, hC⟩ := ht.exists_exp_mul_twoPoint_le hl hn hu hF
  have ht0 := norm_pos_iff.2 (ne_zero_of_invCorrLength_le_mul_norm hl hn)
  have hτ : ∀ n : ℕ, 0 < twoPoint p 0 (n • y) := fun n =>
    twoPoint_pos (pos_of_invCorrLength_pos hl) 0 _
  have hlog : ∀ n : ℕ, 0 < n →
      ∑ i, (t + u) i * (y i : ℝ) - Real.log C / n ≤ -Real.log (twoPoint p 0 (n • y)) / n := by
    intro n hn0
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    have hh : 0 < tiltHeight t (n • y) := by
      rw [map_nsmul, nsmul_eq_mul]
      exact mul_pos hn' (div_pos hy ht0)
    have h := Real.log_le_log (mul_pos (Real.exp_pos _) (hτ n)) (hC _ hh)
    rw [Real.log_mul (Real.exp_ne_zero _) (hτ n).ne', Real.log_exp] at h
    have hdot : ∑ i, (t + u) i * (((n • y) i : ℤ) : ℝ) = n * ∑ i, (t + u) i * (y i : ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp only [Pi.smul_apply, nsmul_eq_mul]; push_cast; ring
    rw [hdot] at h
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn']
    linarith
  have hlim : Tendsto (fun n : ℕ => ∑ i, (t + u) i * (y i : ℝ) - Real.log C / n) atTop
      (𝓝 (∑ i, (t + u) i * (y i : ℝ) - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [sub_zero] at hlim
  exact le_of_tendsto_of_tendsto hlim (tendsto_decayRate p y)
    ((eventually_gt_atTop 0).mono fun n hn0 => hlog n hn0)

/-- **Domination.** If the kernel of one step of the displaced tilt `t + u` has mass less than one,
`t + u` is dominated by the decay norm on the half-space `t · w > 0`. -/
theorem dot_le_decayNorm_of_tsum_lt_one (hl : 0 < invCorrLength d p) (ht : IsSupportingTilt p x t)
    (hn : invCorrLength d p ≤ d * ‖t‖) (hu : ∀ i, |u i| ≤ (2 * (d : ℝ) * cutLength d p)⁻¹)
    (hF : ∑' y, renewalStep p t true y * Real.exp (∑ i, u i * y i) < 1) {w : Fin d → ℝ}
    (hw : 0 < ∑ i, t i * w i) : ∑ i, (t + u) i * w i ≤ decayNorm p w := by
  let y : ℕ → Site d := fun n i => ⌊n * w i⌋
  let q : ℕ → Fin d → ℝ := fun n i => (n : ℝ)⁻¹ * y n i
  have hq : Tendsto q atTop (𝓝 w) := tendsto_inv_mul_floor w
  have hdot : ∀ s : Fin d → ℝ, Continuous fun v : Fin d → ℝ => ∑ i, s i * v i := fun s => by
    fun_prop
  have hscale : ∀ (s : Fin d → ℝ) (n : ℕ),
      ∑ i, s i * q n i = (n : ℝ)⁻¹ * ∑ i, s i * (y n i : ℝ) := fun s n => by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hnorm : ∀ n, decayNorm p (q n) = (n : ℝ)⁻¹ * decayRate p (y n) := fun n => by
    rw [← decayNorm_intCast p (y n), show q n = (n : ℝ)⁻¹ • fun i => (y n i : ℝ) from rfl,
      map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  refine le_of_tendsto_of_tendsto (((hdot (t + u)).tendsto w).comp hq)
    (((continuous_decayNorm p).tendsto w).comp hq) ?_
  filter_upwards [(((hdot t).tendsto w).comp hq).eventually (lt_mem_nhds hw)] with n hn0
  simp only [Function.comp_apply, hscale, hnorm] at hn0 ⊢
  exact mul_le_mul_of_nonneg_left (ht.dot_le_decayRate_of_tsum_lt_one hl hn hu hF
    (pos_of_mul_pos_right hn0 (by positivity))) (by positivity)

end IsSupportingTilt

end Percolation.Lattice
