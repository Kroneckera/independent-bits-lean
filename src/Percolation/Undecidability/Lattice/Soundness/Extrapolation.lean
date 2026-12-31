/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.Soundness.TiltedQuotient

/-!
# The frequent steps of the grid of the reader

Outline: `GUIDE.md` §10.13.

Consider an accepted reader whose steps have length at most `L`. Let `S` be its time, let `Z` be the
base of the powers of `Reader.ScaleBounds`, and let `A` be the matrix of the increments of the
readings on its grid.

* `Reader.Accepts.exists_frequentSteps`: there is an invertible integer matrix `U`, with entries at
  most `L`, such that the readings `R_i(O + U z)` are within a power of `Z` times `e^{-J S}` of
  `R_i(O) + (A z)_i`. The columns of `U` are the most frequent steps of the grid in each direction.
-/

@[expose] public section

open Finset MvPolynomial

namespace Percolation.Lattice.Reader

/-! ### A numerical estimate -/

private theorem step_numeric {Z ν : ℝ} {s q e₁ b w ρ : ℕ} (hZ : 4 ≤ Z) (hν : 0 ≤ ν) :
    (Z ^ w) ^ 2 * (s * (ρ : ℝ) ^ q *
        ((Z ^ w) ^ 2 * (2 * ν) + 3 * (2 + Z ^ b) * Z ^ w * (Z ^ e₁ * ν)) +
          3 * (2 + Z ^ b) * Z ^ w * (Z ^ e₁ * ν)) ≤
      Z ^ (s + q * ρ + 4 * w + b + 4 + e₁) * ν := by
  have hZ2 : 2 ≤ Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hpow : ∀ {m n : ℕ}, m ≤ n → Z ^ m * ν ≤ Z ^ n * ν := fun h =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hZ1 h) hν
  -- both summands are at most `X`, and the factor in front of them is at most `Y`
  set X := Z ^ (2 * w + b + 2 + e₁) * ν with hX
  set Y := Z ^ (s + q * ρ) with hY
  have hX0 : 0 ≤ X := by positivity
  have hY1 : 1 ≤ Y := one_le_pow₀ hZ1
  have h1 : 3 * (2 + Z ^ b) * Z ^ w * (Z ^ e₁ * ν) ≤ X := by
    have hb : 3 * (2 + Z ^ b) ≤ Z ^ 2 * Z ^ b :=
      calc 3 * (2 + Z ^ b) ≤ 4 ^ 2 * Z ^ b := by linarith [one_le_pow₀ (n := b) hZ1]
        _ ≤ Z ^ 2 * Z ^ b := by gcongr
    calc _ ≤ Z ^ 2 * Z ^ b * Z ^ w * (Z ^ e₁ * ν) := by gcongr
      _ = Z ^ (b + 2 + w + e₁) * ν := by ring
      _ ≤ X := hpow (by lia)
  have h2 : (Z ^ w) ^ 2 * (2 * ν) ≤ X := by
    calc _ ≤ (Z ^ w) ^ 2 * (Z * ν) := by gcongr
      _ = Z ^ (2 * w + 1) * ν := by ring
      _ ≤ X := hpow (by lia)
  have h3 : s * (ρ : ℝ) ^ q ≤ Y := by
    calc s * (ρ : ℝ) ^ q ≤ Z ^ s * (Z ^ ρ) ^ q := by
          gcongr
          · linarith [natCast_add_one_le_pow hZ2 s]
          · linarith [natCast_add_one_le_pow hZ2 ρ]
      _ = Y := by rw [hY, ← pow_mul, ← pow_add, Nat.mul_comm ρ q]
  calc _ ≤ (Z ^ w) ^ 2 * (Y * (X + X) + X) := by gcongr
    _ ≤ (Z ^ w) ^ 2 * (Y * (X + X) + Y * X) := by
        gcongr
        exact le_mul_of_one_le_left hX0 hY1
    _ = (Z ^ w) ^ 2 * (3 * (Y * X)) := by ring
    _ ≤ (Z ^ w) ^ 2 * (Z * (Y * X)) := by
        gcongr
        linarith
    _ = Z ^ (s + q * ρ + 4 * w + b + 3 + e₁) * ν := by
        rw [hX, hY]
        ring
    _ ≤ _ := hpow (by lia)

variable {d : ℕ}

/-! ### The rates -/

/-- The margin `J - K - 2 δ` of the rates of the reader. -/
theorem one_div_le_rate (hd : 2 ≤ d) :
    1 / (4 * timeConst d * d : ℝ) ≤ fitRate d - slopeRate d - 2 * rangeRate d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (0 : ℝ) < d - 1 := by linarith
  have hC : (1 : ℝ) ≤ timeConst d := by exact_mod_cast one_le_timeConst d
  have h1 : (fitRate d - slopeRate d - 2 * rangeRate d : ℝ) = 7 / (4 * (d - 1)) := by
    rw [fitRate, slopeRate, rangeRate]
    push_cast
    field_simp
    norm_num
  rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [le_mul_of_one_le_left (zero_le_two.trans hd') hC]

/-- The rate `δ` is nonnegative. -/
theorem rangeRate_nonneg (hd : 2 ≤ d) : 0 ≤ (rangeRate d : ℝ) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (0 : ℝ) < d - 1 := by linarith
  rw [rangeRate]
  push_cast
  positivity

/-- The rate `δ` is at most `1`. -/
theorem rangeRate_le_one (hd : 2 ≤ d) : (rangeRate d : ℝ) ≤ 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [rangeRate]
  push_cast
  rw [div_le_one (by linarith)]
  linarith

/-- The rate `K` is nonnegative. -/
theorem slopeRate_nonneg (hd : 2 ≤ d) : 0 ≤ (slopeRate d : ℝ) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (0 : ℝ) < d - 1 := by linarith
  rw [slopeRate]
  push_cast
  positivity

variable {σ : Type*} {p : unitInterval} {a : Reader d σ} {w : ℝ} {L r H : ℕ} {Z : ℝ}

/-! ### Bounds of the readings -/

/-- The readings are positive and at most `B ^ (d L)`. -/
theorem ratio_mem (hp : 0 < p) (i : Fin d) (hL : supNorm (a.probe' i - a.probe i) ≤ L)
    (V : Site d) : 0 < a.ratio p i V ∧ a.ratio p i V ≤ subcriticalScale d p ^ (d * L) := by
  have h1 := twoPoint_pos hp (a.probe i) V
  have h2 := twoPoint_pos hp 0 (a.probe' i - a.probe i)
  refine ⟨div_pos (twoPoint_pos hp _ _) h1, ?_⟩
  have h3 := twoPoint_mul_twoPoint_le p (a.probe i) (a.probe' i) V
  rw [twoPoint_eq_zero_sub p (a.probe i) (a.probe' i)] at h3
  refine le_trans ?_ (inv_twoPoint_le_pow hp hL)
  rw [ratio, div_le_iff₀ h1, ← div_eq_inv_mul, le_div_iff₀' h2]
  exact h3

variable [NeZero d]

/-- The increments of the readings are at most `Z ^ (d L)`. -/
theorem ScaleBounds.abs_slope_le (hs : ScaleBounds p a L r H Z) (hp : 0 < p) {i : Fin d}
    (hL : supNorm (a.probe' i - a.probe i) ≤ L) (j : Fin d) : |a.slope p i j| ≤ Z ^ (d * L) := by
  have h1 := ratio_mem hp i hL (a.grid (Pi.single j 1))
  have h2 := ratio_mem hp i hL a.origin
  have h3 := pow_le_pow_left₀ (subcriticalScale_pos d p).le hs.scale_le (d * L)
  rw [slope_apply, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The readings at the origin are at most `Z ^ (d L)`. -/
theorem ScaleBounds.abs_ratio_origin_le (hs : ScaleBounds p a L r H Z) (hp : 0 < p) {i : Fin d}
    (hL : supNorm (a.probe' i - a.probe i) ≤ L) : |a.ratio p i a.origin| ≤ Z ^ (d * L) := by
  have h2 := ratio_mem hp i hL a.origin
  rw [abs_of_pos h2.1]
  exact h2.2.trans (pow_le_pow_left₀ (subcriticalScale_pos d p).le hs.scale_le (d * L))

/-- Powers of `Z` are absorbed by every exponential `e^{c S}` with `c ≥ 1 / (4 C₁ d)`. -/
theorem ScaleBounds.pow_mul_exp_le_one (hs : ScaleBounds p a L r H Z) {n : ℕ}
    (hn : n ≤ totalExp d L r) {c : ℝ} (hc : 1 / (4 * timeConst d * d) ≤ c) :
    Z ^ n * Real.exp (-(c * a.time p)) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  calc Z ^ n ≤ Z ^ totalExp d L r := pow_le_pow_right₀ hs.one_le hn
    _ ≤ Real.exp (a.time p / (4 * timeConst d * d)) := hs.pow_le
    _ ≤ Real.exp (c * a.time p) := by
        refine Real.exp_le_exp.2 ?_
        rw [div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_right hc hs.time_pos.le

/-! ### The frequent steps -/

omit [NeZero d] in
private theorem abs_apply_le {x : Site d} {n : ℕ} (h : supNorm x ≤ n) (i : Fin d) : |x i| ≤ n := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (natAbs_le_supNorm x i).trans h

omit [NeZero d] in
private theorem supNorm_le_of_abs_le {x : Site d} {n : ℕ} (h : ∀ i, |x i| ≤ n) : supNorm x ≤ n :=
  supNorm_le_iff.2 fun i => by
    have := h i
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this

omit [NeZero d] in
/-- The box of radius `radius d L` contains the walks used by the reader. -/
theorem mul_le_radius {k : ℕ} (hk : k ≤ gridSide d L + fitDegree d + 1) :
    d * L * k ≤ radius d L := by
  rw [radius]
  exact ((Nat.mul_le_mul_left _ hk).trans (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)

/-- For each direction `j` some step `u j` of the grid is so frequent that the increments of all
readings along it are nearly `A i j` at many sites of a box. -/
private theorem Accepts.exists_frequent {m M : ℕ}
    (h : a.Accepts p w m (gridSide d L) M H) (hsh : a.IsShort (gridSide d L) L) (j : Fin d) :
    ∃ u : Site d, supNorm u ≤ L ∧ ∃ S : Finset (Site d),
      2 * fitDegree d * (2 * (d * L * gridSide d L) + 1) ^ (d - 1) < #S ∧
      ∀ y ∈ S, supNorm y ≤ d * L * gridSide d L ∧ supNorm (y + u) ≤ radius d L ∧
        ∀ i, |a.ratio p i (a.origin + (y + u)) - a.ratio p i (a.origin + y) - a.slope p i j| ≤
          2 * Real.exp (-(fitRate d * a.time p)) := by
  have hinj : Set.InjOn (fun z => a.grid z - a.origin) {z | ∀ i, z i ≤ gridSide d L} :=
    fun z hz z' hz' hzz => h.grid_injOn hz hz' (sub_left_injective hzz)
  have hstep : ∀ z, (∀ i, z i ≤ gridSide d L) → ∀ j, z j < gridSide d L →
      ∀ i, |(a.grid (z + Pi.single j 1) - a.origin) i - (a.grid z - a.origin) i| ≤ L :=
    fun z hz j hzj i => by
      rw [← Pi.sub_apply, sub_sub_sub_cancel_right]
      exact abs_apply_le (hsh.grid_le z hz j hzj) i
  obtain ⟨u, hu, S, hcard, hS⟩ := exists_frequent_increment hinj hstep
    (frequentIncrementSide_spec (m := 2 * fitDegree d) le_rfl) j
  refine ⟨u, supNorm_le_of_abs_le hu, S, hcard, fun y hy => ?_⟩
  obtain ⟨hy0, z, hz, hzj, rfl, hzu⟩ := hS y hy
  have hy0' : supNorm (a.grid z - a.origin) ≤ d * L * gridSide d L :=
    supNorm_le_of_abs_le fun k => by simpa [origin] using hy0 k
  have hz' : ∀ k, (z + Pi.single j 1 : Fin d → ℕ) k ≤ gridSide d L := fun k => by
    rcases eq_or_ne k j with rfl | hk
    · simpa using hzj
    · simpa [hk] using hz k
  refine ⟨hy0', ?_, fun i => ?_⟩
  · calc supNorm (a.grid z - a.origin + u) ≤ d * L * gridSide d L + d * L :=
          (supNorm_add_le _ u).trans (Nat.add_le_add hy0' ((supNorm_le_of_abs_le hu).trans
            (Nat.le_mul_of_pos_left L (NeZero.pos d))))
      _ = d * L * (gridSide d L + 1) := (Nat.mul_succ _ _).symm
      _ ≤ radius d L := mul_le_radius (by lia)
  · rw [← hzu, add_sub_cancel, add_sub_cancel]
    have h1 := abs_lt.1 (h.abs_ratio_sub_lt i z hz)
    have h2 := abs_lt.1 (h.abs_ratio_sub_lt i _ hz')
    have h3 : ∑ k, a.slope p i k * (((z + Pi.single j 1 : Fin d → ℕ) k : ℕ) : ℝ) =
        ∑ k, a.slope p i k * z k + a.slope p i j := by
      simp [mul_add, sum_add_distrib, Pi.single_apply]
    rw [h3] at h2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The increments of the readings along a frequent step are the same on the box of radius
`radius d L`. -/
private theorem ScaleBounds.abs_step_sub_le (hd : 2 ≤ d) (hl : 0 < invCorrLength d p) (hL : 1 ≤ L)
    (hs : ScaleBounds p a L r H Z) {i : Fin d} (hi : supNorm (a.probe' i - a.probe i) ≤ L)
    {j : Fin d} {u : Site d} {S : Finset (Site d)}
    (hcard : 2 * fitDegree d * (2 * (d * L * gridSide d L) + 1) ^ (d - 1) < #S)
    (hS : ∀ y ∈ S, supNorm y ≤ d * L * gridSide d L ∧ supNorm (y + u) ≤ radius d L ∧
      |a.ratio p i (a.origin + (y + u)) - a.ratio p i (a.origin + y) - a.slope p i j| ≤
        2 * Real.exp (-(fitRate d * a.time p)))
    {y : Site d} (hy : supNorm y ≤ radius d L) (hyu : supNorm (y + u) ≤ radius d L) :
    |a.ratio p i (a.origin + (y + u)) - a.ratio p i (a.origin + y) - a.slope p i j| ≤
      Z ^ stepExp d L * Real.exp (-(fitRate d * a.time p)) := by
  have hp := pos_of_invCorrLength_pos hl
  have hZ1 := hs.one_le
  have hl1 : 1 ≤ gridSide d L := by
    rw [gridSide, frequentIncrementSide_def]
    exact Nat.le_add_left 1 _
  obtain ⟨t, ht⟩ := exists_isSupportingTilt p (a.probe i - a.origin)
  simp only [ratio_origin_add hp a i t] at hS ⊢
  have hη : Z ^ interpExp d L * Real.exp (-(fitRate d * a.time p)) ≤ 1 := hs.pow_mul_exp_le_one
    (by rw [totalExp, fitExp, stepExp]; lia)
    (by linarith [one_div_le_rate hd, rangeRate_nonneg hd, slopeRate_nonneg hd])
  refine ((hs.nearQuotient hd hl ht hi).abs_step_sub_le (one_le_pow₀ hZ1)
    (mul_nonneg (pow_nonneg hs.pos.le _) (Real.exp_pos _).le) hη
    (Nat.mul_pos (Nat.mul_pos (NeZero.pos d) hL) hl1) (mul_le_radius (by lia))
    (hs.abs_slope_le hp hi j) hcard hS hy hyu).trans ?_
  refine (step_numeric hs.four_le (Real.exp_pos _).le).trans_eq ?_
  rw [stepExp]

/-- **Frequent steps.** On the grid of an accepted reader some steps are so frequent that the
increments of the readings along them are the same on a whole box. They form an invertible matrix
`U`, and the readings are nearly affine on the lattice spanned by its columns. -/
theorem Accepts.exists_frequentSteps (hd : 2 ≤ d) (hl : 0 < invCorrLength d p) (hL : 1 ≤ L)
    {M : ℕ} (h : a.Accepts p w (clockSide d) (gridSide d L) M H) (hsh : a.IsShort (gridSide d L) L)
    (hs : ScaleBounds p a L r H Z) :
    ∃ U : Matrix (Fin d) (Fin d) ℤ, (∀ i j, |U i j| ≤ L) ∧ U.det ≠ 0 ∧
      ∀ z : Site d, L * oneNorm z ≤ radius d L → ∀ i,
        |a.ratio p i (a.origin + U.mulVec z) - a.ratio p i a.origin - ∑ j, a.slope p i j * z j| ≤
          Z ^ (radius d L + stepExp d L) * Real.exp (-(fitRate d * a.time p)) := by
  choose u hu S hcard hS using fun j => h.exists_frequent hsh j
  set U : Matrix (Fin d) (Fin d) ℤ := .of fun i j => u j i with hU
  have hUL : ∀ i j, |U i j| ≤ L := fun i j => abs_apply_le (hu j) i
  have hstep : ∀ i j (y : Site d), supNorm y ≤ radius d L → supNorm (y + U.col j) ≤ radius d L →
      |a.ratio p i (a.origin + (y + U.col j)) - a.ratio p i (a.origin + y) - a.slope p i j| ≤
        Z ^ stepExp d L * Real.exp (-(fitRate d * a.time p)) := fun i j y hy hyu =>
    hs.abs_step_sub_le hd hl hL (hsh.probe_le i) (hcard j)
      (fun x hx => ⟨(hS j x hx).1, (hS j x hx).2.1, (hS j x hx).2.2 i⟩) hy hyu
  have hwalk : ∀ z : Site d, L * oneNorm z ≤ radius d L → ∀ i,
      |a.ratio p i (a.origin + U.mulVec z) - a.ratio p i a.origin - ∑ j, a.slope p i j * z j| ≤
        Z ^ (radius d L + stepExp d L) * Real.exp (-(fitRate d * a.time p)) := fun z hz i => by
    have h1 := abs_walk_sub_le (r := fun y => a.ratio p i (a.origin + y)) hUL (hstep i) hz
    simp only [add_zero] at h1
    refine h1.trans ?_
    have h2 : (oneNorm z : ℝ) ≤ radius d L := by
      exact_mod_cast (Nat.le_mul_of_pos_left _ hL).trans hz
    have h3 := natCast_add_one_le_pow hs.two_le (radius d L)
    have hZ0 := hs.pos.le
    rw [pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg (pow_nonneg hZ0 _) (Real.exp_pos _).le)
  refine ⟨U, hUL, ?_, hwalk⟩
  refine det_ne_zero_of_abs_walk_sub_le (r := fun i y => a.ratio p i (a.origin + y)) hL hUL
    h.det_slope_ne_zero (fun i j => (h.abs_inv_slope_lt i j).le)
    (fun z hz i => by
      simp only [add_zero]
      exact hwalk z (hz.trans (by rw [radius]; lia)) i) ?_
  have h1 := natCast_add_one_le_pow hs.two_le d
  have h2 : Z ^ (d + (radius d L + stepExp d L)) *
      Real.exp (-((fitRate d - slopeRate d) * a.time p)) ≤ 1 :=
    hs.pow_mul_exp_le_one (by rw [totalExp, fitExp]; lia)
      (by linarith [one_div_le_rate hd, rangeRate_nonneg hd])
  have hZ0 := hs.pos
  have hexp : Real.exp (-((fitRate d - slopeRate d) * a.time p)) =
      Real.exp (slopeRate d * a.time p) * Real.exp (-(fitRate d * a.time p)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [pow_add, hexp] at h2
  refine lt_of_lt_of_le ?_ h2
  calc _ = d * (Real.exp (slopeRate d * a.time p) * (Z ^ (radius d L + stepExp d L) *
        Real.exp (-(fitRate d * a.time p)))) := mul_assoc _ _ _
    _ < Z ^ d * (Real.exp (slopeRate d * a.time p) * (Z ^ (radius d L + stepExp d L) *
        Real.exp (-(fitRate d * a.time p)))) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = _ := by ring

end Percolation.Lattice.Reader
