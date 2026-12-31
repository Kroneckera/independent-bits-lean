/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Nat.Log
public import Percolation.Influence.SurvivalScales
public import Percolation.Tools.Analysis.ExpEstimates

/-!
# The scales of the explicit influence bound

Outline: `GUIDE.md` §11.4.

Catalog: `docs/04-four-point-covariance-and-influences.md`, Theorem 4.1 (the explicit weaker
bound).

For a number `m` of hyperedges let `b = Nat.log (2 ^ 32) m`, so that `16 ^ (8 b) ≤ m`. The
auxiliary scales are `r = 16 ^ j`, `b ≤ j < 2 b`, the main scales are `s = 16 ^ j`, `2 b ≤ j < 7 b`,
and `√s = 4 ^ j`. With the thinning constant `c = 1 / 400`, the window of the scale `16 ^ j` below a
base level `q` is `[scaleLow q j, scaleHigh q j]`, where `scaleLow q j = q - c / 4 ^ j` and
`scaleHigh q j = q - c / 4 ^ (j + 1)`: the windows of consecutive scales touch. The markers of a
main scale are read at a level between `scaleLow (1 / 2) j` and `scaleMid (1 / 2) j`, the middle of
its window.

* `sixteen_pow_log_le`: `16 ^ (8 b) ≤ m`; `sixteen_pow_mul_lt`: `16 ^ j b < m` for `j < 7 b`.
* `log_le_mul_natLog`: `ln m ≤ 22.268 b` if `b ≥ 2 ^ 8`; `log_log_le_log_natLog_add`:
  `ln ln m ≤ ln b + 5 ln 2` if `b ≥ 3`; `two_pow_eight_le_natLog`: `b ≥ 2 ^ 8` if `ln ln m ≥ 9`.
* `scaleHigh_le_scaleLow`: the windows are ordered; `scaleHigh_sub_scaleLow`,
  `scaleMid_sub_scaleLow` and `scaleHigh_sub_scaleMid`: their lengths.
* `sum_exp_mul_pow_le_card_mul`: the exceptions of the prefixes in the survival of an arm
  (`Influence/SurvivalScales`, prefix factor `4`) are at most `m ^ (-4)` for each scale.

No proof evaluates `2 ^ 32` or `16 ^ j`.
-/

@[expose] public section

open Finset

namespace Percolation

/-! ### The number of scales -/

section NumberOfScales

variable {m : ℕ}

/-- `2 ^ 32 = 16 ^ 8`, without evaluating either side. -/
theorem two_pow_thirtytwo_eq : (2 : ℕ) ^ 32 = 16 ^ 8 := by
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]

/-- `16 ^ (8 b) ≤ m` for `b = ⌊log_{2 ^ 32} m⌋` and `m ≠ 0`. -/
theorem sixteen_pow_log_le (hm : m ≠ 0) : 16 ^ (8 * Nat.log (2 ^ 32) m) ≤ m := by
  have h := Nat.pow_log_le_self (2 ^ 32) hm
  rwa [two_pow_thirtytwo_eq, ← pow_mul] at h

/-- A positive number of scales needs `m > 0`. -/
theorem pos_of_one_le_log (hb : 1 ≤ Nat.log (2 ^ 32) m) : 0 < m :=
  Nat.pos_of_ne_zero fun h => by simp [h] at hb

/-- The scales below `16 ^ (7 b)` lie below `m / b`: `16 ^ j b < m` for `j < 7 b`. -/
theorem sixteen_pow_mul_lt {j : ℕ} (hj : j < 7 * Nat.log (2 ^ 32) m) :
    (16 : ℝ) ^ j * Nat.log (2 ^ 32) m < m := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hj
  have h : 16 ^ j * Nat.log (2 ^ 32) m < m :=
    calc 16 ^ j * Nat.log (2 ^ 32) m < 16 ^ j * 16 ^ Nat.log (2 ^ 32) m :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_self (by norm_num)) (by positivity)
      _ = 16 ^ (j + Nat.log (2 ^ 32) m) := (pow_add _ _ _).symm
      _ ≤ 16 ^ (8 * Nat.log (2 ^ 32) m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ m := sixteen_pow_log_le hm
  exact_mod_cast h

/-- There are `5 b` main scales `16 ^ j`, `2 b ≤ j < 7 b`. -/
theorem card_Ico_two_seven (b : ℕ) : #(Ico (2 * b) (7 * b)) = 5 * b := by
  rw [Nat.card_Ico]
  omega

/-- `ln m ≤ 32 ln 2 (b + 1)` for `b = ⌊log_{2 ^ 32} m⌋`. -/
theorem log_le_mul_natLog_add_one (m : ℕ) :
    Real.log m ≤ 32 * Real.log 2 * (Nat.log (2 ^ 32) m + 1) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hb : (0 : ℝ) ≤ Nat.log (2 ^ 32) 0 := Nat.cast_nonneg _
    rw [Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by linarith) (by linarith)
  · have hlt : m < (2 ^ 32) ^ (Nat.log (2 ^ 32) m + 1) :=
      Nat.lt_pow_succ_log_self (Nat.one_lt_two_pow (by norm_num)) m
    have hR : (m : ℝ) ≤ ((2 : ℝ) ^ 32) ^ (Nat.log (2 ^ 32) m + 1) := by
      exact_mod_cast hlt.le
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    calc Real.log m ≤ Real.log (((2 : ℝ) ^ 32) ^ (Nat.log (2 ^ 32) m + 1)) :=
          Real.log_le_log hm0 hR
      _ = 32 * Real.log 2 * (Nat.log (2 ^ 32) m + 1) := by
          rw [Real.log_pow, Real.log_pow]
          push_cast
          ring

/-- `ln m ≤ 22.181 (b + 1)` for `b = ⌊log_{2 ^ 32} m⌋`. -/
private theorem log_le_mul_add_one (m : ℕ) :
    Real.log m ≤ 22.181 * ((Nat.log (2 ^ 32) m : ℝ) + 1) :=
  (log_le_mul_natLog_add_one m).trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.log_two_lt_d9]) (by positivity))

/-- `ln m ≤ 22.268 b` for `b = ⌊log_{2 ^ 32} m⌋ ≥ 2 ^ 8`. -/
theorem log_le_mul_natLog (hb : 2 ^ 8 ≤ Nat.log (2 ^ 32) m) :
    Real.log m ≤ 22.268 * (Nat.log (2 ^ 32) m : ℝ) := by
  have h := log_le_mul_add_one m
  generalize Nat.log (2 ^ 32) m = b at hb h ⊢
  have hb' : (2 : ℝ) ^ 8 ≤ b := by exact_mod_cast hb
  linarith

/-- `b = ⌊log_{2 ^ 32} m⌋` is at least `2 ^ 8` when `ln ln m ≥ 9`. -/
theorem two_pow_eight_le_natLog (h : 9 ≤ Real.log (Real.log m)) : 2 ^ 8 ≤ Nat.log (2 ^ 32) m := by
  have hm : 0 < Real.log m := (Real.log_natCast_nonneg m).lt_of_ne' fun h0 => by
    rw [h0, Real.log_zero] at h
    norm_num at h
  have h8000 : (8000 : ℝ) < Real.log m :=
    calc (8000 : ℝ) < 2.718 ^ 9 := by norm_num
      _ ≤ Real.exp (9 : ℕ) := Real.pow_le_exp_natCast 9
      _ ≤ Real.log m := (Real.le_log_iff_exp_le hm).1 (by exact_mod_cast h)
  have hlog := log_le_mul_add_one m
  generalize Nat.log (2 ^ 32) m = b at hlog ⊢
  have hb : ((2 ^ 8 : ℕ) : ℝ) ≤ b := by
    push_cast
    linarith
  exact_mod_cast hb

/-- `ln ln m ≤ ln b + 5 ln 2` for `b = ⌊log_{2 ^ 32} m⌋ ≥ 3`, since `ln m ≤ 32 b`. -/
theorem log_log_le_log_natLog_add (hb : 3 ≤ Nat.log (2 ^ 32) m) :
    Real.log (Real.log m) ≤ Real.log (Nat.log (2 ^ 32) m) + 5 * Real.log 2 := by
  have hm : 1 < m :=
    (Nat.one_lt_pow (by omega) (by norm_num)).trans_le
      (sixteen_pow_log_le (pos_of_one_le_log (by omega)).ne')
  have hlog := log_le_mul_add_one m
  generalize Nat.log (2 ^ 32) m = b at hb hlog ⊢
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  calc Real.log (Real.log m) ≤ Real.log (b * 2 ^ 5) :=
        Real.log_le_log (Real.log_pos (Nat.one_lt_cast.2 hm)) (by linarith)
    _ = Real.log b + 5 * Real.log 2 := by
        rw [Real.log_mul (by linarith) (by norm_num), Real.log_pow, Nat.cast_ofNat]

end NumberOfScales

/-! ### The windows of the scales -/

section Levels

/-- `√(16 ^ j) = 4 ^ j`. -/
theorem sqrt_sixteen_pow (j : ℕ) : √(16 ^ j) = 4 ^ j := by
  rw [show (16 : ℝ) ^ j = (4 ^ j) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  exact Real.sqrt_sq (by positivity)

/-- Lower end of the window of the scale `16 ^ j` below `q`: `q - c / 4 ^ j` with `c = 1 / 400`. -/
noncomputable def scaleLow (q : ℝ) (j : ℕ) : ℝ :=
  q - 1 / (400 * 4 ^ j)

/-- Upper end of the levels of the markers of the scale `16 ^ j` below `q`: `q - 5 c / (8 · 4 ^ j)`
with `c = 1 / 400`. -/
noncomputable def scaleMid (q : ℝ) (j : ℕ) : ℝ :=
  q - 5 / (3200 * 4 ^ j)

/-- Upper end of the window of the scale `16 ^ j` below `q`: `q - c / 4 ^ (j + 1)` with
`c = 1 / 400`, the lower end of the next window. -/
noncomputable def scaleHigh (q : ℝ) (j : ℕ) : ℝ :=
  q - 1 / (1600 * 4 ^ j)

/-- The distance of the lower end from `q`. -/
theorem sub_scaleLow (q : ℝ) (j : ℕ) : q - scaleLow q j = 1 / (400 * 4 ^ j) := by
  rw [scaleLow, sub_sub_cancel]

/-- The windows of consecutive scales touch. -/
theorem scaleHigh_eq_scaleLow_succ (q : ℝ) (j : ℕ) : scaleHigh q j = scaleLow q (j + 1) := by
  rw [scaleHigh, scaleLow, pow_succ]
  ring_nf

/-- The length of the window. -/
theorem scaleHigh_sub_scaleLow (q : ℝ) (j : ℕ) :
    scaleHigh q j - scaleLow q j = 3 / (1600 * 4 ^ j) := by
  rw [scaleHigh, scaleLow]
  field_simp
  ring

/-- The length of the range of the levels of the markers. -/
theorem scaleMid_sub_scaleLow (q : ℝ) (j : ℕ) :
    scaleMid q j - scaleLow q j = 3 / (3200 * 4 ^ j) := by
  rw [scaleMid, scaleLow]
  field_simp
  ring

/-- The distance between the levels of the markers and the upper end of the window. -/
theorem scaleHigh_sub_scaleMid (q : ℝ) (j : ℕ) :
    scaleHigh q j - scaleMid q j = 3 / (3200 * 4 ^ j) := by
  rw [scaleHigh, scaleMid]
  field_simp
  ring

/-- The window is nondegenerate. -/
theorem scaleLow_lt_scaleHigh (q : ℝ) (j : ℕ) : scaleLow q j < scaleHigh q j :=
  sub_pos.1 (by rw [scaleHigh_sub_scaleLow]; positivity)

/-- The range of the levels of the markers is nondegenerate. -/
theorem scaleLow_lt_scaleMid (q : ℝ) (j : ℕ) : scaleLow q j < scaleMid q j :=
  sub_pos.1 (by rw [scaleMid_sub_scaleLow]; positivity)

/-- The levels of the markers lie below the upper end of the window. -/
theorem scaleMid_lt_scaleHigh (q : ℝ) (j : ℕ) : scaleMid q j < scaleHigh q j :=
  sub_pos.1 (by rw [scaleHigh_sub_scaleMid]; positivity)

/-- The window lies below the base level. -/
theorem scaleHigh_lt (q : ℝ) (j : ℕ) : scaleHigh q j < q :=
  sub_lt_self q (by positivity)

/-- The levels of the markers lie below the base level. -/
theorem scaleMid_lt (q : ℝ) (j : ℕ) : scaleMid q j < q :=
  sub_lt_self q (by positivity)

/-- The lower ends increase. -/
theorem scaleLow_mono (q : ℝ) : Monotone (scaleLow q) := fun i j h => by
  rw [scaleLow, scaleLow]
  gcongr
  norm_num

/-- The levels below `1 / 2` are nonnegative. -/
theorem scaleLow_half_nonneg (j : ℕ) : 0 ≤ scaleLow (1 / 2) j :=
  le_trans (by rw [scaleLow]; norm_num) (scaleLow_mono (1 / 2) (Nat.zero_le j))

/-- The windows are ordered. -/
theorem scaleHigh_le_scaleLow (q : ℝ) {j k : ℕ} (h : j < k) : scaleHigh q j ≤ scaleLow q k :=
  (scaleHigh_eq_scaleLow_succ q j).trans_le (scaleLow_mono q h)

/-- The levels of the markers of consecutive scales are ordered. -/
theorem scaleMid_le_scaleLow_succ (q : ℝ) (j : ℕ) : scaleMid q j ≤ scaleLow q (j + 1) := by
  rw [← scaleHigh_eq_scaleLow_succ, scaleMid, scaleHigh,
    show (1 : ℝ) / (1600 * 4 ^ j) = 2 / (3200 * 4 ^ j) by field_simp; norm_num]
  gcongr
  norm_num

/-- The levels of the scales `j ≥ 2` below `q ≥ 0.4985` are at least `0.498`. -/
theorem le_scaleLow {q : ℝ} (hq : 0.4985 ≤ q) {j : ℕ} (hj : 2 ≤ j) : 0.498 ≤ scaleLow q j := by
  have h4 : (4 : ℝ) ^ 2 ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have h : (1 : ℝ) / (400 * 4 ^ j) ≤ 1 / (400 * 4 ^ 2) := by gcongr
  rw [scaleLow]
  norm_num at h hq ⊢
  linarith

/-- The levels of the scales `j ≥ 1` below `1 / 2` are at least `0.4985`. -/
theorem le_scaleLow_half {j : ℕ} (hj : 1 ≤ j) : 0.4985 ≤ scaleLow (1 / 2) j := by
  have h4 : (4 : ℝ) ^ 1 ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have h : (1 : ℝ) / (400 * 4 ^ j) ≤ 1 / (400 * 4 ^ 1) := by gcongr
  rw [scaleLow]
  norm_num at h ⊢
  linarith

/-- A level of the window of a scale `j ≥ 2` below `1 / 2` lies in `[0.498, 1 / 2]`. -/
theorem level_mem_of_mem_window {j : ℕ} (hj : 2 ≤ j) {t : ℝ}
    (h : scaleLow (1 / 2) j ≤ t ∧ t ≤ scaleHigh (1 / 2) j) : 0.498 ≤ t ∧ t ≤ 1 / 2 :=
  ⟨(le_scaleLow (by norm_num) hj).trans h.1, h.2.trans (scaleHigh_lt _ j).le⟩

/-- The factor `(1 - q) / (1 - v)` of a score at the upper end `v` of a window is close to `1`: for
`q ≤ 1 / 2` and a scale `j ≥ 6`, `(1 - 10 ^ (-6)) (1 - v) ≤ 1 - q`. -/
theorem mul_one_sub_scaleHigh_le {q : ℝ} (hq : q ≤ 1 / 2) {j : ℕ} (hj : 6 ≤ j) :
    (1 - 1 / 10 ^ 6) * (1 - scaleHigh q j) ≤ 1 - q := by
  have h4 : (4 : ℝ) ^ 6 ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have h : (1 : ℝ) / (1600 * 4 ^ j) ≤ 1 / (1600 * 4 ^ 6) := by gcongr
  rw [scaleHigh]
  linarith

end Levels

/-! ### The prefix exceptions -/

/-- `357 b ≤ 16 ^ b` for `b ≥ 8`. -/
private theorem mul_le_sixteen_pow {b : ℕ} (hb : 8 ≤ b) : 357 * b ≤ 16 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ]
    omega

/-- **The prefix exceptions on the scales** `16 ^ j`, `j ≥ b = ⌊log_{2 ^ 32} m⌋ ≥ 2 ^ 8`, at levels
`0.498 ≤ u_j ≤ 1` and with the prefix factor `4`: at most `m ^ (-4)` for each scale. -/
theorem sum_exp_mul_pow_le_card_mul {m : ℕ} (hb : 2 ^ 8 ≤ Nat.log (2 ^ 32) m) {J : Finset ℕ}
    (hJ : ∀ j ∈ J, Nat.log (2 ^ 32) m ≤ j) {u : ℕ → ℝ} (hu : ∀ j ∈ J, 0.498 ≤ u j ∧ u j ≤ 1) :
    ∑ j ∈ J, Real.exp ((16 ^ j : ℕ) : ℝ) * (1 - u j + u j / Real.exp 1) ^ (4 * 16 ^ j) ≤
      #J * ((m : ℝ) ^ 4)⁻¹ := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (pos_of_one_le_log (Nat.one_le_two_pow.trans hb))
  have hlog := log_le_mul_natLog hb
  have h := mul_le_sixteen_pow ((by norm_num : 8 ≤ 2 ^ 8).trans hb)
  generalize Nat.log (2 ^ 32) m = b at hJ hlog h
  refine (Network.sum_exp_mul_pow_four_mul_le J (r := fun j => 16 ^ j) (R := (16 ^ b : ℕ)) hu
    fun j hj => Nat.cast_le.2 (Nat.pow_le_pow_right (by norm_num) (hJ j hj))).trans ?_
  have h' : (357 : ℝ) * b ≤ (16 ^ b : ℕ) := by exact_mod_cast h
  have h4 : ((m : ℝ) ^ 4)⁻¹ = Real.exp (-(4 * Real.log m)) := by
    rw [Real.exp_neg, ← Real.exp_log (pow_pos hm 4), Real.log_pow, Nat.cast_ofNat]
  rw [h4]
  gcongr
  linarith

end Percolation
