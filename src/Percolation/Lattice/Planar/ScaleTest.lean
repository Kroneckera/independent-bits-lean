/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Phase.Alternative
public import Percolation.Lattice.Phase.ShortChain.BoxBound
public import Percolation.Lattice.Planar.Gluing
public import Percolation.Lattice.Subcritical.Expansion.Scales

/-!
# A test of the correlation length with three sites in the plane

Outline: `GUIDE.md` §12.15a.

In the subcritical phase of `ℤ²` three sites `O`, `P`, `Q` with `τ_p(O, Q) < c τ_p(O, P)` and
`τ_p(O, Q) < c τ_p(P, Q)` give an explicit lower bound for the distance of `p` from both ends of the
phase and for the inverse correlation length, in terms of `τ_p(O, P)` and `τ_p(P, Q)`. Such sites
exist for every `p`. The test does not recognize the phase: it assumes `p < p_c`.

* `Lattice.planeLocalConst_mul_min_twoPoint_le`: below the correlation length
  `τ_p(0, x + y) ≥ c min (τ_p(0, x), τ_p(0, y))`.
* `Lattice.planePhaseConst`, `Lattice.planePhaseExp`: the constant and the exponent of the test.
* `Lattice.plane_scaleTest_sound`, `Lattice.plane_scaleTest_complete`: the test bounds the scale
  `2 + 1 / p + 1 / (1 - p) + 1 / λ(p)`, and three sites on a line pass it.
-/

@[expose] public section

open Filter Topology

namespace Percolation.Lattice

variable {p : unitInterval} {x y : Site 2}

/-- The constant of the comparison `Lattice.planeLocalConst_mul_min_twoPoint_le`. -/
@[irreducible, no_expose]
def planeLocalConst : ℚ := min (planeCrossConst ^ 10) ((1 / 8) ^ 256)

/-- Defining expression for `planeLocalConst`, kept opaque to importing modules. -/
theorem planeLocalConst_def : planeLocalConst = min (planeCrossConst ^ 10) ((1 / 8) ^ 256) := by
  rw [planeLocalConst]

/-- The constant `planeLocalConst` lies between `0` and `1 / 2`. -/
theorem planeLocalConst_bounds : 0 < planeLocalConst ∧ planeLocalConst < 1 / 2 := by
  rw [planeLocalConst_def]
  refine ⟨lt_min (pow_pos planeCrossConst_pos 10) (pow_pos (by norm_num) 256), ?_⟩
  exact (min_le_right _ _).trans_lt
    ((pow_le_of_le_one (by norm_num) (by norm_num) (by norm_num)).trans_lt (by norm_num))

/-- The cast of `planeLocalConst` is positive. -/
private theorem planeLocalConst_real_pos : (0 : ℝ) < planeLocalConst :=
  Rat.cast_pos.2 planeLocalConst_bounds.1

/-- The cast of `planeLocalConst` is less than `1 / 2`. -/
private theorem planeLocalConst_real_lt_half : (planeLocalConst : ℝ) < 1 / 2 := by
  have h : (planeLocalConst : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.2 planeLocalConst_bounds.2
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h

/-- The small-box case of `planeLocalConst_mul_min_twoPoint_le`: the norms are below `64`, so
`oneNorm (x + y) ≤ 256` and `τ_p(0, x + y) ≥ (1 / 8) ^ 256 ≥ planeLocalConst`. -/
private theorem planeLocalConst_mul_min_twoPoint_le_small (hp : 0 < p)
    (hn : 1 ≤ max (supNorm x) (supNorm y)) (hn64 : max (supNorm x) (supNorm y) < 64)
    (hlam : invCorrLength 2 p * max (supNorm x) (supNorm y) ≤ (planeLocalConst : ℝ)) :
    (planeLocalConst : ℝ) * min (twoPoint p 0 x) (twoPoint p 0 y) ≤ twoPoint p 0 (x + y) := by
  have hn' : (1 : ℝ) ≤ (max (supNorm x) (supNorm y) : ℕ) := by exact_mod_cast hn
  have hl_half : invCorrLength 2 p ≤ 1 / 2 :=
    (le_mul_of_one_le_right (invCorrLength_nonneg 2 p) hn').trans
      (hlam.trans planeLocalConst_real_lt_half.le)
  have hp8 : (1 / 8 : ℝ) ≤ p := by
    have h := one_div_four_mul_le_of_invCorrLength_le two_pos hp hl_half
    norm_num at h ⊢
    exact h
  have hnorm : oneNorm (x + y) ≤ 256 := by
    have h1 : supNorm (x + y) ≤ supNorm x + supNorm y := supNorm_add_le x y
    have h2 : oneNorm (x + y) ≤ 2 * supNorm (x + y) := oneNorm_le_mul_supNorm (x + y)
    have h3 : supNorm x ≤ max (supNorm x) (supNorm y) := le_max_left _ _
    have h4 : supNorm y ≤ max (supNorm x) (supNorm y) := le_max_right _ _
    omega
  have hpath : (1 / 8 : ℝ) ^ 256 ≤ twoPoint p 0 (x + y) :=
    calc (1 / 8 : ℝ) ^ 256 ≤ (1 / 8 : ℝ) ^ oneNorm (x + y) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hnorm
      _ ≤ (p : ℝ) ^ oneNorm (x + y) := pow_le_pow_left₀ (by norm_num) hp8 _
      _ ≤ twoPoint p 0 (x + y) := pow_oneNorm_le_twoPoint p (x + y)
  have hc : (planeLocalConst : ℝ) ≤ (1 / 8 : ℝ) ^ 256 := by
    have h : (planeLocalConst : ℝ) ≤ (((1 / 8 : ℚ) ^ 256 : ℚ) : ℝ) :=
      Rat.cast_le.2 (by rw [planeLocalConst_def]; exact min_le_right _ _)
    rw [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
    exact h
  have hmin : min (twoPoint p 0 x) (twoPoint p 0 y) ≤ 1 :=
    (min_le_left _ _).trans (twoPoint_le_one ..)
  exact (mul_le_of_le_one_right planeLocalConst_real_pos.le hmin).trans (hc.trans hpath)

/-- **Comparison of two-point functions below the correlation length.** Let `0 < p`, and let `n ≥ 1`
be the larger of the norms of `x` and `y`. If `λ n ≤ c` for the constant
`c = planeLocalConst`, then `τ_p(0, x + y) ≥ c min (τ_p(0, x), τ_p(0, y))`. -/
theorem planeLocalConst_mul_min_twoPoint_le (hp : 0 < p)
    (hn : 1 ≤ max (supNorm x) (supNorm y))
    (hlam : invCorrLength 2 p * max (supNorm x) (supNorm y) ≤ (planeLocalConst : ℝ)) :
    (planeLocalConst : ℝ) * min (twoPoint p 0 x) (twoPoint p 0 y) ≤ twoPoint p 0 (x + y) := by
  by_cases h64 : 64 ≤ max (supNorm x) (supNorm y)
  · have hlam1 : invCorrLength 2 p * max (supNorm x) (supNorm y) ≤ 1 :=
      hlam.trans (planeLocalConst_real_lt_half.le.trans (by norm_num))
    have hle : (planeLocalConst : ℝ) ≤ (planeCrossConst : ℝ) ^ 10 := by
      have h : (planeLocalConst : ℝ) ≤ ((planeCrossConst ^ 10 : ℚ) : ℝ) :=
        Rat.cast_le.2 (by rw [planeLocalConst_def]; exact min_le_left _ _)
      rwa [Rat.cast_pow] at h
    exact (mul_le_mul_of_nonneg_right hle (le_min (twoPoint_nonneg ..) (twoPoint_nonneg ..))).trans
      (pow_ten_mul_min_twoPoint_le hp h64 hlam1)
  · exact planeLocalConst_mul_min_twoPoint_le_small hp hn (not_le.1 h64) hlam

/-- The constant `c` of the planar scale test. -/
@[irreducible, no_expose]
def planePhaseConst : ℚ := min planeLocalConst (1 / (46 + armConst 2 / planeLocalConst))

/-- Defining expression for `planePhaseConst`, kept opaque to importing modules. -/
theorem planePhaseConst_def :
    planePhaseConst =
      min planeLocalConst (1 / (46 + armConst 2 / planeLocalConst)) := by
  rw [planePhaseConst]

/-- The exponent `a` of the planar scale test. -/
def planePhaseExp : ℕ := armExp 2

/-- Unfolding of `Lattice.planePhaseExp`. -/
theorem planePhaseExp_def : planePhaseExp = armExp 2 := rfl

/-- The constant `planePhaseConst` lies between `0` and `1 / 2`. -/
theorem planePhaseConst_bounds : 0 < planePhaseConst ∧ planePhaseConst < 1 / 2 := by
  have h := planeLocalConst_bounds
  have h' : (0 : ℚ) < 46 + armConst 2 / planeLocalConst := by have := h.1; positivity
  rw [planePhaseConst_def]
  exact ⟨lt_min h.1 (one_div_pos.2 h'), (min_le_left _ _).trans_lt h.2⟩

/-- The exponent of the planar scale test is positive. -/
theorem one_le_planePhaseExp : 1 ≤ planePhaseExp :=
  armExp_pos 2

/-- The cast of `planePhaseConst` is at most the cast of `planeLocalConst`. -/
private theorem planePhaseConst_real_le_local : (planePhaseConst : ℝ) ≤ planeLocalConst :=
  Rat.cast_le.2 (by rw [planePhaseConst_def]; exact min_le_left _ _)

/-- If `k ≤ 1` and `τ_p(0, x + y) < k min (τ_p(0, x), τ_p(0, y))`, then `x ≠ 0`: for `x = 0`
the hypothesis reads `τ_p(0, y) < k τ_p(0, y)`. -/
private theorem ne_zero_of_twoPoint_add_lt {k : ℝ} (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (h : twoPoint p 0 (x + y) < k * min (twoPoint p 0 x) (twoPoint p 0 y)) : x ≠ 0 := by
  intro hx
  subst hx
  rw [zero_add, twoPoint_self] at h
  have h1 : k * min 1 (twoPoint p 0 y) ≤ k * twoPoint p 0 y :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hk
  have h2 : k * twoPoint p 0 y ≤ twoPoint p 0 y := mul_le_of_le_one_left (twoPoint_nonneg ..) hk1
  linarith

/-- If `τ_p(0, x + y)` is small compared with `τ_p(0, x)` and `τ_p(0, y)`, the correlation length is
at most a constant times the larger distance. -/
theorem planeLocalConst_lt_invCorrLength_mul (hp : 0 < p)
    (h : twoPoint p 0 (x + y) < (planePhaseConst : ℝ) * min (twoPoint p 0 x) (twoPoint p 0 y)) :
    x ≠ 0 ∧ y ≠ 0 ∧
      (planeLocalConst : ℝ) < invCorrLength 2 p * max (supNorm x) (supNorm y) := by
  have hk : (0 : ℝ) ≤ planePhaseConst := (Rat.cast_pos.2 planePhaseConst_bounds.1).le
  have hk1 : (planePhaseConst : ℝ) ≤ 1 :=
    (planePhaseConst_real_le_local.trans planeLocalConst_real_lt_half.le).trans (by norm_num)
  have hx : x ≠ 0 := ne_zero_of_twoPoint_add_lt hk hk1 h
  have hy : y ≠ 0 := ne_zero_of_twoPoint_add_lt hk hk1 (by rwa [add_comm, min_comm])
  refine ⟨hx, hy, ?_⟩
  by_contra hle
  push Not at hle
  have hn : 1 ≤ max (supNorm x) (supNorm y) :=
    (Nat.pos_of_ne_zero (mt supNorm_eq_zero.1 hx)).trans_le (le_max_left _ _)
  have hmin : 0 ≤ min (twoPoint p 0 x) (twoPoint p 0 y) :=
    le_min (twoPoint_nonneg ..) (twoPoint_nonneg ..)
  have h1 := planeLocalConst_mul_min_twoPoint_le hp hn hle
  have h2 : (planePhaseConst : ℝ) * min (twoPoint p 0 x) (twoPoint p 0 y) ≤
      (planeLocalConst : ℝ) * min (twoPoint p 0 x) (twoPoint p 0 y) :=
    mul_le_mul_of_nonneg_right planePhaseConst_real_le_local hmin
  linarith

/-- The constant `planePhaseConst` is at most `1 / (46 + armConst 2 / planeLocalConst)`. -/
private theorem planePhaseConst_real_le_inv :
    (planePhaseConst : ℝ) ≤ 1 / (46 + (armConst 2 : ℝ) / planeLocalConst) := by
  have h : (planePhaseConst : ℝ) ≤
      ((1 / (46 + (armConst 2 : ℚ) / planeLocalConst) : ℚ) : ℝ) :=
    Rat.cast_le.2 (by rw [planePhaseConst_def]; exact min_le_right _ _)
  push_cast at h
  exact h

/-- A positive real has positive powers, for every exponent. -/
private theorem pow_pos_of_pos {x : ℝ} (h : 0 < x) (n : ℕ) : 0 < x ^ n := pow_pos h n

/-- The term `1 / p` of the full subcritical scale is at most `4 / t` when `t ≤ 4 p`. -/
private theorem one_div_le_four_div {t : ℝ} (hp : 0 < (p : ℝ)) (ht : 0 < t) (h : t ≤ 4 * p) :
    1 / (p : ℝ) ≤ 4 / t := by
  rw [div_le_div_iff₀ hp ht]
  linarith

/-- The term `1 / λ` is at most `(A / k) / s` when `k < l n` and `n s ≤ A`. -/
private theorem one_div_le_of_lt_mul {l k n A s : ℝ} (hl : 0 < l) (hk : 0 < k) (hs : 0 < s)
    (hlt : k < l * n) (hn : n * s ≤ A) : 1 / l ≤ A / k / s := by
  have h1 : 1 / l ≤ n / k := by
    rw [div_le_div_iff₀ hl hk]
    linarith
  have h2 : n ≤ A / s := (le_div_iff₀ hs).2 hn
  calc 1 / l ≤ n / k := h1
    _ ≤ A / s / k := div_le_div_of_nonneg_right h2 hk.le
    _ = A / k / s := div_right_comm _ _ _

/-- The larger norm `n` of two sites satisfies `n t ^ armExp 2 ≤ armConst 2` when `t` bounds both
two-point values from below. -/
private theorem max_mul_pow_le_armConst (hp : 0 < p) (hpc : p < criticalBias 2) {t : ℝ}
    (ht : 0 < t) (hx : t ≤ twoPoint p 0 x) (hy : t ≤ twoPoint p 0 y) :
    ((max (supNorm x) (supNorm y) : ℕ) : ℝ) * t ^ armExp 2 ≤ (armConst 2 : ℝ) := by
  rcases le_total (supNorm x) (supNorm y) with h | h
  · rw [max_eq_right h]
    have h1 := supNorm_mul_pow_le_of_le_twoPoint (d := 2) le_rfl hp hpc ht hy
    rwa [sub_zero] at h1
  · rw [max_eq_left h]
    have h1 := supNorm_mul_pow_le_of_le_twoPoint (d := 2) le_rfl hp hpc ht hx
    rwa [sub_zero] at h1

/-- The full subcritical scale is at most `(46 + B) / t ^ armExp 2` once `t ≤ 4 p`, `t ≤ 1` and
`1 / λ ≤ B / t ^ armExp 2`. -/
private theorem fullSubcriticalScale_le_of_terms (hp : 0 < p) (hpc : p < criticalBias 2)
    {a : ℕ} (ha : 0 < a) {t B : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hpt : t ≤ 4 * p)
    (hl : 1 / invCorrLength 2 p ≤ B / t ^ a) :
    fullSubcriticalScale 2 p ≤ (46 + B) / t ^ a := by
  have hp' : (0 : ℝ) < p := hp
  have hs : 0 < t ^ a := pow_pos ht a
  have hs_le_t : t ^ a ≤ t := pow_le_of_le_one ht.le ht1 ha.ne'
  have hs_le_one : t ^ a ≤ 1 := hs_le_t.trans ht1
  have hp_term : 1 / (p : ℝ) ≤ 4 / t ^ a :=
    (one_div_le_four_div hp' ht hpt).trans (div_le_div_of_nonneg_left (by norm_num) hs hs_le_t)
  have h1m : 1 / (1 - (p : ℝ)) ≤ 40 / t ^ a :=
    (one_div_one_sub_le_forty le_rfl hpc).trans (by rw [le_div_iff₀ hs]; linarith)
  have h2 : (2 : ℝ) ≤ 2 / t ^ a := by
    rw [le_div_iff₀ hs]
    linarith
  rw [fullSubcriticalScale_def]
  calc (2 : ℝ) + 1 / p + 1 / (1 - p) + 1 / invCorrLength 2 p
      ≤ 2 / t ^ a + 4 / t ^ a + 40 / t ^ a + B / t ^ a := by
        linarith
    _ = (46 + B) / t ^ a := by ring

/-- The scale of the subcritical phase in terms of two values of the two-point function. -/
theorem fullSubcriticalScale_two_le (hp : 0 < p) (hpc : p < criticalBias 2)
    (h : twoPoint p 0 (x + y) < (planePhaseConst : ℝ) * min (twoPoint p 0 x) (twoPoint p 0 y)) :
    fullSubcriticalScale 2 p ≤ 1 /
      ((planePhaseConst : ℝ) * min (twoPoint p 0 x) (twoPoint p 0 y) ^ planePhaseExp) := by
  obtain ⟨hx, -, hlam⟩ := planeLocalConst_lt_invCorrLength_mul hp h
  have ht : 0 < min (twoPoint p 0 x) (twoPoint p 0 y) :=
    lt_min (twoPoint_pos hp 0 x) (twoPoint_pos hp 0 y)
  have ht1 : min (twoPoint p 0 x) (twoPoint p 0 y) ≤ 1 :=
    (min_le_left _ _).trans (twoPoint_le_one ..)
  have hpt : min (twoPoint p 0 x) (twoPoint p 0 y) ≤ 4 * p := by
    have h4 := twoPoint_le_two_mul p hx.symm
    push_cast at h4
    exact (min_le_left _ _).trans (by linarith)
  have hsa := max_mul_pow_le_armConst hp hpc ht (min_le_left _ _) (min_le_right _ _)
  have ha : 0 < armExp 2 := armExp_pos 2
  rw [planePhaseExp_def]
  generalize armExp 2 = a at hsa ha ⊢
  have hterm := one_div_le_of_lt_mul (invCorrLength_pos (by omega) hp hpc)
    planeLocalConst_real_pos (pow_pos_of_pos ht a) hlam hsa
  refine (fullSubcriticalScale_le_of_terms hp hpc ha ht ht1 hpt hterm).trans ?_
  have hD : (0 : ℝ) < 46 + (armConst 2 : ℝ) / planeLocalConst :=
    add_pos_of_pos_of_nonneg (by norm_num)
      (div_nonneg (Nat.cast_nonneg _) planeLocalConst_real_pos.le)
  have hk : (0 : ℝ) < planePhaseConst := Rat.cast_pos.2 planePhaseConst_bounds.1
  have hD' : 46 + (armConst 2 : ℝ) / planeLocalConst ≤ 1 / planePhaseConst :=
    (le_one_div hk hD).1 planePhaseConst_real_le_inv
  calc (46 + (armConst 2 : ℝ) / planeLocalConst) / min (twoPoint p 0 x) (twoPoint p 0 y) ^ a
      ≤ (1 / planePhaseConst) / min (twoPoint p 0 x) (twoPoint p 0 y) ^ a :=
        div_le_div_of_nonneg_right hD' (pow_nonneg ht.le a)
    _ = 1 / (planePhaseConst * min (twoPoint p 0 x) (twoPoint p 0 y) ^ a) := div_div _ _ _

/-- The cast of `planePhaseConst` is less than `1 / 2`. -/
private theorem planePhaseConst_real_lt_half : (planePhaseConst : ℝ) < 1 / 2 := by
  have h : (planePhaseConst : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.2 planePhaseConst_bounds.2
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h

/-- **Scale test with three sites in the plane (soundness).** For `0 < p < p_c(ℤ²)` and arbitrary
sites `O`, `P`, `Q`, let `τ_p(O, Q) < c τ_p(O, P)` and `τ_p(O, Q) < c τ_p(P, Q)` with the constant
`c = planePhaseConst`. Then `w = c (τ_p(O, P) τ_p(P, Q)) ^ a`, `a = planePhaseExp`, satisfies
`0 < w < 1 / 2` and `2 + 1 / p + 1 / (1 - p) + 1 / λ(p) ≤ 1 / w`. -/
theorem plane_scaleTest_sound {p : unitInterval} (hp : 0 < p) (hpc : p < criticalBias 2)
    (O P Q : Site 2) (hu : twoPoint p O Q < (planePhaseConst : ℝ) * twoPoint p O P)
    (hv : twoPoint p O Q < (planePhaseConst : ℝ) * twoPoint p P Q) :
    let w : ℝ := (planePhaseConst : ℝ) * (twoPoint p O P * twoPoint p P Q) ^ planePhaseExp
    0 < w ∧ w < 1 / 2 ∧ fullSubcriticalScale 2 p ≤ 1 / w := by
  dsimp only
  have hk : (0 : ℝ) < planePhaseConst := Rat.cast_pos.2 planePhaseConst_bounds.1
  have hsum : (P - O) + (Q - P) = Q - O := by abel
  have hu' : twoPoint p 0 ((P - O) + (Q - P)) < (planePhaseConst : ℝ) * twoPoint p 0 (P - O) := by
    rw [hsum, ← twoPoint_eq_zero_sub p O Q, ← twoPoint_eq_zero_sub p O P]
    exact hu
  have hv' : twoPoint p 0 ((P - O) + (Q - P)) < (planePhaseConst : ℝ) * twoPoint p 0 (Q - P) := by
    rw [hsum, ← twoPoint_eq_zero_sub p O Q, ← twoPoint_eq_zero_sub p P Q]
    exact hv
  have hmin : twoPoint p 0 ((P - O) + (Q - P)) <
      (planePhaseConst : ℝ) * min (twoPoint p 0 (P - O)) (twoPoint p 0 (Q - P)) := by
    rw [mul_min_of_nonneg _ _ hk.le]
    exact lt_min hu' hv'
  have key := fullSubcriticalScale_two_le hp hpc hmin
  have he : 0 < planePhaseExp := one_le_planePhaseExp
  generalize planePhaseExp = e at he key ⊢
  rw [twoPoint_eq_zero_sub p O P, twoPoint_eq_zero_sub p P Q]
  have ha0 := twoPoint_pos hp 0 (P - O)
  have hb0 := twoPoint_pos hp 0 (Q - P)
  have ha1 := twoPoint_le_one p 0 (P - O)
  have hb1 := twoPoint_le_one p 0 (Q - P)
  have hab0 : 0 ≤ twoPoint p 0 (P - O) * twoPoint p 0 (Q - P) := (mul_pos ha0 hb0).le
  have hab1 : twoPoint p 0 (P - O) * twoPoint p 0 (Q - P) ≤ 1 :=
    (mul_le_of_le_one_right ha0.le hb1).trans ha1
  have hpow : 0 < (twoPoint p 0 (P - O) * twoPoint p 0 (Q - P)) ^ e :=
    pow_pos_of_pos (mul_pos ha0 hb0) e
  have hw_half : (planePhaseConst : ℝ) * (twoPoint p 0 (P - O) * twoPoint p 0 (Q - P)) ^ e
      < 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hab0 hab1 (n := e)) hk.le
    linarith [planePhaseConst_real_lt_half]
  have hwmin : (planePhaseConst : ℝ) * (twoPoint p 0 (P - O) * twoPoint p 0 (Q - P)) ^ e ≤
      (planePhaseConst : ℝ) * min (twoPoint p 0 (P - O)) (twoPoint p 0 (Q - P)) ^ e := by
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hab0 ?_ e) hk.le
    exact le_min (mul_le_of_le_one_right ha0.le hb1) (mul_le_of_le_one_left hb0.le ha1)
  exact ⟨mul_pos hk hpow, hw_half, key.trans (one_div_le_one_div_of_le (mul_pos hk hpow) hwmin)⟩

/-- Two steps along the first axis: `τ(n e₀, 2 n e₀) = τ(0, n e₀)`. -/
private theorem twoPoint_axis_step_eq (p : unitInterval) (n : ℕ) :
    twoPoint p (n • step (0 : Fin 2)) ((2 * n) • step (0 : Fin 2)) =
      twoPoint p 0 (n • step (0 : Fin 2)) := by
  rw [twoPoint_eq_zero_sub, two_mul, add_nsmul, add_sub_cancel_left]

/-- **Scale test with three sites in the plane (completeness).** For `0 < p < p_c(ℤ²)` the sites
`O = 0`, `P = n e₀`, `Q = 2 n e₀` pass the test for all large `n`, and `w` tends to `0`. -/
theorem plane_scaleTest_complete {p : unitInterval} (hp : 0 < p) (hpc : p < criticalBias 2) :
    Tendsto (fun n : ℕ => twoPoint p 0 ((2 * n) • step (0 : Fin 2)) /
        ((planePhaseConst : ℝ) * twoPoint p 0 (n • step (0 : Fin 2)))) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (planePhaseConst : ℝ) *
        (twoPoint p 0 (n • step (0 : Fin 2)) *
          twoPoint p (n • step (0 : Fin 2)) ((2 * n) • step (0 : Fin 2))) ^ planePhaseExp)
        atTop (𝓝 0) := by
  have hk : (0 : ℝ) < planePhaseConst := Rat.cast_pos.2 planePhaseConst_bounds.1
  refine ⟨?_, ?_⟩
  · simpa only [Real.rpow_one] using
      tendsto_twoPoint_mul_nsmul_step_div hp hpc 0 (m := 2) (s := 1) (by norm_num) hk
  have hdecay := tendsto_twoPoint_nsmul_step hp hpc 0
  have hmul : Tendsto (fun n : ℕ => (twoPoint p 0 (n • step (0 : Fin 2)) *
      twoPoint p 0 (n • step (0 : Fin 2))) ^ planePhaseExp) atTop (𝓝 0) := by
    have h := (hdecay.mul hdecay).pow planePhaseExp
    rwa [mul_zero, zero_pow (Nat.ne_of_gt one_le_planePhaseExp)] at h
  have h' := hmul.const_mul (planePhaseConst : ℝ)
  rw [mul_zero] at h'
  exact h'.congr fun n => by rw [twoPoint_axis_step_eq p n]

end Percolation.Lattice
