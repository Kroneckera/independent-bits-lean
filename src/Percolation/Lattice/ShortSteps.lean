/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Percolation.Lattice.Detour

/-!
# Short steps

Outline: `GUIDE.md` §12.10.

At a small bias `p` the two-point function `τ` of `ℤ^d` sees the steps of the lattice: a neighbour
of `0` has `τ ≥ p`, every other site `x ≠ 0` has `τ(0, x) ≤ (2 d p)²`. This file recognizes a short
step from the values of `τ` alone, without knowledge of `p`.

* `twoPoint_two_nsmul_step_sub_sq_le`: `0 ≤ τ(0, 2 eᵢ) - τ(0, eᵢ)² ≤ (2 d p) ^ 4`; the only path of
  two bonds from `0` to `2 eᵢ` goes through `eᵢ`.
* `shortStepResidual p a b c = (τ(a, c) - τ(a, b) τ(b, c))² / (Cₐ τ(a, b)⁵ τ(b, c)²)` with the
  integer constant `Cₐ = shortStepConst d = 8 (2 d) ^ 7`. It is at most `1 / 8` at the triple
  `0, eᵢ, 2 eᵢ`, at every bias (`shortStepResidual_step_le`).
* If the residual is less than `1` at a triple with `a ≠ b ≠ c`, then `τ(a, b)` is not much less
  than at a neighbour: `τ(a, b) ^ 3 > c p ^ 4` at the biases `0 < p ≤ q₀ < 1`, with the rational
  constant `c = shortStepRate d q₀` (`mul_pow_four_lt_of_shortStepResidual_lt_one`). This follows
  from the detour inequality.
* Below the rational bias `shortStepBias d q₀`, a pair of sites with more than half the
  probability of such a step is a pair of neighbours (`oneNorm_sub_eq_one_of_shortStepResidual`);
  above it, `τ(a, b) > (shortStepBias d q₀)²` (`sq_shortStepBias_lt`).
-/

@[expose] public section

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval}

/-! ### Counting short paths -/

/-- Two different sites that are not neighbours are connected with probability at most `(2 d p)²`,
at every bias. -/
theorem twoPoint_le_sq (p : unitInterval) {x y : Site d} (hxy : x ≠ y) (h : oneNorm (y - x) ≠ 1) :
    twoPoint p x y ≤ (2 * d * p) ^ 2 := by
  have h₀ : oneNorm (y - x) ≠ 0 := by simpa [sub_eq_zero] using hxy.symm
  have hp : 0 ≤ 2 * d * (p : ℝ) := by have := unitInterval.nonneg p; positivity
  rcases le_total (2 * d * (p : ℝ)) 1 with hp₁ | hp₁
  · exact (twoPoint_le_pow_oneNorm p x y).trans (pow_le_pow_of_le_one hp hp₁ (by omega))
  · exact (twoPoint_le_one p x y).trans (one_le_pow₀ hp₁)

/-- One step of a connection from `0` to `n eᵢ`, `n ≥ 1`: the first bond leads to `eᵢ`, or to one of
the other `2 d - 1` neighbours of `0`, which have the distance `n + 1` from `n eᵢ`. -/
theorem twoPoint_nsmul_step_le_mul_add (p : unitInterval) (i : Fin d) {n : ℕ} (hn : n ≠ 0) :
    twoPoint p 0 (n • step i) ≤
      p * twoPoint p (step i) (n • step i) + (2 * d - 1) * p * (2 * d * p) ^ (n + 1) := by
  have h₀ : (0 : Site d) ≠ n • step i := fun h => hn <| by
    have := congrArg oneNorm h
    rwa [oneNorm_nsmul, oneNorm_step, mul_one, oneNorm_zero, eq_comm] at this
  have hplus : ∀ j, twoPoint p (0 - step j) (n • step i) ≤ (2 * d * p) ^ (n + 1) := fun j => by
    have h : oneNorm (n • step i - (0 - step j)) = n + 1 := by
      rcases eq_or_ne i j with rfl | hij
      · rw [zero_sub, sub_neg_eq_add, ← succ_nsmul, oneNorm_nsmul, oneNorm_step, mul_one]
      · have := oneNorm_zsmul_step_add_zsmul_step hij n 1
        rwa [natCast_zsmul, one_smul, ← sub_neg_eq_add, ← zero_sub] at this
    exact h ▸ twoPoint_le_pow_oneNorm p _ _
  have hminus : ∀ j ≠ i, twoPoint p (0 + step j) (n • step i) ≤ (2 * d * p) ^ (n + 1) :=
    fun j hj => by
      have h : oneNorm (n • step i - (0 + step j)) = n + 1 := by
        have := oneNorm_zsmul_step_add_zsmul_step hj.symm n (-1)
        rwa [natCast_zsmul, neg_one_smul, ← sub_eq_add_neg, ← zero_add (step j)] at this
      exact h ▸ twoPoint_le_pow_oneNorm p _ _
  refine (twoPoint_le_sum_step p h₀).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), zero_add]
  have h₁ : ∑ j ∈ Finset.univ.erase i, twoPoint p (0 + step j) (n • step i) ≤
      (d - 1) * (2 * d * p : ℝ) ^ (n + 1) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun j hj =>
      hminus j (Finset.ne_of_mem_erase hj)).trans_eq ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pred i.pos]
  have h₂ : ∑ j, twoPoint p (0 - step j) (n • step i) ≤ d * (2 * d * p : ℝ) ^ (n + 1) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => hplus j).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc _ ≤ p * (twoPoint p (step i) (n • step i) + (d - 1) * (2 * d * p) ^ (n + 1) +
        d * (2 * d * p : ℝ) ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left (by gcongr) (unitInterval.nonneg p)
    _ = _ := by ring

/-- **The step `2 eᵢ`.** The connections of `0` to `2 eᵢ` that do not use the two bonds between
them have probability at most `(2 d p) ^ 4`. -/
theorem twoPoint_two_nsmul_step_le (p : unitInterval) (i : Fin d) :
    twoPoint p 0 (2 • step i) ≤ p ^ 2 + (2 * d * p) ^ 4 := by
  have hp := unitInterval.nonneg p
  have h₁ := twoPoint_nsmul_step_le_mul_add p i one_ne_zero
  have h₂ := twoPoint_nsmul_step_le_mul_add p i two_ne_zero
  rw [twoPoint_eq_zero_sub p (step i), two_nsmul, add_sub_cancel_right, ← two_nsmul] at h₂
  rw [one_nsmul, twoPoint_self, mul_one] at h₁
  calc _ ≤ _ := h₂
    _ ≤ p * (p + (2 * d - 1) * p * (2 * d * p) ^ (1 + 1)) +
        (2 * d - 1) * p * (2 * d * p) ^ (2 + 1) := by gcongr
    _ = p ^ 2 + (2 * d * p) ^ 4 - (2 * d * p ^ 2) ^ 2 := by ring
    _ ≤ _ := sub_le_self _ (sq_nonneg _)

/-- `τ(0, 2 eᵢ) - τ(0, eᵢ)²` is at least `0`, by Harris' inequality, and at most `(2 d p) ^ 4`. -/
theorem twoPoint_two_nsmul_step_sub_sq_le (p : unitInterval) (i : Fin d) :
    0 ≤ twoPoint p 0 (2 • step i) - twoPoint p 0 (step i) ^ 2 ∧
      twoPoint p 0 (2 • step i) - twoPoint p 0 (step i) ^ 2 ≤ (2 * d * p) ^ 4 := by
  have h : (p : ℝ) ^ 2 ≤ twoPoint p 0 (step i) ^ 2 :=
    pow_le_pow_left₀ (unitInterval.nonneg p) (le_twoPoint_step p i) 2
  exact ⟨sub_nonneg.2 (twoPoint_pow_le_nsmul p (step i) 2),
    by linarith [twoPoint_two_nsmul_step_le p i]⟩

/-! ### The residual of a short step -/

/-- The constant `Cₐ = 8 (2 d) ^ 7` in the residual of a short step. -/
def shortStepConst (d : ℕ) : ℕ := 8 * (2 * d) ^ 7

/-- The residual `(τ(a, c) - τ(a, b) τ(b, c))² / (Cₐ τ(a, b)⁵ τ(b, c)²)` of a triple of sites. A
value less than `1` certifies that `a` and `b` are close to each other. The denominator is positive
at every bias `p > 0`. -/
noncomputable def shortStepResidual (p : unitInterval) (a b c : Site d) : ℝ :=
  (twoPoint p a c - twoPoint p a b * twoPoint p b c) ^ 2 /
    (shortStepConst d * twoPoint p a b ^ 5 * twoPoint p b c ^ 2)

/-- Unfolding of `Lattice.shortStepResidual`. -/
theorem shortStepResidual_def (p : unitInterval) (a b c : Site d) :
    shortStepResidual p a b c = (twoPoint p a c - twoPoint p a b * twoPoint p b c) ^ 2 /
      (shortStepConst d * twoPoint p a b ^ 5 * twoPoint p b c ^ 2) :=
  rfl

/-- **The triple `0, eᵢ, 2 eᵢ` passes the test**: its residual is at most `1 / 8` at every bias. -/
theorem shortStepResidual_step_le (p : unitInterval) (i : Fin d) :
    shortStepResidual p 0 (step i) (2 • step i) ≤ 1 / 8 := by
  have hu : twoPoint p (step i) (2 • step i) = twoPoint p 0 (step i) := by
    rw [twoPoint_eq_zero_sub, two_nsmul, add_sub_cancel_right]
  obtain ⟨h₀, h₁⟩ := twoPoint_two_nsmul_step_sub_sq_le p i
  have hp := le_twoPoint_step p i
  have h₂ : twoPoint p 0 (2 • step i) - twoPoint p 0 (step i) ^ 2 ≤ 1 := by
    linarith [twoPoint_le_one p 0 (2 • step i), sq_nonneg (twoPoint p 0 (step i))]
  rw [shortStepResidual_def, hu, ← sq]
  generalize twoPoint p 0 (2 • step i) - twoPoint p 0 (step i) ^ 2 = δ at *
  generalize twoPoint p 0 (step i) = u at *
  have hp₀ : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have ht : 0 ≤ 2 * d * (p : ℝ) := by positivity
  -- `δ` is at most `1` and at most the fourth power of `2 d p`
  have h : δ ^ 2 ≤ (2 * d * (p : ℝ)) ^ 7 := by
    rcases le_total (2 * d * (p : ℝ)) 1 with h | h
    · calc δ ^ 2 ≤ ((2 * d * (p : ℝ)) ^ 4) ^ 2 := pow_le_pow_left₀ h₀ h₁ 2
        _ = (2 * d * (p : ℝ)) ^ 8 := by rw [← pow_mul]
        _ ≤ _ := pow_le_pow_of_le_one ht h (by norm_num)
    · exact (pow_le_one₀ h₀ h₂).trans (one_le_pow₀ h)
  refine div_le_of_le_mul₀ (by have := hp₀.trans hp; positivity) (by norm_num) (h.trans ?_)
  rw [shortStepConst, mul_pow]
  push_cast
  calc (2 * d : ℝ) ^ 7 * (p : ℝ) ^ 7 ≤ (2 * d : ℝ) ^ 7 * u ^ 7 := by gcongr
    _ = _ := by ring

/-! ### Passing the test forces a short step -/

/-- The rational constant `(1 - q₀) ^ (4 d) / (2 ^ 14 d ^ 11)` in the lower bound for the two-point
function at a short step, for the biases `p ≤ q₀`. -/
def shortStepRate (d : ℕ) (q₀ : ℚ) : ℚ := (1 - q₀) ^ (4 * d) / (2 ^ 14 * d ^ 11)

/-- The rational bias `(1 - q₀) ^ (4 d) / (2 ^ 23 d ^ 17)` below which the residual test recognizes
the neighbours. -/
def shortStepBias (d : ℕ) (q₀ : ℚ) : ℚ := (1 - q₀) ^ (4 * d) / (2 ^ 23 * d ^ 17)

/-- The two constants of the residual test are proportional. -/
theorem shortStepRate_eq (hd : d ≠ 0) (q₀ : ℚ) :
    shortStepRate d q₀ = 2 ^ 9 * d ^ 6 * shortStepBias d q₀ := by
  have : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hd
  rw [shortStepRate, shortStepBias]
  field_simp

variable {q₀ : ℚ}

/-- The constant of the residual test is positive. -/
theorem shortStepRate_pos (hd : d ≠ 0) (hq : q₀ < 1) : 0 < shortStepRate d q₀ := by
  have := sub_pos.2 hq
  have := Nat.pos_of_ne_zero hd
  rw [shortStepRate]
  positivity

/-- The bias of the residual test is positive. -/
theorem shortStepBias_pos (hd : d ≠ 0) (hq : q₀ < 1) : 0 < shortStepBias d q₀ := by
  have := sub_pos.2 hq
  have := Nat.pos_of_ne_zero hd
  rw [shortStepBias]
  positivity

/-- **Passing the test bounds the step from below.** Let `d ≥ 2` and `0 < p ≤ q₀ < 1`. If the
residual of a triple with `a ≠ b` and `b ≠ c` is less than `1`, then
`τ(a, b) ^ 3 > shortStepRate d q₀ * p ^ 4`. -/
theorem mul_pow_four_lt_of_shortStepResidual_lt_one (hd : 2 ≤ d) (hp : 0 < p) (hpq : (p : ℝ) ≤ q₀)
    (hq : q₀ < 1) {a b c : Site d} (hab : a ≠ b) (hbc : b ≠ c)
    (h : shortStepResidual p a b c < 1) :
    (shortStepRate d q₀ : ℝ) * p ^ 4 < twoPoint p a b ^ 3 := by
  have hdet := one_add_mul_twoPoint_mul_twoPoint_le hd p hab hbc
  have hu := twoPoint_pos hp a b
  have hv := twoPoint_pos hp b c
  have hC : (0 : ℝ) < shortStepConst d := by
    rw [shortStepConst]
    positivity
  rw [shortStepResidual_def, div_lt_one (by positivity)] at h
  generalize twoPoint p a b = u at *
  generalize twoPoint p b c = v at *
  have hp₀ : (0 : ℝ) < p := hp
  have hq' : (0 : ℝ) < 1 - q₀ := sub_pos.2 (by exact_mod_cast hq)
  have hd' : (0 : ℝ) < d := by positivity
  -- the surplus of the detour inequality, with `q₀` in place of `p`
  set K : ℝ := p ^ 2 * (1 - q₀) ^ (2 * d) / (4 * d ^ 2) with hK
  have hKp : K ≤ p ^ 2 * (1 - p) ^ (2 * d) / (4 * d ^ 2) := by rw [hK]; gcongr
  have h₁ : K * (u * v) ≤ twoPoint p a c - u * v := by
    have := mul_le_mul_of_nonneg_right hKp (mul_pos hu hv).le
    linarith
  have h₂ : (K * (u * v)) ^ 2 < shortStepConst d * u ^ 5 * v ^ 2 :=
    (pow_le_pow_left₀ (by positivity) h₁ 2).trans_lt h
  have h₃ : K ^ 2 < shortStepConst d * u ^ 3 := by
    refine lt_of_mul_lt_mul_right (a := u ^ 2 * v ^ 2) ?_ (by positivity)
    calc K ^ 2 * (u ^ 2 * v ^ 2) = (K * (u * v)) ^ 2 := by ring
      _ < _ := h₂
      _ = _ := by ring
  refine lt_of_mul_lt_mul_left (a := (shortStepConst d : ℝ)) (lt_of_eq_of_lt ?_ h₃) hC.le
  rw [hK, shortStepConst, shortStepRate]
  push_cast
  field_simp
  ring

/-- **Recognition of neighbours, the core.** Let `c p ^ 4 < u ^ 3`, where the bias `p > 0` is small
in comparison with `c`: `2 ^ 9 d ^ 6 p ≤ c`. Then two different sites with `τ(x, y) ≥ u / 2` are
neighbours, because the two-point function of other sites is at most `(2 d p)²`. -/
theorem oneNorm_sub_eq_one_of_mul_pow_four_lt (hp : 0 < p) {c u : ℝ}
    (hpc : 2 ^ 9 * d ^ 6 * (p : ℝ) ≤ c) (hu₀ : 0 ≤ u) (h : c * p ^ 4 < u ^ 3) {x y : Site d}
    (hxy : x ≠ y) (hu : u ≤ 2 * twoPoint p x y) : oneNorm (y - x) = 1 := by
  by_contra hne
  have hp₀ : (0 : ℝ) < p := hp
  have hu' : u ≤ 2 * (2 * d * p) ^ 2 := by linarith [twoPoint_le_sq p hxy hne]
  refine lt_irrefl (2 ^ 9 * d ^ 6 * (p : ℝ) ^ 5) ?_
  calc 2 ^ 9 * d ^ 6 * (p : ℝ) ^ 5 = 2 ^ 9 * d ^ 6 * (p : ℝ) * p ^ 4 := by ring
    _ ≤ c * (p : ℝ) ^ 4 := by gcongr
    _ < u ^ 3 := h
    _ ≤ (2 * (2 * d * p) ^ 2) ^ 3 := pow_le_pow_left₀ hu₀ hu' 3
    _ = 2 ^ 9 * d ^ 6 * (p : ℝ) ^ 6 := by ring
    _ ≤ 2 ^ 9 * d ^ 6 * (p : ℝ) ^ 5 := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hp₀.le (unitInterval.le_one p) (by norm_num)) (by positivity)

/-- **Recognition of neighbours at a small bias.** Let `d ≥ 2`, `q₀ < 1` and
`0 < p ≤ shortStepBias d q₀`, `p ≤ q₀`. If a triple `a ≠ b ≠ c` passes the residual test, then every
pair of different sites with `τ(x, y) > τ(a, b) / 2` is a pair of neighbours. -/
theorem oneNorm_sub_eq_one_of_shortStepResidual (hd : 2 ≤ d) (hp : 0 < p) (hpq : (p : ℝ) ≤ q₀)
    (hq : q₀ < 1) (hpb : (p : ℝ) ≤ shortStepBias d q₀) {a b c x y : Site d} (hab : a ≠ b)
    (hbc : b ≠ c) (h : shortStepResidual p a b c < 1) (hxy : x ≠ y)
    (hτ : twoPoint p a b / 2 < twoPoint p x y) : oneNorm (y - x) = 1 := by
  have hrate : 2 ^ 9 * d ^ 6 * (p : ℝ) ≤ shortStepRate d q₀ := by
    rw [shortStepRate_eq (by omega)]
    push_cast
    gcongr
  exact oneNorm_sub_eq_one_of_mul_pow_four_lt hp hrate (twoPoint_nonneg p a b)
    (mul_pow_four_lt_of_shortStepResidual_lt_one hd hp hpq hq hab hbc h) hxy (by linarith)

/-- **A lower bound at the other biases.** Let `d ≥ 2` and `shortStepBias d q₀ ≤ p ≤ q₀ < 1`. If a
triple `a ≠ b ≠ c` passes the residual test, then `τ(a, b)` is larger than the square of the
constant `shortStepBias d q₀`. -/
theorem sq_shortStepBias_lt (hd : 2 ≤ d) (hpq : (p : ℝ) ≤ q₀) (hq : q₀ < 1)
    (hpb : (shortStepBias d q₀ : ℝ) ≤ p) {a b c : Site d} (hab : a ≠ b) (hbc : b ≠ c)
    (h : shortStepResidual p a b c < 1) : (shortStepBias d q₀ : ℝ) ^ 2 < twoPoint p a b := by
  have hb : (0 : ℝ) < shortStepBias d q₀ := by exact_mod_cast shortStepBias_pos (by omega) hq
  have hp : (0 : ℝ) < p := hb.trans_le hpb
  have hb₁ : (shortStepBias d q₀ : ℝ) ≤ 1 := hpb.trans (unitInterval.le_one p)
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hrate : (shortStepBias d q₀ : ℝ) ≤ shortStepRate d q₀ := by
    rw [shortStepRate_eq (by omega)]
    push_cast
    exact le_mul_of_one_le_left hb.le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hd₁))
  refine lt_of_pow_lt_pow_left₀ 3 (twoPoint_nonneg p a b) ?_
  calc ((shortStepBias d q₀ : ℝ) ^ 2) ^ 3 = (shortStepBias d q₀ : ℝ) ^ 6 := by rw [← pow_mul]
    _ ≤ (shortStepBias d q₀ : ℝ) ^ 5 := pow_le_pow_of_le_one hb.le hb₁ (by norm_num)
    _ = shortStepBias d q₀ * (shortStepBias d q₀ : ℝ) ^ 4 := by ring
    _ ≤ (shortStepRate d q₀ : ℝ) * (p : ℝ) ^ 4 :=
        mul_le_mul hrate (pow_le_pow_left₀ hb.le hpb 4) (by positivity) (hb.le.trans hrate)
    _ < _ := mul_pow_four_lt_of_shortStepResidual_lt_one hd hp hpq hq hab hbc h

end Percolation.Lattice
