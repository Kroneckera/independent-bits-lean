/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Coordinate
public import BernoulliCube.Covariance
public import BernoulliCube.EfronStein
public import BernoulliCube.Fresh
public import BernoulliCube.Variance

/-!
# Majority is the most sensitive increasing event

Let the bits in a set `S` be fair, and let the other bits have any biases. For `i ∈ S` let
`X i = 2 x i - 1` be the sign of bit `i`.

* `sum_influence_le_bernExp_abs`: for every function with values in `[0, 1]`, in particular for
  every event, the influences of the bits in `S` sum to at most the mean of `|∑ i ∈ S, X i|`.
* `sum_influence_indicator_eq_bernExp_abs`: equality holds for every event that contains all words
  with a positive sum of the signs and no word with a negative sum, for example for the majority
  event.
* `bernExp_abs_sum_sign_le_sqrt`: the mean of `|∑ i ∈ S, X i|` is at most `√|S|`. So the influences
  of `N` fair bits on a function with values in `[0, 1]` sum to at most `√N`
  (`sum_influence_le_sqrt_card`).
* `sum_mul_influence_sq_le_bernCov`: for all biases and every function `f`, the sum of
  `p i (1 - p i) Inf_i(f) ^ 2` over any set of bits is at most the variance of `f`. For an event `A`
  and fair bits in `S`, the squares of the influences sum to at most `4 P(A) P(Aᶜ) ≤ 1`
  (`sum_influence_indicator_sq_le`).

The reason is that the influence of a bit is its correlation with the function
(`bernCov_bitInd_left`): the total influence is the correlation of the event with the sum of the
signs, and the event that is best correlated with this sum is the one determined by its sign.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {S : Finset ι}

/-- **Bessel's inequality for the bits.** For all biases and every function `f`, the sum of
`p i * (1 - p i) * Inf_i(f) ^ 2` over a set of bits is at most the variance of `f`. -/
theorem sum_mul_influence_sq_le_bernCov (hp : IsBias p) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    ∑ i ∈ S, p i * (1 - p i) * influence p f i ^ 2 ≤ bernCov p f f := by
  -- the variance of `f - ∑ i ∈ S, Inf_i(f) x i` is nonnegative
  set L : (ι → Bool) → ℝ := fun x => ∑ i ∈ S, influence p f i * bitInd (x i)
  have hfL : bernCov p f L = ∑ i ∈ S, p i * (1 - p i) * influence p f i ^ 2 := by
    rw [bernCov_finset_sum_right]
    refine sum_congr rfl fun i _ => ?_
    rw [bernCov_const_mul_right, bernCov_bitInd_right]
    ring
  have hLL : bernCov p L L = ∑ i ∈ S, p i * (1 - p i) * influence p f i ^ 2 := by
    rw [bernCov_sum_mul_self]
    refine sum_congr rfl fun i hi => ?_
    simp only [bernCov_bitInd_bitInd, mul_ite, mul_zero, sum_ite_eq, hi, ite_true]
    ring
  have h := bernCov_self_nonneg hp fun x => f x - L x
  rw [bernCov_sub_left, bernCov_sub_right, bernCov_sub_right, bernCov_comm p L f, hfL, hLL] at h
  linarith

/-- For an event and fair bits in `S`, the squares of the influences of these bits sum to at most
`4 P(A) P(Aᶜ)`. -/
theorem sum_influence_indicator_sq_le (hp : IsBias p) (hS : ∀ i ∈ S, p i = 1 / 2)
    (A : Set (ι → Bool)) :
    ∑ i ∈ S, influence p (A.indicator 1) i ^ 2 ≤ 4 * (bernProb p A * bernProb p Aᶜ) := by
  have h := sum_mul_influence_sq_le_bernCov hp (A.indicator 1) S
  have hsum : ∑ i ∈ S, p i * (1 - p i) * influence p (A.indicator 1) i ^ 2 =
      1 / 4 * ∑ i ∈ S, influence p (A.indicator 1) i ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [hS i hi]
    ring
  rw [hsum, bernCov_indicator_one, Set.inter_self] at h
  rw [bernProb_compl]
  linarith

/-- The influences of fair bits on `f` sum to the mean of `2 f - 1` times the sum of their signs. -/
private theorem bernExp_mul_sum_sign (hS : ∀ i ∈ S, p i = 1 / 2) (f : (ι → Bool) → ℝ) :
    bernExp p (fun x => (2 * f x - 1) * ∑ i ∈ S, (2 * bitInd (x i) - 1)) =
      ∑ i ∈ S, influence p f i := by
  simp only [mul_sum]
  rw [bernExp_finset_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := bernCov_bitInd_right p f i
  rw [bernCov, bernExp_bit, hS i hi] at h
  have hsplit : bernExp p (fun x => (2 * f x - 1) * (2 * bitInd (x i) - 1)) =
      4 * bernExp p (fun x => f x * bitInd (x i)) - 2 * bernExp p f -
        (2 * bernExp p (fun x => bitInd (x i)) - 1) := by
    rw [← bernExp_const p 1, ← bernExp_const_mul, ← bernExp_const_mul, ← bernExp_const_mul,
      ← bernExp_sub, ← bernExp_sub, ← bernExp_sub, bernExp_const]
    exact bernExp_congr p fun x => by ring
  rw [hsplit, bernExp_bit, hS i hi]
  linarith

/-- **The total influence of fair bits.** For a function with values in `[0, 1]` the influences of
the bits in a set `S` of fair bits sum to at most the mean absolute value of the sum of the signs of
these bits. The other bits may have any biases. -/
theorem sum_influence_le_bernExp_abs (hp : IsBias p) (hS : ∀ i ∈ S, p i = 1 / 2)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i ∈ S, influence p f i ≤ bernExp p fun x => |∑ i ∈ S, (2 * bitInd (x i) - 1)| := by
  rw [← bernExp_mul_sum_sign hS f]
  refine (le_abs_self _).trans (abs_bernExp_le hp fun x => ?_)
  rw [abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;> linarith [(hf x).1, (hf x).2]

/-- **Majority is the most sensitive event**: the bound of `sum_influence_le_bernExp_abs` is an
equality for every event that contains all words with a positive sum of the signs in `S` and no word
with a negative sum. -/
theorem sum_influence_indicator_eq_bernExp_abs (hS : ∀ i ∈ S, p i = 1 / 2) {A : Set (ι → Bool)}
    (hpos : ∀ x, 0 < ∑ i ∈ S, (2 * bitInd (x i) - 1) → x ∈ A)
    (hneg : ∀ x ∈ A, 0 ≤ ∑ i ∈ S, (2 * bitInd (x i) - 1)) :
    ∑ i ∈ S, influence p (A.indicator 1) i =
      bernExp p fun x => |∑ i ∈ S, (2 * bitInd (x i) - 1)| := by
  rw [← bernExp_mul_sum_sign hS]
  refine bernExp_congr p fun x => ?_
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Pi.one_apply, abs_of_nonneg (hneg x hx)]
    ring
  · rw [Set.indicator_of_notMem hx, abs_of_nonpos (not_lt.1 (mt (hpos x) hx))]
    ring

/-- The mean absolute value of a sum of `m` independent fair signs is at most `√m`. -/
theorem bernExp_abs_sum_sign_le_sqrt (hp : IsBias p) (hS : ∀ i ∈ S, p i = 1 / 2) :
    bernExp p (fun x => |∑ i ∈ S, (2 * bitInd (x i) - 1)|) ≤ √(#S : ℝ) := by
  have hsq : bernExp p (fun x => (∑ i ∈ S, (2 * bitInd (x i) - 1)) ^ 2) = #S := by
    rw [bernExp_sum_sq_of_orthogonal p S fun i hi j hj hij => ?_]
    · have h : ∀ i, bernExp p (fun x => (2 * bitInd (x i) - 1) ^ 2) = 1 := fun i => by
        refine (bernExp_congr p fun x => ?_).trans (bernExp_const p 1)
        cases x i <;> norm_num
      simp [h]
    · rw [bernExp_comp_apply_apply p hij fun a b => (2 * bitInd a - 1) * (2 * bitInd b - 1),
        hS i hi, hS j hj]
      norm_num
  refine Real.le_sqrt_of_sq_le ?_
  have h := bernExp_mul_sq_le hp (fun x => |∑ i ∈ S, (2 * bitInd (x i) - 1)|) fun _ => 1
  simpa only [mul_one, sq_abs, one_pow, bernExp_const, hsq] using h

/-- **The trivial influence bound**: the fair influences of a function with values in `[0, 1]` on
`N` coordinates sum to at most `√N`. -/
theorem sum_influence_le_sqrt_card {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, influence (fun _ => 1 / 2) f i ≤ √(Fintype.card ι) := by
  have hp : IsBias fun _ : ι => (1 / 2 : ℝ) := fun _ => ⟨by norm_num, by norm_num⟩
  rw [← card_univ]
  exact (sum_influence_le_bernExp_abs hp (fun _ _ => rfl) hf).trans
    (bernExp_abs_sum_sign_le_sqrt hp fun _ _ => rfl)

end BernoulliCube
