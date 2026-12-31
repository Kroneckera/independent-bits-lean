/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Covariance on a Bernoulli product and Harris' inequality

`bernCov p f g = E[f g] - E f · E g` is symmetric and bilinear, vanishes on constants and ignores
added constants. The variance of a weighted sum is the double sum of the covariances
(`bernCov_sum_mul_self`), and on a product over `ι ⊕ κ` the law of total covariance holds
(`bernCov_sumElim`). The covariance of two indicators is `P(A ∩ B) - P(A) P(B)`
(`bernCov_indicator_one`). See `GUIDE.md`, section 3.

*Harris' inequality* (`bernCov_nonneg`, from Mathlib's FKG inequality `fkg`): increasing
functions are positively correlated; so are decreasing ones, and an increasing and a decreasing
function are negatively correlated. In product form it reads `E f · E g ≤ E[f g]`
(`bernExp_mul_bernExp_le_bernExp_mul`), and for two upper sets `P(A) P(B) ≤ P(A ∩ B)`
(`bernProb_mul_le_bernProb_inter`).

Consequences against an increasing `V`: covariance grows along increasing differences (if
`C - A` is increasing then `Cov(A, V) ≤ Cov(C, V)`); for increasing `[0, 1]`-valued `X, Y`,
`Cov(X Y, V) ≤ Cov(X, V) + Cov(Y, V)`, as `X + Y - X Y = 1 - (1 - X)(1 - Y)` is increasing; for
increasing `X, Y`, `Cov(max X Y, V) ≤ Cov(X, V) + Cov(Y, V)`, as `X + Y - max X Y = min X Y`.

*Companions* (`bernCov_le_bernExp_companion`): for increasing `X`, `X'`, `Y` the covariance of `X`
and `Y` is at most `E[(X + X' - 1) Y] - (E X + E X' - 1) E Y`. In particular, if `E X + E X' = 1`
and `E[(X + X' - 1) Y] = 0`, then `E[X Y] = E X * E Y` (`bernExp_mul_eq_of_companion`): two
conditions that are linear in the masses imply a product formula, which is quadratic.
-/

@[expose] public section

namespace BernoulliCube

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Covariance under the Bernoulli product with success probabilities `p`. -/
def bernCov (p : ι → ℝ) (f g : (ι → Bool) → ℝ) : ℝ :=
  bernExp p (fun x => f x * g x) - bernExp p f * bernExp p g

/-- The expectation of a product is the covariance plus the product of the expectations. -/
theorem bernExp_mul_eq_bernCov_add (p : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    bernExp p (fun x => f x * g x) = bernCov p f g + bernExp p f * bernExp p g := by
  rw [bernCov, sub_add_cancel]

/-! ### Bilinearity -/

/-- The covariance is the expectation of the first function, centred, times the second. -/
theorem bernCov_eq_bernExp_sub_mul (p : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    bernCov p f g = bernExp p (fun x => (f x - bernExp p f) * g x) := by
  simp only [bernCov, sub_mul, bernExp_sub, bernExp_const_mul]

/-- The covariance of two indicators is `P(A ∩ B) - P(A) P(B)`. -/
theorem bernCov_indicator_one (q : ι → ℝ) (A B : Set (ι → Bool)) :
    bernCov q (A.indicator 1) (B.indicator 1) =
      bernProb q (A ∩ B) - bernProb q A * bernProb q B := by
  rw [bernCov, ← bernExp_indicator_mul_indicator]
  rfl

/-- Covariance is symmetric. -/
theorem bernCov_comm (p : ι → ℝ) (f g : (ι → Bool) → ℝ) : bernCov p f g = bernCov p g f := by
  simp only [bernCov, mul_comm]

/-- Covariance is additive in the first function. -/
theorem bernCov_add_left (p : ι → ℝ) (f₁ f₂ g : (ι → Bool) → ℝ) :
    bernCov p (fun x => f₁ x + f₂ x) g = bernCov p f₁ g + bernCov p f₂ g := by
  simp only [bernCov, add_mul, bernExp_add]
  ring

/-- Covariance commutes with subtraction in the first function. -/
theorem bernCov_sub_left (p : ι → ℝ) (f₁ f₂ g : (ι → Bool) → ℝ) :
    bernCov p (fun x => f₁ x - f₂ x) g = bernCov p f₁ g - bernCov p f₂ g := by
  simp only [bernCov, sub_mul, bernExp_sub]
  ring

/-- Covariance commutes with negation in the first function. -/
theorem bernCov_neg_left (p : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    bernCov p (fun x => -f x) g = -bernCov p f g := by
  simp only [bernCov, neg_mul, bernExp_neg]
  ring

/-- A constant factor of the first function may be taken out of the covariance. -/
theorem bernCov_const_mul_left (p : ι → ℝ) (c : ℝ) (f g : (ι → Bool) → ℝ) :
    bernCov p (fun x => c * f x) g = c * bernCov p f g := by
  simp only [bernCov, mul_assoc, bernExp_const_mul]
  ring

/-- A constant has covariance zero with every function. -/
theorem bernCov_const_left (p : ι → ℝ) (c : ℝ) (g : (ι → Bool) → ℝ) :
    bernCov p (fun _ => c) g = 0 := by
  simp only [bernCov, bernExp_const_mul, bernExp_const]
  ring

/-- Adding a constant to the first function does not change the covariance. -/
theorem bernCov_add_const_left (p : ι → ℝ) (c : ℝ) (f g : (ι → Bool) → ℝ) :
    bernCov p (fun x => f x + c) g = bernCov p f g := by
  rw [bernCov_add_left, bernCov_const_left, add_zero]

/-- Covariance commutes with finite sums in the first function. -/
theorem bernCov_finset_sum_left {β : Type*} (p : ι → ℝ) (s : Finset β)
    (f : β → (ι → Bool) → ℝ) (g : (ι → Bool) → ℝ) :
    bernCov p (fun x => ∑ a ∈ s, f a x) g = ∑ a ∈ s, bernCov p (f a) g := by
  simp only [bernCov, sum_mul, bernExp_finset_sum, sum_sub_distrib]

/-- Covariance is additive in the second function. -/
theorem bernCov_add_right (p : ι → ℝ) (f g₁ g₂ : (ι → Bool) → ℝ) :
    bernCov p f (fun x => g₁ x + g₂ x) = bernCov p f g₁ + bernCov p f g₂ := by
  simp only [bernCov_comm p f, bernCov_add_left]

/-- Covariance commutes with subtraction in the second function. -/
theorem bernCov_sub_right (p : ι → ℝ) (f g₁ g₂ : (ι → Bool) → ℝ) :
    bernCov p f (fun x => g₁ x - g₂ x) = bernCov p f g₁ - bernCov p f g₂ := by
  simp only [bernCov_comm p f, bernCov_sub_left]

/-- Covariance commutes with negation in the second function. -/
theorem bernCov_neg_right (p : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    bernCov p f (fun x => -g x) = -bernCov p f g := by
  simp only [bernCov_comm p f, bernCov_neg_left]

/-- A constant factor of the second function may be taken out of the covariance. -/
theorem bernCov_const_mul_right (p : ι → ℝ) (c : ℝ) (f g : (ι → Bool) → ℝ) :
    bernCov p f (fun x => c * g x) = c * bernCov p f g := by
  simp only [bernCov_comm p f, bernCov_const_mul_left]

/-- Every function has covariance zero with a constant. -/
theorem bernCov_const_right (p : ι → ℝ) (f : (ι → Bool) → ℝ) (c : ℝ) :
    bernCov p f (fun _ => c) = 0 := by
  rw [bernCov_comm, bernCov_const_left]

/-- Adding a constant to the second function does not change the covariance. -/
theorem bernCov_add_const_right (p : ι → ℝ) (c : ℝ) (f g : (ι → Bool) → ℝ) :
    bernCov p f (fun x => g x + c) = bernCov p f g := by
  simp only [bernCov_comm p f, bernCov_add_const_left]

/-- Covariance commutes with finite sums in the second function. -/
theorem bernCov_finset_sum_right {β : Type*} (p : ι → ℝ) (s : Finset β)
    (f : (ι → Bool) → ℝ) (g : β → (ι → Bool) → ℝ) :
    bernCov p f (fun x => ∑ a ∈ s, g a x) = ∑ a ∈ s, bernCov p f (g a) := by
  simp only [bernCov_comm p f, bernCov_finset_sum_left]

/-- The covariance of `a + s f` and `b + t e`, expanded in `s` and `t`. -/
theorem bernCov_affine (p : ι → ℝ) (a f b e : (ι → Bool) → ℝ) (s t : ℝ) :
    bernCov p (fun x => a x + s * f x) (fun x => b x + t * e x) =
      bernCov p a b + t * bernCov p a e + s * bernCov p f b + s * t * bernCov p f e := by
  simp only [bernCov_add_left, bernCov_add_right, bernCov_const_mul_left,
    bernCov_const_mul_right]
  ring

/-- The variance of a weighted sum is the double sum of the weighted covariances. -/
theorem bernCov_sum_mul_self {β : Type*} (p : ι → ℝ) (s : Finset β) (a : β → ℝ)
    (f : β → (ι → Bool) → ℝ) :
    bernCov p (fun x => ∑ i ∈ s, a i * f i x) (fun x => ∑ i ∈ s, a i * f i x) =
      ∑ i ∈ s, ∑ j ∈ s, a i * a j * bernCov p (f i) (f j) := by
  rw [bernCov_finset_sum_left]
  refine sum_congr rfl fun i _ => ?_
  rw [bernCov_const_mul_left, bernCov_finset_sum_right, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [bernCov_const_mul_right, mul_assoc]

/-- **Law of total covariance** on a product over `ι ⊕ κ`: the covariance is the mean of the
conditional covariances given the coordinates in `ι`, plus the covariance of the conditional
means. -/
theorem bernCov_sumElim {κ : Type*} [Fintype κ] [DecidableEq κ] (p : ι → ℝ) (q : κ → ℝ)
    (F H : (ι ⊕ κ → Bool) → ℝ) :
    bernCov (Sum.elim p q) F H =
      bernExp p (fun x => bernCov q (fun z => F (Sum.elim x z)) fun z => H (Sum.elim x z)) +
        bernCov p (fun x => bernExp q fun z => F (Sum.elim x z))
          fun x => bernExp q fun z => H (Sum.elim x z) := by
  simp only [bernCov, bernExp_sumElim, bernExp_sub]
  ring

/-! ### Harris' inequality -/

/-- **Harris' inequality**: increasing functions are positively correlated. -/
theorem bernCov_nonneg {p : ι → ℝ} (hp : IsBias p) {f g : (ι → Bool) → ℝ} (hf : Monotone f)
    (hg : Monotone g) : 0 ≤ bernCov p f g := by
  -- shift both functions to be nonnegative, then apply the FKG inequality
  have key := fkg (μ := bernWeight p) (f := fun x => f x + -f ⊥) (g := fun x => g x + -g ⊥)
    (fun x => bernWeight_nonneg hp x) (fun x => by simpa using hf (bot_le (a := x)))
    (fun x => by simpa using hg (bot_le (a := x))) (fun _ _ h => by simpa using hf h)
    (fun _ _ h => by simpa using hg h) (fun a b => (bernWeight_mul_bernWeight p a b).le)
  rw [sum_bernWeight, one_mul] at key
  rw [← bernCov_add_const_left p (-f ⊥), ← bernCov_add_const_right p (-g ⊥), bernCov]
  unfold bernExp
  linarith

/-- **Harris' inequality** in product form: increasing functions satisfy
`E f · E g ≤ E[f g]`. -/
theorem bernExp_mul_bernExp_le_bernExp_mul {p : ι → ℝ} (hp : IsBias p)
    {f g : (ι → Bool) → ℝ} (hf : Monotone f) (hg : Monotone g) :
    bernExp p f * bernExp p g ≤ bernExp p (f * g) :=
  sub_nonneg.1 (bernCov_nonneg hp hf hg)

/-- **Harris' inequality for events.** Two upper sets of the cube are positively correlated. -/
theorem bernProb_mul_le_bernProb_inter {p : ι → ℝ} (hp : IsBias p) {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    bernProb p A * bernProb p B ≤ bernProb p (A ∩ B) := by
  rw [← bernExp_indicator_mul_indicator p A B, bernProb_def, bernProb_def]
  exact bernExp_mul_bernExp_le_bernExp_mul hp hA.monotone_indicator_one hB.monotone_indicator_one

/-- Decreasing functions are positively correlated. -/
theorem bernCov_nonneg_of_antitone {p : ι → ℝ} (hp : IsBias p) {f g : (ι → Bool) → ℝ}
    (hf : Antitone f) (hg : Antitone g) : 0 ≤ bernCov p f g := by
  have h := bernCov_nonneg hp (f := fun x => -f x) (g := fun x => -g x)
    (fun _ _ h => neg_le_neg (hf h)) (fun _ _ h => neg_le_neg (hg h))
  rwa [bernCov_neg_left, bernCov_neg_right, neg_neg] at h

/-- An increasing and a decreasing function are negatively correlated. -/
theorem bernCov_nonpos {p : ι → ℝ} (hp : IsBias p) {f g : (ι → Bool) → ℝ} (hf : Monotone f)
    (hg : Antitone g) : bernCov p f g ≤ 0 := by
  have h := bernCov_nonneg hp (g := fun x => -g x) hf (fun _ _ h => neg_le_neg (hg h))
  rwa [bernCov_neg_right, neg_nonneg] at h

/-! ### Comparisons against an increasing function -/

/-- Covariance against an increasing function grows along increasing differences. -/
theorem bernCov_le_bernCov_of_monotone_sub {p : ι → ℝ} (hp : IsBias p)
    {A C V : (ι → Bool) → ℝ} (hCA : Monotone fun x => C x - A x) (hV : Monotone V) :
    bernCov p A V ≤ bernCov p C V := by
  have h := bernCov_nonneg hp hCA hV
  rw [bernCov_sub_left] at h
  linarith

/-- The product covariance bound for increasing `[0, 1]`-valued functions. -/
theorem bernCov_mul_le {p : ι → ℝ} (hp : IsBias p) {X Y V : (ι → Bool) → ℝ}
    (hX : Monotone X) (hY : Monotone Y) (hV : Monotone V)
    (hX01 : ∀ x, 0 ≤ X x ∧ X x ≤ 1) (hY01 : ∀ x, 0 ≤ Y x ∧ Y x ≤ 1) :
    bernCov p (fun x => X x * Y x) V ≤ bernCov p X V + bernCov p Y V := by
  have hmono : Monotone fun x => (X x + Y x) - X x * Y x := by
    intro x x' h
    have key : (1 - X x') * (1 - Y x') ≤ (1 - X x) * (1 - Y x) :=
      mul_le_mul (sub_le_sub_left (hX h) 1) (sub_le_sub_left (hY h) 1)
        (sub_nonneg.2 (hY01 x').2) (sub_nonneg.2 (hX01 x).2)
    simp only
    linarith
  have h := bernCov_le_bernCov_of_monotone_sub hp hmono hV
  rw [bernCov_add_left] at h
  exact h

/-- Covariance between bounds: if `u` and `c X - u` are increasing, then against an increasing
`W` the covariance of `u` lies between `0` and `c` times that of `X`. -/
theorem bernCov_mem_of_monotone_sub {p : ι → ℝ} (hp : IsBias p) {u X W : (ι → Bool) → ℝ}
    {c : ℝ} (hu : Monotone u) (hcu : Monotone fun x => c * X x - u x) (hW : Monotone W) :
    0 ≤ bernCov p u W ∧ bernCov p u W ≤ c * bernCov p X W := by
  refine ⟨bernCov_nonneg hp hu hW, ?_⟩
  rw [← bernCov_const_mul_left]
  exact bernCov_le_bernCov_of_monotone_sub hp hcu hW

/-- The maximum covariance bound for increasing functions. -/
theorem bernCov_max_le {p : ι → ℝ} (hp : IsBias p) {X Y V : (ι → Bool) → ℝ}
    (hX : Monotone X) (hY : Monotone Y) (hV : Monotone V) :
    bernCov p (fun x => max (X x) (Y x)) V ≤ bernCov p X V + bernCov p Y V := by
  have hmin : ∀ z, X z + Y z - max (X z) (Y z) = min (X z) (Y z) := fun z => by
    linarith [min_add_max (X z) (Y z)]
  have hmono : Monotone fun x => (X x + Y x) - max (X x) (Y x) := by
    intro x x' h
    simp only [hmin]
    exact min_le_min (hX h) (hY h)
  have h := bernCov_le_bernCov_of_monotone_sub hp hmono hV
  rw [bernCov_add_left] at h
  exact h

/-- `bernCov_mul_le` with the increasing test function first. -/
theorem bernCov_mul_le_right {p : ι → ℝ} (hp : IsBias p) {X Y V : (ι → Bool) → ℝ}
    (hX : Monotone X) (hY : Monotone Y) (hV : Monotone V)
    (hX01 : ∀ x, 0 ≤ X x ∧ X x ≤ 1) (hY01 : ∀ x, 0 ≤ Y x ∧ Y x ≤ 1) :
    bernCov p V (fun x => X x * Y x) ≤ bernCov p V X + bernCov p V Y := by
  simpa only [bernCov_comm p V] using bernCov_mul_le hp hX hY hV hX01 hY01

/-- `bernCov_max_le` with the increasing test function first. -/
theorem bernCov_max_le_right {p : ι → ℝ} (hp : IsBias p) {X Y V : (ι → Bool) → ℝ}
    (hX : Monotone X) (hY : Monotone Y) (hV : Monotone V) :
    bernCov p V (fun x => max (X x) (Y x)) ≤ bernCov p V X + bernCov p V Y := by
  simpa only [bernCov_comm p V] using bernCov_max_le hp hX hY hV

/-! ### Companions -/

/-- **Companions**: the covariance of two increasing functions `X`, `Y` is at most
`E[(X + X' - 1) Y] - (E X + E X' - 1) E Y`, for every increasing `X'`. -/
theorem bernCov_le_bernExp_companion {p : ι → ℝ} (hp : IsBias p)
    {X X' Y : (ι → Bool) → ℝ} (hX' : Monotone X') (hY : Monotone Y) :
    bernCov p X Y ≤ bernExp p (fun x => (X x + X' x - 1) * Y x) -
      (bernExp p X + bernExp p X' - 1) * bernExp p Y := by
  have h : bernCov p (fun x => X x + X' x + -1) Y = bernCov p X Y + bernCov p X' Y := by
    rw [bernCov_add_const_left, bernCov_add_left]
  have hE : bernExp p (fun x => X x + X' x + -1) = bernExp p X + bernExp p X' - 1 := by
    rw [bernExp_add, bernExp_add, bernExp_const, ← sub_eq_add_neg]
  rw [← hE]
  exact (le_add_of_nonneg_right (bernCov_nonneg hp hX' hY)).trans_eq h.symm

/-- **Companions, without errors**: if `X`, `X'`, `Y` are increasing, `E X + E X' = 1` and
`E[(X + X' - 1) Y] = 0`, then `E[X Y] = E X * E Y`. -/
theorem bernExp_mul_eq_of_companion {p : ι → ℝ} (hp : IsBias p)
    {X X' Y : (ι → Bool) → ℝ} (hX : Monotone X) (hX' : Monotone X')
    (hY : Monotone Y) (h : bernExp p X + bernExp p X' = 1)
    (h' : bernExp p (fun x => (X x + X' x - 1) * Y x) = 0) :
    bernExp p (fun x => X x * Y x) = bernExp p X * bernExp p Y := by
  have hle := bernCov_le_bernExp_companion hp (X := X) hX' hY
  rw [h, h', sub_self, zero_mul, sub_zero] at hle
  rw [bernExp_mul_eq_bernCov_add, hle.antisymm (bernCov_nonneg hp hX hY), zero_add]

end BernoulliCube
