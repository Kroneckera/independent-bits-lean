/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Conditioning
public import BernoulliCube.Russo
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A formula for the covariance

Read every bit of a word `x` with probability `t`, independently of the other bits and of `x`. Let
`R` be the set of the bits that are read, and let `E(f | R)` be the mean of `f` given these bits
(`condOn`). The mean of `E(f | R) E(g | R)` is `E f E g` for `t = 0` and `E[f g]` for `t = 1`. Its
derivative in `t` is a sum over the bits, and this gives the *covariance formula*
`bernCov_eq_sum_intervalIntegral`: for all functions `f`, `g` and all biases

`Cov(f, g) = ∑ j, p j (1 - p j) ∫ t in 0..1, E[E(D_j f | R) E(D_j g | R)]`,

where `D_j f` is the difference of `f` between the values `1` and `0` of bit `j` (`coordDeriv`).

* `meanProdCondOn p f g K` is the mean of `E(f | K) E(g | K)` for a fixed set `K` of bits. Reading
  one more bit `j` adds `p j (1 - p j)` times the same mean for `D_j f` and `D_j g`
  (`meanProdCondOn_insert_sub`).
* The set `R` is described by a second word `r` whose bits have the common bias `t`: bit `j` is read
  if `r j` is `1`. So the derivative in `t` is Russo's formula.
* `meanProdCondOn_eq` describes the same mean by two words that share the bits in `K` and are
  independent otherwise.

Upper bounds: `abs_bernCov_le_sum_sqrt`, a covariance is at most the sum over the bits `j` of
`p j (1 - p j) √(E (D_j f)² E (D_j g)²)`, and its form for increasing events,
`bernCov_indicator_le_sum_sqrt_influence`.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

/-- The mean of the product of the conditional means of `f` and `g` given the bits in `K`. -/
noncomputable def meanProdCondOn (p : ι → ℝ) (f g : (ι → Bool) → ℝ) (K : Finset ι) : ℝ :=
  bernExp p fun x => condOn p K f x * condOn p K g x

/-- If no bit is read, the mean is the product of the means. -/
theorem meanProdCondOn_empty (p : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    meanProdCondOn p f g ∅ = bernExp p f * bernExp p g := by
  simp only [meanProdCondOn, condOn_empty, bernExp_const]

/-- If all bits are read, the mean is the mean of the product. -/
theorem meanProdCondOn_univ (p : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    meanProdCondOn p f g univ = bernExp p fun x => f x * g x := by
  simp only [meanProdCondOn, condOn_univ]

/-- One of the two conditional means can be replaced by the function itself. -/
theorem meanProdCondOn_eq_bernExp_mul_condOn (p : ι → ℝ) (f g : (ι → Bool) → ℝ) (K : Finset ι) :
    meanProdCondOn p f g K = bernExp p fun x => f x * condOn p K g x := by
  have h : ∀ x, condOn p K f x * condOn p K g x = condOn p K (fun y => condOn p K g y * f y) x :=
    fun x => by rw [condOn_mul_of_dependsOn p K (dependsOn_condOn p K g), mul_comm]
  rw [meanProdCondOn, bernExp_congr p h, bernExp_condOn]
  exact bernExp_congr p fun x => mul_comm _ _

/-- **Two words that share the bits in `K`.** Given these bits, the values of `f` at the first word
and of `g` at the second are independent, and their means are the conditional means. -/
theorem meanProdCondOn_eq (p : ι → ℝ) (f g : (ι → Bool) → ℝ) (K : Finset ι) :
    meanProdCondOn p f g K =
      bernExp p fun x => bernExp p fun y => f x * g (K.piecewise x y) := by
  rw [meanProdCondOn_eq_bernExp_mul_condOn]
  exact bernExp_congr p fun x => by rw [bernExp_const_mul, condOn_apply]

/-- If the values are nonnegative, so is the mean. -/
theorem meanProdCondOn_nonneg (hp : IsBias p) {f g : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) (K : Finset ι) : 0 ≤ meanProdCondOn p f g K :=
  bernExp_nonneg hp fun _ => mul_nonneg (bernExp_nonneg hp fun _ => hf _)
    (bernExp_nonneg hp fun _ => hg _)

/-- The Cauchy–Schwarz bound, uniform in the set of bits that are read. -/
theorem abs_meanProdCondOn_le (hp : IsBias p) (f g : (ι → Bool) → ℝ) (K : Finset ι) :
    |meanProdCondOn p f g K| ≤
      √(bernExp p (fun x => f x ^ 2) * bernExp p fun x => g x ^ 2) := by
  have h : ∀ f : (ι → Bool) → ℝ, bernExp p (fun x => condOn p K f x ^ 2) ≤
      bernExp p fun x => f x ^ 2 := fun f =>
    (bernExp_mono hp fun x => sq_condOn_le hp K f x).trans_eq (bernExp_condOn p K _)
  refine Real.abs_le_sqrt ((bernExp_mul_sq_le hp _ _).trans ?_)
  exact mul_le_mul (h f) (h g) (bernExp_nonneg hp fun x => sq_nonneg _)
    (bernExp_nonneg hp fun x => sq_nonneg _)

/-- **The profit of one bit**: reading one more bit `j` adds `p j (1 - p j)` times the mean of the
product of the conditional means of the differences `D_j f` and `D_j g`. -/
theorem meanProdCondOn_insert_sub (p : ι → ℝ) (f g : (ι → Bool) → ℝ) {K : Finset ι} {j : ι}
    (hj : j ∉ K) : meanProdCondOn p f g (insert j K) - meanProdCondOn p f g K =
      p j * (1 - p j) * meanProdCondOn p (coordDeriv f j) (coordDeriv g j) K := by
  have hD : ∀ (φ : (ι → Bool) → ℝ) x, condOn p K (coordDeriv φ j) x =
      condOn p K (fun y => φ (Function.update y j true)) x -
        condOn p K (fun y => φ (Function.update y j false)) x := fun φ x => by
    simp only [condOn_apply, coordDeriv_apply, bernExp_sub]
  have hu : ∀ (φ : (ι → Bool) → ℝ) (b c : Bool) x,
      condOn p K (fun y => φ (Function.update y j b)) (Function.update x j c) =
        condOn p K (fun y => φ (Function.update y j b)) x := fun φ b c x =>
    condOn_update_of_forall (fun y c => by simp) x c
  unfold meanProdCondOn
  rw [bernExp_split p _ j]
  simp only [condOn_insert, Function.update_self, hu, hD, condOn_split p hj f, condOn_split p hj g]
  simp only [← bernExp_const_mul]
  rw [← bernExp_add, ← bernExp_sub]
  exact bernExp_congr p fun x => by ring

/-- For the differences `D_j f` and `D_j g` it does not matter whether bit `j` is read. -/
private theorem meanProdCondOn_coordDeriv_erase (p : ι → ℝ) (f g : (ι → Bool) → ℝ) (K : Finset ι)
    (j : ι) : meanProdCondOn p (coordDeriv f j) (coordDeriv g j) (K.erase j) =
      meanProdCondOn p (coordDeriv f j) (coordDeriv g j) K := by
  by_cases hj : j ∈ K
  · have h : ∀ (φ : (ι → Bool) → ℝ) x, condOn p (insert j (K.erase j)) (coordDeriv φ j) x =
        condOn p (K.erase j) (coordDeriv φ j) x := fun φ x => by
      rw [condOn_insert]
      simp [coordDeriv_apply, condOn_apply]
    conv_rhs => rw [← insert_erase hj]
    simp only [meanProdCondOn, h]
  · rw [erase_eq_of_notMem hj]

/-- **The covariance formula.** Let every bit be read with probability `t`, independently of the
others and of the word; the bits that are read are those with `r j = 1`. The covariance of `f` and
`g` is the sum over the bits `j` of `p j (1 - p j)` times the integral over `t` of the mean of the
product of the conditional means of `D_j f` and `D_j g` given the bits that have been read. -/
theorem bernCov_eq_sum_intervalIntegral (p : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    bernCov p f g = ∑ j, p j * (1 - p j) * ∫ t in (0 : ℝ)..1, bernExp (fun _ => t) fun r =>
      meanProdCondOn p (coordDeriv f j) (coordDeriv g j) {i | r i = true} := by
  set G : (ι → Bool) → ℝ := fun r => meanProdCondOn p f g {i | r i = true} with hG
  have hD : ∀ j r, coordDeriv G j r =
      p j * (1 - p j) * meanProdCondOn p (coordDeriv f j) (coordDeriv g j) {i | r i = true} :=
    fun j r => by
      have h1 : ({i | Function.update r j true i = true} : Finset ι) =
          insert j (({i | r i = true} : Finset ι).erase j) := by
        ext i
        rcases eq_or_ne i j with rfl | hi <;> simp [*]
      have h0 : ({i | Function.update r j false i = true} : Finset ι) =
          ({i | r i = true} : Finset ι).erase j := by
        ext i
        rcases eq_or_ne i j with rfl | hi <;> simp [*]
      rw [coordDeriv_apply, hG]
      dsimp only
      rw [h1, h0, meanProdCondOn_insert_sub p f g (notMem_erase j _),
        meanProdCondOn_coordDeriv_erase]
  have hcont : ∀ h : (ι → Bool) → ℝ, Continuous fun t : ℝ => bernExp (fun _ : ι => t) h :=
    fun h => (continuous_bernExp h).comp (continuous_pi fun _ => continuous_id)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hasDerivAt_bernExp_const G t)
    ((continuous_finsetSum univ fun j _ => hcont (coordDeriv G j)).intervalIntegrable 0 1)
  have h1 : bernExp (fun _ => (1 : ℝ)) G = bernExp p fun x => f x * g x := by
    rw [bernExp_one, hG, ← meanProdCondOn_univ]
    exact congrArg _ (filter_true_of_mem fun _ _ => rfl)
  have h0 : bernExp (fun _ => (0 : ℝ)) G = bernExp p f * bernExp p g := by
    have h := bernExp_ite_word G fun _ => false
    simp only [Bool.false_eq_true, ite_false] at h
    rw [h, hG, ← meanProdCondOn_empty]
    exact congrArg _ (filter_false_of_mem fun _ _ => Bool.false_ne_true)
  rw [bernCov, ← h1, ← h0, ← hFTC]
  simp only [influence]
  rw [intervalIntegral.integral_finsetSum fun j _ => (hcont _).intervalIntegrable 0 1]
  refine sum_congr rfl fun j _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [bernExp_congr _ (hD j), bernExp_const_mul]

/-- **How large a covariance can be**: at most the sum over the bits `j` of
`p j (1 - p j) √(E (D_j f)² E (D_j g)²)`. -/
theorem abs_bernCov_le_sum_sqrt (hp : IsBias p) (f g : (ι → Bool) → ℝ) :
    |bernCov p f g| ≤ ∑ j, p j * (1 - p j) *
      √(bernExp p (fun x => coordDeriv f j x ^ 2) * bernExp p fun x => coordDeriv g j x ^ 2) := by
  have hpj : ∀ j, 0 ≤ p j * (1 - p j) := fun j => mul_nonneg (hp j).1 (sub_nonneg.2 (hp j).2)
  rw [bernCov_eq_sum_intervalIntegral]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (hpj j)]
  refine mul_le_mul_of_nonneg_left ?_ (hpj j)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t => bernExp (fun _ => t) fun r =>
      meanProdCondOn p (coordDeriv f j) (coordDeriv g j) {i | r i = true})
    (C := √(bernExp p (fun x => coordDeriv f j x ^ 2) *
      bernExp p fun x => coordDeriv g j x ^ 2)) fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs]
      exact (abs_bernExp_le (fun _ => ⟨ht.1.le, ht.2⟩) fun r =>
        abs_meanProdCondOn_le hp _ _ _).trans_eq (bernExp_const _ _)
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h

omit [Fintype ι] in
/-- For an increasing event the difference `D_j` of the indicator is `0` or `1`, so it is its own
square. -/
theorem coordDeriv_indicator_sq {A : Set (ι → Bool)} (hA : IsUpperSet A) (j : ι)
    (x : ι → Bool) : coordDeriv (A.indicator 1) j x ^ 2 =
      coordDeriv (A.indicator (1 : (ι → Bool) → ℝ)) j x := by
  classical
  have h : Function.update x j false ∈ A → Function.update x j true ∈ A := fun h =>
    hA (update_le_update_iff.2 ⟨Bool.false_le _, fun _ _ => le_rfl⟩) h
  rw [coordDeriv_apply]
  by_cases h1 : Function.update x j true ∈ A <;> by_cases h0 : Function.update x j false ∈ A
  · simp [h1, h0]
  · simp [h1, h0]
  · exact absurd (h h0) h1
  · simp [h1, h0]

/-- **How large the covariance of two increasing events can be**: at most the sum over the bits `j`
of `p j (1 - p j) √(Inf_j(A) Inf_j(B))`. -/
theorem bernCov_indicator_le_sum_sqrt_influence (hp : IsBias p) {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    bernCov p (A.indicator 1) (B.indicator 1) ≤ ∑ j, p j * (1 - p j) *
      √(influence p (A.indicator 1) j * influence p (B.indicator 1) j) := by
  have h := (le_abs_self _).trans (abs_bernCov_le_sum_sqrt hp (A.indicator 1) (B.indicator 1))
  simp only [coordDeriv_indicator_sq hA, coordDeriv_indicator_sq hB] at h
  exact h

end BernoulliCube
