/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Influence

/-!
# The Efron–Stein inequality on the cube

The variance of a function on the cube is at most the sum over the coordinates of `pᵢ (1 - pᵢ)`
times the mean square of the discrete derivative. The proof splits the covariance along one
coordinate at a time (`bernCov_split`). All statements hold for every bias vector `p` with
`0 ≤ pᵢ ≤ 1`. See `GUIDE.md`, section 17.

* `bernCov_bitInd_left`: the covariance of a function with the coordinate `i` is
  `pᵢ (1 - pᵢ)` times the influence of `i`.
* `bernCov_self_le_sum_coordDeriv_sq`: the **Efron–Stein inequality**
  `Var f ≤ ∑ᵢ pᵢ (1 - pᵢ) E (∂ᵢ f)²`.
* `bernCov_self_le_sum_closed`: the same bound written with the closed coordinates,
  `Var f ≤ ∑ᵢ E [1{xᵢ = 0} pᵢ (f (x with xᵢ = 1) - f x)²]`. No bias is divided by.
-/

@[expose] public section

namespace BernoulliCube

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Covariance with one coordinate -/

/-- The covariance of a function with the coordinate `i` is `pᵢ (1 - pᵢ)` times the influence
of `i`. -/
theorem bernCov_bitInd_left (p : ι → ℝ) (f : (ι → Bool) → ℝ) (i : ι) :
    bernCov p (fun x => bitInd (x i)) f = p i * (1 - p i) * influence p f i := by
  have hd : coordDeriv (fun x => bitInd (x i)) i = fun _ => 1 :=
    funext fun x => by simp [coordDeriv, bitInd]
  have hinf : influence p (fun x => bitInd (x i)) i = 1 := by
    rw [influence, hd, bernExp_const]
  rw [bernCov_split p _ f i]
  simp only [Function.update_self, bernCov_const_left, hinf]
  ring

/-- The covariance of the coordinate `i` with a function is `pᵢ (1 - pᵢ)` times the influence
of `i`. -/
theorem bernCov_bitInd_right (p : ι → ℝ) (f : (ι → Bool) → ℝ) (i : ι) :
    bernCov p f (fun x => bitInd (x i)) = p i * (1 - p i) * influence p f i := by
  rw [bernCov_comm, bernCov_bitInd_left]

/-- Two different bits have covariance zero, and a bit with bias `p i` has the variance
`p i * (1 - p i)`. -/
theorem bernCov_bitInd_bitInd (p : ι → ℝ) (i j : ι) :
    bernCov p (fun x => bitInd (x i)) (fun x => bitInd (x j)) =
      if i = j then p i * (1 - p i) else 0 := by
  have hinf : influence p (fun x => bitInd (x j)) i = if i = j then 1 else 0 := by
    rw [influence_eq_sub]
    split_ifs with h
    · subst h
      simp [bernExp_const]
    · simp [Ne.symm h]
  rw [bernCov_bitInd_left, hinf, mul_ite, mul_one, mul_zero]

/-! ### The Efron–Stein inequality -/

/-- The square of an influence is at most the mean square of the discrete derivative. -/
theorem influence_sq_le {p : ι → ℝ} (hp : IsBias p) (f : (ι → Bool) → ℝ) (i : ι) :
    influence p f i ^ 2 ≤ bernExp p (fun x => coordDeriv f i x ^ 2) := by
  have h := bernExp_mul_sq_le hp (coordDeriv f i) fun _ => 1
  simpa [influence, bernExp_const] using h

/-- **Efron–Stein inequality** for a function of the coordinates in `S`. -/
theorem bernCov_self_le_sum_coordDeriv_sq_of_dependsOn {p : ι → ℝ} (hp : IsBias p) {S : Finset ι}
    {f : (ι → Bool) → ℝ} (hf : DependsOn f (S : Set ι)) :
    bernCov p f f ≤ ∑ i ∈ S, p i * (1 - p i) * bernExp p (fun x => coordDeriv f i x ^ 2) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have hf' : DependsOn f ∅ := by simpa using hf
    have h : f = fun _ => f fun _ => false := funext fun x => hf'.empty x _
    rw [h, bernCov_const_left, sum_empty]
  | insert i S hi ih =>
    have hdep : ∀ b, DependsOn (fun x => f (Function.update x i b)) (S : Set ι) := fun b x y h =>
      hf fun j hj => by
        rcases eq_or_ne j i with rfl | hji
        · simp
        · simp only [Function.update_of_ne hji]
          exact h j (by simpa [hji] using hj)
    have hderiv : ∀ b, ∀ j ∈ S, ∀ x, coordDeriv (fun x => f (Function.update x i b)) j x =
        coordDeriv f j (Function.update x i b) := fun b j hj x => by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp only [coordDeriv, Function.update_comm hji]
    have hsplit : ∀ j ∈ S,
        p i * bernExp p (fun x => coordDeriv (fun x => f (Function.update x i true)) j x ^ 2) +
          (1 - p i) *
            bernExp p (fun x => coordDeriv (fun x => f (Function.update x i false)) j x ^ 2) =
        bernExp p (fun x => coordDeriv f j x ^ 2) := fun j hj => by
      rw [bernExp_split p (fun x => coordDeriv f j x ^ 2) i]
      simp only [hderiv _ j hj]
    have hpi := hp i
    have h1 := ih (hdep true)
    have h0 := ih (hdep false)
    rw [bernCov_split p f f i, sum_insert hi]
    have hsum : ∑ j ∈ S, p j * (1 - p j) * bernExp p (fun x => coordDeriv f j x ^ 2) =
        p i * ∑ j ∈ S, p j * (1 - p j) *
            bernExp p (fun x => coordDeriv (fun x => f (Function.update x i true)) j x ^ 2) +
          (1 - p i) * ∑ j ∈ S, p j * (1 - p j) *
            bernExp p (fun x => coordDeriv (fun x => f (Function.update x i false)) j x ^ 2) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [← hsplit j hj]
      ring
    rw [hsum]
    have hinf := mul_le_mul_of_nonneg_left (influence_sq_le hp f i)
      (mul_nonneg hpi.1 (sub_nonneg.2 hpi.2))
    rw [sq] at hinf
    linarith [mul_le_mul_of_nonneg_left h1 hpi.1,
      mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hpi.2)]

/-- **Efron–Stein inequality**: `Var f ≤ ∑ᵢ pᵢ (1 - pᵢ) E (∂ᵢ f)²`. -/
theorem bernCov_self_le_sum_coordDeriv_sq {p : ι → ℝ} (hp : IsBias p) (f : (ι → Bool) → ℝ) :
    bernCov p f f ≤ ∑ i, p i * (1 - p i) * bernExp p (fun x => coordDeriv f i x ^ 2) :=
  bernCov_self_le_sum_coordDeriv_sq_of_dependsOn hp (by simpa using dependsOn_univ f)

/-- The term of the coordinate `i` in the Efron–Stein inequality, written with the closed
coordinate: `E [1{xᵢ = 0} pᵢ (f (x with xᵢ = 1) - f x)²] = pᵢ (1 - pᵢ) E (∂ᵢ f)²`. -/
theorem bernExp_closed_eq (p : ι → ℝ) (f : (ι → Bool) → ℝ) (i : ι) :
    bernExp p (fun x => if x i then 0 else p i * (f (Function.update x i true) - f x) ^ 2) =
      p i * (1 - p i) * bernExp p (fun x => coordDeriv f i x ^ 2) := by
  rw [bernExp_split p _ i]
  simp only [Function.update_self, Function.update_idem, ↓reduceIte, Bool.false_eq_true,
    bernExp_const, mul_zero, zero_add, bernExp_const_mul, coordDeriv]
  ring

/-- **Efron–Stein inequality** with the closed coordinates:
`Var f ≤ ∑ᵢ E [1{xᵢ = 0} pᵢ (f (x with xᵢ = 1) - f x)²]`. -/
theorem bernCov_self_le_sum_closed {p : ι → ℝ} (hp : IsBias p) (f : (ι → Bool) → ℝ) :
    bernCov p f f ≤
      ∑ i, bernExp p (fun x => if x i then 0 else p i * (f (Function.update x i true) - f x) ^ 2) :=
  (bernCov_self_le_sum_coordDeriv_sq hp f).trans_eq
    (sum_congr rfl fun i _ => (bernExp_closed_eq p f i).symm)

end BernoulliCube
