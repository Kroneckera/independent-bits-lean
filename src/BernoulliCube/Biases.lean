/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import BernoulliCube.Fresh
public import BernoulliCube.Influence

/-!
# Changing the biases

How means, influences and covariances depend on the bias vector `p`. See `GUIDE.md`, section 18.

* `bernExp_bernExp_bias`: **random biases.** If the bias of each coordinate `i` is `φ i (σ i)` for
  a Bernoulli pattern `σ` with the biases `q`, then the mean expectation is the expectation at the
  mean biases. `sum_mul_bernExp_bias` is the form for sums over the coordinates that `σ` selects.
* `bernExp_update_bias_eq_endpoints`: the expectation is affine in the bias of one coordinate, the
  convex combination of its values at the biases `0` and `1`.
* `influence_update_bias`: the influence of `i` does not depend on the bias of `i`;
  `exists_bernCov_update_bias_eq`: the covariance is a quadratic polynomial in the bias of one
  coordinate, with leading coefficient `-Iᵢ(f) Iᵢ(g)`.
* `influence_comp_equiv`: influences are invariant under a relabelling of the coordinates.
* `bernExp_half`, `bernProb_half`: under fair coins, means and probabilities are averages and
  counts over all words.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Random biases.** If the bias of each coordinate `i` is `φ i (σ i)`, for a Bernoulli pattern
`σ` with the biases `q`, then the mean expectation is the expectation at the mean biases. -/
theorem bernExp_bernExp_bias (q : ι → ℝ) (φ : ι → Bool → ℝ) (g : (ι → Bool) → ℝ) :
    bernExp q (fun σ => bernExp (fun i => φ i (σ i)) g) =
      bernExp (fun i => q i * φ i true + (1 - q i) * φ i false) g := by
  unfold bernExp
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hw : ∀ σ : ι → Bool, bernWeight q σ * (bernWeight (fun i => φ i (σ i)) x * g x) =
      (∏ i, (if σ i then q i else 1 - q i) *
        (if x i then φ i (σ i) else 1 - φ i (σ i))) * g x := by
    intro σ
    rw [← mul_assoc, bernWeight, bernWeight, Finset.prod_mul_distrib]
  have hprod : ∑ σ : ι → Bool,
      ∏ i, (if σ i then q i else 1 - q i) * (if x i then φ i (σ i) else 1 - φ i (σ i)) =
      ∏ i, ∑ b : Bool, (if b then q i else 1 - q i) * (if x i then φ i b else 1 - φ i b) := by
    simp only [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [hw, ← Finset.sum_mul]
  congr 1
  rw [hprod, bernWeight]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  cases x i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  · simp only [Bool.false_eq_true, ↓reduceIte]

/-- The mean of `g` at the biases `φ i (σ i)` does not read the coordinate `i` of the pattern `σ` if
`g` does not read `i`. -/
theorem dependsOn_bernExp_bias (φ : ι → Bool → ℝ) {g : (ι → Bool) → ℝ} {s : Set ι}
    (hg : DependsOn g s) : DependsOn (fun σ : ι → Bool => bernExp (fun j => φ j (σ j)) g) s :=
  fun _ _ h => bernExp_congr_bias hg fun j hj => by rw [h j hj]

/-- **Selected coordinates.** Select every coordinate `j` with probability `a j`, and give it the
bias `φ j true` if it is selected and `φ j false` if not. If `f i` does not read the coordinate `i`,
then `∑ᵢ a i E[f i]` at the mean biases is the mean over the pattern `σ` of the sum over the
selected `i` of `E[f i]` at the biases of `σ`. -/
theorem sum_mul_bernExp_bias (a : ι → ℝ) (φ : ι → Bool → ℝ) (f : ι → (ι → Bool) → ℝ)
    (hf : ∀ i, DependsOn (f i) ({i}ᶜ : Set ι)) :
    ∑ i, a i * bernExp (fun j => a j * φ j true + (1 - a j) * φ j false) (f i) =
      bernExp a fun σ => ∑ i with σ i = true, bernExp (fun j => φ j (σ j)) (f i) := by
  simp only [sum_filter]
  rw [bernExp_finset_sum]
  refine sum_congr rfl fun i _ => ?_
  have hbit : DependsOn (fun σ : ι → Bool => bitInd (σ i)) {i} :=
    fun _ _ h => congrArg bitInd (h i (Set.mem_singleton i))
  rw [← bernExp_bernExp_bias, ← bernExp_bit a i,
    ← bernExp_mul_of_dependsOn a disjoint_compl_right hbit (dependsOn_bernExp_bias φ (hf i))]
  exact bernExp_congr a fun σ => by cases h : σ i <;> simp

/-- **The expectation is affine in the bias of one coordinate.** -/
theorem bernExp_update_bias_eq_endpoints (p : ι → ℝ) (f : (ι → Bool) → ℝ) (i : ι) (t : ℝ) :
    bernExp (Function.update p i t) f =
      (1 - t) * bernExp (Function.update p i 0) f + t * bernExp (Function.update p i 1) f := by
  simp only [bernExp_update_bias_eq]
  ring

/-- **The covariance is quadratic in one bias**, with leading coefficient `-I_f I_g`, the product
of the influences of the coordinate. -/
theorem exists_bernCov_update_bias_eq (p : ι → ℝ) (f g : (ι → Bool) → ℝ) (i : ι) :
    ∃ α β : ℝ, ∀ t, bernCov (Function.update p i t) f g =
      α + β * t - influence p f i * influence p g i * t ^ 2 := by
  refine ⟨bernExp p (fun x => f (Function.update x i false) * g (Function.update x i false)) -
      bernExp p (fun x => f (Function.update x i false)) *
        bernExp p (fun x => g (Function.update x i false)),
    influence p (fun x => f x * g x) i -
      bernExp p (fun x => f (Function.update x i false)) * influence p g i -
      bernExp p (fun x => g (Function.update x i false)) * influence p f i, fun t => ?_⟩
  simp only [bernCov, bernExp_update_bias_eq]
  ring

/-- The influence of `i` does not depend on the bias of `i`. -/
theorem influence_update_bias (p : ι → ℝ) (f : (ι → Bool) → ℝ) (i : ι) (t : ℝ) :
    influence (Function.update p i t) f i = influence p f i := by
  rw [influence_eq_sub, influence_eq_sub, bernExp_update_bias, bernExp_update_bias]

/-- Influences are invariant under a relabelling of the coordinates along an equivalence. -/
theorem influence_comp_equiv {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (e : κ ≃ ι) (p : ι → ℝ) (F : (ι → Bool) → ℝ) (a : κ) :
    influence (fun b => p (e b)) (fun y => F (fun i => y (e.symm i))) a = influence p F (e a) := by
  unfold influence coordDeriv
  rw [← bernExp_comp_equiv e p]
  congr 1
  funext x
  have key : ∀ t : Bool, (fun i => Function.update (fun b => x (e b)) a t (e.symm i)) =
      Function.update x (e a) t := fun t => by
    funext i
    simp only [Function.update_apply, Equiv.symm_apply_eq, Equiv.apply_symm_apply]
  simp only [key]

/-- Under fair coins the expectation is the average over all words. -/
theorem bernExp_half (f : (ι → Bool) → ℝ) :
    bernExp (fun _ => 1 / 2) f = (∑ x, f x) / 2 ^ Fintype.card ι := by
  unfold bernExp
  simp only [bernWeight_half]
  rw [← Finset.mul_sum, one_div_pow]
  ring

/-- Under fair coins the probability of an event is the number of its words over `2 ^ |ι|`. -/
theorem bernProb_half (A : Set (ι → Bool)) [DecidablePred (· ∈ A)] :
    bernProb (fun _ => 1 / 2) A = (#{x | x ∈ A} : ℝ) / 2 ^ Fintype.card ι := by
  rw [bernProb_def, bernExp_half]
  congr 1
  simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]

end BernoulliCube
