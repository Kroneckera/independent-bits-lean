/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import BernoulliCube.Event
public import BernoulliCube.Fresh
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Influences, Russo's formula and the covariance along one coordinate

The expectation of a function on the cube is affine in each bias. This file splits an
expectation along one coordinate `i`, identifies the slope in `p i` as the *influence* of `i`,
and derives Russo's formula and the splitting of a covariance. All identities hold for every real
vector `p`. See `GUIDE.md`, section 7.

* `bernExp_split`: `E f = pᵢ E f(x with xᵢ = 1) + (1 - pᵢ) E f(x with xᵢ = 0)`; on a cube with
  one coordinate this is the whole expectation (`bernExp_unique`).
* `coordDeriv f i`: the discrete derivative `f(x with xᵢ = 1) - f(x with xᵢ = 0)`, and
  `influence p f i`: its expectation, linear in `f` (`influence_const_mul`,
  `influence_finset_sum`).
* `bernExp_update_bias_eq`: `E f` as an affine function of the bias of `i`, with slope
  `influence p f i`, and `bernExp_update_bias_eq_add`: moving the bias of `i` changes `E f` by the
  influence times the change; an event that does not see the coordinate `i` does not depend on its
  bias (`bernProb_update_bias_of_iff`).
* `hasDerivAt_bernExp_update`, `hasDerivAt_bernExp`: *Russo's formula* in one coordinate and
  along a differentiable path of biases.
* `IsPivotal A i x`: changing the coordinate `i` of `x` changes whether `x ∈ A`. For an
  increasing event the influence of `i` is the probability that `i` is pivotal
  (`influence_indicator_eq_bernProb`), and `1 - pᵢ` times the influence is the probability that the
  event fails and occurs once `i` is opened (`one_sub_mul_influence_indicator`).
* `bernCov_split`: a covariance is the mean of the covariances given `xᵢ`, plus
  `pᵢ (1 - pᵢ)` times the product of the two influences of `i`.
-/

@[expose] public section

namespace BernoulliCube

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### One coordinate -/

/-- The coordinate `i` succeeds with probability `p i`. -/
theorem bernExp_bit (p : ι → ℝ) (i : ι) : bernExp p (fun x => bitInd (x i)) = p i :=
  (bernExp_ite_one p _).trans (bernProb_eq_true p i)

/-- Splitting an expectation along the coordinate `i`. -/
theorem bernExp_split (p : ι → ℝ) (f : (ι → Bool) → ℝ) (i : ι) :
    bernExp p f = p i * bernExp p (fun x => f (Function.update x i true)) +
      (1 - p i) * bernExp p (fun x => f (Function.update x i false)) := by
  have hbit : ∀ F : Bool → ℝ, DependsOn (fun x : ι → Bool => F (x i)) {i} := fun F x y h =>
    congrArg F (h i rfl)
  have h1 : ∀ x, f x = bitInd (x i) * f (Function.update x i true) +
      (1 - bitInd (x i)) * f (Function.update x i false) := fun x => by
    cases hx : x i <;> rw [← hx, Function.update_eq_self] <;> simp [hx]
  rw [bernExp_congr p h1, bernExp_add,
    bernExp_mul_of_dependsOn p disjoint_compl_right (hbit bitInd) (dependsOn_comp_update f i true),
    bernExp_mul_of_dependsOn p disjoint_compl_right (hbit fun b => 1 - bitInd b)
      (dependsOn_comp_update f i false),
    bernExp_sub, bernExp_const, bernExp_bit]

/-- Splitting the probability of an event along the coordinate `i`. -/
theorem bernProb_split (p : ι → ℝ) (A : Set (ι → Bool)) (i : ι) :
    bernProb p A = p i * bernProb p {x | Function.update x i true ∈ A} +
      (1 - p i) * bernProb p {x | Function.update x i false ∈ A} :=
  bernExp_split p (A.indicator 1) i

/-- On a cube with one coordinate the expectation is a mean of two values. -/
theorem bernExp_unique {ι : Type*} [Unique ι] (p : ι → ℝ) (f : (ι → Bool) → ℝ) :
    bernExp p f = p default * f (fun _ => true) + (1 - p default) * f (fun _ => false) := by
  have h : ∀ (b : Bool) (x : ι → Bool), Function.update x default b = fun _ => b := fun b x =>
    funext fun i => by rw [Subsingleton.elim i default, Function.update_self]
  rw [bernExp_split p f default]
  simp only [h, bernExp_const]

/-- The probability of an event of `ι ⊕ κ`, where `κ` has one element, by the value of the
coordinate in `κ`. -/
theorem bernProb_sumElim_unique {κ : Type*} [Unique κ] (p : ι → ℝ) (q : κ → ℝ)
    (S : Set (ι ⊕ κ → Bool)) : bernProb (Sum.elim p q) S =
      q default * bernProb p {x | Sum.elim x (fun _ => true) ∈ S} +
        (1 - q default) * bernProb p {x | Sum.elim x (fun _ => false) ∈ S} := by
  refine (bernProb_sumElim p q S).trans ((bernExp_congr p fun x => bernExp_unique q _).trans ?_)
  rw [bernExp_add, bernExp_const_mul, bernExp_const_mul]
  rfl

/-- Changing the bias of `i` does not change the expectation of a function whose coordinate `i`
is fixed. -/
theorem bernExp_update_bias (p : ι → ℝ) (f : (ι → Bool) → ℝ) (i : ι) (t : ℝ) (b : Bool) :
    bernExp (Function.update p i t) (fun x => f (Function.update x i b)) =
      bernExp p fun x => f (Function.update x i b) :=
  bernExp_congr_bias (dependsOn_comp_update f i b) fun _ hj => Function.update_of_ne hj t p

/-- Changing the bias of `i` does not change the probability of an event that does not see the
coordinate `i`. -/
theorem bernProb_update_bias_of_iff (p : ι → ℝ) (i : ι) (t : ℝ) (b : Bool)
    {P : (ι → Bool) → Prop} (hP : ∀ x, P x ↔ P (Function.update x i b)) :
    bernProb (Function.update p i t) {x | P x} = bernProb p {x | P x} := by
  classical
  have h : (fun x => if P x then (1 : ℝ) else 0) =
      fun x => (fun y => if P y then (1 : ℝ) else 0) (Function.update x i b) :=
    funext fun x => if_congr (hP x) rfl rfl
  rw [← bernExp_ite_one, ← bernExp_ite_one, h]
  exact bernExp_update_bias p (fun y => if P y then (1 : ℝ) else 0) i t b

/-! ### Influences -/

/-- The discrete derivative of `f` at the coordinate `i`. -/
def coordDeriv (f : (ι → Bool) → ℝ) (i : ι) (x : ι → Bool) : ℝ :=
  f (Function.update x i true) - f (Function.update x i false)

omit [Fintype ι] in
/-- Unfolding of `coordDeriv`. -/
theorem coordDeriv_apply (f : (ι → Bool) → ℝ) (i : ι) (x : ι → Bool) :
    coordDeriv f i x = f (Function.update x i true) - f (Function.update x i false) :=
  rfl

omit [Fintype ι] in
/-- The discrete derivatives of an increasing function are nonnegative. -/
theorem coordDeriv_nonneg {f : (ι → Bool) → ℝ} (hf : Monotone f) (i : ι) (x : ι → Bool) :
    0 ≤ coordDeriv f i x :=
  sub_nonneg.2 (hf (Function.update_mono (Bool.false_le true)))

/-- The influence of the coordinate `i` on `f`: the expectation of the discrete derivative. -/
def influence (p : ι → ℝ) (f : (ι → Bool) → ℝ) (i : ι) : ℝ :=
  bernExp p (coordDeriv f i)

/-- The influence of `i` is the difference of the expectations with `i` open and closed. -/
theorem influence_eq_sub (p : ι → ℝ) (f : (ι → Bool) → ℝ) (i : ι) :
    influence p f i = bernExp p (fun x => f (Function.update x i true)) -
      bernExp p (fun x => f (Function.update x i false)) :=
  bernExp_sub p _ _

/-- The influences on an increasing function are nonnegative. -/
theorem influence_nonneg {p : ι → ℝ} (hp : IsBias p) {f : (ι → Bool) → ℝ} (hf : Monotone f)
    (i : ι) : 0 ≤ influence p f i :=
  bernExp_nonneg hp (coordDeriv_nonneg hf i)

/-- The influences on a multiple of a function. -/
theorem influence_const_mul (p : ι → ℝ) (c : ℝ) (f : (ι → Bool) → ℝ) (i : ι) :
    influence p (fun x => c * f x) i = c * influence p f i := by
  simp only [influence, ← bernExp_const_mul, coordDeriv_apply, mul_sub]
  rfl

/-- The influences on a finite sum of functions. -/
theorem influence_finset_sum {α : Type*} (p : ι → ℝ) (s : Finset α) (f : α → (ι → Bool) → ℝ)
    (i : ι) : influence p (fun x => ∑ a ∈ s, f a x) i = ∑ a ∈ s, influence p (f a) i := by
  simp only [influence, ← bernExp_finset_sum]
  exact bernExp_congr p fun x => (sum_sub_distrib _ _).symm

/-- A sign change of the function changes the signs of its influences. -/
theorem influence_neg (p : ι → ℝ) (f : (ι → Bool) → ℝ) (i : ι) :
    influence p (-f) i = -influence p f i := by
  simp only [influence_eq_sub, Pi.neg_apply, bernExp_neg]
  ring

/-- The expectation is affine in the bias of `i`, with slope the influence of `i`. -/
theorem bernExp_update_bias_eq (p : ι → ℝ) (f : (ι → Bool) → ℝ) (i : ι) (t : ℝ) :
    bernExp (Function.update p i t) f = bernExp p (fun x => f (Function.update x i false)) +
      t * influence p f i := by
  rw [bernExp_split _ f i, Function.update_self, bernExp_update_bias, bernExp_update_bias,
    influence_eq_sub]
  ring

/-- Moving the bias of `i` to `t` changes the expectation by the influence of `i` times the change
of the bias. -/
theorem bernExp_update_bias_eq_add (p : ι → ℝ) (f : (ι → Bool) → ℝ) (i : ι) (t : ℝ) :
    bernExp (Function.update p i t) f = bernExp p f + (t - p i) * influence p f i := by
  have h := bernExp_update_bias_eq p f i (p i)
  rw [Function.update_eq_self] at h
  rw [bernExp_update_bias_eq p f i t, h]
  ring

/-- **The influence on a product of independent factors**: if `f` and `g` read disjoint sets of
coordinates and `f` reads `i`, then the influence of `i` on `f g` is the mean of `g` times that on
`f`. -/
theorem influence_mul_of_dependsOn (p : ι → ℝ) {f g : (ι → Bool) → ℝ} {s t : Set ι}
    (hst : Disjoint s t) (hf : DependsOn f s) (hg : DependsOn g t) {i : ι} (hi : i ∈ s) :
    influence p (fun x => f x * g x) i = bernExp p g * influence p f i := by
  have hupd (b : Bool) (x : ι → Bool) : g (Function.update x i b) = g x := hg fun j hj =>
    Function.update_of_ne (fun h => Set.disjoint_left.1 hst hi (by rwa [← h])) _ _
  have hfu (b : Bool) : DependsOn (fun x => f (Function.update x i b)) s := fun x y hxy =>
    hf fun j hj => by
      rcases eq_or_ne j i with rfl | hne
      · simp
      · rw [Function.update_of_ne hne, Function.update_of_ne hne, hxy j hj]
  rw [influence_eq_sub, influence_eq_sub]
  simp only [hupd]
  rw [bernExp_mul_of_dependsOn p hst (hfu true) hg, bernExp_mul_of_dependsOn p hst (hfu false) hg]
  ring

/-! ### Russo's formula -/

/-- **Russo's formula** in one coordinate: the derivative of the expectation in the bias of `i`
is the influence of `i`. -/
theorem hasDerivAt_bernExp_update (p : ι → ℝ) (f : (ι → Bool) → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (fun s => bernExp (Function.update p i s) f) (influence p f i) t := by
  simp only [bernExp_update_bias_eq]
  exact (hasDerivAt_mul_const (influence p f i)).const_add _

/-- The weight of a word with the factor of the coordinate `i` separated and its bias changed. -/
theorem bernWeight_update_bias (p : ι → ℝ) (i : ι) (t : ℝ) (x : ι → Bool) :
    bernWeight (Function.update p i t) x =
      (if x i then t else 1 - t) * ∏ j ∈ univ.erase i, if x j then p j else 1 - p j := by
  rw [bernWeight, ← mul_prod_erase univ _ (mem_univ i), Function.update_self]
  refine congrArg _ (prod_congr rfl fun j hj => ?_)
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- The influence of `i` as a signed sum over the words, without the factor of `i` in the
weights. -/
theorem influence_eq_sum (p : ι → ℝ) (f : (ι → Bool) → ℝ) (i : ι) :
    influence p f i = ∑ x : ι → Bool, (if x i then 1 else -1) *
      (∏ j ∈ univ.erase i, if x j then p j else 1 - p j) * f x := by
  have h : influence p f i =
      bernExp (Function.update p i 1) f - bernExp (Function.update p i 0) f := by
    rw [bernExp_update_bias_eq, bernExp_update_bias_eq]
    ring
  rw [h, bernExp, bernExp, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [bernWeight_update_bias, bernWeight_update_bias]
  split_ifs <;> ring

/-- The derivative of the weight of a word along a differentiable path of biases. -/
theorem hasDerivAt_bernWeight {p : ℝ → ι → ℝ} {p' : ι → ℝ} {t : ℝ}
    (hp : ∀ i, HasDerivAt (fun s => p s i) (p' i) t) (x : ι → Bool) :
    HasDerivAt (fun s => bernWeight (p s) x)
      (∑ i, p' i * ((if x i then 1 else -1) *
        ∏ j ∈ univ.erase i, if x j then p t j else 1 - p t j)) t := by
  have hi : ∀ i, HasDerivAt (fun s => if x i then p s i else 1 - p s i)
      (p' i * if x i then 1 else -1) t := fun i => by
    cases x i
    · simpa using (hp i).const_sub 1
    · simpa using hp i
  refine (HasDerivAt.fun_finsetProd fun i _ => hi i).congr_deriv (sum_congr rfl fun i _ => ?_)
  rw [smul_eq_mul]
  ring

/-- **Russo's formula** along a differentiable path of biases: the derivative of the expectation
is the sum of the influences, each times the derivative of the bias. -/
theorem hasDerivAt_bernExp {p : ℝ → ι → ℝ} {p' : ι → ℝ} {t : ℝ}
    (hp : ∀ i, HasDerivAt (fun s => p s i) (p' i) t) (f : (ι → Bool) → ℝ) :
    HasDerivAt (fun s => bernExp (p s) f) (∑ i, p' i * influence (p t) f i) t := by
  refine (HasDerivAt.fun_sum fun x _ =>
    (hasDerivAt_bernWeight hp x).mul_const (f x)).congr_deriv ?_
  simp only [influence_eq_sum, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => mul_assoc _ _ _

/-! ### Pivotal coordinates -/

/-- The coordinate `i` is pivotal for the event `A` at `x`: whether `x` lies in `A` changes with
the value of the coordinate `i`. -/
def IsPivotal (A : Set (ι → Bool)) (i : ι) (x : ι → Bool) : Prop :=
  ¬(Function.update x i true ∈ A ↔ Function.update x i false ∈ A)

omit [Fintype ι] in
/-- A coordinate is pivotal for an increasing event when the event holds with the coordinate
open and fails with it closed. -/
theorem isPivotal_iff_of_isUpperSet {A : Set (ι → Bool)} (hA : IsUpperSet A) (i : ι)
    (x : ι → Bool) :
    IsPivotal A i x ↔ Function.update x i true ∈ A ∧ Function.update x i false ∉ A := by
  have h : Function.update x i false ∈ A → Function.update x i true ∈ A :=
    hA (Function.update_mono (Bool.false_le true))
  unfold IsPivotal
  tauto

/-- For an increasing event the influence of `i` is the probability that `i` is pivotal. -/
theorem influence_indicator_eq_bernProb (p : ι → ℝ) {A : Set (ι → Bool)} (hA : IsUpperSet A)
    (i : ι) : influence p (A.indicator 1) i = bernProb p {x | IsPivotal A i x} := by
  refine bernExp_congr p fun x => ?_
  have hpiv := isPivotal_iff_of_isUpperSet hA i x
  by_cases h0 : Function.update x i false ∈ A
  · have h1 : Function.update x i true ∈ A := hA (Function.update_mono (Bool.false_le true)) h0
    simp [coordDeriv, hpiv, h0, h1]
  · by_cases h1 : Function.update x i true ∈ A <;> simp [coordDeriv, hpiv, h0, h1]

/-- For an increasing event `A` the influence of `i`, times the probability `1 - pᵢ` that `i` is
closed, is the probability that `A` fails and occurs once `i` is opened. -/
theorem one_sub_mul_influence_indicator (p : ι → ℝ) {A : Set (ι → Bool)} (hA : IsUpperSet A)
    (i : ι) : (1 - p i) * influence p (A.indicator 1) i =
      bernProb p {x | x ∉ A ∧ Function.update x i true ∈ A} := by
  classical
  have h1 : bernExp p (fun x => 1 - bitInd (x i)) = 1 - p i := by
    rw [bernExp_sub, bernExp_const, bernExp_bit]
  have h2 : DependsOn (fun x : ι → Bool => 1 - bitInd (x i)) {i} := fun x y h => by
    simp only [h i rfl]
  have h3 : DependsOn (coordDeriv (A.indicator (1 : (ι → Bool) → ℝ)) i) {i}ᶜ := fun x y h =>
    congrArg₂ (· - ·) (dependsOn_comp_update _ i true h) (dependsOn_comp_update _ i false h)
  rw [influence, ← h1, ← bernExp_mul_of_dependsOn p disjoint_compl_right h2 h3]
  refine bernExp_congr p fun x => ?_
  rcases hx : x i with - | -
  · have hx' : Function.update x i false = x := by rw [← hx, Function.update_eq_self]
    by_cases h0 : x ∈ A
    · have h1 : Function.update x i true ∈ A := hA (le_update_iff.2 ⟨Bool.le_true _, by simp⟩) h0
      simp [coordDeriv, hx', h0, h1]
    · by_cases h1 : Function.update x i true ∈ A <;> simp [coordDeriv, hx', h0, h1]
  · have hx' : Function.update x i true = x := by rw [← hx, Function.update_eq_self]
    simp [hx']

/-! ### Covariance along one coordinate -/

/-- **The covariance along one coordinate**: the mean of the covariances with the coordinate `i`
open and closed, plus `pᵢ (1 - pᵢ)` times the product of the influences of `i`. -/
theorem bernCov_split (p : ι → ℝ) (f g : (ι → Bool) → ℝ) (i : ι) :
    bernCov p f g =
      p i * bernCov p (fun x => f (Function.update x i true))
          (fun x => g (Function.update x i true)) +
        (1 - p i) * bernCov p (fun x => f (Function.update x i false))
          (fun x => g (Function.update x i false)) +
        p i * (1 - p i) * influence p f i * influence p g i := by
  simp only [bernCov, influence_eq_sub]
  rw [bernExp_split p f i, bernExp_split p g i, bernExp_split p (fun x => f x * g x) i]
  ring

end BernoulliCube
