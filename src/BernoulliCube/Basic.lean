/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith.Frontend

/-!
# Bernoulli products on a finite Boolean cube: weights and expectation

On the cube `ι → Bool`, ordered coordinatewise with `false < true`, let the coordinates be
independent with success probabilities `p`. This file defines the weight `bernWeight p x` of a
word `x` and the expectation `bernExp p f` of a real function `f`, for every real vector `p`;
the predicates `IsBias p` (values in `[0, 1]`) and `FullSupport p` (values in `(0, 1)`) are
hypotheses of the lemmas that need them (one bias may be changed within `[0, 1]`:
`IsBias.update`). `bitInd` is the real indicator of a Boolean, and `onesPoint O` the word whose ones
are the elements of the finite set `O`. See `GUIDE.md`, section 1.

The weights sum to one for every `p` and are modular, `μ x μ y = μ (x ⊓ y) μ (x ⊔ y)`.
Under the fair product every word has mass `2⁻ⁿ`, and at the bias vector of a word `ω` (biases `0`
and `1`) only `ω` has mass (`bernWeight_ite_word`, `bernExp_ite_word`). Reflecting all bits
exchanges the biases `p` and `1 - p` (`bernExp_one_sub_comp_not`).

Expectation is linear and monotone and satisfies the Cauchy–Schwarz inequality; the second moment
of a sum of orthogonal functions is the sum of the second moments
(`bernExp_sum_sq_of_orthogonal`). Under full support a nonnegative function of mean zero vanishes;
for every bias vector it vanishes on the words of positive weight, so every function that vanishes
wherever it does has mean zero (`bernExp_eq_zero_of_bernExp_eq_zero`).
The mean of `g` under the law of a function `X` with finitely many values is the expectation of
`g ∘ X` (`sum_bernExp_ite_mul`). An expectation over a disjoint union of index sets integrates in
two steps, and a function of the coordinates in the range of an embedding has the expectation of
the restricted product (marginals). Two independent expectations may be exchanged
(`bernExp_comm`), and the expectation of a function of the bits `0, …, n` splits along the first bit
(`bernExp_fin_succ`).
-/

@[expose] public section

namespace BernoulliCube

open Finset

/-! ### Words and the real indicator of a Boolean -/

/-- The real indicator of a Boolean: `1` for `true`, `0` for `false`. -/
def bitInd (B : Bool) : ℝ := if B then 1 else 0

/-- The indicator of `true` is `1`. -/
@[simp] theorem bitInd_true : bitInd true = 1 := rfl

/-- The indicator of `false` is `0`. -/
@[simp] theorem bitInd_false : bitInd false = 0 := rfl

/-- The indicator of a Boolean is nonnegative. -/
theorem bitInd_nonneg (B : Bool) : 0 ≤ bitInd B := by
  cases B <;> simp

/-- The indicator of a Boolean is at most one. -/
theorem bitInd_le_one (B : Bool) : bitInd B ≤ 1 := by
  cases B <;> simp

/-- The indicator of a Boolean is idempotent. -/
theorem bitInd_mul_self (B : Bool) : bitInd B * bitInd B = bitInd B := by
  cases B <;> simp

/-- The indicator is increasing for the order `false < true`. -/
theorem monotone_bitInd : Monotone bitInd := by
  intro a b hab
  cases a <;> cases b <;> first | exact absurd hab (by decide) | simp

/-- A function on a finite cube is increasing when opening one coordinate never lowers it. -/
theorem monotone_of_le_update {ι β : Type*} [Finite ι] [DecidableEq ι] [Preorder β]
    {f : (ι → Bool) → β} (h : ∀ x i, f x ≤ f (Function.update x i true)) : Monotone f := by
  have := Fintype.ofFinite ι
  have hsub : ∀ s : Finset ι, ∀ x, f x ≤ f (s.piecewise (fun _ => true) x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro x; simp
    | insert i s hi ih =>
      intro x
      rw [Finset.piecewise_insert]
      exact (ih x).trans (h _ i)
  intro x y hxy
  have hy : y = (Finset.univ.filter fun i => x i = false ∧ y i = true).piecewise
      (fun _ => true) x := by
    funext i
    have hi : x i ≤ y i := hxy i
    simp only [Finset.piecewise, Finset.mem_filter, Finset.mem_univ, true_and]
    revert hi
    cases x i <;> cases y i <;> decide
  rw [hy]
  exact hsub _ x

/-- The word whose ones are the elements of the finite set `O`. -/
def onesPoint {ι : Type*} [DecidableEq ι] (O : Finset ι) (i : ι) : Bool :=
  decide (i ∈ O)

/-- A coordinate of the word with the set `O` of ones. -/
@[simp]
theorem onesPoint_apply {ι : Type*} [DecidableEq ι] (O : Finset ι) (i : ι) :
    onesPoint O i = decide (i ∈ O) :=
  rfl

/-- The word without ones. -/
@[simp]
theorem onesPoint_empty {ι : Type*} [DecidableEq ι] : onesPoint (∅ : Finset ι) = fun _ => false :=
  funext fun i => by simp

/-- More ones give a larger word. -/
theorem monotone_onesPoint {ι : Type*} [DecidableEq ι] :
    Monotone (onesPoint : Finset ι → ι → Bool) := fun _ _ h _ =>
  Bool.le_iff_imp.2 fun hi => decide_eq_true (h (of_decide_eq_true hi))

/-! ### Weights, expectation, biases -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The mass of the word `x` under the product of Bernoulli laws with success probabilities
`p`. -/
def bernWeight (p : ι → ℝ) (x : ι → Bool) : ℝ := ∏ i, if x i then p i else 1 - p i

/-- Expectation under the Bernoulli product with success probabilities `p`. -/
def bernExp (p : ι → ℝ) (f : (ι → Bool) → ℝ) : ℝ := ∑ x, bernWeight p x * f x

/-- Success probabilities in `[0, 1]`. -/
def IsBias (p : ι → ℝ) : Prop := ∀ i, 0 ≤ p i ∧ p i ≤ 1

/-- Full support: success probabilities in `(0, 1)`. -/
def FullSupport (p : ι → ℝ) : Prop := ∀ i, 0 < p i ∧ p i < 1

omit [Fintype ι] [DecidableEq ι] in
/-- Success probabilities in `(0, 1)` lie in `[0, 1]`. -/
theorem FullSupport.isBias {p : ι → ℝ} (hp : FullSupport p) : IsBias p :=
  fun i => ⟨(hp i).1.le, (hp i).2.le⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Numbers of the unit interval form a bias vector. -/
theorem isBias_coe (p : ι → Set.Icc (0 : ℝ) 1) : IsBias fun i => (p i : ℝ) :=
  fun i => (p i).prop

omit [Fintype ι] [DecidableEq ι] in
/-- Bias vectors on two index sets form a bias vector on their disjoint union. -/
theorem IsBias.sumElim {κ : Type*} {p : ι → ℝ} {q : κ → ℝ} (hp : IsBias p) (hq : IsBias q) :
    IsBias (Sum.elim p q) :=
  Sum.forall.2 ⟨hp, hq⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Exchanging `0` and `1` turns the biases `p` into the biases `1 - p`. -/
theorem IsBias.one_sub {p : ι → ℝ} (hp : IsBias p) : IsBias fun i => 1 - p i :=
  fun i => ⟨sub_nonneg.2 (hp i).2, sub_le_self _ (hp i).1⟩

omit [Fintype ι] in
/-- Changing one bias of a bias vector to a value in `[0, 1]` gives a bias vector. -/
theorem IsBias.update {p : ι → ℝ} (hp : IsBias p) (i : ι) {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) :
    IsBias (Function.update p i t) :=
  (Function.forall_update_iff p fun _ s => 0 ≤ s ∧ s ≤ 1).2 ⟨ht, fun j _ => hp j⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Full support passes to the product over a disjoint union of index sets. -/
theorem FullSupport.sumElim {κ : Type*} {p : ι → ℝ} {q : κ → ℝ} (hp : FullSupport p)
    (hq : FullSupport q) : FullSupport (Sum.elim p q) :=
  Sum.forall.2 ⟨hp, hq⟩

omit [DecidableEq ι] in
/-- The weights of a bias vector are nonnegative. -/
theorem bernWeight_nonneg {p : ι → ℝ} (hp : IsBias p) (x : ι → Bool) : 0 ≤ bernWeight p x :=
  prod_nonneg fun i _ => by split_ifs <;> linarith [hp i]

omit [DecidableEq ι] in
/-- Under full support every word has positive weight. -/
theorem bernWeight_pos {p : ι → ℝ} (hp : FullSupport p) (x : ι → Bool) :
    0 < bernWeight p x :=
  prod_pos fun i _ => by split_ifs <;> linarith [hp i]

/-- The weights sum to one, for every `p`. -/
theorem sum_bernWeight (p : ι → ℝ) : ∑ x, bernWeight p x = 1 := by
  simp only [bernWeight]
  rw [← Fintype.prod_sum (fun i (b : Bool) => if b then p i else 1 - p i)]
  simp

omit [DecidableEq ι] in
/-- The product weight is modular: `μ x μ y = μ (x ⊓ y) μ (x ⊔ y)`. -/
theorem bernWeight_mul_bernWeight (p : ι → ℝ) (x y : ι → Bool) :
    bernWeight p x * bernWeight p y = bernWeight p (x ⊓ y) * bernWeight p (x ⊔ y) := by
  simp only [bernWeight, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy, mul_comm]

omit [DecidableEq ι] in
/-- The weight of a word `x` at the bias vector of a word `ω` is `1` if `x = ω` and `0`
otherwise. -/
theorem bernWeight_ite_word (ω x : ι → Bool) :
    bernWeight (fun i => if ω i then 1 else 0) x = if x = ω then 1 else 0 := by
  split_ifs with hx
  · subst hx
    exact prod_eq_one fun i _ => by cases h : x i <;> simp [h]
  · obtain ⟨i, hi⟩ := not_forall.1 (mt funext hx)
    exact prod_eq_zero (mem_univ i) (by cases hxi : x i <;> simp_all)

omit [DecidableEq ι] in
/-- The product weight of the zero biases is the point mass at the bottom word. -/
theorem bernWeight_zero (x : ι → Bool) :
    bernWeight (fun _ => (0 : ℝ)) x = if x = ⊥ then 1 else 0 := by
  simpa using bernWeight_ite_word ⊥ x

omit [DecidableEq ι] in
/-- Under the fair product every word has mass `2⁻ⁿ`. -/
theorem bernWeight_half (x : ι → Bool) :
    bernWeight (fun _ => (1 / 2 : ℝ)) x = (1 / 2) ^ Fintype.card ι := by
  have h : ∀ i, (if x i then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := fun i => by
    split_ifs <;> norm_num
  simp only [bernWeight, h, prod_const, card_univ]

/-- **Reflection**: if `x` has the biases `1 - p`, then `!x` has the biases `p`. -/
theorem bernExp_one_sub_comp_not (p : ι → ℝ) (f : (ι → Bool) → ℝ) :
    bernExp (fun i => 1 - p i) (fun x => f fun i => !x i) = bernExp p f := by
  refine Fintype.sum_equiv (Function.Involutive.toPerm (fun (x : ι → Bool) i => !x i)
    fun x => funext fun i => Bool.not_not (x i)) _ _ fun x => ?_
  refine congrArg (· * _) (prod_congr rfl fun i _ => ?_)
  change _ = if (!x i) = true then p i else 1 - p i
  cases x i <;> simp

/-! ### Linearity and monotonicity of the expectation -/

/-- Functions that agree at every word have the same expectation. -/
theorem bernExp_congr (p : ι → ℝ) {f g : (ι → Bool) → ℝ} (h : ∀ x, f x = g x) :
    bernExp p f = bernExp p g := by
  rw [funext h]

/-- The expectation of a constant is the constant, for every `p`. -/
theorem bernExp_const (p : ι → ℝ) (c : ℝ) : bernExp p (fun _ => c) = c := by
  rw [bernExp, ← sum_mul, sum_bernWeight, one_mul]

/-- Expectation is additive. -/
theorem bernExp_add (p : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    bernExp p (fun x => f x + g x) = bernExp p f + bernExp p g := by
  simp only [bernExp, mul_add, sum_add_distrib]

/-- Expectation commutes with subtraction. -/
theorem bernExp_sub (p : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    bernExp p (fun x => f x - g x) = bernExp p f - bernExp p g := by
  simp only [bernExp, mul_sub, sum_sub_distrib]

/-- Expectation commutes with negation. -/
theorem bernExp_neg (p : ι → ℝ) (f : (ι → Bool) → ℝ) :
    bernExp p (fun x => -f x) = -bernExp p f := by
  simp only [bernExp, mul_neg, sum_neg_distrib]

/-- A constant factor may be taken out of the expectation. -/
theorem bernExp_const_mul (p : ι → ℝ) (c : ℝ) (f : (ι → Bool) → ℝ) :
    bernExp p (fun x => c * f x) = c * bernExp p f := by
  simp only [bernExp, mul_sum, mul_left_comm]

/-- Division by a constant commutes with expectation. -/
theorem bernExp_div_const (p : ι → ℝ) (f : (ι → Bool) → ℝ) (c : ℝ) :
    bernExp p (fun x => f x / c) = bernExp p f / c := by
  simp only [bernExp, div_eq_mul_inv, mul_assoc, sum_mul]

/-- Expectation commutes with finite sums. -/
theorem bernExp_finset_sum {α : Type*} (p : ι → ℝ) (s : Finset α)
    (f : α → (ι → Bool) → ℝ) :
    bernExp p (fun x => ∑ a ∈ s, f a x) = ∑ a ∈ s, bernExp p (f a) := by
  simp only [bernExp, mul_sum]
  exact sum_comm

/-- The expectation of a pointwise list sum is the sum of the expectations. -/
theorem bernExp_list_sum {α : Type*} (p : ι → ℝ) (φ : α → (ι → Bool) → ℝ)
    (l : List α) :
    bernExp p (fun x => (l.map fun q => φ q x).sum) = (l.map fun q => bernExp p (φ q)).sum := by
  induction l with
  | nil => simpa using bernExp_const p 0
  | cons q l ih => simp only [List.map_cons, List.sum_cons, bernExp_add, ih]

/-- **Orthogonal sums**: the second moment of a sum of pairwise orthogonal functions is the sum of
their second moments. -/
theorem bernExp_sum_sq_of_orthogonal {κ : Type*} (p : ι → ℝ) (s : Finset κ)
    {f : κ → (ι → Bool) → ℝ}
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → bernExp p (fun x => f a x * f b x) = 0) :
    bernExp p (fun x => (∑ a ∈ s, f a x) ^ 2) = ∑ a ∈ s, bernExp p fun x => f a x ^ 2 := by
  simp only [sq, sum_mul_sum, bernExp_finset_sum]
  exact sum_congr rfl fun a ha =>
    sum_eq_single_of_mem a ha fun b hb hba => h a ha b hb hba.symm

/-- Expectation is monotone in the function. -/
theorem bernExp_mono {p : ι → ℝ} (hp : IsBias p) {f g : (ι → Bool) → ℝ}
    (h : ∀ x, f x ≤ g x) : bernExp p f ≤ bernExp p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (bernWeight_nonneg hp x)

/-- A nonnegative function has nonnegative expectation. -/
theorem bernExp_nonneg {p : ι → ℝ} (hp : IsBias p) {f : (ι → Bool) → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ bernExp p f :=
  sum_nonneg fun x _ => mul_nonneg (bernWeight_nonneg hp x) (h x)

/-- A function with positive expectation is positive somewhere. -/
theorem exists_pos_of_bernExp_pos {p : ι → ℝ} (hp : IsBias p) {f : (ι → Bool) → ℝ}
    (h : 0 < bernExp p f) : ∃ x, 0 < f x := by
  by_contra! hf
  exact h.not_ge ((bernExp_mono hp hf).trans_eq (bernExp_const p 0))

/-- An expectation is at most the expectation of a pointwise bound of the absolute value. -/
theorem abs_bernExp_le {p : ι → ℝ} (hp : IsBias p) {f g : (ι → Bool) → ℝ}
    (h : ∀ x, |f x| ≤ g x) : |bernExp p f| ≤ bernExp p g := by
  rw [abs_le, ← bernExp_neg]
  exact ⟨bernExp_mono hp fun x => neg_le.2 ((neg_le_abs _).trans (h x)),
    bernExp_mono hp fun x => (le_abs_self _).trans (h x)⟩

/-- Cauchy–Schwarz. -/
theorem bernExp_mul_sq_le {p : ι → ℝ} (hp : IsBias p) (f g : (ι → Bool) → ℝ) :
    bernExp p (fun x => f x * g x) ^ 2 ≤
      bernExp p (fun x => f x ^ 2) * bernExp p (fun x => g x ^ 2) :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun x _ => mul_nonneg (bernWeight_nonneg hp x) (sq_nonneg _))
    (fun x _ => mul_nonneg (bernWeight_nonneg hp x) (sq_nonneg _)) (fun x _ => by ring_nf; rfl)

/-- Under full support, a nonnegative function of expectation zero vanishes. -/
theorem eq_zero_of_bernExp_eq_zero {p : ι → ℝ} (hp : FullSupport p) {f : (ι → Bool) → ℝ}
    (h0 : ∀ x, 0 ≤ f x) (h : bernExp p f = 0) (x : ι → Bool) : f x = 0 := by
  have hx := (sum_eq_zero_iff_of_nonneg fun y _ =>
    mul_nonneg (bernWeight_pos hp y).le (h0 y)).1 h x (mem_univ x)
  exact (mul_eq_zero.1 hx).resolve_left (bernWeight_pos hp x).ne'

/-! ### Null functions -/

section Null

variable {p : ι → ℝ} {f g : (ι → Bool) → ℝ}

/-- A nonnegative function of mean zero vanishes on every word of positive weight. -/
theorem bernWeight_mul_eq_zero_of_bernExp_eq_zero (hp : IsBias p) (hf : ∀ x, 0 ≤ f x)
    (h : bernExp p f = 0) (x : ι → Bool) : bernWeight p x * f x = 0 :=
  (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (bernWeight_nonneg hp y) (hf y)).1 h x
    (mem_univ x)

/-- **Null functions.** If `f ≥ 0` has mean zero, then every function `g` vanishing wherever `f`
vanishes has mean zero. -/
theorem bernExp_eq_zero_of_bernExp_eq_zero (hp : IsBias p) (hf : ∀ x, 0 ≤ f x)
    (h : bernExp p f = 0) (hg : ∀ x, f x = 0 → g x = 0) : bernExp p g = 0 := by
  refine sum_eq_zero fun x _ => ?_
  rcases mul_eq_zero.1 (bernWeight_mul_eq_zero_of_bernExp_eq_zero hp hf h x) with h0 | h0
  · rw [h0, zero_mul]
  · rw [hg x h0, mul_zero]

/-- A product with a nonnegative function of mean zero on the left has mean zero. -/
theorem bernExp_mul_eq_zero_of_left (hp : IsBias p) (hf : ∀ x, 0 ≤ f x)
    (h : bernExp p f = 0) (g : (ι → Bool) → ℝ) : bernExp p (f * g) = 0 :=
  bernExp_eq_zero_of_bernExp_eq_zero hp hf h fun x hx => by simp [hx]

/-- A product with a nonnegative function of mean zero on the right has mean zero. -/
theorem bernExp_mul_eq_zero_of_right (hp : IsBias p) (hg : ∀ x, 0 ≤ g x)
    (h : bernExp p g = 0) (f : (ι → Bool) → ℝ) : bernExp p (f * g) = 0 :=
  bernExp_eq_zero_of_bernExp_eq_zero hp hg h fun x hx => by simp [hx]

end Null

/-! ### Events -/

/-- The probability of an event is the total weight of its words. -/
theorem bernExp_ite (p : ι → ℝ) (P : (ι → Bool) → Prop) [DecidablePred P] :
    bernExp p (fun x => if P x then 1 else 0) = ∑ x with P x, bernWeight p x := by
  simp [bernExp, sum_filter]

/-- The mass of a single word. -/
theorem bernExp_ite_eq (p : ι → ℝ) (v : ι → Bool) :
    bernExp p (fun x => if x = v then 1 else 0) = bernWeight p v := by
  simp [bernExp]

/-- **At the bias vector of a word, the expectation is the value at the word.** -/
theorem bernExp_ite_word (f : (ι → Bool) → ℝ) (ω : ι → Bool) :
    bernExp (fun i => if ω i then 1 else 0) f = f ω := by
  simp [bernExp, bernWeight_ite_word]

/-- With success probabilities one, only the word of successes has mass. -/
theorem bernExp_one (f : (ι → Bool) → ℝ) : bernExp (fun _ => 1) f = f fun _ => true :=
  bernExp_ite_word f fun _ => true

/-- The expectations of `c` on the fibres of `X`, summed against `g`, give the expectation of
`c * g ∘ X`. For `c = 1` this computes the mean of `g` under the law of `X`. -/
theorem sum_bernExp_ite_mul {κ : Type*} [Fintype κ] [DecidableEq κ] (p : ι → ℝ)
    (X : (ι → Bool) → κ) (c : (ι → Bool) → ℝ) (g : κ → ℝ) :
    ∑ k, bernExp p (fun x => if X x = k then c x else 0) * g k =
      bernExp p fun x => c x * g (X x) := by
  simp only [mul_comm _ (g _), ← bernExp_const_mul]
  rw [← bernExp_finset_sum]
  exact bernExp_congr p fun x => by simp [mul_comm]

/-! ### Products over a disjoint union of index sets -/

omit [DecidableEq ι] in
/-- The weight of a word on `ι ⊕ κ` splits into the weights of its two parts. -/
theorem bernWeight_sumElim {κ : Type*} [Fintype κ] (p : ι → ℝ) (q : κ → ℝ) (x : ι → Bool)
    (z : κ → Bool) :
    bernWeight (Sum.elim p q) (Sum.elim x z) = bernWeight p x * bernWeight q z := by
  rw [bernWeight, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rfl

/-- Integration over `ι ⊕ κ` in two steps. -/
theorem bernExp_sumElim {κ : Type*} [Fintype κ] [DecidableEq κ] (p : ι → ℝ) (q : κ → ℝ)
    (f : (ι ⊕ κ → Bool) → ℝ) :
    bernExp (Sum.elim p q) f = bernExp p (fun x => bernExp q (fun z => f (Sum.elim x z))) := by
  simp only [bernExp]
  rw [← (Equiv.sumArrowEquivProdArrow ι κ Bool).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  change bernWeight _ (Sum.elim x z) * f (Sum.elim x z) = _
  rw [bernWeight_sumElim, mul_assoc]

/-- A function of the coordinates in `ι` has the same expectation on `ι ⊕ κ`. -/
theorem bernExp_comp_inl {κ : Type*} [Fintype κ] [DecidableEq κ] (p : ι → ℝ) (q : κ → ℝ)
    (f : (ι → Bool) → ℝ) :
    bernExp (Sum.elim p q) (fun y => f (fun i => y (Sum.inl i))) = bernExp p f := by
  simp [bernExp_sumElim, bernExp_const]

/-! ### Marginals -/

/-- Reindexing a Bernoulli product along an equivalence. -/
theorem bernExp_comp_equiv {α : Type*} [Fintype α] [DecidableEq α] (e : α ≃ ι) (p : ι → ℝ)
    (g : (α → Bool) → ℝ) :
    bernExp p (fun x => g (fun a => x (e a))) = bernExp (fun a => p (e a)) g := by
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) _ _ fun x => ?_
  congr 1
  exact (Equiv.prod_comp e (fun i => if x i then p i else 1 - p i)).symm

/-- **Marginalization**: a function of the coordinates in the range of an embedding has the
expectation of the restricted product. -/
theorem bernExp_comp_embedding {α : Type*} [Fintype α] [DecidableEq α] (e : α ↪ ι) (p : ι → ℝ)
    (g : (α → Bool) → ℝ) :
    bernExp p (fun x => g (fun a => x (e a))) = bernExp (fun a => p (e a)) g := by
  classical
  let ε : α ⊕ {i : ι // i ∉ Set.range e} ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range e))
  have h := bernExp_comp_equiv ε p (fun y => g (fun a => y (Sum.inl a)))
  have hp : (fun b => p (ε b)) = Sum.elim (fun a => p (e a)) (fun t => p t.val) := by
    funext b
    cases b <;> rfl
  rw [hp, bernExp_comp_inl] at h
  exact h

/-- **Fubini for two independent words**: the order of the two expectations does not matter. -/
theorem bernExp_comm {κ : Type*} [Fintype κ] [DecidableEq κ] (p : ι → ℝ) (q : κ → ℝ)
    (k : (ι → Bool) → (κ → Bool) → ℝ) :
    (bernExp p fun x => bernExp q fun y => k x y) =
      bernExp q fun y => bernExp p fun x => k x y := by
  simp only [bernExp, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-! ### The first bit -/

/-- The expectation of a function of `n + 1` bits, by the value of the first bit. -/
theorem bernExp_fin_succ {n : ℕ} (p : Fin (n + 1) → ℝ) (f : (Fin (n + 1) → Bool) → ℝ) :
    bernExp p f = p 0 * bernExp (fun i => p i.succ) (fun u => f (Fin.cons true u)) +
      (1 - p 0) * bernExp (fun i => p i.succ) fun u => f (Fin.cons false u) := by
  have hw : ∀ a (u : Fin n → Bool), bernWeight p (Fin.cons a u : Fin (n + 1) → Bool) =
      (if a then p 0 else 1 - p 0) * bernWeight (fun i => p i.succ) u := fun a u => by
    simp only [bernWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  unfold bernExp
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, mul_sum,
    mul_sum]
  simp only [Fin.consEquiv_apply, hw, ite_true, Bool.false_eq_true, ite_false, mul_assoc]

end BernoulliCube
