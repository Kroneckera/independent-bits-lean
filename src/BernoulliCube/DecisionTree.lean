/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Conditioning
public import BernoulliCube.Covariance
public import BernoulliCube.Influence

/-!
# Harris' inequality along a decision tree

A *decision tree* reads the coordinates of a Bernoulli product one at a time, each choice
depending on the values read so far. `IsDecisionTree S` says that the random set `S x` of the
coordinates read on `x` arises in this way; a leaf may read a fixed set at once. The conditional
mean of `f` given what the tree has read is `condOn p (S x) f x`. See `GUIDE.md`, section 18.

* `IsDecisionTree.isStoppingSet`: the set read by a decision tree is a stopping set.
* `IsDecisionTree.bernExp_mul_le`: **Harris' inequality for conditional means.** For increasing `f`
  and `g`, `E f E g ≤ E[E[f | S] E[g | S]]`.
* `IsDecisionTree.bernExp_bernCov_le`: the covariance of increasing functions is at least the mean
  of their covariances given what the tree has read.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} [DecidableEq ι]

/-- The random set `S x` of coordinates is read by a decision tree: either it is a fixed set, or
one coordinate `i` is read first and the rest is read by one of two decision trees, according to
the value of `i`; neither of them looks at `i`. -/
inductive IsDecisionTree : ((ι → Bool) → Finset ι) → Prop
  /-- A leaf reads a fixed set of coordinates. -/
  | const (J : Finset ι) : IsDecisionTree fun _ => J
  /-- A node reads the coordinate `i`, then follows `S₀` if it is `false` and `S₁` if it is
  `true`. -/
  | node {S S₀ S₁ : (ι → Bool) → Finset ι} (i : ι) :
      IsDecisionTree S₀ → IsDecisionTree S₁ → (∀ x b, S₀ (Function.update x i b) = S₀ x) →
      (∀ x b, S₁ (Function.update x i b) = S₁ x) →
      (∀ x, S x = insert i (if x i then S₁ x else S₀ x)) → IsDecisionTree S

/-- A decision tree that reads the same coordinates as a decision tree is a decision tree. -/
theorem IsDecisionTree.congr {S S' : (ι → Bool) → Finset ι} (hS : IsDecisionTree S)
    (h : ∀ x, S x = S' x) : IsDecisionTree S' :=
  funext h ▸ hS

/-- **The set read by a decision tree is a stopping set**: two words that agree on the
coordinates read on the first are read on the same coordinates. -/
theorem IsDecisionTree.isStoppingSet {S : (ι → Bool) → Finset ι} (hS : IsDecisionTree S) :
    IsStoppingSet S := by
  induction hS with
  | const J => exact fun _ _ _ => rfl
  | @node S S₀ S₁ i _ _ _ _ hS ih₀ ih₁ =>
    intro x y hxy
    have hi : y i = x i := (hxy i (by rw [hS x]; exact mem_insert_self _ _)).symm
    have hsub : ∀ j ∈ (if x i then S₁ x else S₀ x), x j = y j := fun j hj =>
      hxy j (by rw [hS x]; exact mem_insert_of_mem hj)
    rw [hS y, hS x, hi]
    split_ifs at hsub ⊢
    · rw [ih₁ x y hsub]
    · rw [ih₀ x y hsub]

variable [Fintype ι]

/-- **Harris' inequality for conditional means along a decision tree.** For increasing `f` and
`g`, the means of `f` and `g` given the coordinates read by a decision tree are positively
correlated: `E f E g ≤ E[E[f | S] E[g | S]]`. -/
theorem IsDecisionTree.bernExp_mul_le {S : (ι → Bool) → Finset ι} (hS : IsDecisionTree S)
    {p : ι → ℝ} (hp : IsBias p) {f g : (ι → Bool) → ℝ} (hf : Monotone f) (hg : Monotone g) :
    bernExp p f * bernExp p g ≤ bernExp p fun x => condOn p (S x) f x * condOn p (S x) g x := by
  induction hS generalizing f g with
  | const J =>
    have h := bernCov_nonneg hp (monotone_condOn hp J hf) (monotone_condOn hp J hg)
    rw [bernCov, bernExp_condOn, bernExp_condOn] at h
    linarith
  | @node S S₀ S₁ i _ _ hS₀ hS₁ hS ih₀ ih₁ =>
    -- the functions with the coordinate `i` fixed
    set f₀ : (ι → Bool) → ℝ := fun y => f (Function.update y i false)
    set f₁ : (ι → Bool) → ℝ := fun y => f (Function.update y i true)
    set g₀ : (ι → Bool) → ℝ := fun y => g (Function.update y i false)
    set g₁ : (ι → Bool) → ℝ := fun y => g (Function.update y i true)
    have hmono : ∀ (h : (ι → Bool) → ℝ) (b : Bool), Monotone h →
        Monotone fun y => h (Function.update y i b) := fun h b hh y z hyz =>
      hh (update_le_update_iff.2 ⟨le_rfl, fun j _ => hyz j⟩)
    -- along the branch `b`, the tree reads `i`, then the coordinates of `S_b`
    have hF : ∀ (b : Bool) (h : (ι → Bool) → ℝ) (x : ι → Bool),
        condOn p (S (Function.update x i b)) h (Function.update x i b) =
          condOn p (if b then S₁ x else S₀ x) (fun y => h (Function.update y i b)) x := by
      intro b h x
      have hh : ∀ y c, (fun y => h (Function.update y i b)) (Function.update y i c) =
          h (Function.update y i b) := fun y c => by simp
      rw [hS, condOn_insert, Function.update_self, condOn_update_of_forall hh]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, hS₀]
      · simp only [↓reduceIte, hS₁]
    -- the products of conditional means in the two subtrees
    set F₀ : (ι → Bool) → ℝ := fun x => condOn p (S₀ x) f₀ x * condOn p (S₀ x) g₀ x
    set F₁ : (ι → Bool) → ℝ := fun x => condOn p (S₁ x) f₁ x * condOn p (S₁ x) g₁ x
    have hsplit : (bernExp p fun x => condOn p (S x) f x * condOn p (S x) g x) =
        p i * bernExp p F₁ + (1 - p i) * bernExp p F₀ := by
      rw [bernExp_split p _ i]
      simp only [hF]
      rfl
    have hupd : ∀ y : ι → Bool, Function.update y i false ≤ Function.update y i true := fun y =>
      update_le_update_iff.2 ⟨Bool.false_le _, fun _ _ => le_rfl⟩
    have hf₀₁ : bernExp p f₀ ≤ bernExp p f₁ := bernExp_mono hp fun y => hf (hupd y)
    have hg₀₁ : bernExp p g₀ ≤ bernExp p g₁ := bernExp_mono hp fun y => hg (hupd y)
    have h₀ := ih₀ (hmono f false hf) (hmono g false hg)
    have h₁ := ih₁ (hmono f true hf) (hmono g true hg)
    rw [hsplit, bernExp_split p f i, bernExp_split p g i]
    have hpi := hp i
    -- the defect of the product is `p (1 - p) (E f₁ - E f₀) (E g₁ - E g₀) ≥ 0`
    linarith [mul_le_mul_of_nonneg_left h₁ hpi.1,
      mul_le_mul_of_nonneg_left h₀ (sub_nonneg.2 hpi.2),
      mul_nonneg (mul_nonneg hpi.1 (sub_nonneg.2 hpi.2))
        (mul_nonneg (sub_nonneg.2 hf₀₁) (sub_nonneg.2 hg₀₁))]

/-- **Total covariance along a decision tree.** The covariance of increasing functions is at least
the mean of their covariances given the coordinates read by a decision tree. -/
theorem IsDecisionTree.bernExp_bernCov_le {S : (ι → Bool) → Finset ι} (hS : IsDecisionTree S)
    {p : ι → ℝ} (hp : IsBias p) {f g : (ι → Bool) → ℝ} (hf : Monotone f) (hg : Monotone g) :
    (bernExp p fun x =>
        bernCov p (fun y => f ((S x).piecewise x y)) fun y => g ((S x).piecewise x y)) ≤
      bernCov p f g := by
  have hfg := bernExp_stoppingSet p hS.isStoppingSet fun _ y => f y * g y
  have h := hS.bernExp_mul_le hp hf hg
  simp only [bernCov, bernExp_sub, hfg, condOn_apply] at h ⊢
  linarith

end BernoulliCube
