/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Basic
public import Mathlib.Logic.Function.DependsOn

/-!
# Independence, fresh coordinates and stopping sets on a Bernoulli product

Functions that read disjoint sets of coordinates are independent, and coordinates that have not
been read yet may be resampled. Reading a set of coordinates is expressed by Mathlib's predicate
`DependsOn f s`. All identities hold for every real vector `p`. See `GUIDE.md`, section 6.

* `glue s a b`: the word that is `a` on the coordinates in `s` and `b` on the others.
* `bernExp_block`: an expectation integrates first over the coordinates outside `s`, then over
  those in `s`.
* `bernExp_mul_of_dependsOn`, `bernExp_prod_of_dependsOn`: functions with pairwise disjoint read
  sets are independent.
* `bernExp_congr_bias`: an expectation depends only on the biases of the coordinates read.
* `bernExp_fresh`: the *fresh-exterior identity*, a strong Markov property. If deciding `W = w`
  and evaluating `f w` there reads only the coordinates `R w`, and `g w` reads only the others,
  then `g (W x)` may be replaced by its mean under a fresh copy of the product.
* `condOn p J f`: the conditional expectation of `f` given the coordinates in `J`, that is, `f`
  with the coordinates outside `J` resampled; `bernExp_condOn` is the tower property.
* `IsStoppingSet S`: the random set `S x` is determined by the coordinates it contains;
  `bernExp_stoppingSet` resamples everything outside a stopping set, and
  `bernExp_mul_piecewise_stoppingSet` resamples everything inside it.
-/

@[expose] public section

namespace BernoulliCube

open Finset

variable {ι : Type*}

/-! ### Gluing partial words -/

/-- The word that agrees with `a` on the coordinates in `s` and with `b` on the others. -/
def glue (s : Set ι) [DecidablePred (· ∈ s)] (a : {i // i ∈ s} → Bool)
    (b : {i // i ∉ s} → Bool) : ι → Bool :=
  fun i => if h : i ∈ s then a ⟨i, h⟩ else b ⟨i, h⟩

section Glue

variable {s : Set ι} [DecidablePred (· ∈ s)] {β : Type*} {f : (ι → Bool) → β}

/-- On the coordinates in `s` the glued word is the first partial word. -/
@[simp]
theorem glue_of_mem (a : {i // i ∈ s} → Bool) (b : {i // i ∉ s} → Bool) {i : ι} (hi : i ∈ s) :
    glue s a b i = a ⟨i, hi⟩ := by
  simp [glue, hi]

/-- On the coordinates outside `s` the glued word is the second partial word. -/
@[simp]
theorem glue_of_notMem (a : {i // i ∈ s} → Bool) (b : {i // i ∉ s} → Bool) {i : ι}
    (hi : i ∉ s) : glue s a b i = b ⟨i, hi⟩ := by
  simp [glue, hi]

/-- A function of the coordinates in `s` ignores the second partial word. -/
theorem apply_glue_eq_of_dependsOn (hf : DependsOn f s) (a : {i // i ∈ s} → Bool)
    (b b' : {i // i ∉ s} → Bool) : f (glue s a b) = f (glue s a b') :=
  hf fun i hi => by rw [glue_of_mem a b hi, glue_of_mem a b' hi]

/-- A function of the coordinates outside `s` ignores the first partial word. -/
theorem apply_glue_eq_of_dependsOn_compl (hf : DependsOn f sᶜ) (a a' : {i // i ∈ s} → Bool)
    (b : {i // i ∉ s} → Bool) : f (glue s a b) = f (glue s a' b) :=
  hf fun i hi => by rw [glue_of_notMem a b hi, glue_of_notMem a' b hi]

end Glue

/-! ### Independence -/

variable [Fintype ι] [DecidableEq ι]

/-- Integration in two steps: over the coordinates outside `s`, then over those in `s`. -/
theorem bernExp_block (s : Set ι) [DecidablePred (· ∈ s)] (p : ι → ℝ) (f : (ι → Bool) → ℝ) :
    bernExp p f = bernExp (fun i : {i // i ∈ s} => p i) fun a =>
      bernExp (fun i : {i // i ∉ s} => p i) fun b => f (glue s a b) := by
  let e : {i // i ∈ s} ⊕ {i // i ∉ s} ≃ ι := Equiv.sumCompl (· ∈ s)
  have h := bernExp_comp_equiv e p fun y => f fun i => y (e.symm i)
  simp only [Equiv.apply_symm_apply] at h
  have hp : (fun a => p (e a)) =
      Sum.elim (fun i : {i // i ∈ s} => p i) (fun i : {i // i ∉ s} => p i) := by
    funext a
    cases a <;> rfl
  rw [h, hp, bernExp_sumElim]
  refine bernExp_congr _ fun a => bernExp_congr _ fun b => congrArg f (funext fun i => ?_)
  by_cases hi : i ∈ s <;> simp [hi, e, Equiv.sumCompl]

/-- **Independence.** Functions that read disjoint sets of coordinates are independent. -/
theorem bernExp_mul_of_dependsOn (p : ι → ℝ) {f g : (ι → Bool) → ℝ} {s t : Set ι}
    (hst : Disjoint s t) (hf : DependsOn f s) (hg : DependsOn g t) :
    bernExp p (fun x => f x * g x) = bernExp p f * bernExp p g := by
  classical
  have hg' : DependsOn g sᶜ := hg.mono hst.subset_compl_left
  rw [bernExp_block s p, bernExp_block s p f, bernExp_block s p g]
  simp only [fun a b => apply_glue_eq_of_dependsOn hf a b fun _ => false,
    fun a b => apply_glue_eq_of_dependsOn_compl hg' a (fun _ => false) b,
    bernExp_const_mul, bernExp_const]
  simp only [mul_comm _ (bernExp _ fun b => g (glue s _ b)), bernExp_const_mul]

/-- **Independence of finitely many readings**: functions that read pairwise disjoint sets of
coordinates are independent. -/
theorem bernExp_prod_of_dependsOn {κ : Type*} (p : ι → ℝ) {f : κ → (ι → Bool) → ℝ}
    {D : κ → Set ι} (s : Finset κ) (hD : (s : Set κ).PairwiseDisjoint D)
    (hf : ∀ k ∈ s, DependsOn (f k) (D k)) :
    bernExp p (fun x => ∏ k ∈ s, f k x) = ∏ k ∈ s, bernExp p (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using bernExp_const p 1
  | insert a s ha ih =>
    rw [coe_insert] at hD
    have hdis : Disjoint (D a) (⋃ k ∈ s, D k) := Set.disjoint_iUnion₂_right.2 fun k hk =>
      hD (Set.mem_insert a _) (Set.mem_insert_of_mem a hk) fun h => ha (h ▸ hk)
    have hdep : DependsOn (fun x => ∏ k ∈ s, f k x) (⋃ k ∈ s, D k) := fun x y hxy =>
      prod_congr rfl fun k hk =>
        hf k (mem_insert_of_mem hk) fun i hi => hxy i (Set.mem_iUnion₂.2 ⟨k, hk, hi⟩)
    simp only [prod_insert ha]
    rw [bernExp_mul_of_dependsOn p hdis (hf a (mem_insert_self a s)) hdep,
      ih (hD.subset (Set.subset_insert a _)) fun k hk => hf k (mem_insert_of_mem hk)]

/-- The expectation of a function depends only on the biases of the coordinates it reads. -/
theorem bernExp_congr_bias {p q : ι → ℝ} {f : (ι → Bool) → ℝ} {s : Set ι} (hf : DependsOn f s)
    (h : ∀ i ∈ s, p i = q i) : bernExp p f = bernExp q f := by
  classical
  rw [bernExp_block s p, bernExp_block s q]
  simp only [fun a b => apply_glue_eq_of_dependsOn hf a b fun _ => false, bernExp_const,
    fun i : {i // i ∈ s} => h i i.property]

/-- **Fresh exterior** (a strong Markov property). If the restriction of `f w` to the event
`W = w` reads only the coordinates `R w`, and `g w` reads only the other coordinates, then `g`
may be integrated against a fresh copy of the product. -/
theorem bernExp_fresh {κ : Type*} [DecidableEq κ] (p : ι → ℝ) (W : (ι → Bool) → κ)
    (R : κ → Set ι) (f g : κ → (ι → Bool) → ℝ)
    (hf : ∀ w, DependsOn (fun x => if W x = w then f w x else 0) (R w))
    (hg : ∀ w, DependsOn (g w) (R w)ᶜ) :
    bernExp p (fun x => f (W x) x * g (W x) x) =
      bernExp p (fun x => f (W x) x * bernExp p (g (W x))) := by
  -- split both sides along the values of `W`
  have key : ∀ (G : κ → (ι → Bool) → ℝ) (x : ι → Bool), f (W x) x * G (W x) x =
      ∑ w ∈ univ.image W, (if W x = w then f w x else 0) * G w x := fun G x => by
    simp [ite_mul]
  rw [bernExp_congr p (key g), bernExp_congr p (key fun w _ => bernExp p (g w)),
    bernExp_finset_sum, bernExp_finset_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [bernExp_mul_of_dependsOn p disjoint_compl_right (hf w) (hg w)]
  simp only [mul_comm _ (bernExp p (g w)), bernExp_const_mul]

/-! ### Resampling and stopping sets -/

/-- The conditional expectation of `f` given the coordinates in `J`: the coordinates outside `J`
are resampled. -/
def condOn (p : ι → ℝ) (J : Finset ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  bernExp p fun y => f (J.piecewise x y)

/-- Unfolding of `condOn`. -/
theorem condOn_apply (p : ι → ℝ) (J : Finset ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    condOn p J f x = bernExp p fun y => f (J.piecewise x y) :=
  rfl

/-- The conditional expectation given `J` reads only the coordinates in `J`. -/
theorem dependsOn_condOn (p : ι → ℝ) (J : Finset ι) (f : (ι → Bool) → ℝ) :
    DependsOn (condOn p J f) (J : Set ι) := fun _ _ h =>
  bernExp_congr p fun _ => congrArg f <| J.piecewise_congr h fun _ _ => rfl

/-- **Tower property**: conditioning on `J` does not change the expectation. -/
theorem bernExp_condOn (p : ι → ℝ) (J : Finset ι) (f : (ι → Bool) → ℝ) :
    bernExp p (condOn p J f) = bernExp p f := by
  have h : ∀ a b a' b', J.piecewise (glue (J : Set ι) a b) (glue (J : Set ι) a' b') =
      glue (J : Set ι) a b' := fun a b a' b' => funext fun i => by
    by_cases hi : i ∈ J <;> simp [hi]
  rw [bernExp_block (J : Set ι) p, bernExp_block (J : Set ι) p f]
  simp only [condOn, bernExp_block (J : Set ι) p fun y => f (J.piecewise _ y), h, bernExp_const]

/-- `S` is a stopping set: the set `S x` is determined by the coordinates of `x` it contains. -/
def IsStoppingSet (S : (ι → Bool) → Finset ι) : Prop :=
  ∀ x y, (∀ i ∈ S x, x i = y i) → S y = S x

omit [Fintype ι] in
/-- Resampling outside `J` does not change whether a stopping set equals `J`. -/
theorem IsStoppingSet.piecewise_eq_iff {S : (ι → Bool) → Finset ι} (hS : IsStoppingSet S)
    (J : Finset ι) (x y : ι → Bool) : S (J.piecewise x y) = J ↔ S x = J := by
  constructor <;> intro h
  · rw [← h]
    exact hS _ _ fun i hi => by simp [h ▸ hi]
  · rw [← h]
    exact hS _ _ fun i hi => by simp [hi]

/-- **Fresh exterior of a stopping set.** The coordinates outside a stopping set may be
resampled. -/
theorem bernExp_stoppingSet (p : ι → ℝ) {S : (ι → Bool) → Finset ι} (hS : IsStoppingSet S)
    (F : Finset ι → (ι → Bool) → ℝ) :
    bernExp p (fun x => F (S x) x) = bernExp p (fun x => condOn p (S x) (F (S x)) x) := by
  have split : ∀ G : Finset ι → (ι → Bool) → ℝ, bernExp p (fun x => G (S x) x) =
      ∑ J : Finset ι, bernExp p (fun x => if S x = J then G J x else 0) := fun G => by
    rw [← bernExp_finset_sum]
    exact bernExp_congr p fun x => by simp
  rw [split F, split fun J => condOn p J (F J)]
  refine sum_congr rfl fun J _ => ?_
  rw [← bernExp_condOn p J]
  refine bernExp_congr p fun x => ?_
  simp only [condOn, hS.piecewise_eq_iff]
  split_ifs
  · rfl
  · exact bernExp_const p 0

/-- **Resampling a stopping set.** Let `S` be a stopping set, and let `F x` depend only on the
coordinates of `x` in `S x`. Replace the coordinates of `x` in `S x` by those of an independent
copy `η`. The new word is independent of `F` and has the original law. -/
theorem bernExp_mul_piecewise_stoppingSet (p : ι → ℝ) {S : (ι → Bool) → Finset ι}
    (hS : IsStoppingSet S) {F : (ι → Bool) → ℝ} (hF : ∀ x y, F ((S x).piecewise x y) = F x)
    (g : (ι → Bool) → ℝ) :
    (bernExp p fun x => bernExp p fun η => F x * g ((S x).piecewise η x)) =
      bernExp p F * bernExp p g := by
  have h := bernExp_stoppingSet p hS fun J x => bernExp p fun η => F x * g (J.piecewise η x)
  simp only [condOn, hF, piecewise_piecewise_of_subset_right (subset_refl _),
    bernExp_const_mul] at h
  simp only [bernExp_const_mul]
  rw [h, mul_comm, ← bernExp_const_mul]
  refine bernExp_congr p fun x => ?_
  rw [mul_comm, bernExp_comm]
  exact congrArg (· * F x) (bernExp_condOn p (S x) g)

end BernoulliCube
