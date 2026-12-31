/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Probability.IsotonicProjection

/-!
# Mediators: tests that carry the covariance contraction

Let `h` be an increasing function on the cube of independent bits and `U` an up-set. A *mediator*
for `U` along `h` (`IsMediator`) is a function `κ` with values in `[0, 1]` that is decreasing on
each level of `h`, has the mass of `U` on each level of `h`, and lies between `1_U` and the
constant `P(U)`: `E g · P(U) ≤ E[g κ] ≤ E[g 1_U]` for every increasing `g`.

* `bernCov_isoProj_sub_indicator_le_of_isMediator`: a mediator for `U` along the projection
  `h = isoProj p (f - g)` is enough for the contraction inequality `Cov(h, 1_U) ≤ Cov(f, 1_U)`.
* `isMediator_dualTest`: the scan gives a mediator, for every increasing `h` and every up-set `U`:
  `dualTest p U h x` is the probability that `x` is kept by the scan of the face spanned by `x`
  and an independent point.

Source: *Monotone Functions of Independent Bits*, the chapter on the nearest increasing function.
-/

@[expose] public section

namespace PosetLaws.Tools

open Finset BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

/-- A **mediator** for the up-set `U` along `h`: a test with values in `[0, 1]`, decreasing on the
levels of `h`, with the mass of `U` on every level of `h`, that lies lower than `U` but not lower
than the constant `P(U)`. -/
structure IsMediator (p : ι → ℝ) (h : (ι → Bool) → ℝ) (U : Set (ι → Bool))
    (κ : (ι → Bool) → ℝ) : Prop where
  /-- The values lie in `[0, 1]`. -/
  mem_Icc : ∀ x, κ x ∈ Set.Icc (0 : ℝ) 1
  /-- The mediator is decreasing on the levels of `h`. -/
  le_of_eq : ∀ x y, x ≤ y → h x = h y → κ y ≤ κ x
  /-- On every level of `h` the mediator has the mass of `U`. -/
  bernExp_level : ∀ t, bernExp p (fun x => {x | h x = t}.indicator 1 x * κ x) =
    bernProb p (U ∩ {x | h x = t})
  /-- The mediator lies lower than `U`. -/
  bernExp_mul_le : ∀ g, Monotone g →
    bernExp p (fun x => g x * κ x) ≤ bernExp p fun x => g x * U.indicator 1 x
  /-- The mediator does not lie too low. -/
  le_bernExp_mul : ∀ g, Monotone g → bernExp p g * bernProb p U ≤ bernExp p fun x => g x * κ x

/-- A mediator along `h` and the indicator of `U` have the same integral against every function
of `h`. -/
theorem IsMediator.bernExp_comp_mul_eq {h κ : (ι → Bool) → ℝ} {U : Set (ι → Bool)}
    (hκ : IsMediator p h U κ) (ψ : ℝ → ℝ) :
    bernExp p (fun x => ψ (h x) * κ x) = bernExp p fun x => ψ (h x) * U.indicator 1 x := by
  -- cut the cube into the levels of `h`
  have key : ∀ φ : (ι → Bool) → ℝ, bernExp p (fun x => ψ (h x) * φ x) =
      ∑ t ∈ univ.image h, ψ t * bernExp p fun x => {x | h x = t}.indicator 1 x * φ x := fun φ => by
    simp only [← bernExp_const_mul]
    rw [← bernExp_finset_sum]
    refine bernExp_congr p fun x => ?_
    rw [sum_eq_single_of_mem (h x) (mem_image_of_mem h (mem_univ x))]
    · simp
    · intro t _ ht
      simp [ht.symm]
  rw [key, key]
  refine sum_congr rfl fun t _ => congrArg (ψ t * ·) ((hκ.bernExp_level t).trans ?_)
  rw [Set.inter_comm]
  exact (bernExp_indicator_mul_indicator p _ _).symm

/-- A mediator along `h` and the indicator of `U` have the same integral against `h`. -/
theorem IsMediator.bernExp_mul_eq {h κ : (ι → Bool) → ℝ} {U : Set (ι → Bool)}
    (hκ : IsMediator p h U κ) :
    bernExp p (fun x => h x * κ x) = bernExp p fun x => h x * U.indicator 1 x :=
  hκ.bernExp_comp_mul_eq id

/-- **A mediator is enough**: for increasing `f, g`, a mediator for the up-set `U` along the
projection `h` of `f - g` gives `Cov(h, 1_U) ≤ Cov(f, 1_U)`. -/
theorem bernCov_isoProj_sub_indicator_le_of_isMediator (hp : FullSupport p)
    {f g : (ι → Bool) → ℝ} (hf : Monotone f) (hg : Monotone g) {U : Set (ι → Bool)}
    {κ : (ι → Bool) → ℝ} (hκ : IsMediator p (isoProj p fun x => f x - g x) U κ) :
    bernCov p (isoProj p fun x => f x - g x) (U.indicator 1) ≤ bernCov p f (U.indicator 1) := by
  set h := isoProj p fun x => f x - g x with hh
  have d₁ := hκ.bernExp_mul_le f hf
  have d₂ := hκ.bernExp_mul_eq
  have d₃ := hκ.le_bernExp_mul g hg
  have d₄ := bernExp_sub_isoProj_mul_le_of_levels hp (fun x => f x - g x) (v := fun x => -κ x)
    fun x y hxy he => neg_le_neg (hκ.le_of_eq x y hxy he)
  have e : bernExp p (fun x => (f x - g x - h x) * -κ x) = bernExp p (fun x => h x * κ x) +
      bernExp p (fun x => g x * κ x) - bernExp p (fun x => f x * κ x) := by
    rw [← bernExp_add, ← bernExp_sub]
    exact bernExp_congr p fun x => by ring
  have hm : bernExp p h = bernExp p f - bernExp p g := by rw [hh, bernExp_isoProj hp, bernExp_sub]
  rw [← hh, e] at d₄
  rw [bernProb_def] at d₃
  rw [bernCov, bernCov, hm]
  linarith

/-- **The scan gives a mediator**, for every increasing `h` and every up-set `U`. -/
theorem isMediator_dualTest (hp : IsBias p) {h : (ι → Bool) → ℝ} (hh : Monotone h)
    {U : Set (ι → Bool)} (hU : IsUpperSet U) : IsMediator p h U (dualTest p U h) where
  mem_Icc x := by
    have h01 : ∀ y, (scanKept U h (x ⊓ y) (x ⊔ y)).indicator (1 : (ι → Bool) → ℝ) x ∈
        Set.Icc (0 : ℝ) 1 := fun y => by
      by_cases hx : x ∈ scanKept U h (x ⊓ y) (x ⊔ y) <;> simp [hx]
    exact ⟨sum_nonneg fun y _ => mul_nonneg (bernWeight_nonneg hp y) (h01 y).1,
      (sum_le_sum fun y _ => mul_le_of_le_one_right (bernWeight_nonneg hp y) (h01 y).2).trans_eq
        (sum_bernWeight p)⟩
  le_of_eq x y hxy he := dualTest_antitone_of_eq hp hh hxy he
  bernExp_level t := by
    -- a level is the difference of the initial segments `{t ≤ h}` and `{t < h}` of the scan
    have h1 := bernExp_indicator_mul_dualTest_eq p U h (T := {x | t ≤ h x})
      (fun x y hxy hx => le_trans hx (hh hxy)) fun x z hx hz => le_trans hx (le_of_scanKey_lt hz)
    have h2 := bernExp_indicator_mul_dualTest_eq p U h (T := {x | t < h x})
      (fun x y hxy hx => lt_of_lt_of_le hx (hh hxy))
      fun x z hx hz => lt_of_lt_of_le hx (le_of_scanKey_lt hz)
    have e : ∀ φ : (ι → Bool) → ℝ, bernExp p (fun x => {x | h x = t}.indicator 1 x * φ x) =
        bernExp p (fun x => {x | t ≤ h x}.indicator 1 x * φ x) -
          bernExp p fun x => {x | t < h x}.indicator 1 x * φ x := fun φ => by
      rw [← bernExp_sub]
      refine bernExp_congr p fun x => ?_
      rcases lt_trichotomy (h x) t with hx | hx | hx
      · simp [hx.ne, hx.not_ge, hx.le.not_gt]
      · simp [hx]
      · simp [hx.ne', hx, hx.le]
    rw [Set.inter_comm, ← bernExp_indicator_mul_indicator]
    change _ = bernExp p fun x => {x | h x = t}.indicator 1 x * U.indicator 1 x
    rw [e, e, h1, h2]
  bernExp_mul_le _ hg := bernExp_mul_dualTest_le hp U h hg
  le_bernExp_mul _ hg := le_bernExp_mul_dualTest hp hU h hg

end PosetLaws.Tools
