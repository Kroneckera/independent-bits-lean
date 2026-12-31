/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Fresh
public import PosetLaws.Sahi.Tilt

/-!
# Sahi's inequality if one event says that at least one bit of a set is on

Statement in words (`sahiThree_clause_nonneg`): let `f` be the indicator of the event that at least
one bit of a set `J` is on, and let `g, h ≥ 0` be increasing functions of independent bits, with
any biases in `[0, 1]`. Then `E₃(f, g, h) ≥ 0`. By linearity the same holds if `f` is a constant
`c ≥ 0` plus a sum of nonnegative multiples of such indicators (`sahiThree_sum_clause_nonneg`).

The proof uses only Harris' inequality. Let `a` be the word on `J`, `b` the word outside `J`, `q`
the probability that `a = 0`, and write `g₀(b)` for `g` at `a = 0` and `ḡ(b)` for the mean of `g`
over `a`. Then `E₃(f, g, h) = q s₁ + s₂ + s₃ + q s₄` with four nonnegative numbers:
* `s₁ = E[g h] - q E[g₀ h₀] - (E g E h - q E g₀ E h₀)`: Harris over `b` for every `a ≠ 0`, and then
  Harris over `a` for the means;
* `s₂ = E[g h] - E[ḡ h̄]`: Harris over `a` for every `b`;
* `s₃`, the covariance of `ḡ - q g₀` and `h̄ - q h₀`: Harris over `b`;
* `s₄ = E[g₀ (h̄ - h₀) + h₀ (ḡ - g₀)]`.
The mathematics is in *Monotone Functions of Independent Bits*, the chapter on three functions.
-/

@[expose] public section

namespace PosetLaws.Sahi

open Finset BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {g h : (ι → Bool) → ℝ}

/-- The indicator of the event that at least one bit of `J` is on. -/
noncomputable def clause (J : Set ι) : (ι → Bool) → ℝ := {x | ∃ i ∈ J, x i = true}.indicator 1

omit [Fintype ι] [DecidableEq ι] in
/-- Gluing two words is increasing in both of them. -/
private theorem glue_mono (J : Set ι) [DecidablePred (· ∈ J)] {a a' : {i // i ∈ J} → Bool}
    {b b' : {i // i ∉ J} → Bool} (ha : a ≤ a') (hb : b ≤ b') : glue J a b ≤ glue J a' b' :=
  fun i => by by_cases hi : i ∈ J <;> simp [hi, ha _, hb _]

/-- **One function says that at least one bit of a set is on**: `E₃(f, g, h) ≥ 0` for increasing
`g, h ≥ 0`, if `f` is the indicator of the event that at least one bit of `J` is on. -/
theorem sahiThree_clause_nonneg (hp : IsBias p) (J : Set ι) (hg0 : 0 ≤ g) (hh0 : 0 ≤ h)
    (hg : Monotone g) (hh : Monotone h) : 0 ≤ sahiThree (bernWeight p) (clause J) g h := by
  classical
  -- the biases on `J` and outside `J`, and the probability of the word of zeros on `J`
  let r : {i // i ∈ J} → ℝ := fun i => p i
  let t : {i // i ∉ J} → ℝ := fun i => p i
  have hr : IsBias r := fun i => hp i
  have ht : IsBias t := fun i => hp i
  set q := bernWeight r ⊥
  have hq : 0 ≤ q := bernWeight_nonneg hr _
  have hblock : ∀ F : (ι → Bool) → ℝ,
      bernExp p F = bernExp r fun a => bernExp t fun b => F (glue J a b) := bernExp_block J p
  -- the mean over `a ≠ 0`
  have hclause : ∀ F : (ι → Bool) → ℝ, bernExp p (clause J * F) =
      bernExp p F - q * bernExp t fun b => F (glue J ⊥ b) := fun F => by
    have h1 : ∀ a b, (clause J * F) (glue J a b) = F (glue J a b) -
        (if a = ⊥ then 1 else 0) * F (glue J a b) := fun a b => by
      have h2 : (∃ i ∈ J, glue J a b i = true) ↔ a ≠ ⊥ := by
        rw [Function.ne_iff]
        exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, by simpa [hi] using h⟩,
          fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi, by simpa [hi] using h⟩⟩
      by_cases ha : a = ⊥
      · rw [Pi.mul_apply, clause, Set.indicator_of_notMem fun h => h2.1 h ha, ite_eq_left ha]
        ring
      · rw [Pi.mul_apply, clause, Set.indicator_of_mem (h2.2 ha), ite_eq_right ha, Pi.one_apply]
        ring
    rw [hblock, hblock F]
    simp only [h1, bernExp_sub, bernExp_const_mul]
    congr 1
    simp [bernExp, q]
  -- the functions `g₀`, `ḡ`, `h₀`, `h̄` of the word outside `J`
  have hmono : ∀ {F : (ι → Bool) → ℝ}, Monotone F → ∀ a, Monotone fun b => F (glue J a b) :=
    fun hF a b b' hb => hF (glue_mono J le_rfl hb)
  have hmono' : ∀ {F : (ι → Bool) → ℝ}, Monotone F → ∀ b, Monotone fun a => F (glue J a b) :=
    fun hF b a a' ha => hF (glue_mono J ha le_rfl)
  set g₀ : ({i // i ∉ J} → Bool) → ℝ := fun b => g (glue J ⊥ b) with hg₀
  set h₀ : ({i // i ∉ J} → Bool) → ℝ := fun b => h (glue J ⊥ b) with hh₀
  set g₁ : ({i // i ∉ J} → Bool) → ℝ := fun b => bernExp r fun a => g (glue J a b) with hg₁
  set h₁ : ({i // i ∉ J} → Bool) → ℝ := fun b => bernExp r fun a => h (glue J a b) with hh₁
  have hEg : bernExp p g = bernExp t g₁ := (hblock g).trans (bernExp_comm r t _)
  have hEh : bernExp p h = bernExp t h₁ := (hblock h).trans (bernExp_comm r t _)
  -- the mean without the word of zeros
  have hsub : ∀ φ : ({i // i ∈ J} → Bool) → ℝ, bernExp r φ - q * φ ⊥ =
      ∑ a ∈ univ.erase ⊥, bernWeight r a * φ a := fun φ => by
    rw [sum_erase_eq_sub (mem_univ _)]
    rfl
  -- the four nonnegative numbers
  have s1 : 0 ≤ bernExp p (g * h) - q * bernExp t (fun b => g₀ b * h₀ b) -
      (bernExp p g * bernExp p h - q * (bernExp t g₀ * bernExp t h₀)) := by
    let c : ({i // i ∈ J} → Bool) → ℝ := fun a =>
      bernCov t (fun b => g (glue J a b)) fun b => h (glue J a b)
    have h1 : 0 ≤ bernExp r c - q * c ⊥ := hsub c ▸ sum_nonneg fun a _ =>
      mul_nonneg (bernWeight_nonneg hr a) (bernCov_nonneg ht (hmono hg a) (hmono hh a))
    have h2 : 0 ≤ bernCov r (fun a => bernExp t fun b => g (glue J a b))
        fun a => bernExp t fun b => h (glue J a b) :=
      bernCov_nonneg hr (fun a a' ha => bernExp_mono ht fun b => hmono' hg b ha)
        fun a a' ha => bernExp_mono ht fun b => hmono' hh b ha
    have h3 : bernExp r c = bernExp p (g * h) - bernExp r fun a =>
        (bernExp t fun b => g (glue J a b)) * bernExp t fun b => h (glue J a b) := by
      rw [hblock, ← bernExp_sub]
      rfl
    rw [h3] at h1
    rw [bernCov, ← hblock g, ← hblock h] at h2
    have h4 : c ⊥ = bernExp t (fun b => g₀ b * h₀ b) - bernExp t g₀ * bernExp t h₀ := rfl
    rw [h4] at h1
    linarith
  have s2 : 0 ≤ bernExp p (g * h) - bernExp t (fun b => g₁ b * h₁ b) := by
    rw [hblock, bernExp_comm, ← bernExp_sub]
    exact bernExp_nonneg ht fun b => bernCov_nonneg hr (hmono' hg b) (hmono' hh b)
  have hrest : ∀ {F : (ι → Bool) → ℝ}, Monotone F →
      Monotone fun b => bernExp r (fun a => F (glue J a b)) - q * F (glue J ⊥ b) :=
    fun {F} hF b b' hb => by
      dsimp only
      rw [hsub fun a => F (glue J a b), hsub fun a => F (glue J a b')]
      exact sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (hmono hF a hb) (bernWeight_nonneg hr a)
  have s3 := bernCov_nonneg ht (hrest hg) (hrest hh)
  have hle : ∀ {F : (ι → Bool) → ℝ}, Monotone F → ∀ b,
      F (glue J ⊥ b) ≤ bernExp r fun a => F (glue J a b) := fun hF b =>
    (bernExp_const r _).symm.trans_le (bernExp_mono hr fun a => hmono' hF b bot_le)
  have s4 : 0 ≤ bernExp t (fun b => g₀ b * h₁ b) + bernExp t (fun b => h₀ b * g₁ b) -
      2 * bernExp t (fun b => g₀ b * h₀ b) := by
    have := bernExp_nonneg ht (f := fun b => g₀ b * (h₁ b - h₀ b) + h₀ b * (g₁ b - g₀ b))
      fun b => add_nonneg (mul_nonneg (hg0 _) (sub_nonneg.2 (hle hh b)))
        (mul_nonneg (hh0 _) (sub_nonneg.2 (hle hg b)))
    refine this.trans_eq ?_
    rw [← bernExp_const_mul, ← bernExp_add, ← bernExp_sub]
    exact bernExp_congr t fun b => by ring
  have e3 : bernCov t (fun b => g₁ b - q * g₀ b) (fun b => h₁ b - q * h₀ b) =
      bernExp t (fun b => g₁ b * h₁ b) - q * bernExp t (fun b => g₀ b * h₁ b) -
        q * bernExp t (fun b => h₀ b * g₁ b) + q ^ 2 * bernExp t (fun b => g₀ b * h₀ b) -
      (bernExp t g₁ - q * bernExp t g₀) * (bernExp t h₁ - q * bernExp t h₀) := by
    simp only [bernCov, bernExp_sub, bernExp_const_mul]
    congr 1
    simp only [← bernExp_const_mul, ← bernExp_add, ← bernExp_sub]
    exact bernExp_congr t fun b => by ring
  change 0 ≤ bernCov t (fun b => g₁ b - q * g₀ b) (fun b => h₁ b - q * h₀ b) at s3
  rw [e3, ← hEg, ← hEh] at s3
  -- `E₃ = q s₁ + s₂ + s₃ + q s₄`
  have hf : bernExp p (clause J) = 1 - q := by
    have := hclause 1
    rwa [mul_one, show (1 : (ι → Bool) → ℝ) = fun _ => 1 from rfl, bernExp_const, bernExp_const,
      mul_one] at this
  have key : sahiThree (bernWeight p) (clause J) g h =
      2 * (bernExp p (g * h) - q * bernExp t (fun b => g₀ b * h₀ b)) -
        (bernExp p g - q * bernExp t g₀) * bernExp p h -
        (bernExp p h - q * bernExp t h₀) * bernExp p g - bernExp p (g * h) * (1 - q) +
        (1 - q) * bernExp p g * bernExp p h := by
    rw [← hf, ← hclause g, ← hclause h]
    have := hclause (g * h)
    rw [← mul_assoc] at this
    rw [sahiThree_bernWeight, this]
    rfl
  rw [key]
  have h5 := mul_nonneg hq s1
  have h6 := mul_nonneg hq s4
  linarith

/-- **Combinations of such events**: `E₃(f, g, h) ≥ 0` for increasing `g, h ≥ 0` if `f` is a
constant `c ≥ 0` plus nonnegative multiples of the indicators "at least one bit of `J k` is on". -/
theorem sahiThree_sum_clause_nonneg {κ : Type*} (hp : IsBias p) (s : Finset κ) (J : κ → Set ι)
    {a : κ → ℝ} (ha : ∀ k ∈ s, 0 ≤ a k) {c : ℝ} (hc : 0 ≤ c) (hg0 : 0 ≤ g) (hh0 : 0 ≤ h)
    (hg : Monotone g) (hh : Monotone h) :
    0 ≤ sahiThree (bernWeight p) (c • 1 + ∑ k ∈ s, a k • clause (J k)) g h := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, add_zero, sahiThree_smul_left, sahiThree_one_left (sum_bernWeight p)]
    exact mul_nonneg hc (bernCov_nonneg hp hg hh)
  | insert k s hk ih =>
    rw [sum_insert hk, add_left_comm, sahiThree_add_left, sahiThree_smul_left]
    exact add_nonneg (mul_nonneg (ha k (mem_insert_self k s))
      (sahiThree_clause_nonneg hp _ hg0 hh0 hg hh)) (ih fun l hl => ha l (mem_insert_of_mem hl))

end PosetLaws.Sahi
