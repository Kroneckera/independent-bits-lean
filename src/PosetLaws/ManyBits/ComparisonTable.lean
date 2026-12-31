/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Compare
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# Comparison tables

A *comparison table* (`ComparisonTable`) consists of three independent random variables
`X 0, X 1, X 2` with finitely many values, called symbols, and of a comparison of the symbols of
different types: a symbol `x` of type `i` is smaller than, tied with, or larger than a symbol `y` of
type `j ≠ i`. The comparison is consistent: for each choice of one symbol of every type there are
three real numbers that compare with each other in the same way. Two symbols of the same type are
not compared. In the *standard table* of size `n` (`standardTable`) every type has the symbols
`0, …, n - 1` with equal probabilities, and the comparison is that of numbers.

The three signs between `X 0`, `X 1`, `X 2` are the *pattern* of the table; `patternProb s` is the
probability of the pattern `s`. Now let the type `i` choose twice, independently, while the other
two types keep their symbols. `twoChoiceProb i s s'` is the probability that the pattern is `s` with
the first choice and `s'` with the second one. The type `i` *leaps* if the second choice stands
higher than the first one against both other types (`IsLeap`).

This file has the calculus for one table: the mean `exp` of a function of the three symbols, the
mean `cond i` over the symbol of type `i` while the other two stay as they are, and their relation
to the probabilities of patterns and of pairs of patterns (`exp_comp_pattern`,
`exp_cond_mul_cond_comp_pattern`).

Source: *Monotone Functions of Independent Bits*, the chapter on the number of bits.
-/

@[expose] public section

open Finset Function

namespace PosetLaws.ManyBits

/-- A comparison table: three independent random variables with finitely many values and a
consistent comparison of the values of different variables. The sign of two different symbols of
the same type has no meaning. -/
structure ComparisonTable (𝒳 : Fin 3 → Type*) [∀ i, Fintype (𝒳 i)] where
  /-- The probability of a symbol. -/
  weight : ∀ i, 𝒳 i → ℝ
  /-- Every symbol has positive probability. -/
  weight_pos : ∀ i x, 0 < weight i x
  /-- The probabilities of the symbols of one type add up to one. -/
  sum_weight : ∀ i, ∑ x, weight i x = 1
  /-- The sign between a symbol of type `i` and a symbol of type `j`. -/
  sign : ∀ i j, 𝒳 i → 𝒳 j → Ordering
  /-- For each choice of one symbol of every type there are three real numbers that compare with
  each other in the same way. -/
  consistent : ∀ x : ∀ i, 𝒳 i, ∃ r : Fin 3 → ℝ, ∀ i j, sign i j (x i) (x j) = cmp (r i) (r j)

/-- The signs between three symbols, one of each type. -/
abbrev Pattern : Type := Fin 3 → Fin 3 → Ordering

/-- The sign `b` is higher than the sign `a`, where `<` is lower than `=`, and `=` lower than
`>`. -/
def Rises (a b : Ordering) : Prop := a = .lt ∧ b ≠ .lt ∨ a ≠ .gt ∧ b = .gt

/-- No sign is higher than itself. -/
theorem not_rises_self (a : Ordering) : ¬Rises a a := by
  cases a <;> simp [Rises]

/-- Type `i` **leaps** from the pattern `s` to the pattern `s'`: its sign against each of the other
two types rises. -/
def IsLeap (i : Fin 3) (s s' : Pattern) : Prop := ∀ j ≠ i, Rises (s i j) (s' i j)

/-- The two patterns of a leap are different. -/
theorem IsLeap.ne {i : Fin 3} {s s' : Pattern} (h : IsLeap i s s') : s ≠ s' := by
  obtain ⟨j, hj⟩ := exists_ne i
  rintro rfl
  exact not_rises_self _ (h j hj)

/-- The standard table of size `n`: three independent uniform numbers among `0, …, n - 1`. -/
noncomputable def standardTable (n : ℕ) [NeZero n] : ComparisonTable fun _ => Fin n where
  weight _ _ := 1 / n
  weight_pos _ _ := one_div_pos.2 (Nat.cast_pos.2 (NeZero.pos n))
  sum_weight _ := by simp [NeZero.ne n]
  sign _ _ a b := cmp a b
  consistent a := ⟨fun i => ((a i : ℕ) : ℝ), fun i j =>
    ((Nat.strictMono_cast (α := ℝ)).comp Fin.val_strictMono).cmp_map_eq (a i) (a j) |>.symm⟩

namespace ComparisonTable

variable {𝒳 : Fin 3 → Type*} [∀ i, Fintype (𝒳 i)] (T : ComparisonTable 𝒳)

/-- The signs between three symbols. -/
def pattern (x : ∀ i, 𝒳 i) : Pattern := fun i j => T.sign i j (x i) (x j)

/-- The probability of a choice of one symbol of every type. -/
def prob (x : ∀ i, 𝒳 i) : ℝ := ∏ i, T.weight i (x i)

/-- The probability that the three symbols have the signs `s`. -/
def patternProb (s : Pattern) : ℝ := ∑ x, if T.pattern x = s then T.prob x else 0

/-- Let the type `i` choose twice, independently, while the other two types keep their symbols: the
probability of the pattern `s` with the first choice and `s'` with the second one. -/
def twoChoiceProb (i : Fin 3) (s s' : Pattern) : ℝ :=
  ∑ x, ∑ x', if T.pattern x = s ∧ T.pattern (update x i x') = s' then
    T.prob x * T.weight i x' else 0

/-- The mean of a function of the three symbols. -/
def exp (φ : (∀ i, 𝒳 i) → ℝ) : ℝ := ∑ x, T.prob x * φ x

/-- The mean over the symbol of type `i`, while the other two symbols stay as they are. -/
def cond (i : Fin 3) (φ : (∀ i, 𝒳 i) → ℝ) (x : ∀ i, 𝒳 i) : ℝ :=
  ∑ x', T.weight i x' * φ (update x i x')

include T in
/-- Every type has a symbol. -/
theorem nonempty (i : Fin 3) : Nonempty (𝒳 i) := by
  by_contra h
  simpa [not_nonempty_iff.1 h] using T.sum_weight i

/-! ### Signs -/

/-- Exchanging the two types turns the sign around. -/
theorem pattern_swap (x : ∀ i, 𝒳 i) (i j : Fin 3) : T.pattern x j i = (T.pattern x i j).swap := by
  obtain ⟨r, hr⟩ := T.consistent x
  simp only [pattern, hr, cmp_swap]

/-- Two types tie independently of the order in which they are named. -/
theorem pattern_eq_comm {x : ∀ i, 𝒳 i} {i j : Fin 3} :
    T.pattern x j i = .eq ↔ T.pattern x i j = .eq := by
  rw [T.pattern_swap x i j]
  cases T.pattern x i j <;> simp

/-! ### Means -/

/-- The probabilities of the choices are positive. -/
theorem prob_pos (x : ∀ i, 𝒳 i) : 0 < T.prob x := prod_pos fun i _ => T.weight_pos i (x i)

/-- The mean of a constant. -/
theorem exp_const (c : ℝ) : T.exp (fun _ => c) = c := by
  rw [exp, ← sum_mul]
  simp only [prob]
  rw [← Fintype.prod_sum fun i a => T.weight i a]
  simp [T.sum_weight]

/-- Means are additive. -/
theorem exp_add (φ ψ : (∀ i, 𝒳 i) → ℝ) : T.exp (fun x => φ x + ψ x) = T.exp φ + T.exp ψ := by
  simp only [exp, mul_add, sum_add_distrib]

/-- Means commute with subtraction. -/
theorem exp_sub (φ ψ : (∀ i, 𝒳 i) → ℝ) : T.exp (fun x => φ x - ψ x) = T.exp φ - T.exp ψ := by
  simp only [exp, mul_sub, sum_sub_distrib]

/-- Constant factors may be taken out of a mean. -/
theorem exp_const_mul (c : ℝ) (φ : (∀ i, 𝒳 i) → ℝ) : T.exp (fun x => c * φ x) = c * T.exp φ := by
  simp only [exp, mul_sum, mul_left_comm]

/-- A nonnegative function with mean zero vanishes, because every symbol has positive
probability. -/
theorem eq_zero_of_exp_eq_zero {φ : (∀ i, 𝒳 i) → ℝ} (h0 : ∀ x, 0 ≤ φ x) (h : T.exp φ = 0)
    (x : ∀ i, 𝒳 i) : φ x = 0 := by
  have hx := (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (T.prob_pos y).le (h0 y)).1 h x
    (mem_univ x)
  exact (mul_eq_zero.1 hx).resolve_left (T.prob_pos x).ne'

/-! ### Means over one symbol -/

/-- The mean over the symbol of type `i` does not depend on the symbol of type `i`. -/
theorem cond_update (i : Fin 3) (φ : (∀ i, 𝒳 i) → ℝ) (x : ∀ i, 𝒳 i) (a : 𝒳 i) :
    T.cond i φ (update x i a) = T.cond i φ x := by
  simp only [cond, update_idem]

/-- A factor that does not depend on the symbol of type `i` may be taken out of the mean over
it. -/
theorem cond_mul_of_forall_update {i : Fin 3} {ψ : (∀ i, 𝒳 i) → ℝ}
    (hψ : ∀ x a, ψ (update x i a) = ψ x) (φ : (∀ i, 𝒳 i) → ℝ) (x : ∀ i, 𝒳 i) :
    T.cond i (fun x => φ x * ψ x) x = T.cond i φ x * ψ x := by
  simp only [cond, hψ, sum_mul, mul_assoc]

/-- Averaging over the symbol of type `i` first does not change the mean. -/
theorem exp_cond (i : Fin 3) (φ : (∀ i, 𝒳 i) → ℝ) : T.exp (T.cond i φ) = T.exp φ := by
  -- exchange the symbol of type `i` with the second choice
  have hσ : Involutive fun z : (∀ i, 𝒳 i) × 𝒳 i => (update z.1 i z.2, z.1 i) := fun z => by simp
  have hw (x : ∀ i, 𝒳 i) (a : 𝒳 i) :
      T.prob (update x i a) * T.weight i (x i) = T.prob x * T.weight i a := by
    simp only [prob, ← mul_prod_erase univ _ (mem_univ i), update_self]
    rw [prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]]
    ring
  calc T.exp (T.cond i φ)
      = ∑ z : (∀ i, 𝒳 i) × 𝒳 i, T.prob z.1 * T.weight i z.2 * φ (update z.1 i z.2) := by
        simp only [exp, cond, mul_sum, Fintype.sum_prod_type, mul_assoc]
    _ = ∑ z : (∀ i, 𝒳 i) × 𝒳 i, T.prob z.1 * T.weight i z.2 * φ z.1 := by
        refine Fintype.sum_equiv hσ.toPerm _ _ fun z => ?_
        simp only [Involutive.coe_toPerm, hw]
    _ = T.exp φ := by
        simp only [Fintype.sum_prod_type, exp, ← sum_mul, ← mul_sum, T.sum_weight, mul_one]

/-- The mean of a product of two means over the symbol of type `i`, with two independent
choices. -/
theorem exp_cond_mul_cond (i : Fin 3) (φ ψ : (∀ i, 𝒳 i) → ℝ) :
    T.exp (fun x => T.cond i φ x * T.cond i ψ x) =
      ∑ x, ∑ x', T.prob x * T.weight i x' * (φ x * ψ (update x i x')) := by
  rw [funext fun x => (T.cond_mul_of_forall_update (T.cond_update i ψ) φ x).symm, exp_cond]
  simp only [exp, cond, mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => by ring

/-- The means over one symbol of functions of the signs against two different types are
independent. -/
theorem exp_cond_mul_cond_of_sign {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (u v : Ordering → ℝ) :
    T.exp (fun x => T.cond i (fun x => u (T.pattern x i j)) x *
        T.cond i (fun x => v (T.pattern x i k)) x) =
      T.exp (fun x => u (T.pattern x i j)) * T.exp (fun x => v (T.pattern x i k)) := by
  set F := T.cond i fun x => u (T.pattern x i j)
  set G := T.cond i fun x => v (T.pattern x i k)
  -- `F` depends only on the symbol of type `j`, and `G` only on the symbol of type `k`
  have hF (x : ∀ i, 𝒳 i) : T.cond j F x = ∑ b, T.weight j b * ∑ a, T.weight i a *
      u (T.sign i j a b) := by
    simp [F, cond, pattern, update_of_ne hij.symm]
  have hG (x : ∀ i, 𝒳 i) (b : 𝒳 j) : G (update x j b) = G x := by
    simp [G, cond, pattern, update_of_ne hik.symm, update_of_ne hjk.symm]
  have h₁ : T.exp F = ∑ b, T.weight j b * ∑ a, T.weight i a * u (T.sign i j a b) := by
    rw [← T.exp_cond j, funext hF, exp_const]
  have h₂ : T.exp (fun x => F x * G x) = T.exp F * T.exp G := by
    rw [← T.exp_cond j, funext (T.cond_mul_of_forall_update hG F), h₁]
    simp only [hF, exp_const_mul]
  rw [h₂, exp_cond, exp_cond]

/-! ### Functions of the pattern -/

/-- The mean of a function of the pattern. -/
theorem exp_comp_pattern (φ : Pattern → ℝ) :
    T.exp (fun x => φ (T.pattern x)) = ∑ s, T.patternProb s * φ s := by
  simp only [patternProb, sum_mul, exp]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp

/-- The mean of a function of the two patterns for two choices of type `i`. -/
theorem exp_cond_mul_cond_comp_pattern (i : Fin 3) (φ ψ : Pattern → ℝ) :
    T.exp (fun x => T.cond i (fun x => φ (T.pattern x)) x *
        T.cond i (fun x => ψ (T.pattern x)) x) =
      ∑ s, ∑ s', T.twoChoiceProb i s s' * (φ s * ψ s') := by
  have h (x : ∀ i, 𝒳 i) (a : 𝒳 i) : T.prob x * T.weight i a *
      (φ (T.pattern x) * ψ (T.pattern (update x i a))) = ∑ s, ∑ s',
      (if T.pattern x = s ∧ T.pattern (update x i a) = s' then T.prob x * T.weight i a else 0) *
        (φ s * ψ s') := by
    simp [ite_and]
  rw [exp_cond_mul_cond]
  simp only [h, twoChoiceProb, sum_mul]
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  exact sum_congr rfl fun s _ => by rw [sum_congr rfl fun x _ => sum_comm, sum_comm]

end ComparisonTable

end PosetLaws.ManyBits
