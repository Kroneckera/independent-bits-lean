/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.LinearCombination

/-!
# Codes by sums and sums of squares

Label the elements of a finite type `α` by values `r i` in a semiring `R` and code a finite set `A`
by its sum and sum of squares, `sumSqCode r A = (∑_{i ∈ A} r i, ∑_{i ∈ A} r i²)`.

Statements in words:
* two pairs with the same sum and the same sum of squares share an entry, in a commutative ring
  without zero divisors where `2 ≠ 0` (`eq_or_eq_of_add_eq_of_sq_add_sq_eq`): they are the roots of
  one quadratic;
* hence, with injective labels, two sets of the same size and the same code that differ in at most
  two elements are equal (`Finset.eq_of_sumSqCode_eq`);
* pigeonhole: if `|R|² M ≤ C(|α|, s)`, some code class of the `s`-subsets of `α` has at least `M`
  members (`Finset.exists_le_card_sumSqCode`). For `R = ℤ/p` this is `C(|α|, s) / p²`.

Used for the centers of the displays, GUIDE.md §6.8 and §11.3.
-/

@[expose] public section

/-- Two pairs with the same sum and the same sum of squares share an entry, in a commutative ring
without zero divisors where `2 ≠ 0`. -/
theorem eq_or_eq_of_add_eq_of_sq_add_sq_eq {R : Type*} [CommRing R] [NoZeroDivisors R]
    (h2 : (2 : R) ≠ 0) {a b c d : R} (hs : a + b = c + d) (hq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    a = c ∨ a = d := by
  have hp : 2 * (a * b - c * d) = 0 := by linear_combination (a + b + c + d) * hs - hq
  have hab : a * b = c * d := sub_eq_zero.1 ((mul_eq_zero.1 hp).resolve_left h2)
  have hf : (a - c) * (a - d) = 0 := by linear_combination a * hs - hab
  exact (mul_eq_zero.1 hf).imp sub_eq_zero.1 sub_eq_zero.1

namespace Finset

variable {α R : Type*}

/-- The code `(∑_{i ∈ A} r i, ∑_{i ∈ A} r i²)` of a finite set `A` under labels `r`. -/
def sumSqCode [Semiring R] (r : α → R) (A : Finset α) : R × R :=
  (∑ i ∈ A, r i, ∑ i ∈ A, r i ^ 2)

/-- The first coordinate of the code is the sum of the values. -/
@[simp]
theorem sumSqCode_fst [Semiring R] (r : α → R) (A : Finset α) :
    (sumSqCode r A).1 = ∑ i ∈ A, r i := rfl

/-- The second coordinate of the code is the sum of the squares of the values. -/
@[simp]
theorem sumSqCode_snd [Semiring R] (r : α → R) (A : Finset α) :
    (sumSqCode r A).2 = ∑ i ∈ A, r i ^ 2 := rfl

/-- **Sets with the same code.** In a commutative ring without zero divisors where `2 ≠ 0`, and
with injective labels, two sets of the same size and the same code that differ in at most two
elements are equal. -/
theorem eq_of_sumSqCode_eq [DecidableEq α] [CommRing R] [NoZeroDivisors R] (h2 : (2 : R) ≠ 0)
    {r : α → R} (hr : Function.Injective r) {A B : Finset α} (hcard : #A = #B)
    (hcode : sumSqCode r A = sumSqCode r B) (hd : #(A \ B) ≤ 2) : A = B := by
  by_contra hne
  have hc : #(B \ A) = #(A \ B) := (card_sdiff_comm hcard).symm
  have hs := sum_sdiff_eq_sum_sdiff_iff.2 (congrArg Prod.fst hcode)
  have hq := sum_sdiff_eq_sum_sdiff_iff.2 (congrArg Prod.snd hcode)
  have hr' : ∀ x ∈ A \ B, ∀ y ∈ B \ A, r x ≠ r y := fun x hx y hy h =>
    (mem_sdiff.1 hy).2 (hr h ▸ (mem_sdiff.1 hx).1)
  have h1 : 1 ≤ #(A \ B) :=
    card_pos.2 (sdiff_nonempty.2 fun h => hne (eq_of_subset_of_card_le h hcard.ge))
  rcases (by omega : #(A \ B) = 1 ∨ #(A \ B) = 2) with h | h
  · obtain ⟨x, hx⟩ := card_eq_one.1 h
    obtain ⟨y, hy⟩ := card_eq_one.1 (hc.trans h)
    rw [hx, hy, sum_singleton, sum_singleton] at hs
    exact hr' x (by simp [hx]) y (by simp [hy]) hs
  · obtain ⟨x₁, x₂, hx₁₂, hx⟩ := card_eq_two.1 h
    obtain ⟨y₁, y₂, hy₁₂, hy⟩ := card_eq_two.1 (hc.trans h)
    rw [hx, hy, sum_pair hx₁₂, sum_pair hy₁₂] at hs hq
    rcases eq_or_eq_of_add_eq_of_sq_add_sq_eq h2 hs hq with h | h
    · exact hr' x₁ (by simp [hx]) y₁ (by simp [hy]) h
    · exact hr' x₁ (by simp [hx]) y₂ (by simp [hy]) h

/-- **Pigeonhole for codes.** If `|R|² M ≤ C(|α|, s)`, some code class of the `s`-subsets of `α`
has at least `M` members. -/
theorem exists_le_card_sumSqCode [Fintype α] [Semiring R] [Fintype R] [DecidableEq R]
    (r : α → R) {s M : ℕ} (h : Fintype.card R ^ 2 * M ≤ (Fintype.card α).choose s) :
    ∃ κ : R × R, M ≤ #{A ∈ powersetCard s (univ : Finset α) | sumSqCode r A = κ} := by
  obtain ⟨κ, -, hκ⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (f := sumSqCode r)
    (s := powersetCard s univ) (t := univ) (n := M) (fun _ _ => mem_univ _) ⟨(0, 0), mem_univ _⟩
    (by rwa [card_univ, Fintype.card_prod, ← sq, card_powersetCard, card_univ])
  exact ⟨κ, hκ⟩

end Finset
