/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Sahi.Orders.Functional
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Sahi's functionals of all orders: a constant function, and a chain of events

* `Eₙ(f₁, …, fₙ₋₁, 1) = (n - 2) Eₙ₋₁(f₁, …, fₙ₋₁)` (`sahi_snoc_one`), and `Eₙ(1, …, 1) = 0` for
  `n ≥ 2` (`sahi_one`).
* If `A₁ ⊆ A₂ ⊆ … ⊆ Aₙ` are events with probabilities `a₁ ≤ a₂ ≤ … ≤ aₙ`, then
  `Eₙ(A₁, …, Aₙ) = a₁ (1 - a₂) (2 - a₃) ⋯ (n - 1 - aₙ) ≥ 0` (`sahiSum_measureReal_of_monotone`,
  `sahiSum_measureReal_nonneg_of_monotone`).

Both follow from the rule for the insertion of one element, `sahiSum_insert_of_forall`.

The mathematics is in *Monotone Functions of Independent Bits*, the chapter on more than three
increasing functions.
-/

@[expose] public section

namespace PosetLaws.Sahi

open Finset PosetLaws.Laws

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- If `m (B ∪ {x}) = m B` whenever `x` is larger than all elements of the nonempty set `B`, then
the functional is a product: `-∏ x ∈ S, (r(x) - m {x})`, where `r(x)` is the number of elements of
`S` before `x`. -/
theorem sahiSum_eq_neg_prod {ι : Type*} [LinearOrder ι] {m : Finset ι → R}
    (h : ∀ (B : Finset ι) (x : ι), B.Nonempty → (∀ y ∈ B, y < x) → m (insert x B) = m B)
    (S : Finset ι) : sahiSum m S = -∏ x ∈ S, ((#{y ∈ S | y < x} : R) - m {x}) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert x S hx ih =>
    have hxS : x ∉ S := fun h => (hx x h).false
    have hlt : ∀ y ∈ S, {z ∈ insert x S | z < y} = {z ∈ S | z < y} := fun y hy => by
      rw [filter_insert, ite_eq_right (hx y hy).not_gt]
    have hltx : {z ∈ insert x S | z < x} = S := by
      rw [filter_insert, ite_eq_right (lt_irrefl x), filter_true_of_mem hx]
    have hprod : ∏ y ∈ S, ((#{z ∈ insert x S | z < y} : R) - m {y}) =
        ∏ y ∈ S, ((#{z ∈ S | z < y} : R) - m {y}) :=
      prod_congr rfl fun y hy => by rw [hlt y hy]
    rw [sahiSum_insert_of_forall hxS fun B hB hB' => h B x hB' fun y hy => hx y (hB hy), ih,
      prod_insert hxS, hltx, hprod, mul_neg]

/-- If all numbers `m B` are equal to `c`, then the functional is
`c (1 - c) (2 - c) ⋯ (n - 1 - c)`, here with the first factor `0 - c` and a sign. -/
theorem sahiSum_const (c : R) (S : Finset ι) :
    sahiSum (fun _ => c) S = -∏ k ∈ range #S, ((k : R) - c) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [sahiSum_insert_of_forall hx fun _ _ _ => rfl, ih, card_insert_of_notMem hx,
      prod_range_succ]
    ring

/-- If all numbers `m B` are one, then the functional vanishes for at least two indices. -/
theorem sahiSum_one {S : Finset ι} (hS : 1 < #S) : sahiSum (fun _ : Finset ι => (1 : R)) S = 0 := by
  rw [sahiSum_const, prod_eq_zero (mem_range.2 hS) (by simp), neg_zero]

/-- If all numbers `m B` are one, then the functional is nonnegative: it is one for one index, and
zero for more. -/
theorem sahiSum_one_nonneg {S : Finset ι} (hS : S.Nonempty) :
    0 ≤ sahiSum (fun _ : Finset ι => (1 : ℝ)) S := by
  obtain h | h := (one_le_card.2 hS).eq_or_lt
  · obtain ⟨i, rfl⟩ := card_eq_one.1 h.symm
    rw [sahiSum_singleton]
    exact zero_le_one
  · exact (sahiSum_one h).ge

section Functions

variable {Ω : Type*} [Fintype Ω]

/-- **A constant function**: `Eₙ₊₁(f₁, …, fₙ, 1) = (n - 1) Eₙ(f₁, …, fₙ)`. -/
theorem sahi_snoc_one {μ : Ω → ℝ} (h1 : ∑ x, μ x = 1) {n : ℕ} (f : Fin n → Ω → ℝ) :
    sahi μ (Fin.snoc f 1 : Fin (n + 1) → Ω → ℝ) = (n - 1) * sahi μ f := by
  have hl : Fin.last n ∉ (univ : Finset (Fin n)).map Fin.castSuccEmb := by simp
  rw [sahi_def, Fin.univ_castSuccEmb, cons_eq_insert, sahiSum_insert_of_forall hl, sahiSum_map]
  · simp [mean_one h1, sahi_def, prod_map]
  · intro B hB _
    rw [prod_insert fun h => hl (hB h), Fin.snoc_last, one_mul]

/-- `Eₙ(1, …, 1) = 0` for `n ≥ 2`. -/
theorem sahi_one [Fintype ι] [Nontrivial ι] {μ : Ω → ℝ} (h1 : ∑ x, μ x = 1) :
    sahi μ (1 : ι → Ω → ℝ) = 0 := by
  simp only [sahi_def, Pi.one_apply, prod_const_one, mean_one h1]
  exact sahiSum_one (by simpa using Fintype.one_lt_card)

end Functions

section Chain

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {A : Fin (n + 1) → Set Ω}

/-- **A chain of events** `A₀ ⊆ A₁ ⊆ … ⊆ Aₙ`: Sahi's functional of order `n + 1` is
`P(A₀) (1 - P(A₁)) (2 - P(A₂)) ⋯ (n - P(Aₙ))`. -/
theorem sahiSum_measureReal_of_monotone (hA : Monotone A) :
    sahiSum (fun B => P.real (⋂ j ∈ B, A j)) univ =
      P.real (A 0) * ∏ i : Fin n, ((i : ℝ) + 1 - P.real (A i.succ)) := by
  rw [sahiSum_eq_neg_prod, Fin.prod_univ_succ]
  · simp only [Finset.filter_gt_eq_Iio, Fin.card_Iio, Fin.val_zero, Fin.val_succ,
      set_biInter_singleton]
    push_cast
    ring
  · intro B x ⟨y, hy⟩ hB
    refine congrArg _ ?_
    rw [set_biInter_insert]
    exact Set.inter_eq_right.2 ((Set.biInter_subset_of_mem hy).trans (hA (hB y hy).le))

/-- For a chain of events Sahi's functionals are nonnegative. -/
theorem sahiSum_measureReal_nonneg_of_monotone [IsProbabilityMeasure P] (hA : Monotone A) :
    0 ≤ sahiSum (fun B => P.real (⋂ j ∈ B, A j)) univ := by
  rw [sahiSum_measureReal_of_monotone hA]
  refine mul_nonneg measureReal_nonneg (prod_nonneg fun i _ => ?_)
  have : P.real (A i.succ) ≤ 1 := measureReal_le_one
  linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

end Chain

end PosetLaws.Sahi
