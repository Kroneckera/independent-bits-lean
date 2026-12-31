/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Combinatorics.WeakOrders
public import PosetLaws.Undecidability.Statements

/-!
# The twelve-bit comparison law `w₁₂(s, t)`: definitions

Outline: GUIDE.md §6.7.

Three types `i = 0, 1, 2` get independent counts `cᵢ ∈ {0,1,2,3}` with weights
`1, t, b t², t³`, `b = (1 - s)/2`, normalized by `D₀ = 1 + t + b t² + t³`. A type with count
one or two has that many slots (the two slots of a type in strictly increasing order); a weak
order of the slots with `k` distinct ranks has weight `s^(d-k) ∏_{l<k} (1 - l s) / (bᵉ k!)`,
`d` the number of slots and `e` the number of types with two slots. The law `w₁₂(s, t)`
reports the three presence bits `cᵢ ≥ 1` and, for each pair of types and each sign `<, =, >`,
whether the sign occurs between a slot of one and a slot of the other (empty if a count is
zero, full if a count is three). `combCoeff y a j` is the coefficient of `sᵃ tʲ` in
`720 D₀³ w₁₂(s, t)(y)`.

Basic facts: at most six slots and at most as many ranks as slots; the count weights are
nonnegative, sum to `D₀`, and their product is `t^(∑ cᵢ) bᵉ`; the order weights are
nonnegative for `0 ≤ s < 1/6`; in a valid ranking the slots of a doubleton are ordered.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset PosetLaws.Tools Polynomial

/-- Counts of the three types, `0, …, 3`. -/
abbrev Counts : Type := Fin 3 → Fin 4

/-- A ranking of the (at most six) slots: slot `m` of type `i` has rank `r i m`. -/
abbrev Ranking : Type := Fin 3 → Fin 2 → Fin 6

/-- Slot `m` of type `i` is present: a type with count one or two has that many slots. -/
def slotPresent (c : Counts) (i : Fin 3) (m : Fin 2) : Bool :=
  decide ((m : ℕ) < c i ∧ (c i : ℕ) ≤ 2)

/-- The number of slots. -/
def slotCount (c : Counts) : ℕ :=
  (univ.filter fun im : Fin 3 × Fin 2 => slotPresent c im.1 im.2 = true).card

/-- The set of ranks used by the present slots. -/
def rankSet (c : Counts) (r : Ranking) : Finset (Fin 6) :=
  (univ.filter fun im : Fin 3 × Fin 2 => slotPresent c im.1 im.2 = true).image
    fun im => r im.1 im.2

/-- The number of distinct ranks. -/
def rankCount (c : Counts) (r : Ranking) : ℕ := (rankSet c r).card

/-- The number of types with two slots. -/
def doubleCount (c : Counts) : ℕ := (univ.filter fun i : Fin 3 => (c i : ℕ) = 2).card

/-- A normalized ranking: absent slots have rank `0`, the ranks used are `0, …, k - 1`, and the
two slots of a doubleton are strictly increasing. Each weak order of the slots allowed by the
counts has exactly one normalized ranking. -/
def validRanking (c : Counts) (r : Ranking) : Bool :=
  decide ((∀ i m, slotPresent c i m = false → r i m = 0) ∧
    (∀ l : Fin 6, l ∈ rankSet c r ↔ (l : ℕ) < rankCount c r) ∧
    (∀ i, (c i : ℕ) = 2 → r i 0 < r i 1))

/-- The pairs of types `(0,1), (0,2), (1,2)`. -/
def typePair : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

/-- Whether the sign `a` occurs between the two types of the pair `π`, with the precedence for
counts zero (empty report) and three (full report). -/
def signReport (c : Counts) (r : Ranking) (π a : Fin 3) : Bool :=
  if (c (typePair π).1 : ℕ) = 0 ∨ (c (typePair π).2 : ℕ) = 0 then false
  else if (c (typePair π).1 : ℕ) = 3 ∨ (c (typePair π).2 : ℕ) = 3 then true
  else decide (∃ m m', slotPresent c (typePair π).1 m = true ∧
    slotPresent c (typePair π).2 m' = true ∧
      rankSign (r (typePair π).1 m) (r (typePair π).2 m') = a)

/-- The payload position of the presence bit of type `i`. -/
def presBit (i : Fin 3) : Fin 12 := ⟨i, by omega⟩

/-- The payload position of the sign bit `a` of the pair `π`. -/
def signBit (π a : Fin 3) : Fin 12 := ⟨3 + 3 * π + a, by omega⟩

/-- The twelve reported bits: positions `0, 1, 2` are the presence bits, position `3 + 3π + a`
the sign bit `a` of the pair `π`. -/
def combReport (c : Counts) (r : Ranking) : Cube 12 := fun j =>
  if h : (j : ℕ) < 3 then decide (0 < (c ⟨j, h⟩ : ℕ))
  else signReport c r ⟨((j : ℕ) - 3) / 3, by omega⟩ ⟨((j : ℕ) - 3) % 3, by omega⟩

/-- Count weights `1, t, b t², t³`, `b = (1 - s)/2`. -/
noncomputable def countWeight (s t : ℝ) (k : Fin 4) : ℝ := ![1, t, (1 - s) / 2 * t ^ 2, t ^ 3] k

/-- The normalizer `D₀ = 1 + t + b t² + t³`. -/
noncomputable def countNorm (s t : ℝ) : ℝ := 1 + t + (1 - s) / 2 * t ^ 2 + t ^ 3

/-- The weight of a normalized ranking: `s^(d-k) ∏_{l<k} (1 - l s) / (bᵉ k!)`. -/
noncomputable def orderWeight (s : ℝ) (c : Counts) (r : Ranking) : ℝ :=
  s ^ (slotCount c - rankCount c r) * (∏ l ∈ range (rankCount c r), (1 - l * s)) /
    (((1 - s) / 2) ^ doubleCount c * (rankCount c r).factorial)

/-- **The comparison law** `w₁₂(s, t)` on `B 12`. -/
noncomputable def w12 (s t : ℝ) (y : Cube 12) : ℝ :=
  ∑ c : Counts, ∑ r : Ranking,
    if validRanking c r = true ∧ combReport c r = y then
      (∏ i, countWeight s t (c i)) / countNorm s t ^ 3 * orderWeight s c r
    else 0

/-- `∏_{l<k} (1 - l X)`. -/
noncomputable def fallPoly (k : ℕ) : ℤ[X] := ∏ l ∈ range k, (1 - (l : ℤ[X]) * X)

/-- The coefficient of `Xⁱ` in `fallPoly k` (`coeff_fallPoly`), by the recursion of the product. -/
def fallCoeff : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => fallCoeff k 0
  | k + 1, i + 1 => fallCoeff k (i + 1) - k * fallCoeff k i

/-- The coefficient of `sᵃ tʲ` in `720 D₀³ w₁₂(s, t)(y)`. -/
def combCoeff (y : Cube 12) (a j : ℕ) : ℤ :=
  ∑ c : Counts, ∑ r : Ranking,
    if validRanking c r = true ∧ combReport c r = y ∧ (∑ i, (c i : ℕ)) = j ∧
        slotCount c - rankCount c r ≤ a then
      ((720 / (rankCount c r).factorial : ℕ) : ℤ) *
        fallCoeff (rankCount c r) (a - (slotCount c - rankCount c r))
    else 0

/-- The total absolute size `∑_y ∑_{a<6} ∑_{j<10} |c(y, a, j)|` of the atom coefficients. -/
noncomputable def combCoeffMass : ℝ :=
  ∑ y : Cube 12, ∑ a ∈ range 6, ∑ j ∈ range 10, |(combCoeff y a j : ℝ)|

/-- `combCoeffMass` is nonnegative. -/
theorem combCoeffMass_nonneg : 0 ≤ combCoeffMass :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

/-! ### Slots and ranks -/

/-- The number of slots of a type with count `k`: `k` for `k ≤ 2`, none for `k = 3`. -/
def slotNum (k : Fin 4) : ℕ := if (k : ℕ) ≤ 2 then k else 0

theorem slotNum_le_two (k : Fin 4) : slotNum k ≤ 2 := by
  unfold slotNum; split_ifs <;> omega

theorem slotNum_eq_of_le {k : Fin 4} (hk : (k : ℕ) ≤ 2) : slotNum k = (k : ℕ) :=
  ite_eq_left hk

theorem slotPresent_eq_true_iff (c : Counts) (i : Fin 3) (m : Fin 2) :
    slotPresent c i m = true ↔ (m : ℕ) < slotNum (c i) := by
  unfold slotPresent slotNum
  split_ifs with h <;> simp only [decide_eq_true_eq] <;> omega

theorem slotCount_eq_sum (c : Counts) : slotCount c = ∑ i, slotNum (c i) := by
  rw [slotCount, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [slotPresent_eq_true_iff]
  have h := slotNum_le_two (c i)
  generalize slotNum (c i) = k at h ⊢
  interval_cases k <;> rw [Fin.sum_univ_two] <;> simp

theorem slotCount_le_six (c : Counts) : slotCount c ≤ 6 :=
  (card_le_univ _).trans (by simp)

theorem rankCount_le_slotCount (c : Counts) (r : Ranking) : rankCount c r ≤ slotCount c :=
  card_image_le

theorem rankCount_eq_zero_iff (c : Counts) (r : Ranking) :
    rankCount c r = 0 ↔ slotCount c = 0 := by
  simp [rankCount, rankSet, slotCount, card_eq_zero, image_eq_empty]

theorem mem_rankSet_iff {c : Counts} {r : Ranking} {x : Fin 6} :
    x ∈ rankSet c r ↔ ∃ i m, slotPresent c i m = true ∧ r i m = x := by
  simp [rankSet]

theorem sum_counts_le (c : Counts) : ∑ i, (c i : ℕ) ≤ 9 := by
  simp only [Fin.sum_univ_three]
  omega

/-- In a valid ranking the two slots of a doubleton are strictly ordered. -/
theorem validRanking_slot_lt {c : Counts} {r : Ranking} (hr : validRanking c r = true)
    {i : Fin 3} (h1 : slotPresent c i 1 = true) : r i 0 < r i 1 :=
  (of_decide_eq_true hr).2.2 i (by simp [slotPresent] at h1; omega)

/-! ### The weights -/

theorem countWeight_nonneg {s t : ℝ} (hs : s ≤ 1) (ht : 0 ≤ t) (k : Fin 4) :
    0 ≤ countWeight s t k := by
  have hb : 0 ≤ (1 - s) / 2 := by linarith
  fin_cases k
  exacts [zero_le_one, ht, mul_nonneg hb (sq_nonneg t), pow_nonneg ht 3]

theorem sum_countWeight (s t : ℝ) : ∑ k, countWeight s t k = countNorm s t := by
  simp [Fin.sum_univ_four, countWeight, countNorm]

/-- The normalizer `D₀ = 1 + t + b t² + t³` is at least one. -/
theorem one_le_countNorm {s t : ℝ} (hs : s ≤ 1) (ht : 0 ≤ t) : 1 ≤ countNorm s t := by
  have := mul_nonneg (show 0 ≤ (1 - s) / 2 by linarith) (sq_nonneg t)
  unfold countNorm
  linarith [pow_nonneg ht 3]

/-- The normalizer `D₀` is positive. -/
theorem countNorm_pos {s t : ℝ} (hs : s ≤ 1) (ht : 0 ≤ t) : 0 < countNorm s t :=
  one_pos.trans_le (one_le_countNorm hs ht)

theorem sum_prod_countWeight (s t : ℝ) :
    ∑ c : Counts, ∏ i, countWeight s t (c i) = countNorm s t ^ 3 := by
  rw [← Fintype.prod_sum (fun _ k => countWeight s t k)]
  simp [sum_countWeight]

theorem prod_countWeight (s t : ℝ) (c : Counts) :
    ∏ i, countWeight s t (c i) = t ^ (∑ i, (c i : ℕ)) * ((1 - s) / 2) ^ doubleCount c := by
  have key : ∀ k : Fin 4, countWeight s t k =
      t ^ (k : ℕ) * ((1 - s) / 2) ^ (if (k : ℕ) = 2 then 1 else 0) := by
    intro k
    fin_cases k <;> simp [countWeight]
    ring
  rw [prod_congr rfl fun i _ => key (c i), prod_mul_distrib, prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum, doubleCount, card_filter]

theorem orderWeight_nonneg {s : ℝ} (hs : 0 ≤ s) (hs6 : s < 1 / 6) (c : Counts) (r : Ranking) :
    0 ≤ orderWeight s c r := by
  have hk6 : rankCount c r ≤ 6 := (rankCount_le_slotCount c r).trans (slotCount_le_six c)
  have hprod : 0 ≤ ∏ l ∈ range (rankCount c r), (1 - (l : ℝ) * s) := prod_nonneg fun l hl => by
    have hl5 : (l : ℝ) ≤ 5 := by exact_mod_cast (by rw [mem_range] at hl; omega : l ≤ 5)
    linarith [mul_le_mul_of_nonneg_right hl5 hs]
  exact div_nonneg (mul_nonneg (pow_nonneg hs _) hprod)
    (mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _))

end PosetLaws.Undecidability
