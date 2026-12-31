/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Ring

/-!
# Weak orders of three names

Independent uniform names from a set of `n` names are compared. Every probability is a polynomial in
`s = 1 / n`; the formulas are used for every real `s`.

* `rankSign i j` is the comparison sign of two names or ranks: `0` for `<`, `1` for `=`, `2` for
  `>`. The three signs have the probabilities `pairWeight s`.
* A weak order of three names is given by its ranks, a function `Fin 3 → Fin 3` whose values form an
  initial segment (`IsRanking`). Its probability `orderWeight₃ s o` depends only on the number of
  ranks (`orderWeight₃_of_card_one`, `_two`, `_three`). The weights of the `13` weak orders add up
  to one (`sum_orderWeight₃`). A weak order is determined by its three comparison signs
  (`IsRanking.ext`), and only the order of three equal names has two ties (`sum_orderWeight₃_tie`).
* `nameBelow s` is the probability that one name is below two others.
* `doubleReports` lists the ten reports that two draws of a name against two opponents can give and
  one draw cannot; `doubleWeight s` is the sum of their probabilities.
-/

@[expose] public section

open Finset

namespace PosetLaws.Tools

/-! ### Comparison signs -/

section Sign

variable {k : ℕ} {i j : Fin k}

/-- The comparison sign of two names or ranks: `0` for `<`, `1` for `=`, `2` for `>`. -/
def rankSign (i j : Fin k) : Fin 3 :=
  if i < j then 0 else if i = j then 1 else 2

/-- The reversed sign: `<` and `>` are exchanged. -/
def revSign (a : Fin 3) : Fin 3 :=
  ![2, 1, 0] a

/-- The sign of two equal names is `=`. -/
@[simp]
theorem rankSign_self (i : Fin k) : rankSign i i = 1 := by
  simp [rankSign]

/-- The sign does not change if the names are regarded as elements of a larger set. -/
@[simp]
theorem rankSign_castLE {m : ℕ} (h : k ≤ m) (i j : Fin k) :
    rankSign (Fin.castLE h i) (Fin.castLE h j) = rankSign i j := by
  simp only [rankSign, Fin.castLE_lt_castLE_iff, Fin.castLE_inj]

/-- The sign `=` means that the names are equal. -/
theorem rankSign_eq_one_iff : rankSign i j = 1 ↔ i = j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [rankSign, h, h.ne]
  · simp
  · simp [rankSign, h.not_gt, h.ne']

/-- Exchanging two names reverses their sign. -/
theorem rankSign_comm (i j : Fin k) : rankSign j i = revSign (rankSign i j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [rankSign, revSign, h, h.ne', h.not_gt]
  · simp [revSign]
  · simp [rankSign, revSign, h, h.ne', h.not_gt]

/-- The reversed signs of two names in both orders. -/
theorem rankSign_eq_revSign_iff {a : Fin 3} : rankSign j i = revSign a ↔ rankSign i j = a := by
  have h : Function.Injective revSign := by decide
  rw [rankSign_comm i j, h.eq_iff]

end Sign

/-- The probability of the sign `a` for two independent uniform names among `1 / s` names. -/
noncomputable def pairWeight (s : ℝ) (a : Fin 3) : ℝ :=
  ![(1 - s) / 2, s, (1 - s) / 2] a

/-- The weights of the three comparison signs add up to one. -/
theorem sum_pairWeight (s : ℝ) : ∑ a, pairWeight s a = 1 := by
  simp only [Fin.sum_univ_three, pairWeight, Matrix.cons_val]
  ring

/-- The weights of the comparison signs are bounded. -/
theorem abs_pairWeight_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (a : Fin 3) :
    |pairWeight s a| ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := hs
  rw [abs_le]
  fin_cases a <;> simp only [pairWeight, Fin.reduceFinMk, Matrix.cons_val] <;>
    constructor <;> linarith

/-! ### Weak orders -/

/-- The ranks of a weak order of three names form an initial segment of `Fin 3`. -/
def IsRanking (o : Fin 3 → Fin 3) : Prop :=
  ∀ l : Fin 3, (∃ i, o i = l) ∨ ∀ i, o i < l

instance (o : Fin 3 → Fin 3) : Decidable (IsRanking o) := by
  unfold IsRanking; infer_instance

/-- The probability of the weak order `o` for three independent uniform names among `1 / s` names:
`s ^ (3 - r) ∏ l < r, (1 - l s) / r!` for `r` distinct ranks. -/
noncomputable def orderWeight₃ (s : ℝ) (o : Fin 3 → Fin 3) : ℝ :=
  s ^ (3 - (univ.image o).card) * (∏ l ∈ range (univ.image o).card, (1 - l * s)) /
    (univ.image o).card.factorial

/-- There are `13` weak orders of three names. -/
theorem card_isRanking : (univ.filter IsRanking).card = 13 := by
  decide

section Weights

variable {s : ℝ} {o : Fin 3 → Fin 3}

/-- A weak order with one rank has weight `s ^ 2`. -/
theorem orderWeight₃_of_card_one (h : (univ.image o).card = 1) : orderWeight₃ s o = s ^ 2 := by
  simp [orderWeight₃, h]

/-- A weak order with two ranks has weight `s * (1 - s) / 2`. -/
theorem orderWeight₃_of_card_two (h : (univ.image o).card = 2) :
    orderWeight₃ s o = s * (1 - s) / 2 := by
  simp [orderWeight₃, h, prod_range_succ]

/-- A weak order with three ranks has weight `(1 - s) * (1 - 2 * s) / 6`. -/
theorem orderWeight₃_of_card_three (h : (univ.image o).card = 3) :
    orderWeight₃ s o = (1 - s) * (1 - 2 * s) / 6 := by
  simp [orderWeight₃, h, prod_range_succ, Nat.factorial]

/-- Every function `Fin 3 → Fin 3` has one, two or three values. -/
private theorem card_image_mem : ∀ o : Fin 3 → Fin 3,
    (univ.image o).card = 1 ∨ (univ.image o).card = 2 ∨ (univ.image o).card = 3 := by
  decide

/-- The weights of the weak orders are bounded; for `s > 1 / 2` some are negative. -/
theorem abs_orderWeight₃_le (hs : s ∈ Set.Icc (0 : ℝ) 1) (o : Fin 3 → Fin 3) :
    |orderWeight₃ s o| ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := hs
  have h₂ := mul_nonneg h₀ (sub_nonneg.2 h₁)
  rcases card_image_mem o with h | h | h
  · rw [orderWeight₃_of_card_one h, abs_of_nonneg (sq_nonneg s)]
    linarith
  · rw [orderWeight₃_of_card_two h, abs_of_nonneg (by linarith)]
    linarith [sq_nonneg s]
  · rw [orderWeight₃_of_card_three h, abs_le]
    constructor <;> linarith [sq_nonneg s]

end Weights

/-- The weights of the weak orders add up to one, identically in `s`. -/
theorem sum_orderWeight₃ (s : ℝ) : ∑ o ∈ univ.filter IsRanking, orderWeight₃ s o = 1 := by
  have h₁ : ((univ.filter IsRanking).filter fun o => (univ.image o).card = 1).card = 1 := by decide
  have h₂ : ((univ.filter IsRanking).filter fun o => (univ.image o).card = 2).card = 6 := by decide
  have h₃ : ((univ.filter IsRanking).filter fun o => (univ.image o).card = 3).card = 6 := by decide
  rw [← sum_fiberwise_of_maps_to (t := {1, 2, 3}) (g := fun o => (univ.image o).card)
    fun o _ => by simpa using card_image_mem o, sum_insert (by decide), sum_insert (by decide),
    sum_singleton,
    sum_congr rfl fun o ho => orderWeight₃_of_card_one (mem_filter.1 ho).2,
    sum_congr rfl fun o ho => orderWeight₃_of_card_two (mem_filter.1 ho).2,
    sum_congr rfl fun o ho => orderWeight₃_of_card_three (mem_filter.1 ho).2]
  simp only [sum_const, nsmul_eq_mul, h₁, h₂, h₃]
  push_cast
  ring

/-- A sum over the weak orders with two given signs. -/
theorem sum_filter_rankSign (s : ℝ) (P P' : (Fin 3 → Fin 3) → Prop) [DecidablePred P]
    [DecidablePred P'] : ∑ o ∈ univ.filter (fun o => IsRanking o ∧ P o ∧ P' o), orderWeight₃ s o =
      ∑ o ∈ univ.filter IsRanking,
        (if P o then 1 else 0) * (if P' o then 1 else 0) * orderWeight₃ s o := by
  rw [← filter_filter, sum_filter]
  exact sum_congr rfl fun o _ => by by_cases h : P o <;> by_cases h' : P' o <;> simp [h, h']

/-- Three equal names have the weight `s ^ 2`, and this is the only weak order with two ties. -/
theorem sum_orderWeight₃_tie (s : ℝ) : ∑ o ∈ univ.filter IsRanking,
    (if rankSign (o 0) (o 1) = 1 then 1 else 0) * (if rankSign (o 1) (o 2) = 1 then 1 else 0) *
      orderWeight₃ s o = s ^ 2 := by
  rw [← sum_filter_rankSign, show univ.filter (fun o : Fin 3 → Fin 3 => IsRanking o ∧
    rankSign (o 0) (o 1) = 1 ∧ rankSign (o 1) (o 2) = 1) = {fun _ => 0} by decide, sum_singleton,
    orderWeight₃_of_card_one (by decide)]

/-- A weak order is determined by its three comparison signs. -/
theorem IsRanking.ext : ∀ {o o' : Fin 3 → Fin 3}, IsRanking o → IsRanking o' →
    rankSign (o 0) (o 1) = rankSign (o' 0) (o' 1) → rankSign (o 0) (o 2) = rankSign (o' 0) (o' 2) →
      rankSign (o 1) (o 2) = rankSign (o' 1) (o' 2) → o = o' := by
  decide

/-! ### One name below two others, and contradictory reports -/

/-- The probability that one name is below two others that are drawn independently. -/
noncomputable def nameBelow (s : ℝ) : ℝ :=
  (1 - s) * (1 - 2 * s) / 3 + s * (1 - s) / 2

/-- The ten double reports on a name that is drawn twice against two opponents: `(a, u, v)` stands
for the sign `a` of the first opponent against the second, the sign `u` of the first draw against
the first opponent and the sign `v` of the second draw against the second. One draw never gives such
a report. The reports `(0, 0, 2)` and `(2, 2, 0)` are listed twice, once for each strict sign. -/
def doubleReports : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0, 0, 1), (0, 0, 2), (0, 1, 2), (0, 0, 2), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 2, 0),
    (1, 0, 2), (1, 2, 0)]

/-- The sum of the probabilities of the ten double reports, for two opponents with uniform names and
two independent uniform draws. -/
noncomputable def doubleWeight (s : ℝ) : ℝ :=
  (1 - s) * (1 + 3 * s) * (1 - 2 * s) / 6

/-- The weight of the double reports is bounded; it is negative for `1 / 2 < s < 1`. -/
theorem abs_doubleWeight_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : |doubleWeight s| ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := hs
  have h₂ : (1 - s) * (1 + 3 * s) ∈ Set.Icc (0 : ℝ) 4 :=
    ⟨mul_nonneg (by linarith) (by linarith), by linarith [mul_nonneg h₀ h₀, sq_nonneg (s - 1 / 3)]⟩
  rw [doubleWeight, abs_div, abs_mul, abs_of_nonneg h₂.1, abs_of_pos (by norm_num : (0 : ℝ) < 6),
    div_le_one (by norm_num)]
  have h₃ : |1 - 2 * s| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith [mul_le_of_le_one_right h₂.1 h₃, h₂.2]

/-- The weight of the double reports is nonnegative for `0 ≤ s ≤ 1 / 2`. -/
theorem doubleWeight_nonneg {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) : 0 ≤ doubleWeight s :=
  div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by norm_num)

end PosetLaws.Tools
