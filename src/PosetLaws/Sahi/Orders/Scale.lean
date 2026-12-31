/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Association
public import PosetLaws.Sahi.Orders.Insertion
public import PosetLaws.Sahi.ThreeColors
public import PosetLaws.Sahi.Tilt

/-!
# A scale of inequalities between Harris and Sahi

For `0 ≤ q ≤ 1` let `Eₙ^(q)(f₁, …, fₙ) = ∑ π, (-1)^(|π| - 1) ∏_{1 ≤ i < |π|} (1 - i q) ∏ B ∈ π, ∏_{1
≤ i < |B|} (i - q) E f_B`, the sum over the partitions `π` of the index set (`sahiPower q μ f`; for
a set function `m` in the place of `B ↦ E f_B`, `sahiPowerSum q m S`). For `q = 0` this is Sahi's
functional (`sahiPowerSum_zero`), for two functions it is `(1 - q) Cov(f₁, f₂)`
(`sahiPower_fin_two`), and for three functions
`(1 - q)² E₃ + q (1 - q) (E[f₁ f₂ f₃] - E f₁ E f₂ E f₃)` (`sahiPower_fin_three`).

* `sahiPower_snoc_one`: `Eₙ^(q)(f₁, …, fₙ₋₁, 1) = (n - 2) Eₙ₋₁^(q)(f₁, …, fₙ₋₁)` for every `q`.
* `sahiPowerSum_eq_sum_sub`: therefore `Eₙ^(q)` is a combination of the differences
  `E[f₁ ⋯ fₙ] - ∏ B ∈ π, E f_B`.
* `sahiPower_nonneg`: for `1/2 ≤ q ≤ 1` all coefficients of this combination are nonnegative. So
  `Eₙ^(q)(f₁, …, fₙ) ≥ 0` for nonnegative increasing functions on a finite poset with an associated
  law, in particular for independent bits (`sahiPower_bernWeight_nonneg`).
* `exists_sahiPower_indicator_neg_of_le`: if some `m ≥ 2` up-sets have a negative functional, then
  so do some `n` up-sets for every `n ≥ m`.
* `sahiPower_permutationLaw`: under the permutation law, which is associated, there are three
  increasing events with `E₃^(q) = -(1 - q) (1 - 2 q) / 24`. So the number `1/2` is best possible.

See `GUIDE.md` §13.
-/

@[expose] public section

namespace PosetLaws.Sahi

open Finset Finpartition Nat PosetLaws.Laws

variable {ι R : Type*} [DecidableEq ι]

section SetFunctions

variable [CommRing R] {q : R} {m m' : Finset ι → R} {S : Finset ι}

/-- The weight of no block is `-1`. -/
@[simp]
theorem countWeight_zero_right (q : R) : countWeight q 0 = -1 := by simp [countWeight]

/-- The weight of one block is `1`. -/
@[simp]
theorem countWeight_one (q : R) : countWeight q 1 = 1 := by simp [countWeight]

/-- The weight of two blocks is `-(1 - q)`. -/
@[simp]
theorem countWeight_two (q : R) : countWeight q 2 = -(1 - q) := by
  simp [countWeight, pow_succ]

/-- One more block multiplies the weight by `-(1 - k q)`. -/
theorem countWeight_succ (q : R) (k : ℕ) :
    countWeight q (k + 1) = -((1 - k * q) * countWeight q k) := by
  obtain rfl | hk := k.eq_zero_or_pos
  · simp
  · rw [countWeight, countWeight, prod_Ico_succ_top hk]
    ring

/-- A block with one element has the weight `1`. -/
@[simp]
theorem blockWeight_one (q : R) : blockWeight q 1 = 1 := by simp [blockWeight]

/-- One more element multiplies the weight of a block with `b` elements by `b - q`. -/
theorem blockWeight_succ (q : R) {b : ℕ} (hb : 0 < b) :
    blockWeight q (b + 1) = (b - q) * blockWeight q b := by
  rw [blockWeight, blockWeight, prod_Ico_succ_top hb, mul_comm]

/-- The falling product `q (q - 1) ⋯ (q - k + 1)` in terms of the weight of a block with `k`
elements. -/
theorem prod_range_sub_mul (q : R) {k : ℕ} (hk : 1 ≤ k) :
    (∏ i ∈ range k, (q - i)) * (-1) ^ k = -q * blockWeight q k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [prod_range_succ, blockWeight_succ q hk, _root_.pow_succ]
    linear_combination (k - q) * ih

/-- For `q = 0` a block with `b` elements has the weight `(b - 1)!`. -/
theorem blockWeight_zero (b : ℕ) : blockWeight (0 : R) b = (b - 1)! := by
  obtain rfl | hb := b.eq_zero_or_pos
  · simp [blockWeight]
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hb
    simp only [blockWeight, sub_zero, zero_add, Nat.add_sub_cancel]
    rw [← Nat.cast_prod, prod_Ico_id_eq_factorial]

/-- For `q = 0` the scale ends at Sahi's functional. -/
theorem sahiPowerSum_zero (m : Finset ι → R) (S : Finset ι) : sahiPowerSum 0 m S = sahiSum m S := by
  simp only [sahiPowerSum, sahiSum_eq_weightedSum, blockWeight_zero]
  exact weightedSum_congr_weight _ fun k _ _ => by simp [countWeight]

/-- Only the values at the nonempty subsets of `S` count. -/
theorem sahiPowerSum_congr (h : ∀ B ⊆ S, B.Nonempty → m B = m' B) :
    sahiPowerSum q m S = sahiPowerSum q m' S := by
  rw [sahiPowerSum, sahiPowerSum, weightedSum_congr fun B hB hB' => by rw [h B hB hB']]

/-- The functional of the image of `S` under an embedding `e`. -/
theorem sahiPowerSum_map {κ : Type*} [DecidableEq κ] (e : κ ↪ ι) (q : R) (m : Finset ι → R)
    (S : Finset κ) : sahiPowerSum q m (S.map e) = sahiPowerSum q (fun B => m (B.map e)) S := by
  simp only [sahiPowerSum, weightedSum_map, card_map]

/-- **Insertion of an element that changes nothing** multiplies the functional by `|S| - 1`, for
every `q`. -/
theorem sahiPowerSum_insert_of_forall {x : ι} (hx : x ∉ S) (h1 : m {x} = 1)
    (h : ∀ B ⊆ S, B.Nonempty → m (insert x B) = m B) :
    sahiPowerSum q m (insert x S) = (#S - 1) * sahiPowerSum q m S := by
  rw [sahiPowerSum, weightedSum_insert_of_forall hx _ (q := q), sahiPowerSum, mul_weightedSum]
  · refine weightedSum_congr_weight _ fun k _ _ => ?_
    rw [card_singleton, blockWeight_one, h1, countWeight_succ]
    ring
  · intro B hB hB'
    rw [h B hB hB', card_insert_of_notMem fun hxB => hx (hB hxB), blockWeight_succ q hB'.card_pos,
      mul_assoc]

/-- If all numbers `m B` are one, then the functional vanishes for at least two indices. -/
theorem sahiPowerSum_one (q : R) (hS : 1 < #S) : sahiPowerSum q (fun _ => 1) S = 0 := by
  have key : ∀ S : Finset ι, sahiPowerSum q (fun _ => 1) S = -∏ k ∈ range #S, ((k : R) - 1) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [sahiPowerSum]
    | insert x S hx ih =>
      rw [sahiPowerSum_insert_of_forall hx rfl fun _ _ _ => rfl, ih, card_insert_of_notMem hx,
        prod_range_succ]
      ring
  rw [key, prod_eq_zero (mem_range.2 hS) (by simp), neg_zero]

/-- **The functional as a combination of differences** `m S - ∏ B ∈ π, m B`. -/
theorem sahiPowerSum_eq_sum_sub (q : R) (m : Finset ι → R) (hS : 1 < #S) :
    sahiPowerSum q m S = ∑ π : Finpartition S, -countWeight q #π.parts *
      (∏ B ∈ π.parts, blockWeight q #B) * (m S - ∏ B ∈ π.parts, m B) := by
  have h0 := sahiPowerSum_one q hS
  rw [sahiPowerSum, weightedSum] at h0 ⊢
  rw [← sub_zero (∑ π : Finpartition S, _), ← mul_zero (m S), ← h0, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun π _ => ?_
  rw [prod_mul_distrib]
  simp only [mul_one]
  ring

end SetFunctions

/-! ### Nonnegativity from exponent one half on -/

section Real

variable {q : ℝ} {m : Finset ι → ℝ} {S : Finset ι}

/-- For `q ≤ 1` the weights of the blocks are nonnegative. -/
theorem blockWeight_nonneg (hq : q ≤ 1) (b : ℕ) : 0 ≤ blockWeight q b :=
  prod_nonneg fun i hi => sub_nonneg.2 (hq.trans (by exact_mod_cast (mem_Ico.1 hi).1))

/-- For `1/2 ≤ q ≤ 1` the weight of two or more blocks is nonpositive. -/
theorem countWeight_nonpos (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    countWeight q k ≤ 0 := by
  induction k, hk using Nat.le_induction with
  | base => rw [countWeight_two]; linarith
  | succ k hk ih =>
    rw [countWeight_succ, neg_nonpos]
    refine mul_nonneg_of_nonpos_of_nonpos ?_ ih
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith

/-- **From exponent one half on** the functional is nonnegative, if the number of the whole set is
at least the product of the numbers of the blocks, for every partition. -/
theorem sahiPowerSum_nonneg (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1) (hS : S.Nonempty) (h0 : 0 ≤ m S)
    (h : ∀ π : Finpartition S, ∏ B ∈ π.parts, m B ≤ m S) : 0 ≤ sahiPowerSum q m S := by
  obtain h1 | h1 := (one_le_card.2 hS).eq_or_lt
  · obtain ⟨i, rfl⟩ := card_eq_one.1 h1.symm
    simpa [sahiPowerSum, weightedSum_singleton] using h0
  rw [sahiPowerSum_eq_sum_sub q m h1]
  refine sum_nonneg fun π _ => ?_
  obtain h2 | h2 := (one_le_card.2 (π.parts_nonempty hS.ne_empty)).eq_or_lt
  · obtain ⟨B, hB⟩ := card_eq_one.1 h2.symm
    have : B = S := by simpa [hB] using π.sup_parts
    rw [hB, prod_singleton, prod_singleton, this, sub_self, mul_zero]
  · exact mul_nonneg (mul_nonneg (neg_nonneg.2 (countWeight_nonpos hq hq1 h2))
      (prod_nonneg fun B _ => blockWeight_nonneg hq1 _)) (sub_nonneg.2 (h π))

end Real

/-! ### Functions on a finite set -/

section Functions

variable {Ω : Type*} [Fintype Ω] [Fintype ι]

/-- `Eₙ^(0)` is Sahi's functional `Eₙ`. -/
theorem sahiPower_zero (μ : Ω → ℝ) (f : ι → Ω → ℝ) : sahiPower 0 μ f = sahi μ f :=
  sahiPowerSum_zero _ _

/-- `E₂^(q)(f, g) = (1 - q) Cov(f, g)`. -/
theorem sahiPower_fin_two (q : ℝ) (μ : Ω → ℝ) (f : Fin 2 → Ω → ℝ) :
    sahiPower q μ f = (1 - q) * cov μ (f 0) (f 1) := by
  rw [sahiPower, sahiPowerSum, show (univ : Finset (Fin 2)) = {0, 1} from rfl,
    weightedSum_pair (by decide)]
  simp [cov, blockWeight_succ]
  ring

/-- **The bridge for three functions**:
`E₃^(q) = (1 - q)² E₃ + q (1 - q) (E[f g h] - E f E g E h)`. -/
theorem sahiPower_fin_three (q : ℝ) (μ : Ω → ℝ) (f : Fin 3 → Ω → ℝ) :
    sahiPower q μ f = (1 - q) ^ 2 * sahiThree μ (f 0) (f 1) (f 2) + q * (1 - q) *
      (mean μ (f 0 * f 1 * f 2) - mean μ (f 0) * mean μ (f 1) * mean μ (f 2)) := by
  rw [sahiPower, sahiPowerSum, show (univ : Finset (Fin 3)) = {0, 1, 2} from rfl,
    weightedSum_triple (by decide) (by decide) (by decide), sahiThree]
  simp [prod_insert, blockWeight_succ, countWeight_succ, mul_assoc]
  ring

/-- **A constant function**: `Eₙ₊₁^(q)(f₁, …, fₙ, 1) = (n - 1) Eₙ^(q)(f₁, …, fₙ)`, for every `q`. -/
theorem sahiPower_snoc_one (q : ℝ) {μ : Ω → ℝ} (h1 : ∑ x, μ x = 1) {n : ℕ} (f : Fin n → Ω → ℝ) :
    sahiPower q μ (Fin.snoc f 1 : Fin (n + 1) → Ω → ℝ) = (n - 1) * sahiPower q μ f := by
  have hl : Fin.last n ∉ (univ : Finset (Fin n)).map Fin.castSuccEmb := by simp
  rw [sahiPower, Fin.univ_castSuccEmb, cons_eq_insert, sahiPowerSum_insert_of_forall hl,
    sahiPowerSum_map]
  · simp [sahiPower, prod_map]
  · simp [mean_one h1]
  · intro B hB _
    rw [prod_insert fun h => hl (hB h), Fin.snoc_last, one_mul]

end Functions

/-! ### More functions than necessary -/

/-- If `m ≥ 2` up-sets have a negative functional, then so do `n` up-sets for every `n ≥ m`: append
the whole space. -/
theorem exists_sahiPower_indicator_neg_of_le {V : Type*} [Fintype V] [LE V] {ν : V → ℝ}
    (h1 : ∑ v, ν v = 1) {q : ℝ} {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) {A : Fin m → Set V}
    (hA : ∀ i, IsUpperSet (A i)) (h : sahiPower q ν (fun i => (A i).indicator 1) < 0) :
    ∃ B : Fin n → Set V, (∀ i, IsUpperSet (B i)) ∧
      sahiPower q ν (fun i => (B i).indicator 1) < 0 := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨A, hA, h⟩
  | succ n hn ih =>
    obtain ⟨B, hB, hneg⟩ := ih
    refine ⟨Fin.snoc B Set.univ, Fin.lastCases (by simpa using isUpperSet_univ)
      fun j => by simpa using hB j, ?_⟩
    have e : (fun i => ((Fin.snoc B Set.univ : Fin (n + 1) → Set V) i).indicator 1) =
        (Fin.snoc (fun i => (B i).indicator 1) 1 : Fin (n + 1) → V → ℝ) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hm.trans hn
    rw [e, sahiPower_snoc_one q h1]
    exact mul_neg_of_pos_of_neg (by linarith) hneg

/-! ### Associated laws -/

section Associated

open BernoulliCube

variable {V : Type*} [Fintype V] [DecidableEq V] [Preorder V] {ν : V → ℝ}

/-- **Association for several functions**: for nonnegative increasing functions under an associated
law the product of the means is at most the mean of the product. -/
theorem prod_mean_le_mean_prod (hν : IsAssociated ν) (hν0 : 0 ≤ ν) (h1 : ∑ v, ν v = 1)
    {α : Type*} (s : Finset α) {g : α → V → ℝ} (hg0 : ∀ i ∈ s, 0 ≤ g i)
    (hg : ∀ i ∈ s, Monotone (g i)) : ∏ i ∈ s, mean ν (g i) ≤ mean ν (∏ i ∈ s, g i) := by
  simpa only [mean, Finset.prod_apply] using hν.prod_sum_mul_le ⟨hν0, h1⟩ s hg0 hg

/-- **Exponent one half.** Let `1/2 ≤ q ≤ 1`. Then `Eₙ^(q)(f₁, …, fₙ) ≥ 0` for nonnegative
increasing functions on a finite poset with an associated law. -/
theorem sahiPower_nonneg [Fintype ι] [Nonempty ι] {q : ℝ} (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1)
    (hν : IsAssociated ν) (hν0 : 0 ≤ ν) (h1 : ∑ v, ν v = 1) {f : ι → V → ℝ} (hf0 : ∀ i, 0 ≤ f i)
    (hf : ∀ i, Monotone (f i)) : 0 ≤ sahiPower q ν f := by
  have hprod0 : ∀ B : Finset ι, 0 ≤ ∏ j ∈ B, f j := fun B => prod_nonneg fun i _ => hf0 i
  have hprod : ∀ B : Finset ι, Monotone (∏ j ∈ B, f j) := fun B x y hxy => by
    rw [Finset.prod_apply, Finset.prod_apply]
    exact prod_le_prod₀ (fun i _ => hf0 i x) fun i _ => hf i hxy
  refine sahiPowerSum_nonneg hq hq1 univ_nonempty (mean_nonneg hν0 (hprod0 _)) fun π => ?_
  refine (prod_mean_le_mean_prod hν hν0 h1 π.parts (fun B _ => hprod0 B)
    fun B _ => hprod B).trans_eq (congrArg _ ?_)
  exact (prod_biUnion π.disjoint).symm.trans (congrArg (fun s => ∏ j ∈ s, f j) π.biUnion_parts)

/-- For `1/2 ≤ q ≤ 1` the inequality `Eₙ^(q)(f₁, …, fₙ) ≥ 0` holds for nonnegative increasing
functions of independent bits. -/
theorem sahiPower_bernWeight_nonneg [Fintype ι] [Nonempty ι] {q : ℝ} (hq : 1 / 2 ≤ q)
    (hq1 : q ≤ 1) {κ : Type*} [Fintype κ] [DecidableEq κ] {p : κ → ℝ} (hp : IsBias p)
    {f : ι → (κ → Bool) → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf : ∀ i, Monotone (f i)) :
    0 ≤ sahiPower q (bernWeight p) f :=
  sahiPower_nonneg hq hq1 (isAssociated_bernWeight hp) (bernWeight_nonneg hp) (sum_bernWeight p)
    hf0 hf

/-- **The exponent one half is best possible for associated laws.** Under the permutation law the
three increasing events "some letter other than `i` is right" have
`E₃^(q) = -(1 - q) (1 - 2 q) / 24`, which is negative for `q < 1/2`. -/
theorem sahiPower_permutationLaw (q : ℝ) :
    sahiPower q permutationLaw (fun i => (avoid i).indicator 1) =
      -((1 - q) * (1 - 2 * q)) / 24 := by
  have h3 : mean permutationLaw ((avoid 0).indicator 1 * (avoid 1).indicator 1 *
      (avoid 2).indicator 1) = 1 / 6 := by
    simp [mean, Mk.sum_Mk3, avoid, permutationLaw]
  have h1 : ∀ i, mean permutationLaw ((avoid i).indicator 1) = 1 / 2 := fun i => by
    fin_cases i <;> simp [mean, Mk.sum_Mk3, avoid, permutationLaw] <;> norm_num
  rw [sahiPower_fin_three, sahiThree_avoid permutationLaw_mem_simplex.2 (by decide) (by decide)
    (by decide), h3, h1, h1, h1, Mk.H, Mk.e_two_three, Mk.e_three_three]
  simp only [permutationLaw]
  ring

/-- For every `n ≥ 3` and every `q < 1/2` there are `n` increasing events with `Eₙ^(q) < 0` under
the permutation law. -/
theorem exists_sahiPower_permutationLaw_neg {q : ℝ} (hq : q < 1 / 2) {n : ℕ} (hn : 3 ≤ n) :
    ∃ A : Fin n → Set (Mk 3), (∀ i, IsUpperSet (A i)) ∧
      sahiPower q permutationLaw (fun i => (A i).indicator 1) < 0 := by
  refine exists_sahiPower_indicator_neg_of_le permutationLaw_mem_simplex.2 (by norm_num) hn
    (A := avoid) (fun i => ?_) ?_
  · rintro v w (rfl | rfl | rfl) hv
    · exact absurd hv (by simp [avoid])
    · simp [avoid]
    · exact hv
  · rw [sahiPower_permutationLaw]
    have : 0 < (1 - q) * (1 - 2 * q) := mul_pos (by linarith) (by linarith)
    linarith

end Associated

end PosetLaws.Sahi
