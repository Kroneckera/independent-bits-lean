/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.IntegerTest.ReferenceCounts

/-!
# Reports of the small count patterns

Outline: GUIDE.md §6.7.

The report bits of a pair of types with one or two slots each carry the signs between their
slots (`combReport_sgnPos`). The count patterns with at most four names that matter at small
`t`: three singletons (`c111`), whose valid rankings are the weak orders of three singletons, so
that `countExp s c111` is the law `singleExp s` of three singletons; and one doubleton of type
`i` with two singletons (`cPat i`), whose 31 valid rankings are given by four ranks below four
(`embQ`). The redraw prices `priceFn i j k` vanish when the averaged type `i` is a singleton (a
priced triple of signs contradicts transitivity); on `cPat i` they sum to
`(1 - s)(1 + 3s)(1 - 2s)/6`, a finite count over the four ranks: the priced rankings with three
and with four distinct ranks carry prices six and four.
-/

@[expose] public section

namespace PosetLaws.Undecidability.IntegerTest

open Finset PosetLaws.Tools

/-! ### Reports of pairs -/

/-- The sign bit of a pair of types is the report bit of its slot. -/
theorem combReport_signBit (c : Counts) (r : Ranking) (π a : Fin 3) :
    combReport c r (signBit π a) = signReport c r π a := by
  have h3 : ¬ (signBit π a : ℕ) < 3 := by
    simp only [signBit, Fin.val_mk]; omega
  simp only [combReport, h3, ↓reduceDIte]
  have hπ := π.isLt
  have ha := a.isLt
  congr 1 <;> apply Fin.ext <;> simp only [signBit, Fin.val_mk] <;> omega

/-- The report bit of sign `a` of `i` against `j`, for types with one or two slots: some slot of
`i` and some slot of `j` compare with sign `a`. -/
theorem combReport_sgnPos {c : Counts} {i j : Fin 3} (hij : i ≠ j)
    (hi : 0 < (c i : ℕ) ∧ (c i : ℕ) ≤ 2) (hj : 0 < (c j : ℕ) ∧ (c j : ℕ) ≤ 2) (r : Ranking)
    (a : Fin 3) :
    combReport c r (sgnPos i j a) = decide (∃ m m', slotPresent c i m = true ∧
      slotPresent c j m' = true ∧ rankSign (r i m) (r j m') = a) := by
  have hT : ∀ i j : Fin 3, i ≠ j → (i < j ∧ typePair (pairIdx i j) = (i, j)) ∨
      (j < i ∧ typePair (pairIdx i j) = (j, i)) := by
    decide
  have h0 : ¬ ((c i : ℕ) = 0 ∨ (c j : ℕ) = 0) := by omega
  have h0' : ¬ ((c j : ℕ) = 0 ∨ (c i : ℕ) = 0) := by omega
  have h3 : ¬ ((c i : ℕ) = 3 ∨ (c j : ℕ) = 3) := by omega
  have h3' : ¬ ((c j : ℕ) = 3 ∨ (c i : ℕ) = 3) := by omega
  rw [sgnPos, combReport_signBit]
  unfold signReport
  rcases hT i j hij with ⟨hlt, hpq⟩ | ⟨hlt, hpq⟩
  · simp only [hpq, hlt, h0, h3, ite_true, ite_false]
  · simp only [hpq, not_lt.2 hlt.le, h0', h3', ite_false, decide_eq_decide]
    exact ⟨fun ⟨m, m', h1, h2, h3⟩ => ⟨m', m, h2, h1, rankSign_eq_revSign_iff.1 h3⟩,
      fun ⟨m, m', h1, h2, h3⟩ => ⟨m', m, h2, h1, rankSign_eq_revSign_iff.2 h3⟩⟩

/-- For two singletons, the report bit of sign `a` compares their ranks. -/
theorem combReport_sgnPos_single {c : Counts} {i j : Fin 3} (hij : i ≠ j) (hi : (c i : ℕ) = 1)
    (hj : (c j : ℕ) = 1) (r : Ranking) (a : Fin 3) :
    combReport c r (sgnPos i j a) = decide (rankSign (r i 0) (r j 0) = a) := by
  have h : ∀ l m, (c l : ℕ) = 1 → (slotPresent c l m = true ↔ m = 0) := fun l m hl => by
    rw [slotPresent_eq_true_iff, slotNum, ite_eq_left (by omega), hl, Fin.ext_iff]; omega
  rw [combReport_sgnPos hij (by omega) (by omega)]
  simp only [h i _ hi, h j _ hj, exists_and_left, exists_eq_left]

/-- A product of two numbers of absolute value at most one. -/
theorem abs_mul_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_mul hx hy (abs_nonneg y) zero_le_one).trans_eq (one_mul 1)

/-- The tail `∑ₐ flag i j a - guard i · guard j` of a pair is at most three. -/
theorem abs_tail_le (i j : Fin 3) (y : Cube 12) :
    |∑ a, flag i j a y - guard i y * guard j y| ≤ 3 := by
  have h := fun a => flag_mem_Icc i j a y
  have hg := unitInterval.mul_mem (guard_mem_Icc i y) (guard_mem_Icc j y)
  rw [Fin.sum_univ_three, abs_le]
  constructor <;> linarith [(h 0).1, (h 0).2, (h 1).1, (h 1).2, (h 2).1, (h 2).2, hg.1, hg.2]

/-- The tail of a pair, with a third guard, is at most three. -/
theorem abs_guard_mul_tail_le (i j k : Fin 3) (y : Cube 12) :
    |guard k y * (|∑ a, flag i j a y - guard i y * guard j y|)| ≤ 3 := by
  rw [abs_mul, abs_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_guard_le k y)).trans (abs_tail_le i j y)

namespace Ref

/-- The tail of the pair `{i, j}` vanishes when a type is absent or both are singletons. -/
theorem tail_combReport_eq_zero {i j : Fin 3} (hij : i ≠ j) {c : Counts}
    (h : (c i : ℕ) = 0 ∨ (c j : ℕ) = 0 ∨ ((c i : ℕ) = 1 ∧ (c j : ℕ) = 1)) (r : Ranking) :
    |∑ a, flag i j a (combReport c r) -
      guard i (combReport c r) * guard j (combReport c r)| = 0 := by
  simp only [flag, ← mul_sum]
  rcases h with h | h | ⟨h1, h2⟩
  · simp [guard_combReport, h]
  · simp [guard_combReport, h]
  · simp [guard_combReport, h1, h2, cmpBit, combReport_sgnPos_single hij h1 h2, sum_ite_eq]

/-- All three guards of a pattern report are on iff all three types are present. -/
theorem allGuard_combReport (c : Counts) (r : Ranking) :
    allGuard (combReport c r) = if ∃ l, (c l : ℕ) = 0 then 0 else 1 := by
  simp only [allGuard, guard_combReport, Fin.exists_fin_succ, Fin.exists_fin_zero]
  split_ifs <;> simp_all

/-! ### The small patterns and their rankings -/

/-- Three singletons. -/
def c111 : Counts := fun _ => 1

/-- One doubleton of type `d` and two singletons. -/
def cPat (d : Fin 3) : Counts := fun i => if i = d then 2 else 1

/-- The ranking of three singletons with ranks `x`. -/
def emb3 (x : Fin 3 → Fin 3) : Ranking := fun i m =>
  if m = 0 then Fin.castLE (by norm_num) (x i) else 0

/-- The ranking of `cPat i` (`i, j, k` distinct) with ranks `a = (a₀, a₁, b, c)` of the two
slots of `i` and of the slots of `j` and `k`. -/
def embQ (i j : Fin 3) (a : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Ranking := fun l m =>
  Fin.castLE (by norm_num) <| if l = i then (if m = 0 then a.1 else a.2.1)
    else if m = 0 then (if l = j then a.2.2.1 else a.2.2.2) else 0

/-- The set of the four ranks of `a`. -/
def quadSet (a : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Finset (Fin 6) :=
  {Fin.castLE (by norm_num) a.1, Fin.castLE (by norm_num) a.2.1,
    Fin.castLE (by norm_num) a.2.2.1, Fin.castLE (by norm_num) a.2.2.2}

/-- The four ranks form a weak order of the slots of `cPat i` (`validRanking` of `embQ`). -/
def validQuad (a : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  decide ((∀ l : Fin 6, l ∈ quadSet a ↔ (l : ℕ) < (quadSet a).card) ∧ a.1 < a.2.1)

theorem sum_c111 : ∑ i, (c111 i : ℕ) = 3 := by decide

theorem doubleCount_c111 : doubleCount c111 = 0 := by decide

theorem slotCount_c111 : slotCount c111 = 3 := by decide

theorem sum_cPat (d : Fin 3) : ∑ i, (cPat d i : ℕ) = 4 := by revert d; decide

theorem doubleCount_cPat (d : Fin 3) : doubleCount (cPat d) = 1 := by revert d; decide

theorem slotCount_cPat (d : Fin 3) : slotCount (cPat d) = 4 := by revert d; decide

theorem slotPresent_cPat (d i : Fin 3) (m : Fin 2) :
    slotPresent (cPat d) i m = decide (m = 0 ∨ i = d) := by
  revert d i m; decide

theorem cPat_eq_two_iff (d i : Fin 3) : (cPat d i : ℕ) = 2 ↔ i = d := by
  revert d i; decide

theorem cPat_mem (d i : Fin 3) : 0 < (cPat d i : ℕ) ∧ (cPat d i : ℕ) ≤ 2 := by
  revert d i; decide

/-- The patterns with fewer than four names: three singletons, or a type is absent. -/
theorem counts_lt_four (c : Counts) (hc : ∑ i, (c i : ℕ) < 4) : c = c111 ∨ ∃ l, (c l : ℕ) = 0 := by
  revert c; decide

/-- The patterns with fewer than five names: three singletons, one doubleton and two
singletons, or a type is absent. -/
theorem counts_lt_five (c : Counts) (hc : ∑ i, (c i : ℕ) < 5) :
    c = c111 ∨ (∃ d, c = cPat d) ∨ ∃ l, (c l : ℕ) = 0 := by
  revert c; decide

theorem rank_eq_zero_of_validRanking {c : Counts} {r : Ranking} (hr : validRanking c r = true)
    {i : Fin 3} {m : Fin 2} (hp : slotPresent c i m = false) : r i m = 0 := by
  simp only [validRanking, decide_eq_true_eq] at hr
  exact hr.1 i m hp

theorem rank_lt_slotCount_of_validRanking {c : Counts} {r : Ranking}
    (hr : validRanking c r = true) {i : Fin 3} {m : Fin 2} (hp : slotPresent c i m = true) :
    (r i m : ℕ) < slotCount c := by
  simp only [validRanking, decide_eq_true_eq] at hr
  have h1 := (hr.2.1 (r i m)).1 (mem_rankSet_iff.2 ⟨i, m, hp, rfl⟩)
  exact lt_of_lt_of_le h1 (rankCount_le_slotCount c r)

theorem exists_emb3_of_validRanking {r : Ranking} (hr : validRanking c111 r = true) :
    ∃ x, r = emb3 x := by
  have hlt : ∀ i, (r i 0 : ℕ) < 3 := fun i => by
    have h := rank_lt_slotCount_of_validRanking hr (show slotPresent c111 i 0 = true by
      revert i; decide)
    rwa [slotCount_c111] at h
  refine ⟨fun i => ⟨(r i 0 : ℕ), hlt i⟩, ?_⟩
  funext i m
  fin_cases m
  · apply Fin.ext
    simp [emb3]
  · have hp : slotPresent c111 i 1 = false := by revert i; decide
    simp [emb3, rank_eq_zero_of_validRanking hr hp]

theorem emb3_injective : Function.Injective emb3 := by
  intro x y h
  funext i
  have := congrFun (congrFun h i) 0
  simpa [emb3, Fin.ext_iff] using this

/-- The valid rankings of three singletons are the rankings `emb3 x`. -/
theorem sum_validRanking_c111 {M : Type*} [AddCommMonoid M] (F : Ranking → M) :
    ∑ r, (if validRanking c111 r = true then F r else 0) =
      ∑ x : Fin 3 → Fin 3, if validRanking c111 (emb3 x) = true then F (emb3 x) else 0 := by
  have h : ∑ x : Fin 3 → Fin 3, (if validRanking c111 (emb3 x) = true then F (emb3 x) else 0) =
      ∑ r ∈ univ.image emb3, (if validRanking c111 r = true then F r else 0) := by
    rw [sum_image fun x _ y _ hxy => emb3_injective hxy]
  rw [h]
  refine (sum_subset (subset_univ _) fun r _ hr => ?_).symm
  by_cases hv : validRanking c111 r = true
  · obtain ⟨x, rfl⟩ := exists_emb3_of_validRanking hv
    exact absurd (mem_image.2 ⟨x, mem_univ _, rfl⟩) hr
  · simp [hv]

section Quad

variable {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
include hij hik hjk

theorem rankSet_embQ (a : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    rankSet (cPat i) (embQ i j a) = quadSet a := by
  have hf : univ.filter (fun lm : Fin 3 × Fin 2 => slotPresent (cPat i) lm.1 lm.2 = true) =
      {(i, 0), (i, 1), (j, 0), (k, 0)} := by
    revert i j k; decide
  simp [rankSet, hf, quadSet, embQ, hij.symm, hik.symm, hjk.symm]

/-- `embQ i j a` is a valid ranking of `cPat i` iff `validQuad a`. -/
theorem validRanking_embQ (a : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    validRanking (cPat i) (embQ i j a) = validQuad a := by
  rw [validRanking, validQuad, rankCount, rankSet_embQ hij hik hjk, decide_eq_decide]
  simp only [cPat_eq_two_iff, forall_eq, slotPresent_cPat, decide_eq_false_iff_not, not_or]
  refine ⟨fun h => ⟨h.2.1, by simpa [embQ] using h.2.2⟩, fun h => ⟨fun l m hm => ?_, h.1, ?_⟩⟩
  · simp [embQ, hm.1, hm.2]
  · simpa [embQ] using h.2

theorem rankCount_embQ (a : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    rankCount (cPat i) (embQ i j a) = (quadSet a).card := by
  rw [rankCount, rankSet_embQ hij hik hjk]

theorem embQ_injective : Function.Injective (embQ i j) := by
  intro a a' h
  have e : ∀ l m, embQ i j a l m = embQ i j a' l m := fun l m => by rw [h]
  have h1 := e i 0
  have h2 := e i 1
  have h3 := e j 0
  have h4 := e k 0
  simp only [embQ, ite_true, hij.symm, hik.symm, hjk.symm, ite_false, Fin.castLE_inj] at h1 h2 h3 h4
  exact Prod.ext h1 (Prod.ext (by simpa using h2) (Prod.ext h3 h4))

theorem exists_embQ_of_validRanking {r : Ranking} (hr : validRanking (cPat i) r = true) :
    ∃ a, r = embQ i j a := by
  have hlt : ∀ l m, slotPresent (cPat i) l m = true → (r l m : ℕ) < 4 := fun l m h => by
    simpa [slotCount_cPat] using rank_lt_slotCount_of_validRanking hr h
  refine ⟨(⟨r i 0, hlt i 0 (by simp [slotPresent_cPat])⟩, ⟨r i 1, hlt i 1 (by
    simp [slotPresent_cPat])⟩, ⟨r j 0, hlt j 0 (by simp [slotPresent_cPat])⟩,
    ⟨r k 0, hlt k 0 (by simp [slotPresent_cPat])⟩), ?_⟩
  funext l m
  have h0 : ∀ l, l ≠ i → r l 1 = 0 := fun l hl =>
    rank_eq_zero_of_validRanking hr (by simp [slotPresent_cPat, hl])
  rcases Fin.eq_or_eq_or_eq_of_ne hij hik hjk l with rfl | rfl | rfl <;> fin_cases m <;>
    simp [embQ, hij.symm, hik.symm, hjk.symm, h0]

/-- The valid rankings of `cPat i` are the rankings `embQ i j a` with `validQuad a`. -/
theorem sum_validRanking_cPat {M : Type*} [AddCommMonoid M] (F : Ranking → M) :
    ∑ r, (if validRanking (cPat i) r = true then F r else 0) =
      ∑ a, if validQuad a = true then F (embQ i j a) else 0 := by
  simp only [← validRanking_embQ hij hik hjk]
  rw [← sum_subset (subset_univ (univ.image (embQ i j))) fun r _ hr => ite_eq_right fun hv => hr ?_,
    sum_image fun a _ a' _ h => embQ_injective hij hik hjk h]
  obtain ⟨a, rfl⟩ := exists_embQ_of_validRanking hij hik hjk hv
  exact mem_image_of_mem _ (mem_univ a)

end Quad

/-! ### Three singletons -/

/-- The rankings `emb3 x` of three singletons: valid iff `x` is a weak order, and then with the
report and the number of ranks of `x`. -/
theorem emb3_spec : ∀ x : Fin 3 → Fin 3, validRanking c111 (emb3 x) = decide (IsRanking x) ∧
    (IsRanking x → combReport c111 (emb3 x) = singleReport x ∧
      rankCount c111 (emb3 x) = (univ.image x).card) := by
  decide +kernel

/-- **Three singletons**: the reports of the pattern `c111` have the law of three singletons. -/
theorem countExp_c111 (s : ℝ) (φ : Cube 12 → ℝ) : countExp s c111 φ = singleExp s φ := by
  unfold countExp singleExp
  rw [sum_validRanking_c111 (fun r => orderWeight s c111 r * φ (combReport c111 r))]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨hv, h⟩ := emb3_spec x
  rw [hv]
  by_cases hx : IsRanking x
  · obtain ⟨hc, hr⟩ := h hx
    simp only [hx, decide_true, ite_true, hc, orderWeight, orderWeight₃, hr, slotCount_c111,
      doubleCount_c111, pow_zero, one_mul]
  · simp [hx]

/-! ### The redraw prices -/

/-- The flag of sign `a` of `i` against `j`, as a Boolean. -/
def flagB (i j a : Fin 3) (y : Cube 12) : Bool :=
  y (presBit i) && y (presBit j) && y (sgnPos i j a)

/-- Both guards of `j, k` are on and `a` is the only sign of `j` against `k`, as a Boolean. -/
def uniqB (j k a : Fin 3) (y : Cube 12) : Bool :=
  flagB j k a y && decide (∀ b : Fin 3, b ≠ a → y (sgnPos j k b) = false)

/-- The number of priced triples `(a, u, v)` (with multiplicity) with `U a`, `F u` and `G v`. -/
def priceCount (U F G : Fin 3 → Prop) [DecidablePred U] [DecidablePred F] [DecidablePred G] :
    ℕ :=
  (doubleReports.map fun q => if U q.1 ∧ F q.2.1 ∧ G q.2.2 then 1 else 0).sum

theorem flag_eq_ite_flagB (i j a : Fin 3) (y : Cube 12) :
    flag i j a y = if flagB i j a y = true then 1 else 0 := by
  unfold flag guard cmpBit flagB
  cases y (presBit i) <;> cases y (presBit j) <;> cases y (sgnPos i j a) <;> simp

/-- The unique-sign event is an indicator: both guards on, the sign bit `a` on, the others off. -/
theorem uniq_eq_ite_uniqB (j k a : Fin 3) (y : Cube 12) :
    uniq j k a y = if uniqB j k a y = true then 1 else 0 := by
  have h : ∀ b, 1 - cmpBit j k b y = if y (sgnPos j k b) = false then 1 else 0 := fun b => by
    unfold cmpBit; cases y (sgnPos j k b) <;> simp
  simp only [uniq, uniqB, flag_eq_ite_flagB, h, prod_boole, ite_zero_mul_ite_zero, mul_one,
    Bool.and_eq_true, decide_eq_true_eq, mem_erase, mem_univ, and_true, ne_eq]

/-- The price function counts the priced triples of its Boolean events. -/
theorem priceFn_eq_priceCount (i j k : Fin 3) (y : Cube 12) :
    priceFn i j k y = (priceCount (uniqB j k · y = true) (flagB i j · y = true)
      (flagB i k · y = true) : ℝ) := by
  simp only [priceFn, priceCount, Nat.cast_list_sum, List.map_map, Function.comp_def,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, uniq_eq_ite_uniqB, flag_eq_ite_flagB,
    ite_zero_mul_ite_zero, mul_one, and_assoc]

theorem priceCount_le (U F G : Fin 3 → Prop) [DecidablePred U] [DecidablePred F]
    [DecidablePred G] : priceCount U F G ≤ 10 :=
  (List.sum_le_length_nsmul _ 1 fun n hn => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hn
    split_ifs <;> simp).trans (by simp [doubleReports])

theorem priceCount_eq_zero {U F G : Fin 3 → Prop} [DecidablePred U] [DecidablePred F]
    [DecidablePred G] (h : ∀ q ∈ doubleReports, ¬ (U q.1 ∧ F q.2.1 ∧ G q.2.2)) :
    priceCount U F G = 0 :=
  List.sum_eq_zero fun n hn => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hn
    exact ite_eq_right (h q hq)

theorem priceCount_congr {U U' F F' G G' : Fin 3 → Prop} [DecidablePred U] [DecidablePred U']
    [DecidablePred F] [DecidablePred F'] [DecidablePred G] [DecidablePred G']
    (hU : ∀ a, U a ↔ U' a) (hF : ∀ a, F a ↔ F' a) (hG : ∀ a, G a ↔ G' a) :
    priceCount U F G = priceCount U' F' G' := by
  simp only [priceCount, hU, hF, hG]

theorem flagB_combReport {c : Counts} {i j : Fin 3} (hij : i ≠ j)
    (hi : 0 < (c i : ℕ) ∧ (c i : ℕ) ≤ 2) (hj : 0 < (c j : ℕ) ∧ (c j : ℕ) ≤ 2) (r : Ranking)
    (a : Fin 3) :
    flagB i j a (combReport c r) = true ↔ ∃ m m', slotPresent c i m = true ∧
      slotPresent c j m' = true ∧ rankSign (r i m) (r j m') = a := by
  simp [flagB, combReport_presBit, combReport_sgnPos hij hi hj, hi.1, hj.1]

/-- A priced triple of signs contradicts transitivity: no ranks `ρ, x, y` compare by the signs
`(x ⋚ y, ρ ⋚ x, ρ ⋚ y)` of a priced triple. -/
theorem rankSign_notMem_doubleReports :
    ∀ ρ x y : Fin 6, (rankSign x y, rankSign ρ x, rankSign ρ y) ∉ doubleReports := by
  decide +kernel

/-- **The prices need the averaged type doubled**: with `i` a singleton (and `j`, `k` of one or
two slots) the prices vanish. -/
theorem priceFn_combReport_of_single {c : Counts} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hi : (c i : ℕ) = 1) (hj : 0 < (c j : ℕ) ∧ (c j : ℕ) ≤ 2)
    (hk : 0 < (c k : ℕ) ∧ (c k : ℕ) ≤ 2) (r : Ranking) : priceFn i j k (combReport c r) = 0 := by
  have hi' : 0 < (c i : ℕ) ∧ (c i : ℕ) ≤ 2 := by omega
  have h0 : ∀ m, slotPresent c i m = true → m = 0 := fun m h => by
    rw [slotPresent_eq_true_iff, slotNum, ite_eq_left (by omega), hi] at h
    exact Fin.ext (by omega)
  rw [priceFn_eq_priceCount, Nat.cast_eq_zero]
  refine priceCount_eq_zero fun q hq => ?_
  simp only [uniqB, Bool.and_eq_true, decide_eq_true_eq, flagB_combReport hij hi' hj,
    flagB_combReport hik hi' hk, flagB_combReport hjk hj hk, combReport_sgnPos hjk hj hk,
    decide_eq_false_iff_not]
  rintro ⟨⟨-, hU⟩, ⟨m, mj, hm, hmj, hu⟩, ⟨m', mk, hm', hmk, hv⟩⟩
  obtain rfl := h0 m hm
  obtain rfl := h0 m' hm'
  have ha : rankSign (r j mj) (r k mk) = q.1 := by
    by_contra hb
    exact hU _ hb ⟨mj, mk, hmj, hmk, rfl⟩
  exact rankSign_notMem_doubleReports (r i 0) (r j mj) (r k mk) (by rwa [ha, hu, hv])

/-- The prices need all three types. -/
theorem priceFn_combReport_of_exists_eq_zero {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {c : Counts} (h : ∃ l, (c l : ℕ) = 0) (r : Ranking) :
    priceFn i j k (combReport c r) = 0 := by
  obtain ⟨l, hl⟩ := h
  have hp : combReport c r (presBit l) = false := by simp [combReport_presBit, hl]
  rw [priceFn_eq_priceCount, Nat.cast_eq_zero]
  refine priceCount_eq_zero fun q _ h => ?_
  obtain ⟨-, hF, hG⟩ := h
  rcases Fin.eq_or_eq_or_eq_of_ne hij hik hjk l with rfl | rfl | rfl <;> simp_all [flagB]

/-- The price on `cPat i` with ranks `a = (a₀, a₁, b, c)`: `b` against `c` gives the opponent
sign, `a₀` or `a₁` against `b` and against `c` the signs of the two draws. -/
def quadPrice (a : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℕ :=
  priceCount (rankSign a.2.2.1 a.2.2.2 = ·)
    (fun u => rankSign a.1 a.2.2.1 = u ∨ rankSign a.2.1 a.2.2.1 = u)
    (fun v => rankSign a.1 a.2.2.2 = v ∨ rankSign a.2.1 a.2.2.2 = v)

/-- The price on `cPat i` depends on the four ranks only. -/
theorem priceFn_combReport_embQ {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    priceFn i j k (combReport (cPat i) (embQ i j a)) = quadPrice a := by
  rw [priceFn_eq_priceCount, quadPrice]
  congr 1
  refine priceCount_congr (fun b => ?_) (fun u => ?_) (fun v => ?_)
  · simp only [uniqB, Bool.and_eq_true, decide_eq_true_eq, flagB_combReport hjk (cPat_mem i j)
      (cPat_mem i k), combReport_sgnPos hjk (cPat_mem i j) (cPat_mem i k),
      decide_eq_false_iff_not, slotPresent_cPat, hij.symm, hik.symm]
    simp only [Fin.isValue, or_false, embQ, hij.symm, ↓reduceIte, hik.symm, hjk.symm,
      exists_and_left, ↓existsAndEq, true_and, exists_eq_left, ne_eq, and_iff_left_iff_imp,
      rankSign_castLE]
    exact fun h b' hb' h' => hb' (h'.symm.trans h)
  · rw [flagB_combReport hij (cPat_mem i i) (cPat_mem i j)]
    simp [slotPresent_cPat, hij.symm, embQ, Fin.exists_fin_two]
  · rw [flagB_combReport hik (cPat_mem i i) (cPat_mem i k)]
    simp [slotPresent_cPat, hik.symm, hjk.symm, embQ, Fin.exists_fin_two]

/-- The prices of the rankings of `cPat i` by their number of distinct ranks: none with at most
two, six in all with three, four in all with four. -/
theorem sum_quadPrice : (∑ a, if validQuad a = true then
    ((if (quadSet a).card ≤ 2 then quadPrice a else 0),
      (if (quadSet a).card = 3 then quadPrice a else 0),
      (if (quadSet a).card = 4 then quadPrice a else 0)) else 0) = (0, 6, 4) := by
  decide +kernel

theorem countExp_priceFn_of_single {c : Counts} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hi : (c i : ℕ) = 1) (hj : 0 < (c j : ℕ) ∧ (c j : ℕ) ≤ 2)
    (hk : 0 < (c k : ℕ) ∧ (c k : ℕ) ≤ 2) (s : ℝ) : countExp s c (priceFn i j k) = 0 :=
  countExp_eq_zero fun r _ => priceFn_combReport_of_single hij hik hjk hi hj hk r

theorem orderWeight_cPat_mul (i : Fin 3) {s : ℝ} (hs : s ≠ 1) (r : Ranking) :
    (1 - s) / 2 * orderWeight s (cPat i) r =
      s ^ (4 - rankCount (cPat i) r) * (∏ l ∈ range (rankCount (cPat i) r), (1 - l * s)) /
        ((rankCount (cPat i) r).factorial : ℝ) := by
  have hb : (1 - s) / 2 ≠ 0 := by
    intro h
    apply hs
    linarith
  unfold orderWeight
  rw [slotCount_cPat, doubleCount_cPat, pow_one]
  field_simp

/-- **The reference price**: with the averaged type `i` doubled the prices sum to
`(1 - s)(1 + 3s)(1 - 2s)/6` (times `b = (1 - s)/2`). -/
theorem countExp_cPat_priceFn {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {s : ℝ} (hs : s ≠ 1) : (1 - s) / 2 * countExp s (cPat i) (priceFn i j k) = doubleWeight s := by
  have h0 : ∀ a, validQuad a = true → (quadSet a).card ≤ 2 → quadPrice a = 0 := fun a hv hc => by
    have h := congrArg Prod.fst sum_quadPrice
    simp only [Prod.fst_sum, apply_ite Prod.fst, Prod.fst_zero] at h
    simpa [hv, hc] using sum_eq_zero_iff.1 h a (mem_univ a)
  have h3 : (∑ a, if validQuad a = true then
      (if (quadSet a).card = 3 then (quadPrice a : ℝ) else 0) else 0) = 6 := by
    have h := congrArg (·.2.1) sum_quadPrice
    simp only [Prod.snd_sum, Prod.fst_sum, apply_ite Prod.snd, apply_ite Prod.fst, Prod.snd_zero,
      Prod.fst_zero] at h
    exact_mod_cast h
  have h4 : (∑ a, if validQuad a = true then
      (if (quadSet a).card = 4 then (quadPrice a : ℝ) else 0) else 0) = 4 := by
    have h := congrArg (·.2.2) sum_quadPrice
    simp only [Prod.snd_sum, apply_ite Prod.snd, Prod.snd_zero] at h
    exact_mod_cast h
  have hterm : ∀ a, (1 - s) / 2 * (if validQuad a = true then orderWeight s (cPat i) (embQ i j a) *
      priceFn i j k (combReport (cPat i) (embQ i j a)) else 0) =
      s * (1 - s) * (1 - 2 * s) / 6 * (if validQuad a = true then
        (if (quadSet a).card = 3 then (quadPrice a : ℝ) else 0) else 0) +
      (1 - s) * (1 - 2 * s) * (1 - 3 * s) / 24 * (if validQuad a = true then
        (if (quadSet a).card = 4 then (quadPrice a : ℝ) else 0) else 0) := by
    intro a
    rw [priceFn_combReport_embQ hij hik hjk]
    by_cases hv : validQuad a = true
    · rw [ite_eq_left hv, ite_eq_left hv, ite_eq_left hv, ← mul_assoc, orderWeight_cPat_mul i hs,
        rankCount_embQ hij hik hjk]
      have hc : (quadSet a).card ≤ 4 := card_le_four
      rcases (by omega : (quadSet a).card ≤ 2 ∨ (quadSet a).card = 3 ∨ (quadSet a).card = 4)
        with h | h | h
      · simp [h0 a hv h]
      · have w : s ^ (4 - 3) * (∏ l ∈ range 3, (1 - (l : ℝ) * s)) / ((3 : ℕ).factorial : ℝ) =
            s * (1 - s) * (1 - 2 * s) / 6 := by
          norm_num [prod_range_succ, Nat.factorial]; ring
        simp only [h, (by decide : (3 : ℕ) ≠ 4), ↓reduceIte, w, mul_zero, add_zero]
      · have w : s ^ (4 - 4) * (∏ l ∈ range 4, (1 - (l : ℝ) * s)) / ((4 : ℕ).factorial : ℝ) =
            (1 - s) * (1 - 2 * s) * (1 - 3 * s) / 24 := by
          norm_num [prod_range_succ, Nat.factorial]
        simp only [h, (by decide : (4 : ℕ) ≠ 3), ↓reduceIte, w, mul_zero, zero_add]
    · simp [hv]
  rw [countExp, sum_validRanking_cPat hij hik hjk, mul_sum]
  simp only [hterm, sum_add_distrib, ← mul_sum, h3, h4, doubleWeight]
  ring

end Ref

/-- The price function is nonnegative. -/
theorem priceFn_nonneg (i j k : Fin 3) (y : Cube 12) : 0 ≤ priceFn i j k y := by
  rw [Ref.priceFn_eq_priceCount]
  exact Nat.cast_nonneg _

/-- The price function is at most ten, the length of `doubleReports`. -/
theorem abs_priceFn_le (i j k : Fin 3) (y : Cube 12) : |priceFn i j k y| ≤ 10 := by
  rw [abs_of_nonneg (priceFn_nonneg i j k y), Ref.priceFn_eq_priceCount]
  exact_mod_cast Ref.priceCount_le (Ref.uniqB j k · y = true) (Ref.flagB i j · y = true)
    (Ref.flagB i k · y = true)

end PosetLaws.Undecidability.IntegerTest
