/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.ManyBits.ComparisonTable
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.LinearCombination

/-!
# Ties are rigid

Let a comparison table have a pattern with the same law as in the standard table of size `n`, and
let no leap be more probable than in the standard table. Then the table is the standard table,
except that a number may be written in several ways:

* `sum_weight_tie`: if two symbols of different types tie, then the variable of the third type ties
  with both of them with probability `1 / n`;
* `sum_weight_equiv`, `card_quotient`: call two symbols of one type equivalent if they compare in
  the same way with every symbol of the other types. Every class has probability `1 / n`, so every
  type has exactly `n` classes.

The proof: for a downward closed set of signs (only `<`, or `<` and `=`), the probability that the
first choice of the type `i` has such signs against both other types and the second choice has them
against neither is a function of the law of the pattern (`exp_cond_low_mul_cond_high`). It is a sum
of probabilities of leaps, so all these leaps have the same probability as in the standard table
(`twoChoiceProb_eq`). Two of them give the second moment of the probability `θ` that the variable of
type `i` ties with a pair of tied symbols, and this makes the mean of `(θ - 1 / n) ^ 2` over the
tied pairs equal to its value in the standard table, which is zero.

Source: *Monotone Functions of Independent Bits*, the chapter on the number of bits.
-/

@[expose] public section

open Finset Function

namespace PosetLaws.ManyBits.ComparisonTable

variable {𝒳 𝒴 : Fin 3 → Type*} [∀ i, Fintype (𝒳 i)] [∀ i, Fintype (𝒴 i)]
  (T : ComparisonTable 𝒳) (T' : ComparisonTable 𝒴)

/-! ### Two choices and one choice -/

section Nested

variable {i j k : Fin 3} {Q : Ordering → Prop} [DecidablePred Q]

/-- If one of two events contains the other one, then
`P(U ∩ V) P(Uᶜ ∩ Vᶜ) = P(U ∩ V) - P(U) P(V)`. -/
private theorem sum_mul_sum_of_nested {α : Type*} [Fintype α] {w : α → ℝ} (hw : ∑ a, w a = 1)
    {U V : α → Prop} [DecidablePred U] [DecidablePred V]
    (h : (∀ a, U a → V a) ∨ ∀ a, V a → U a) :
    (∑ a, w a * if U a ∧ V a then 1 else 0) * (∑ a, w a * if ¬U a ∧ ¬V a then 1 else 0) =
      (∑ a, w a * if U a ∧ V a then 1 else 0) -
        (∑ a, w a * if U a then 1 else 0) * ∑ a, w a * if V a then 1 else 0 := by
  have hc (V : α → Prop) [DecidablePred V] :
      ∑ a, (w a * if ¬V a then 1 else 0) = 1 - ∑ a, w a * if V a then 1 else 0 := by
    refine eq_sub_of_add_eq ?_
    rw [← sum_add_distrib]
    exact (sum_congr rfl fun a _ => by split_ifs <;> simp).trans hw
  rcases h with h | h
  · simp only [and_iff_left_of_imp (h _), and_iff_right_of_imp (mt (h _)), hc V]
    ring
  · simp only [and_iff_right_of_imp (h _), and_iff_left_of_imp (mt (h _)), hc U]
    ring

/-- If a number compares with `b` by a sign in the downward closed set `Q` and with `c` by a sign
outside of `Q`, then `c < b`. -/
private theorem lt_of_cmp {Q : Ordering → Prop} (hlt : Q .lt) (hgt : ¬Q .gt) {a b c : ℝ}
    (hb : Q (cmp a b))
    (hc : ¬Q (cmp a c)) : c < b := by
  by_contra! hbc
  rcases lt_trichotomy a b with h | h | h
  · exact hc (by rwa [(cmp_eq_lt_iff _ _).2 (h.trans_le hbc)])
  · subst h
    rcases hbc.lt_or_eq with h | h
    · exact hc (by rwa [(cmp_eq_lt_iff _ _).2 h])
    · exact hc (h ▸ hb)
  · exact hgt (by rwa [(cmp_eq_gt_iff _ _).2 h] at hb)

/-- **What one choice knows about two choices.** Let `Q` be a downward closed set of signs. The
probability that the first choice of type `i` has signs in `Q` against both other types and the
second choice has signs in `Q` against neither is determined by the law of the pattern. -/
theorem exp_cond_mul_cond_not (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hlt : Q .lt)
    (hgt : ¬Q .gt) :
    T.exp (fun x =>
        T.cond i (fun x => if Q (T.pattern x i j) ∧ Q (T.pattern x i k) then 1 else 0) x *
          T.cond i (fun x => if ¬Q (T.pattern x i j) ∧ ¬Q (T.pattern x i k) then 1 else 0) x) =
      T.exp (fun x => if Q (T.pattern x i j) ∧ Q (T.pattern x i k) then 1 else 0) -
        T.exp (fun x => if Q (T.pattern x i j) then 1 else 0) *
          T.exp (fun x => if Q (T.pattern x i k) then 1 else 0) := by
  rw [← T.exp_cond_mul_cond_of_sign hij hik hjk (fun σ => if Q σ then 1 else 0) fun σ =>
    if Q σ then 1 else 0, ← T.exp_cond i fun x => if Q (T.pattern x i j) ∧ Q (T.pattern x i k)
    then 1 else 0, ← exp_sub]
  refine congrArg T.exp (funext fun x => sum_mul_sum_of_nested (T.sum_weight i) ?_)
  -- the two events for the choice of type `i` are nested
  by_contra! h
  obtain ⟨⟨a, haj, hak⟩, b, hbk, hbj⟩ := h
  obtain ⟨r, hr⟩ := T.consistent (update x i a)
  obtain ⟨r', hr'⟩ := T.consistent (update x i b)
  simp only [pattern, hr, hr'] at haj hak hbk hbj
  have h₁ := (hr j k).trans ((cmp_eq_gt_iff _ _).2 (lt_of_cmp hlt hgt haj hak))
  have h₂ := (hr' j k).trans ((cmp_eq_lt_iff _ _).2 (lt_of_cmp hlt hgt hbk hbj))
  simp only [update_of_ne hij.symm, update_of_ne hik.symm] at h₁ h₂
  exact absurd (h₁.symm.trans h₂) (by decide)

end Nested

/-! ### Two tables with the same pattern -/

section Compare

variable {T T'} (hpat : ∀ s, T.patternProb s = T'.patternProb s)
include hpat

/-- The mean of a function of the pattern is the same in both tables. -/
theorem exp_comp_pattern_eq (φ : Pattern → ℝ) :
    T.exp (fun x => φ (T.pattern x)) = T'.exp (fun x => φ (T'.pattern x)) := by
  simp only [exp_comp_pattern, hpat]

variable (hleap : ∀ i s s', IsLeap i s s' → T.twoChoiceProb i s s' ≤ T'.twoChoiceProb i s s')
include hleap

variable {i j k : Fin 3} {Q : Ordering → Prop}

/-- **Leaps have the standard probability.** Suppose that the patterns of two tables have the same
law, and that no leap is more probable in the first table. Let `Q` be a downward closed set of
signs. If the signs of type `i` are in `Q` before a leap and not in `Q` after it, then this leap has
the same probability in both tables. -/
theorem twoChoiceProb_eq (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hlt : Q .lt) (hgt : ¬Q .gt)
    {s s' : Pattern} (hs : Q (s i j) ∧ Q (s i k)) (hs' : ¬Q (s' i j) ∧ ¬Q (s' i k)) :
    T.twoChoiceProb i s s' = T'.twoChoiceProb i s s' := by
  classical
  let φ : Pattern → ℝ := fun s => if Q (s i j) ∧ Q (s i k) then 1 else 0
  let ψ : Pattern → ℝ := fun s => if ¬Q (s i j) ∧ ¬Q (s i k) then 1 else 0
  have hsum : ∑ s, ∑ s', T.twoChoiceProb i s s' * (φ s * ψ s') =
      ∑ s, ∑ s', T'.twoChoiceProb i s s' * (φ s * ψ s') := by
    rw [← exp_cond_mul_cond_comp_pattern, ← exp_cond_mul_cond_comp_pattern]
    simp only [φ, ψ]
    rw [T.exp_cond_mul_cond_not hij hik hjk hlt hgt, T'.exp_cond_mul_cond_not hij hik hjk hlt hgt,
      exp_comp_pattern_eq hpat fun s => if Q (s i j) ∧ Q (s i k) then 1 else 0,
      exp_comp_pattern_eq hpat fun s => if Q (s i j) then 1 else 0,
      exp_comp_pattern_eq hpat fun s => if Q (s i k) then 1 else 0]
  -- every summand on the left is at most the one on the right
  have hle (s s' : Pattern) : T.twoChoiceProb i s s' * (φ s * ψ s') ≤
      T'.twoChoiceProb i s s' * (φ s * ψ s') := by
    by_cases h : (Q (s i j) ∧ Q (s i k)) ∧ ¬Q (s' i j) ∧ ¬Q (s' i k)
    · refine mul_le_mul_of_nonneg_right (hleap i s s' fun l hl => ?_) (by simp [φ, ψ, h])
      have hrise {a b : Ordering} (ha : Q a) (hb : ¬Q b) : Rises a b := by
        cases a <;> cases b <;> simp_all [Rises]
      obtain rfl | rfl : l = j ∨ l = k := by omega
      exacts [hrise h.1.1 h.2.1, hrise h.1.2 h.2.2]
    · have h0 : φ s * ψ s' = 0 := by
        rw [not_and_or] at h
        rcases h with h | h
        · simp only [φ, ite_eq_right h, zero_mul]
        · simp only [ψ, ite_eq_right h, mul_zero]
      rw [h0, mul_zero, mul_zero]
  have h := (sum_eq_sum_iff_of_le fun s _ => sum_le_sum fun s' _ => hle s s').1 hsum s (mem_univ s)
  have h := (sum_eq_sum_iff_of_le fun s' _ => hle s s').1 h s' (mem_univ s')
  simpa [φ, ψ, hs, hs'] using h

/-- The means over two choices of type `i` agree in both tables, if the first function vanishes
unless both signs of type `i` lie in the downward closed set `Q`, and the second one unless both
signs lie outside of `Q`. -/
theorem exp_cond_mul_cond_eq (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hlt : Q .lt)
    (hgt : ¬Q .gt) {φ ψ : Pattern → ℝ} (hφ : ∀ s, φ s ≠ 0 → Q (s i j) ∧ Q (s i k))
    (hψ : ∀ s, ψ s ≠ 0 → ¬Q (s i j) ∧ ¬Q (s i k)) :
    T.exp (fun x => T.cond i (fun x => φ (T.pattern x)) x *
        T.cond i (fun x => ψ (T.pattern x)) x) =
      T'.exp (fun x => T'.cond i (fun x => φ (T'.pattern x)) x *
        T'.cond i (fun x => ψ (T'.pattern x)) x) := by
  rw [exp_cond_mul_cond_comp_pattern, exp_cond_mul_cond_comp_pattern]
  refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
  by_cases h : φ s = 0
  · simp [h]
  by_cases h' : ψ s' = 0
  · simp [h']
  rw [twoChoiceProb_eq hpat hleap hij hik hjk hlt hgt (hφ s h) (hψ s' h')]

end Compare

/-! ### The variance of a tie -/

/-- The indicator of the event that the symbols of types `j` and `k` tie and that the symbol of type
`i` has the sign `σ` against both. -/
def atTie (i j k : Fin 3) (σ : Ordering) (s : Pattern) : ℝ :=
  if s i j = σ ∧ s i k = σ ∧ s j k = .eq then 1 else 0

/-- The mean over the symbol of type `i` does not change a function of the sign between the other
two types. -/
theorem cond_of_sign {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (u : Ordering → ℝ)
    (x : ∀ i, 𝒳 i) : T.cond i (fun x => u (T.pattern x j k)) x = u (T.pattern x j k) := by
  simp only [cond, pattern, update_of_ne hij.symm, update_of_ne hik.symm, ← sum_mul, T.sum_weight,
    one_mul]

/-- Against two tied symbols a third symbol has the same sign. -/
theorem sum_atTie (i j k : Fin 3) (x : ∀ i, 𝒳 i) :
    atTie i j k .lt (T.pattern x) + atTie i j k .eq (T.pattern x) + atTie i j k .gt (T.pattern x) =
      if T.pattern x j k = .eq then 1 else 0 := by
  obtain ⟨r, hr⟩ := T.consistent x
  simp only [atTie, pattern, hr]
  by_cases h : r j = r k
  · rw [h, cmp_self_eq_eq]
    cases cmp (r i) (r k) <;> simp
  · simp [mt (cmp_eq_eq_iff (r j) (r k)).1 h]

/-- Suppose that the symbols of types `j` and `k` tie, and let `θ` be the probability that type `i`
ties with both. The mean of `(θ - c) ^ 2` over the ties, in terms of means over one choice and of
products of means over two choices of type `i`. -/
theorem exp_sq_tie {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (c : ℝ) :
    T.exp (fun x => (T.cond i (fun x => atTie i j k .eq (T.pattern x)) x -
        c * if T.pattern x j k = .eq then 1 else 0) ^ 2) =
      (1 - 2 * c) * T.exp (fun x => atTie i j k .eq (T.pattern x)) +
        c ^ 2 * T.exp (fun x => if T.pattern x j k = .eq then 1 else 0) -
        T.exp (fun x => T.cond i (fun x => atTie i j k .lt (T.pattern x)) x *
          T.cond i (fun x => atTie i j k .eq (T.pattern x)) x) -
        T.exp (fun x => T.cond i (fun x => atTie i j k .eq (T.pattern x)) x *
          T.cond i (fun x => atTie i j k .gt (T.pattern x)) x) := by
  rw [← T.exp_cond i fun x => atTie i j k .eq (T.pattern x), ← exp_const_mul, ← exp_const_mul,
    ← exp_add, ← exp_sub, ← exp_sub]
  refine congrArg T.exp (funext fun x => ?_)
  have hκ := T.cond_of_sign hij hik (fun σ => if σ = .eq then 1 else 0)
  have h₁ : T.cond i (fun x => atTie i j k .lt (T.pattern x)) x +
      T.cond i (fun x => atTie i j k .eq (T.pattern x)) x +
      T.cond i (fun x => atTie i j k .gt (T.pattern x)) x =
        if T.pattern x j k = .eq then 1 else 0 := by
    rw [← hκ, cond, cond, cond, cond, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by rw [← mul_add, ← mul_add, sum_atTie]
  have h₂ : T.cond i (fun x => atTie i j k .eq (T.pattern x)) x *
      (if T.pattern x j k = .eq then 1 else 0) =
        T.cond i (fun x => atTie i j k .eq (T.pattern x)) x := by
    rw [cond, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : T.pattern x j k = .eq
    · simp [h]
    · have h' : T.pattern (update x i a) j k ≠ .eq := by
        simpa [pattern, update_of_ne hij.symm, update_of_ne hik.symm] using h
      simp [atTie, h, h']
  have h₃ : (if T.pattern x j k = .eq then 1 else 0 : ℝ) ^ 2 =
      if T.pattern x j k = .eq then 1 else 0 := by split_ifs <;> simp
  linear_combination T.cond i (fun x => atTie i j k .eq (T.pattern x)) x * h₁ +
    (1 - 2 * c) * h₂ + c ^ 2 * h₃

section Compare

variable {T T'} (hpat : ∀ s, T.patternProb s = T'.patternProb s)
  (hleap : ∀ i s s', IsLeap i s s' → T.twoChoiceProb i s s' ≤ T'.twoChoiceProb i s s')
include hpat hleap

variable {i j k : Fin 3}

/-- For two tables as above, the mean of `(θ - c) ^ 2` over the ties of types `j` and `k`, where `θ`
is the probability that type `i` ties with both symbols, is the same. -/
theorem exp_sq_tie_eq (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (c : ℝ) :
    T.exp (fun x => (T.cond i (fun x => atTie i j k .eq (T.pattern x)) x -
        c * if T.pattern x j k = .eq then 1 else 0) ^ 2) =
      T'.exp (fun x => (T'.cond i (fun x => atTie i j k .eq (T'.pattern x)) x -
        c * if T'.pattern x j k = .eq then 1 else 0) ^ 2) := by
  rw [T.exp_sq_tie hij hik, T'.exp_sq_tie hij hik, exp_comp_pattern_eq hpat,
    exp_comp_pattern_eq hpat fun s => if s j k = .eq then 1 else 0,
    exp_cond_mul_cond_eq (Q := (· = .lt)) hpat hleap hij hik hjk rfl (by decide),
    exp_cond_mul_cond_eq (Q := (· ≠ .gt)) hpat hleap hij hik hjk (by decide) (by decide)]
  all_goals
    intro s hs
    simp only [atTie, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hs
    simp [hs]

end Compare

/-! ### Counting the symbols -/

/-- If the symbols of types `i` and `m` tie, then they compare in the same way with every symbol of
the third type. -/
theorem sign_eq_of_tie {x : ∀ i, 𝒳 i} {i m l : Fin 3} (hil : i ≠ l) (hml : m ≠ l)
    (h : T.pattern x i m = .eq) (y : 𝒳 l) : T.sign i l (x i) y = T.sign m l (x m) y := by
  obtain ⟨r, hr⟩ := T.consistent (update x l y)
  have h₁ := hr i m
  have h₂ := hr i l
  have h₃ := hr m l
  simp only [update_self, update_of_ne hil, update_of_ne hml] at h₁ h₂ h₃
  rw [h₂, h₃, (cmp_eq_eq_iff _ _).1 (h₁.symm.trans h)]

/-- Two symbols of type `i` are equivalent if they compare in the same way with every symbol of the
other types. -/
def symbolSetoid (i : Fin 3) : Setoid (𝒳 i) where
  r a a' := ∀ j ≠ i, ∀ b : 𝒳 j, T.sign i j a b = T.sign i j a' b
  iseqv := ⟨fun _ _ _ _ => rfl, fun h j hj b => (h j hj b).symm,
    fun h h' j hj b => (h j hj b).trans (h' j hj b)⟩

/-- Unfolding of the equivalence of symbols. -/
theorem symbolSetoid_def {i : Fin 3} {a a' : 𝒳 i} :
    T.symbolSetoid i a a' ↔ ∀ j ≠ i, ∀ b : 𝒳 j, T.sign i j a b = T.sign i j a' b :=
  Iff.rfl

section Standard

variable {T} {n : ℕ} [NeZero n]
  (hpat : ∀ s, T.patternProb s = (standardTable n).patternProb s)
  (hleap : ∀ i s s', IsLeap i s s' →
    T.twoChoiceProb i s s' ≤ (standardTable n).twoChoiceProb i s s')
include hpat hleap

variable {i j k : Fin 3}

/-- **The probability of a tie is constant.** If the symbols of types `j` and `k` tie, then the
symbol of type `i` ties with both with probability `1 / n`. -/
theorem cond_atTie_eq (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : ∀ i, 𝒳 i}
    (hx : T.pattern x j k = .eq) :
    T.cond i (fun x => atTie i j k .eq (T.pattern x)) x = 1 / n := by
  have h := exp_sq_tie_eq hpat hleap hij hik hjk (1 / n)
  -- in the standard table the mean of the square is zero
  have h0 (a : Fin 3 → Fin n) : (standardTable n).cond i
      (fun x => atTie i j k .eq ((standardTable n).pattern x)) a =
        1 / n * if (standardTable n).pattern a j k = .eq then 1 else 0 := by
    simp only [cond, atTie, pattern, standardTable, update_self, update_of_ne hij.symm,
      update_of_ne hik.symm, cmp_eq_eq_iff, ← mul_sum]
    by_cases hjk : a j = a k <;> simp [hjk]
  simp only [h0, sub_self, zero_pow two_ne_zero, exp_const] at h
  have h := T.eq_zero_of_exp_eq_zero (fun x => sq_nonneg _) h x
  rwa [hx, ite_eq_left rfl, mul_one, sq_eq_zero_iff, sub_eq_zero] at h

/-- If the symbols of types `j` and `k` tie, then some symbol of type `i` ties with both. -/
theorem exists_tie (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : ∀ i, 𝒳 i}
    (hx : T.pattern x j k = .eq) :
    ∃ a, T.pattern (update x i a) i j = .eq ∧ T.pattern (update x i a) i k = .eq := by
  by_contra! h
  have h0 : T.cond i (fun x => atTie i j k .eq (T.pattern x)) x = 0 :=
    sum_eq_zero fun a _ => by simp +contextual [atTie, h a]
  rw [cond_atTie_eq hpat hleap hij hik hjk hx] at h0
  exact NeZero.ne n (by simpa using h0)

/-- **Ties are rigid.** If the symbols `b` and `c` of types `j` and `k` tie, then the variable of
the third type `i` ties with both of them with probability exactly `1 / n`. -/
theorem sum_weight_tie (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {b : 𝒳 j} {c : 𝒳 k}
    (h : T.sign j k b c = .eq) :
    (∑ a, if T.sign i j a b = .eq ∧ T.sign i k a c = .eq then T.weight i a else 0) = 1 / n := by
  classical
  obtain ⟨x, rfl, rfl⟩ : ∃ x : ∀ l, 𝒳 l, x j = b ∧ x k = c :=
    ⟨update (update (fun l => Classical.choice (T.nonempty l)) j b) k c, by
      simp [update_of_ne hjk], by simp⟩
  rw [← cond_atTie_eq hpat hleap hij hik hjk h]
  refine sum_congr rfl fun a _ => ?_
  have h' : T.sign j k (x j) (x k) = .eq := h
  simp [atTie, pattern, update_of_ne hij.symm, update_of_ne hik.symm, h']

/-- **Every symbol** ties with a symbol of another type with probability `1 / n`. -/
theorem cond_tie_eq (hij : i ≠ j) (x : ∀ i, 𝒳 i) :
    T.cond j (fun x => if T.pattern x i j = .eq then 1 else 0) x = 1 / n := by
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by norm_num)
  -- the probability is `0` or `1 / n`
  have hle (x : ∀ i, 𝒳 i) :
      T.cond j (fun x => if T.pattern x i j = .eq then 1 else 0) x ≤ 1 / n := by
    by_cases h : ∃ b, T.pattern (update x j b) i j = .eq
    · obtain ⟨b, hb⟩ := h
      obtain ⟨a, ha, -⟩ := exists_tie hpat hleap hki hkj hij hb
      rw [← cond_atTie_eq hpat hleap hij.symm hkj.symm hki.symm (T.pattern_eq_comm.1 ha)]
      refine (sum_congr rfl fun b' _ => ?_).le
      set x' := update (update (update x j b) k a) j b' with hx'
      have h₁ : T.pattern (update x j b') i j = T.pattern x' i j := by
        simp [pattern, hx', update_of_ne hij, update_of_ne hki.symm]
      have h₂ : T.pattern x' i k = .eq := by
        rw [← T.pattern_eq_comm.1 ha]
        simp [pattern, hx', update_of_ne hij, update_of_ne hkj]
      dsimp only
      rw [h₁]
      congr 1
      by_cases h : T.pattern x' i j = .eq
      · have h₃ : T.pattern x' j k = .eq :=
          (T.sign_eq_of_tie hkj.symm hki.symm (T.pattern_eq_comm.2 h) (x' k)).trans h₂
        simp [atTie, h, h₂, h₃, T.pattern_eq_comm.2 h]
      · simp [atTie, h, mt T.pattern_eq_comm.1 h]
    · push Not at h
      simp [cond, h]
  -- and its mean is `1 / n`
  have hmean : T.exp (T.cond j fun x => if T.pattern x i j = .eq then 1 else 0) = 1 / n := by
    rw [exp_cond, exp_comp_pattern_eq hpat fun s => if s i j = .eq then 1 else 0,
      ← (standardTable n).exp_cond j]
    have h0 (a : Fin 3 → Fin n) : (standardTable n).cond j
        (fun x => if (standardTable n).pattern x i j = .eq then 1 else 0) a = 1 / n := by
      simp [cond, pattern, standardTable, update_of_ne hij]
    rw [funext h0, exp_const]
  have h := T.eq_zero_of_exp_eq_zero (fun x => sub_nonneg.2 (hle x))
    (by rw [exp_sub, hmean, exp_const, sub_self]) x
  exact (sub_eq_zero.1 h).symm

open Classical in
/-- **Every class has probability `1 / n`.** The symbols that compare with every symbol of the other
types in the same way as a given symbol have together the probability `1 / n`. -/
theorem sum_weight_equiv (a : 𝒳 i) :
    (∑ a', if T.symbolSetoid i a' a then T.weight i a' else 0) = 1 / n := by
  obtain ⟨j, hji, -⟩ := Fin.exists_ne_and_ne_of_two_lt i i (by norm_num)
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by norm_num)
  -- symbols of the other two types that tie with `a` and with each other
  obtain ⟨x, rfl⟩ : ∃ x : ∀ l, 𝒳 l, x i = a :=
    ⟨update (fun l => Classical.choice (T.nonempty l)) i a, update_self ..⟩
  obtain ⟨b, hb⟩ : ∃ b, T.pattern (update x j b) i j = .eq := by
    by_contra! h
    have h0 := cond_tie_eq hpat hleap hji.symm x
    simp only [cond, h, ite_false, mul_zero, sum_const_zero] at h0
    exact NeZero.ne n (by simpa using h0.symm)
  obtain ⟨c, hc, hc'⟩ := exists_tie hpat hleap hki hkj hji.symm hb
  set y := update (update x j b) k c with hy
  have hyi : y i = x i := by simp [hy, update_of_ne hji.symm, update_of_ne hki.symm]
  rw [← hyi]
  have hij : T.pattern y i j = .eq := by
    rw [← hb]
    simp [pattern, hy, update_of_ne hji.symm, update_of_ne hki.symm, update_of_ne hkj.symm]
  have hjk : T.pattern y j k = .eq := T.pattern_eq_comm.1 hc'
  have hik : T.pattern y i k = .eq := T.pattern_eq_comm.1 hc
  -- the symbols equivalent to `a` are those that tie with `y j`
  have key (a' : 𝒳 i) : T.symbolSetoid i a' (y i) ↔ T.pattern (update y i a') j i = .eq := by
    rw [T.pattern_eq_comm]
    constructor
    · intro h
      rw [← hij]
      simpa [pattern, update_of_ne hji] using h j hji (y j)
    · intro h
      -- a symbol that ties with `y j` also ties with `y k`
      have hz {l : Fin 3} (hl : l ≠ i) : update y i a' l = y l := update_of_ne hl _ _
      have h' : T.pattern (update y i a') i k = .eq := by
        refine (T.sign_eq_of_tie hki.symm hkj.symm h _).trans ?_
        rw [hz hji, hz hki]
        exact hjk
      have h₁ {m l : Fin 3} (hm : m ≠ i) (hl : l ≠ i) (hml : m ≠ l)
          (h₁ : T.pattern (update y i a') i m = .eq) (h₂ : T.pattern y i m = .eq) (z : 𝒳 l) :
          T.sign i l a' z = T.sign i l (y i) z := by
        have := T.sign_eq_of_tie hl.symm hml h₁ z
        rw [update_self, hz hm] at this
        rw [this, T.sign_eq_of_tie hl.symm hml h₂ z]
      intro l hl
      obtain rfl | rfl : l = j ∨ l = k := by omega
      exacts [h₁ hki hl hkj h' hik, h₁ hji hl hkj.symm h hij]
  rw [← cond_tie_eq hpat hleap hji y, cond]
  exact sum_congr rfl fun a' _ => by simp only [key, mul_ite, mul_one, mul_zero]

/-- **The number of symbols.** Every type has exactly `n` classes of equivalent symbols. -/
theorem card_quotient (i : Fin 3) : Nat.card (Quotient (T.symbolSetoid i)) = n := by
  classical
  have h (q : Quotient (T.symbolSetoid i)) :
      ∑ a with ⟦a⟧ = q, T.weight i a = 1 / n := by
    induction q using Quotient.inductionOn with
    | h a => rw [sum_filter, ← sum_weight_equiv hpat hleap a]; simp only [Quotient.eq]
  have hsum := sum_fiberwise univ (fun a => (⟦a⟧ : Quotient (T.symbolSetoid i))) (T.weight i)
  simp only [h, sum_const, card_univ, nsmul_eq_mul, T.sum_weight] at hsum
  rw [Nat.card_eq_fintype_card]
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  field_simp at hsum
  exact_mod_cast hsum

end Standard

end PosetLaws.ManyBits.ComparisonTable
