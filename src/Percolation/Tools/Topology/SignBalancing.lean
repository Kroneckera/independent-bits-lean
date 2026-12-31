/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Tactic.Linarith
public import Percolation.Tools.Topology.SignVectorFlag

/-!
# Balancing vectors by signs with few changes

Mathlib-only tool. Outline: `GUIDE.md` §1.12.

`Percolation.exists_monotone_abs_sum_neg_one_pow_le`: for vectors `s 0, …, s (n - 1)` in `ℝ ^ d`
with entries at most `δ` in absolute value, there are signs that change at most `d` times along the
sequence, such that all entries of the signed sum are at most `2 * d * δ`. The bound does not depend
on `n`. This is a discrete form of the Hobby–Rice theorem.

The proof applies the theorem on complete flags (`exists_signVector_flag`) to the following set of
sign vectors `x : Fin n → {-1, 0, 1}`.
* If `x` has less than `n - d` nonzero entries, the sign of its first nonzero entry decides. The
  rule (`Front`) is such that a flag in the set must add every new entry in front, with a sign
  determined by the position; a vector with `n - d` entries obtained in this way is `Good`, and all
  its completions have at most `d` sign changes (`Good.exists_exponent`).
* Otherwise the first coordinate of `∑ x e * s e` that exceeds `δ` times the number of zeros of `x`
  decides (`FirstUnbalanced`), with a sign that alternates with the number of nonzero entries. Along
  a flag this coordinate strictly decreases (`firstUnbalanced_lt`), but there are `d + 1` levels and
  only `d` coordinates. So the last vector of the flag has no large coordinate.
-/

@[expose] public section

open Finset Function

namespace Percolation

variable {n d : ℕ}

/-! ### Alternating vectors -/

/-- The sign that an alternating vector has at `e`: the parity of the number of zeros before `e`
plus the number of nonzero entries. -/
private def phase (x : Fin n → SignType) (e : Fin n) : SignType :=
  (-1) ^ (#{j | j < e ∧ x j = 0} + #{j | x j ≠ 0})

/-- The first nonzero entry of `x` agrees with the phase. -/
private def Front (x : Fin n → SignType) : Prop :=
  ∃ e, x e = phase x e ∧ ∀ j < e, x j = 0

/-- All nonzero entries of `x` agree with the phase. -/
private def Good (x : Fin n → SignType) : Prop :=
  ∀ e, x e ≠ 0 → x e = phase x e

private theorem phase_ne_zero (x : Fin n → SignType) (e : Fin n) : phase x e ≠ 0 :=
  pow_ne_zero _ (by decide)

private theorem phase_neg (x : Fin n → SignType) : phase (-x) = phase x := by
  funext e
  simp [phase, SignType.neg_eq_zero_iff]

private theorem front_iff {x : Fin n → SignType} {e : Fin n} (he : x e ≠ 0)
    (hfirst : ∀ j < e, x j = 0) : Front x ↔ x e = phase x e := by
  refine ⟨fun ⟨f, hf, hfj⟩ => ?_, fun h => ⟨e, h, hfirst⟩⟩
  rcases lt_trichotomy f e with h | rfl | h
  · exact absurd (hf.symm.trans (hfirst f h)) (phase_ne_zero x f)
  · exact hf
  · exact absurd (hfj e h) he

private theorem front_neg {x : Fin n → SignType} (hx : x ≠ 0) : Front (-x) ↔ ¬Front x := by
  obtain ⟨e, he, hmin⟩ := wellFounded_lt.has_min {e | x e ≠ 0} (ne_iff.1 hx)
  have hfirst : ∀ j < e, x j = 0 := fun j hj => not_not.1 fun h => hmin j h hj
  have key : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → (-a = b ↔ ¬a = b) := by decide
  rw [front_iff he hfirst, front_iff (x := -x) (by simpa using he) (by simpa using hfirst),
    phase_neg]
  exact key _ _ he (phase_ne_zero x e)

/-- A new entry comes in front of a good vector, if the first entry of the new vector agrees with
the phase; and then the new vector is good. -/
private theorem good_of_update {x : Fin n → SignType} {c : Fin n} (hc : x c ≠ 0)
    (hgood : Good (update x c 0)) (hfront : Front x) : Good x := by
  obtain ⟨e, he, hfirst⟩ := hfront
  have hcard := card_update_zero_ne_zero_add_one hc
  have hec : e = c := by
    by_contra hne
    have hlt : e < c := lt_of_le_of_ne (not_lt.1 fun h => hc (hfirst c h)) hne
    have hz : #{j | j < e ∧ update x c 0 j = 0} = #{j | j < e ∧ x j = 0} := by
      refine congrArg card (filter_congr fun j _ => and_congr_right fun hj => ?_)
      rw [update_of_ne (hj.trans hlt).ne]
    have h := hgood e (by rw [update_of_ne hne, he]; exact phase_ne_zero x e)
    rw [update_of_ne hne, he, phase, phase, hz, ← hcard, ← add_assoc, pow_succ] at h
    rcases neg_one_pow_eq_or SignType (#{j | j < e ∧ x j = 0} + #{j | update x c 0 j ≠ 0}) with
      h' | h' <;> rw [h'] at h <;> revert h <;> decide
  subst hec
  intro f hf
  rcases eq_or_ne f e with rfl | hfe
  · exact he
  have hef : e < f := lt_of_le_of_ne (not_lt.1 fun h => hf (hfirst f h)) hfe.symm
  have hz : #{j | j < f ∧ update x e 0 j = 0} = #{j | j < f ∧ x j = 0} + 1 := by
    rw [← card_insert_of_notMem (a := e) (by simp [hc])]
    congr 1
    ext j
    rcases eq_or_ne j e with rfl | hj <;> simp [*]
  have h := hgood f (by rwa [update_of_ne hfe])
  rwa [update_of_ne hfe, phase, hz, add_assoc, add_comm 1, hcard] at h

/-- Every completion of a good vector with `z` zeros has at most `z` sign changes. -/
private theorem Good.exists_exponent {x w : Fin n → SignType} (hx : Good x)
    (hw : ∀ e, w e ≠ 0) (hxw : ∀ e, x e ≠ 0 → w e = x e) :
    ∃ κ : ℕ → ℕ, Monotone κ ∧ (∀ e, κ e ≤ #{j | x j = 0}) ∧
      ∃ u : SignType, u ≠ 0 ∧ ∀ e : Fin n, w e = u * (-1) ^ κ e := by
  classical
  -- the number of zeros of `x` before `e`
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℕ, ∀ e, z e = #{j : Fin n | (j : ℕ) < e ∧ x j = 0} :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : SignType, u = (-1) ^ #{j | x j ≠ 0} := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := hu ▸ pow_ne_zero _ (by decide)
  have hzle : ∀ e, z e ≤ #{j | x j = 0} := fun e => by
    rw [hz]
    exact card_le_card fun j hj => by simp_all
  have hzmono : ∀ e, z e ≤ z (e + 1) := fun e => by
    rw [hz, hz]
    exact card_le_card fun j hj => by
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact ⟨hj.1.trans (Nat.lt_succ_self e), hj.2⟩
  have hzsucc : ∀ e : Fin n, x e = 0 → z e + 1 ≤ z (e + 1) := fun e he => by
    rw [hz, hz, Nat.succ_le_iff]
    refine card_lt_card (ssubset_iff_of_subset (fun j hj => ?_) |>.2 ⟨e, by simp [he], by simp⟩)
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact ⟨hj.1.trans (Nat.lt_succ_self _), hj.2⟩
  have hgood : ∀ e : Fin n, x e ≠ 0 → w e = u * (-1) ^ z e := fun e he => by
    rw [hxw e he, hx e he, phase, pow_add, mul_comm, hu, hz]
    rfl
  -- the exponent grows by one after `e` or already at `e`, as the sign `w e` requires
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℕ, ∀ e, κ e =
      if ∃ h : e < n, w ⟨e, h⟩ ≠ u * (-1) ^ z e then z e + 1 else z e := ⟨_, fun _ => rfl⟩
  have hlow : ∀ e, z e ≤ κ e := fun e => by
    rw [hκ]
    split_ifs <;> omega
  have hhigh : ∀ e, κ e ≤ z (e + 1) := fun e => by
    rw [hκ]
    split_ifs with h
    · obtain ⟨he, h⟩ := h
      exact hzsucc ⟨e, he⟩ (not_not.1 (mt (hgood ⟨e, he⟩) h))
    · exact hzmono e
  refine ⟨κ, monotone_nat_of_le_succ fun e => (hhigh e).trans (hlow (e + 1)),
    fun e => (hhigh e).trans (hzle (e + 1)), u, hu0, fun e => ?_⟩
  have key : ∀ a b c : SignType, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b * c → a = b * (c * -1) := by
    decide
  rw [hκ]
  split_ifs with h
  · rw [pow_succ]
    exact key _ _ _ (hw e) hu0 (pow_ne_zero _ (by decide)) h.2
  · exact not_not.1 fun h' => h ⟨e.isLt, h'⟩

/-! ### Unbalanced coordinates -/

/-- The signed sum of the vectors `s`. -/
private def signedSum (s : Fin n → Fin d → ℝ) (x : Fin n → SignType) (i : Fin d) : ℝ :=
  ∑ e, (x e : ℝ) * s e i

private theorem signedSum_neg (s : Fin n → Fin d → ℝ) (x : Fin n → SignType) (i : Fin d) :
    signedSum s (-x) i = -signedSum s x i := by
  simp [signedSum, SignType.coe_neg, sum_neg_distrib]

private theorem abs_signedSum_sub_update_le {s : Fin n → Fin d → ℝ} {δ : ℝ}
    (hs : ∀ e i, |s e i| ≤ δ) (x : Fin n → SignType) (c : Fin n) (i : Fin d) :
    |signedSum s x i - signedSum s (update x c 0) i| ≤ δ := by
  have h : signedSum s x i - signedSum s (update x c 0) i = (x c : ℝ) * s c i := by
    rw [signedSum, signedSum, ← sum_sub_distrib, sum_eq_single c (fun b _ hb => by simp [hb])
      fun h => absurd (mem_univ c) h]
    simp
  have hx : |(x c : ℝ)| ≤ 1 := by cases x c <;> simp
  rw [h, abs_mul]
  exact (mul_le_mul hx (hs c i) (abs_nonneg _) zero_le_one).trans_eq (one_mul δ)

/-- The coordinate `i` is unbalanced: its signed sum exceeds `δ` times the number of zeros. -/
private def Unbalanced (s : Fin n → Fin d → ℝ) (δ : ℝ) (x : Fin n → SignType) (i : Fin d) : Prop :=
  #{j | x j = 0} * δ < |signedSum s x i|

/-- The signed sum of the first unbalanced coordinate is positive exactly when the number of
nonzero entries is even. -/
private def FirstUnbalanced (s : Fin n → Fin d → ℝ) (δ : ℝ) (x : Fin n → SignType) : Prop :=
  ∃ i, Unbalanced s δ x i ∧ (∀ j < i, ¬Unbalanced s δ x j) ∧
    (0 < signedSum s x i ↔ Even #{j | x j ≠ 0})

private theorem card_zero_add_card_ne_zero (x : Fin n → SignType) :
    #{j | x j = 0} + #{j | x j ≠ 0} = n :=
  (card_filter_add_card_filter_not (s := univ) fun j => x j = 0).trans (by simp)

section

variable {s : Fin n → Fin d → ℝ} {δ : ℝ} {x : Fin n → SignType}

private theorem unbalanced_neg {i : Fin d} : Unbalanced s δ (-x) i ↔ Unbalanced s δ x i := by
  simp [Unbalanced, signedSum_neg]

private theorem firstUnbalanced_iff {i : Fin d} (hi : Unbalanced s δ x i)
    (hmin : ∀ j < i, ¬Unbalanced s δ x j) :
    FirstUnbalanced s δ x ↔ (0 < signedSum s x i ↔ Even #{j | x j ≠ 0}) := by
  refine ⟨fun ⟨k, hk, hkmin, h⟩ => ?_, fun h => ⟨i, hi, hmin, h⟩⟩
  obtain rfl : k = i := le_antisymm (not_lt.1 fun h => hkmin i h hi) (not_lt.1 fun h => hmin k h hk)
  exact h

private theorem firstUnbalanced_neg (hδ : 0 ≤ δ) (hx : ∃ i, Unbalanced s δ x i) :
    FirstUnbalanced s δ (-x) ↔ ¬FirstUnbalanced s δ x := by
  obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | Unbalanced s δ x i} hx
  have hmin' : ∀ j < i, ¬Unbalanced s δ x j := fun j hj h => hmin j h hj
  have hS : signedSum s x i ≠ 0 :=
    abs_pos.1 ((mul_nonneg (Nat.cast_nonneg _) hδ).trans_lt hi)
  have hneg : 0 < -signedSum s x i ↔ ¬0 < signedSum s x i := by
    rw [neg_pos, not_lt, hS.le_iff_lt]
  have hcard : #{j | (-x) j ≠ 0} = #{j | x j ≠ 0} := by simp [SignType.neg_eq_zero_iff]
  rw [firstUnbalanced_iff hi hmin', firstUnbalanced_iff (unbalanced_neg.2 hi)
    fun j hj h => hmin' j hj (unbalanced_neg.1 h), signedSum_neg, hcard, hneg]
  exact not_iff.symm

/-- Along a flag, the first unbalanced coordinate strictly decreases when its sign follows the
parity of the number of nonzero entries. -/
private theorem firstUnbalanced_lt (hδ : 0 ≤ δ) (hs : ∀ e i, |s e i| ≤ δ) {c : Fin n}
    (hc : x c ≠ 0) {i j : Fin d} (hi : Unbalanced s δ (update x c 0) i)
    (hi' : 0 < signedSum s (update x c 0) i ↔ Even #{e | update x c 0 e ≠ 0})
    (hj : ∀ k < j, ¬Unbalanced s δ x k) (hj' : 0 < signedSum s x j ↔ Even #{e | x e ≠ 0}) :
    j < i := by
  have hcard := card_update_zero_ne_zero_add_one hc
  have hz : #{e | update x c 0 e = 0} = #{e | x e = 0} + 1 := by
    have h1 := card_zero_add_card_ne_zero x
    have h2 := card_zero_add_card_ne_zero (update x c 0)
    omega
  have hz0 : (0 : ℝ) ≤ #{e | x e = 0} * δ := mul_nonneg (Nat.cast_nonneg _) hδ
  have hsub := abs_le.1 (abs_signedSum_sub_update_le hs x c i)
  rw [Unbalanced, hz, Nat.cast_succ, add_one_mul] at hi
  -- `i` is unbalanced for `x` as well, with the same sign
  have key : (#{e | x e = 0} * δ < |signedSum s x i|) ∧
      (0 < signedSum s x i ↔ 0 < signedSum s (update x c 0) i) := by
    rcases lt_abs.1 hi with h | h
    · have h' : #{e | x e = 0} * δ < signedSum s x i := by linarith [hsub.1]
      exact ⟨lt_abs.2 (Or.inl h'), iff_of_true (hz0.trans_lt h') (by linarith)⟩
    · have h' : #{e | x e = 0} * δ < -signedSum s x i := by linarith [hsub.2]
      exact ⟨lt_abs.2 (Or.inr h'), iff_of_false (by linarith) (by linarith)⟩
  refine lt_of_le_of_ne (not_lt.1 fun h => hj i h key.1) ?_
  rintro rfl
  rw [key.2, hi', ← hcard, Nat.even_add_one] at hj'
  exact iff_not_self hj'

end

/-! ### The theorem -/

/-- The vector `x` has an unbalanced coordinate, and all its completions have few sign changes. -/
private def Tight (s : Fin n → Fin d → ℝ) (δ : ℝ) (x : Fin n → SignType) : Prop :=
  (∃ i, Unbalanced s δ x i) ∧
    (n - d < #{j | x j ≠ 0} ∨ #{j | x j ≠ 0} = n - d ∧ (Good x ∨ Good (-x)))

private theorem tight_neg {s : Fin n → Fin d → ℝ} {δ : ℝ} {x : Fin n → SignType} :
    Tight s δ (-x) ↔ Tight s δ x := by
  have hN : #{j | (-x) j ≠ 0} = #{j | x j ≠ 0} := by simp [SignType.neg_eq_zero_iff]
  rw [Tight, Tight, hN, neg_neg, or_comm (a := Good (-x))]
  simp only [unbalanced_neg]

open Classical in
/-- The half of the sign vectors to which the theorem on flags is applied: tight vectors follow
their first unbalanced coordinate, the others their first entry. -/
private def Selected (s : Fin n → Fin d → ℝ) (δ : ℝ) (x : Fin n → SignType) : Prop :=
  if Tight s δ x then FirstUnbalanced s δ x else Front x

private theorem selected_neg {s : Fin n → Fin d → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) {x : Fin n → SignType}
    (hx : x ≠ 0) : Selected s δ (-x) ↔ ¬Selected s δ x := by
  by_cases h : Tight s δ x
  · rw [Selected, Selected, ite_eq_left h, ite_eq_left (tight_neg.2 h)]
    exact firstUnbalanced_neg hδ h.1
  · rw [Selected, Selected, ite_eq_right h, ite_eq_right (mt tight_neg.1 h)]
    exact front_neg hx

/-- The vectors `y 0, …, y n` form a complete flag: `y k` has `k` nonzero entries and is obtained
from `y (k + 1)` by replacing one of them by zero. -/
private def IsFlag (y : ℕ → Fin n → SignType) : Prop :=
  (∀ k ≤ n, #{i | y k i ≠ 0} = k) ∧
    ∀ k < n, ∃ c, y (k + 1) c ≠ 0 ∧ y k = update (y (k + 1)) c 0

section Flag

variable {y : ℕ → Fin n → SignType} {s : Fin n → Fin d → ℝ} {δ : ℝ}

private theorem IsFlag.apply_add (hy : IsFlag y) {j k : ℕ} (hk : k + j ≤ n) {e : Fin n}
    (he : y k e ≠ 0) : y (k + j) e = y k e := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih (by omega)] at he ⊢
    obtain ⟨c, -, hc⟩ := hy.2 (k + j) (by omega)
    rw [hc] at he ⊢
    rcases eq_or_ne e c with rfl | hec
    · simp at he
    · rw [update_of_ne hec, add_assoc]

/-- A selected flag consists of good vectors up to the level `n - d`, up to sign. -/
private theorem IsFlag.good (hy : IsFlag y) (hsel : ∀ k < n, Selected s δ (y (k + 1)))
    (hnd : d < n) : Good (y (n - d)) ∨ Good (-y (n - d)) := by
  have hstep : ∀ k < n, Good (y k) → ¬Tight s δ (y (k + 1)) → Good (y (k + 1)) :=
    fun k hk hg ht => by
      obtain ⟨c, hc, hc'⟩ := hy.2 k hk
      have h := hsel k hk
      rw [Selected, ite_eq_right ht] at h
      exact good_of_update hc (hc' ▸ hg) h
  have hgood : ∀ k < n - d, Good (y k) := fun k => by
    induction k with
    | zero =>
      intro _ e he
      have he' : e ∈ ({i | y 0 i ≠ 0} : Finset (Fin n)) := by simpa using he
      simp [card_eq_zero.1 (hy.1 0 (Nat.zero_le _))] at he'
    | succ k ih =>
      refine fun hk => hstep k (by omega) (ih (by omega)) fun h => ?_
      have := h.2
      have := hy.1 (k + 1) (by omega)
      omega
  by_contra h
  obtain ⟨k, hk⟩ : ∃ k, n - d = k + 1 := ⟨n - d - 1, by omega⟩
  rw [hk] at h
  refine h (Or.inl (hstep k (by omega) (hgood k (by omega)) fun h' => ?_))
  have := hy.1 (k + 1) (by omega)
  exact h'.2.elim (by omega) fun h1 => h h1.2

/-- The last vector of a selected flag has no large signed sum: otherwise the first unbalanced
coordinate would decrease `d` times above the level `n - d`. -/
private theorem IsFlag.abs_signedSum_le (hy : IsFlag y)
    (hsel : ∀ k < n, Selected s δ (y (k + 1))) (hnd : d < n) (hδ : 0 ≤ δ)
    (hs : ∀ e i, |s e i| ≤ δ) (i₀ : Fin d) : |signedSum s (y n) i₀| ≤ 2 * d * δ := by
  by_contra! hlt
  have hbig : ∀ j ≤ d, 2 * d * δ - j * δ < |signedSum s (y (n - j)) i₀| := fun j => by
    induction j with
    | zero => intro _; simpa using hlt
    | succ j ih =>
      intro hj
      obtain ⟨c, -, hc⟩ := hy.2 (n - (j + 1)) (by omega)
      rw [show n - (j + 1) + 1 = n - j by omega] at hc
      have h1 := abs_signedSum_sub_update_le hs (y (n - j)) c i₀
      rw [← hc] at h1
      have h2 := abs_sub_abs_le_abs_sub (signedSum s (y (n - j)) i₀)
        (signedSum s (y (n - (j + 1))) i₀)
      have h3 := ih (by omega)
      push_cast
      linarith
  have hfirst : ∀ j ≤ d, FirstUnbalanced s δ (y (n - j)) := fun j hj => by
    have hcard := hy.1 (n - j) (Nat.sub_le _ _)
    have hzero : #{e | y (n - j) e = 0} = j := by
      have := card_zero_add_card_ne_zero (y (n - j))
      omega
    have hunb : Unbalanced s δ (y (n - j)) i₀ := by
      have h : (j : ℝ) * δ ≤ d * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hδ
      rw [Unbalanced, hzero]
      linarith [hbig j hj]
    have hlevel : n - d < #{e | y (n - j) e ≠ 0} ∨
        #{e | y (n - j) e ≠ 0} = n - d ∧ (Good (y (n - j)) ∨ Good (-y (n - j))) := by
      rcases hj.lt_or_eq with h | rfl
      · exact Or.inl (by omega)
      · exact Or.inr ⟨hcard, hy.good hsel hnd⟩
    have h := hsel (n - j - 1) (by omega)
    rwa [show n - j - 1 + 1 = n - j by omega, Selected, ite_eq_left ⟨⟨i₀, hunb⟩, hlevel⟩] at h
  have hdesc : ∀ a ≤ d, ∃ i : Fin d, (i : ℕ) + a < d ∧ Unbalanced s δ (y (n - d + a)) i ∧
      (0 < signedSum s (y (n - d + a)) i ↔ Even #{e | y (n - d + a) e ≠ 0}) := fun a => by
    induction a with
    | zero =>
      intro _
      obtain ⟨i, hi, -, hi'⟩ := hfirst d le_rfl
      exact ⟨i, i.isLt, hi, hi'⟩
    | succ a ih =>
      intro ha
      obtain ⟨i, hia, hi, hi'⟩ := ih (by omega)
      obtain ⟨j, hj, hjmin, hj'⟩ := hfirst (d - (a + 1)) (Nat.sub_le _ _)
      rw [show n - (d - (a + 1)) = n - d + (a + 1) by omega] at hj hjmin hj'
      obtain ⟨c, hc, hc'⟩ := hy.2 (n - d + a) (by omega)
      rw [hc'] at hi hi'
      have := firstUnbalanced_lt hδ hs hc hi hi' hjmin hj'
      exact ⟨j, by omega, hj, hj'⟩
  obtain ⟨i, hi, -⟩ := hdesc d le_rfl
  omega

/-- The last vector of a selected flag has at most `d` sign changes. -/
private theorem IsFlag.exists_exponent (hy : IsFlag y)
    (hsel : ∀ k < n, Selected s δ (y (k + 1))) (hnd : d < n) :
    ∃ κ : ℕ → ℕ, Monotone κ ∧ (∀ e, κ e ≤ d) ∧
      ∃ u : SignType, u ≠ 0 ∧ ∀ e : Fin n, y n e = u * (-1) ^ κ e := by
  have hw : ∀ e, y n e ≠ 0 := fun e => by
    have h := card_zero_add_card_ne_zero (y n)
    rw [hy.1 n le_rfl, Nat.add_eq_right, card_eq_zero, filter_eq_empty_iff] at h
    exact h (mem_univ e)
  have hyw : ∀ e, y (n - d) e ≠ 0 → y n e = y (n - d) e := fun e he => by
    have h := hy.apply_add (j := d) (k := n - d) (by omega) he
    rwa [Nat.sub_add_cancel hnd.le] at h
  have hzero : #{j | y (n - d) j = 0} = d := by
    have := card_zero_add_card_ne_zero (y (n - d))
    have := hy.1 (n - d) (Nat.sub_le _ _)
    omega
  rcases hy.good hsel hnd with h | h
  · simpa only [hzero] using h.exists_exponent hw hyw
  · obtain ⟨κ, hκ, hκd, u, hu, hwκ⟩ := h.exists_exponent (w := -y n) (by simpa using hw)
      (by simpa using hyw)
    refine ⟨κ, hκ, by simpa [hzero] using hκd, -u, by simpa using hu, fun e => ?_⟩
    rw [neg_mul, ← hwκ e, Pi.neg_apply, neg_neg]

end Flag

/-- **Balancing by signs with few changes.** For vectors `s 0, …, s (n - 1)` in `ℝ ^ d` with
entries at most `δ` in absolute value, there are signs `(-1) ^ κ e`, where `κ` is monotone and at
most `d` (so the signs change at most `d` times), such that every entry of the signed sum is at most
`2 * d * δ` in absolute value. -/
theorem exists_monotone_abs_sum_neg_one_pow_le {δ : ℝ} (hδ : 0 ≤ δ) (s : Fin n → Fin d → ℝ)
    (hs : ∀ e i, |s e i| ≤ δ) :
    ∃ κ : ℕ → ℕ, Monotone κ ∧ (∀ e, κ e ≤ d) ∧
      ∀ i, |∑ e : Fin n, (-1) ^ κ e * s e i| ≤ 2 * d * δ := by
  rcases le_or_gt n d with hnd | hnd
  · refine ⟨fun _ => 0, monotone_const, fun _ => Nat.zero_le _, fun i => ?_⟩
    have hnd' : (n : ℝ) ≤ d := by exact_mod_cast hnd
    calc |∑ e : Fin n, (-1) ^ 0 * s e i| ≤ ∑ e : Fin n, |s e i| := by
          simpa using abs_sum_le_sum_abs (fun e => s e i) univ
      _ ≤ n * δ := by simpa using sum_le_sum fun e (_ : e ∈ univ) => hs e i
      _ ≤ d * δ := mul_le_mul_of_nonneg_right hnd' hδ
      _ ≤ 2 * d * δ := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hδ]
  obtain ⟨y, hcard, hflag⟩ := exists_signVector_flag (p := Selected s δ) fun x => selected_neg hδ
  rw [Fintype.card_fin] at hcard hflag
  have hy : IsFlag y := ⟨hcard, fun k hk => (hflag k hk).2⟩
  have hsel : ∀ k < n, Selected s δ (y (k + 1)) := fun k hk => (hflag k hk).1
  obtain ⟨κ, hκ, hκd, u, hu, hyκ⟩ := hy.exists_exponent hsel hnd
  refine ⟨κ, hκ, hκd, fun i => (le_of_eq ?_).trans (hy.abs_signedSum_le hsel hnd hδ hs i)⟩
  have hu' : |(u : ℝ)| = 1 := by revert hu; cases u <;> simp
  have h : signedSum s (y n) i = u * ∑ e : Fin n, (-1) ^ κ e * s e i := by
    rw [signedSum, mul_sum]
    exact sum_congr rfl fun e _ => by simp [hyκ e, mul_assoc]
  rw [h, abs_mul, hu', one_mul]

end Percolation
