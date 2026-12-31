/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.NumberTheory.Dioph
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mrdp.Data.Nat.Digits.FinsetSum

/-!
# Binomial coefficients, factorials and products are Diophantine

The binomial coefficient `n.choose k`, the factorial `n !`, the descending factorial
`n.descFactorial k` and the product `∏ k ∈ range y, (a + b * (k + 1))` are Diophantine functions
(`Dioph.choose_dioph`, `Dioph.factorial_dioph`, `Dioph.descFactorial_dioph`,
`Dioph.prod_range_dioph`).

This is Theorem 4.1 of M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80
(1973), §4:
* the binomial coefficient is the `k`-th base-`u` digit of `(u + 1) ^ n` when `2 ^ n < u`
  (Lemmas 4.1–4.3), here `Nat.choose_eq_add_one_pow_div_pow_mod`;
* `n ! = ⌊r ^ n / r.choose n⌋` for `r` large (Lemmas 4.4–4.5), here
  `Nat.factorial_eq_pow_div_choose`;
* `∏ k ∈ range y, (a + b * (k + 1)) ≡ b ^ y * (q + y).descFactorial y` modulo `N` when
  `b * q ≡ a` modulo `N`, and the product is the unique such residue below
  `N = b * (a + b * y) ^ y + 1` (Lemmas 4.6–4.7), here `Nat.prod_range_add_mul_eq_iff`.

All exponentiations are Diophantine by Matiyasevich's theorem `Dioph.pow_dioph`.
-/

@[expose] public section

open Finset
open scoped Nat

namespace Nat

/-! ### Binomial coefficients (Davis, Lemmas 4.1–4.3) -/

/-- The binomial coefficient `n.choose k` is the `k`-th base-`u` digit of `(u + 1) ^ n` when
`2 ^ n < u` (Davis 1973, Lemma 4.2). -/
theorem choose_eq_add_one_pow_div_pow_mod {n u : ℕ} (hu : 2 ^ n < u) (k : ℕ) :
    n.choose k = (u + 1) ^ n / u ^ k % u := by
  have e : (u + 1) ^ n = ∑ i ∈ range (n + 1), n.choose i * u ^ i := by
    rw [add_pow]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have hd : ∀ i < n + 1, n.choose i < u := fun i _ => (Nat.choose_le_two_pow n i).trans_lt hu
  rw [e]
  rcases lt_or_ge k (n + 1) with hk | hk
  · exact (sum_range_mul_pow_div_pow_mod hd hk).symm
  · have hlt := (sum_range_mul_pow_lt hd).trans_le
      (Nat.pow_le_pow_right ((Nat.two_pow_pos n).trans hu) hk)
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.div_eq_of_lt hlt, Nat.zero_mod]

/-! ### Factorials (Davis, Lemmas 4.4–4.5) -/

/-- `r ^ n` exceeds `r.descFactorial n` by at most `n ^ 2 * r ^ (n - 1)`, in the form
`r * r ^ n ≤ r * r.descFactorial n + n ^ 2 * r ^ n`. -/
theorem mul_pow_le_mul_descFactorial_add (r n : ℕ) :
    r * r ^ n ≤ r * r.descFactorial n + n ^ 2 * r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hD : r.descFactorial n ≤ r ^ n := Nat.descFactorial_le_pow r n
    have hs : r ≤ (r - n) + n := by omega
    rw [Nat.descFactorial_succ, pow_succ r n]
    generalize r.descFactorial n = D at hD ih ⊢
    generalize r - n = s at hs ⊢
    have h1 : r * (r * r ^ n) ≤ r * (r * D + n ^ 2 * r ^ n) := Nat.mul_le_mul_left r ih
    have h2 : r * r * D ≤ r * (s + n) * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left r hs)
    have h3 : r * n * D ≤ r * n * r ^ n := Nat.mul_le_mul_left _ hD
    nlinarith [h1, h2, h3, Nat.zero_le (n * r * r ^ n), Nat.zero_le (r * r ^ n)]

/-- The key estimate of Davis 1973, Lemma 4.4: `r ^ n / r.choose n < n ! + 1` for `r` large. -/
theorem factorial_mul_pow_lt_mul_descFactorial {r n : ℕ} (hr : n ^ 2 * (n ! + 1) < r) :
    n ! * r ^ n < (n ! + 1) * r.descFactorial n := by
  have h1 := mul_pow_le_mul_descFactorial_add r n
  have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le _) hr
  have hP : 0 < r ^ n := pow_pos hr0 n
  have h2 : (n ^ 2 * n ! + n ^ 2) * r ^ n < r * r ^ n :=
    mul_lt_mul_of_pos_right (by nlinarith [hr]) hP
  have h3 : n ! * n ^ 2 * r ^ n < r * r.descFactorial n := by nlinarith [h1, h2]
  have h5 := Nat.mul_le_mul_left (n !) h1
  refine lt_of_mul_lt_mul_left (a := r) ?_ (Nat.zero_le r)
  nlinarith [h5, h3]

/-- `n ! = ⌊r ^ n / r.choose n⌋` for `r` large (Davis 1973, Lemma 4.4). -/
theorem factorial_eq_pow_div_choose {r n : ℕ} (hr : n ^ 2 * (n ! + 1) < r) :
    n ! = r ^ n / r.choose n := by
  have hle := Nat.descFactorial_le_pow r n
  have h2 := factorial_mul_pow_lt_mul_descFactorial hr
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hle h2
  refine (Nat.div_eq_of_lt_le ?_ ?_).symm
  · linarith
  · have h3 : n ! * r ^ n < n ! * ((n ! + 1) * r.choose n) := by linarith [h2]
    exact lt_of_mul_lt_mul_left h3 (Nat.zero_le _)

/-- An explicit `r` for which `Nat.factorial_eq_pow_div_choose` applies. -/
theorem sq_mul_factorial_add_one_lt (n : ℕ) : n ^ 2 * (n ! + 1) < (n + 1) ^ (n + 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  have h0 := Nat.factorial_le_pow n
  have h1 : n ^ n < (n + 1) ^ n := Nat.pow_lt_pow_left (Nat.lt_succ_self n) hn.ne'
  have h1' : n ! + 1 ≤ (n + 1) ^ n := by omega
  have h2 : n ^ 2 < (n + 1) ^ 2 := Nat.pow_lt_pow_left (Nat.lt_succ_self n) two_ne_zero
  have hP : 0 < (n + 1) ^ n := by positivity
  have h3 : n ^ 2 * (n ! + 1) ≤ n ^ 2 * (n + 1) ^ n := Nat.mul_le_mul_left _ h1'
  have h4 : n ^ 2 * (n + 1) ^ n < (n + 1) ^ 2 * (n + 1) ^ n := mul_lt_mul_of_pos_right h2 hP
  calc n ^ 2 * (n ! + 1) ≤ n ^ 2 * (n + 1) ^ n := h3
    _ < (n + 1) ^ 2 * (n + 1) ^ n := h4
    _ = (n + 1) ^ (n + 2) := by ring

/-! ### Products `∏ (a + b * (k + 1))` (Davis, Lemmas 4.6–4.7) -/

/-- Davis 1973, Lemma 4.6. -/
theorem prod_range_modEq_pow_mul_descFactorial {a b q N : ℕ} (h : b * q ≡ a [MOD N]) (y : ℕ) :
    ∏ k ∈ range y, (a + b * (k + 1)) ≡ b ^ y * (q + y).descFactorial y [MOD N] := by
  have e1 : (q + y).descFactorial y = ∏ i ∈ range y, (q + 1 + i) := by
    rw [Nat.add_descFactorial_eq_ascFactorial, Nat.ascFactorial_eq_prod_range]
  have hb' : b ^ y = ∏ i ∈ range y, b := by simp
  have e2 : b ^ y * ∏ i ∈ range y, (q + 1 + i) = ∏ i ∈ range y, (b * q + b * (i + 1)) := by
    rw [hb', ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [e1, e2]
  exact (Nat.ModEq.prod fun i _ => (h.add_right (b * (i + 1)))).symm

/-- The bound `∏ k < y, (a + b * (k + 1)) < b * (a + b * y) ^ y + 1` of Davis 1973, Lemma 4.7. -/
theorem prod_range_add_mul_lt {a b : ℕ} (hb : 0 < b) (y : ℕ) :
    ∏ k ∈ range y, (a + b * (k + 1)) < b * (a + b * y) ^ y + 1 := by
  have h1 : ∏ k ∈ range y, (a + b * (k + 1)) ≤ (a + b * y) ^ y := by
    have h := Finset.prod_le_pow_card (range y) (fun k => a + b * (k + 1)) (a + b * y) ?_
    · simpa using h
    · intro k hk
      have hk' : k < y := Finset.mem_range.mp hk
      exact Nat.add_le_add_left (Nat.mul_le_mul_left b (by omega)) a
  have h2 : (a + b * y) ^ y ≤ b * (a + b * y) ^ y := Nat.le_mul_of_pos_left _ hb
  exact Nat.lt_add_one_iff.mpr (h1.trans h2)

/-- `b * q ≡ a [MOD b * X + 1]` is solvable, since `b * X ^ 2` is an inverse of `b` modulo
`b * X + 1`. -/
theorem exists_mul_modEq_mul_add_one (a b X : ℕ) : ∃ q, b * q ≡ a [MOD b * X + 1] :=
  ⟨a * (b * X) * X, Nat.modEq_iff_dvd.2 ⟨a * (1 - b * X), by push_cast; ring⟩⟩

/-- The product `∏ k ∈ range y, (a + b * (k + 1))` is the unique residue below
`N = b * (a + b * y) ^ y + 1` congruent to `b ^ y * (q + y).descFactorial y`, where
`b * q ≡ a [MOD N]` (Davis 1973, proof of Lemma 4.7). -/
theorem prod_range_add_mul_eq_iff {a b y z : ℕ} (hb : 0 < b) :
    ∏ k ∈ range y, (a + b * (k + 1)) = z ↔
      ∃ q, b * q ≡ a [MOD b * (a + b * y) ^ y + 1] ∧ z < b * (a + b * y) ^ y + 1 ∧
        z ≡ b ^ y * (q + y).descFactorial y [MOD b * (a + b * y) ^ y + 1] := by
  have hlt := prod_range_add_mul_lt (a := a) hb y
  constructor
  · rintro rfl
    obtain ⟨q, hq⟩ := exists_mul_modEq_mul_add_one a b ((a + b * y) ^ y)
    exact ⟨q, hq, hlt, prod_range_modEq_pow_mul_descFactorial hq y⟩
  · rintro ⟨q, hq, hz, hzm⟩
    have h1 := prod_range_modEq_pow_mul_descFactorial hq y
    exact ((hzm.trans h1.symm).eq_of_lt_of_lt hz hlt).symm

end Nat

namespace Dioph

variable {α : Type} {f g h : (α → ℕ) → ℕ}

/-- The binomial coefficient is a Diophantine function (Davis 1973, Lemma 4.3). -/
theorem choose_dioph (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => (f v).choose (g v) := by
  have e : (fun v => (f v).choose (g v)) =
      fun v => (2 ^ f v + 1 + 1) ^ f v / (2 ^ f v + 1) ^ g v % (2 ^ f v + 1) :=
    funext fun v => Nat.choose_eq_add_one_pow_div_pow_mod (Nat.lt_succ_self _) (g v)
  rw [e]
  have du : DiophFn fun v => 2 ^ f v + 1 :=
    add_dioph (pow_dioph (const_dioph 2) df) (const_dioph 1)
  exact mod_dioph (div_dioph (pow_dioph (add_dioph du (const_dioph 1)) df) (pow_dioph du dg)) du

/-- The factorial is a Diophantine function (Davis 1973, Lemma 4.5). -/
theorem factorial_dioph (df : DiophFn f) : DiophFn fun v => (f v)! := by
  have e : (fun v => (f v)!) =
      fun v => ((f v + 1) ^ (f v + 2)) ^ f v / ((f v + 1) ^ (f v + 2)).choose (f v) :=
    funext fun v => Nat.factorial_eq_pow_div_choose (Nat.sq_mul_factorial_add_one_lt (f v))
  rw [e]
  have dr : DiophFn fun v => (f v + 1) ^ (f v + 2) :=
    pow_dioph (add_dioph df (const_dioph 1)) (add_dioph df (const_dioph 2))
  exact div_dioph (pow_dioph dr df) (choose_dioph dr df)

/-- The descending factorial is a Diophantine function. -/
theorem descFactorial_dioph (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => (f v).descFactorial (g v) := by
  have e : (fun v => (f v).descFactorial (g v)) = fun v => (g v)! * (f v).choose (g v) :=
    funext fun v => Nat.descFactorial_eq_factorial_mul_choose _ _
  rw [e]
  exact mul_dioph (factorial_dioph dg) (choose_dioph df dg)

/-- The product `∏ k ∈ range y, (a + b * (k + 1))` is a Diophantine function of `a`, `b`, `y`
(Davis 1973, Lemma 4.7). -/
theorem prod_range_dioph (df : DiophFn f) (dg : DiophFn g) (dh : DiophFn h) :
    DiophFn fun v => ∏ k ∈ range (h v), (f v + g v * (k + 1)) := by
  -- The graph lives on `Option α → ℕ`: `w none` is the value, `w ∘ some` the arguments.
  have df' : DiophFn fun w : Option α → ℕ => f (w ∘ some) := reindex_diophFn some df
  have dg' : DiophFn fun w : Option α → ℕ => g (w ∘ some) := reindex_diophFn some dg
  have dh' : DiophFn fun w : Option α → ℕ => h (w ∘ some) := reindex_diophFn some dh
  have dz : DiophFn fun w : Option α → ℕ => w none := proj_dioph none
  have dN : DiophFn fun w : Option α → ℕ =>
      g (w ∘ some) * (f (w ∘ some) + g (w ∘ some) * h (w ∘ some)) ^ h (w ∘ some) + 1 :=
    add_dioph (mul_dioph dg' (pow_dioph (add_dioph df' (mul_dioph dg' dh')) dh')) (const_dioph 1)
  -- The existential part lives on `Option (Option α) → ℕ`: `s none` is `q`, `s ∘ some` is `w`.
  have dE : Dioph {w : Option α → ℕ | ∃ q,
      g (w ∘ some) * q ≡ f (w ∘ some)
        [MOD g (w ∘ some) * (f (w ∘ some) + g (w ∘ some) * h (w ∘ some)) ^ h (w ∘ some) + 1] ∧
      w none < g (w ∘ some) * (f (w ∘ some) + g (w ∘ some) * h (w ∘ some)) ^ h (w ∘ some) + 1 ∧
      w none ≡ g (w ∘ some) ^ h (w ∘ some) * (q + h (w ∘ some)).descFactorial (h (w ∘ some))
        [MOD g (w ∘ some) * (f (w ∘ some) + g (w ∘ some) * h (w ∘ some)) ^ h (w ∘ some) + 1]} := by
    have dq : DiophFn fun s : Option (Option α) → ℕ => s none := proj_dioph none
    have dN'' := reindex_diophFn some dN
    have df'' := reindex_diophFn some df'
    have dg'' := reindex_diophFn some dg'
    have dh'' := reindex_diophFn some dh'
    have dz'' := reindex_diophFn some dz
    exact ex1_dioph ((modEq_dioph (mul_dioph dg'' dq) df'' dN'').inter
      ((lt_dioph dz'' dN'').inter (modEq_dioph dz''
        (mul_dioph (pow_dioph dg'' dh'') (descFactorial_dioph (add_dioph dq dh'') dh'')) dN'')))
  have dG := ((eq_dioph dg' (const_dioph 0)).inter (eq_dioph dz (pow_dioph df' dh'))).union
    ((lt_dioph (const_dioph 0) dg').inter dE)
  refine ext dG fun w => ?_
  change _ ↔ ∏ k ∈ range (h (w ∘ some)), (f (w ∘ some) + g (w ∘ some) * (k + 1)) = w none
  rcases Nat.eq_zero_or_pos (g (w ∘ some)) with h0 | hpos
  · simp [h0, eq_comm]
  · rw [Nat.prod_range_add_mul_eq_iff hpos]
    simp [hpos.ne', hpos]

end Dioph
