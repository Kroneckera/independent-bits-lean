/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Primrec.List
public import Mathlib.Algebra.Order.Group.Unbundled.Int

/-!
# Integer arithmetic is primitive recursive

`ℤ` is coded by `Encodable.encode = Equiv.intEquivNat`: `n ↦ 2 n` and `-(n + 1) ↦ 2 n + 1`. So the
positive part `c ↦ c.toNat` and the negative part `c ↦ (-c).toNat` are read off the parity and the
half of the code (`Primrec.int_toNat`, `Primrec.int_neg_toNat`), and the cast from `ℕ` doubles the
code (`Primrec.int_natCast`). Writing each integer as the difference of its two parts, the
difference of two naturals as an integer (`Primrec.int_natCast_sub`), the sum, the negation, the
difference, the product, the absolute value, the order, the powers of naturals and the sums and
products of lists of integers are primitive recursive. So are Euclidean division (by cases on the
signs, from division of naturals) and the sign.
-/

@[expose] public section

namespace Primrec

/-- The positive part of an integer is primitive recursive. -/
theorem int_toNat : Primrec Int.toNat :=
  (Primrec.cond (nat_bodd.comp Primrec.encode) (const 0)
    (nat_div2.comp Primrec.encode)).of_eq fun c => by
    rcases c with m | m
    · change (bif Nat.bodd (2 * m) then 0 else Nat.div2 (2 * m)) = m
      simp [Nat.bodd_mul, Nat.div2_val]
    · change (bif Nat.bodd (2 * m + 1) then 0 else Nat.div2 (2 * m + 1)) = 0
      simp [Nat.bodd_mul]

/-- The negative part of an integer is primitive recursive. -/
theorem int_neg_toNat : Primrec fun c : ℤ => (-c).toNat :=
  (Primrec.cond (nat_bodd.comp Primrec.encode) (succ.comp (nat_div2.comp Primrec.encode))
    (const 0)).of_eq fun c => by
    rcases c with m | m
    · change (bif Nat.bodd (2 * m) then Nat.div2 (2 * m) + 1 else 0) = (-(m : ℤ)).toNat
      simp [Nat.bodd_mul]
    · change (bif Nat.bodd (2 * m + 1) then Nat.div2 (2 * m + 1) + 1 else 0) =
        (-Int.negSucc m).toNat
      simp [Nat.bodd_mul, Nat.div2_val, Int.neg_negSucc]

/-- The cast `ℕ → ℤ` is primitive recursive: the code of `n` is `2 n`. -/
theorem int_natCast : Primrec fun n : ℕ => (n : ℤ) :=
  encode_iff.1 <| (nat_mul.comp (const 2) Primrec.id).of_eq fun _ => rfl

/-- `n ↦ -n`, from `ℕ` to `ℤ`, is primitive recursive: the code of `-n` is `2 n - 1`. -/
private theorem int_neg_natCast : Primrec fun n : ℕ => -(n : ℤ) :=
  encode_iff.1 <| (nat_sub.comp (nat_mul.comp (const 2) Primrec.id) (const 1)).of_eq fun n => by
    change 2 * n - 1 = Equiv.intEquivNat (-(n : ℤ))
    rcases n with _ | n
    · rfl
    · rw [show -((n + 1 : ℕ) : ℤ) = Int.negSucc n from rfl]
      simp [Equiv.intEquivNat, Equiv.intEquivNatSumNat]
      omega

/-- The difference of two naturals, as an integer, is primitive recursive. -/
theorem int_natCast_sub : Primrec₂ fun a b : ℕ => (a - b : ℤ) :=
  (ite (nat_le.comp snd fst) (int_natCast.comp (nat_sub.comp fst snd))
    (int_neg_natCast.comp (nat_sub.comp snd fst))).of_eq fun _ => by
    dsimp only
    split_ifs <;> omega

/-- The sum of integers is primitive recursive. -/
theorem int_add : Primrec₂ fun a b : ℤ => a + b :=
  (int_natCast_sub.comp (nat_add.comp (int_toNat.comp fst) (int_toNat.comp snd))
    (nat_add.comp (int_neg_toNat.comp fst) (int_neg_toNat.comp snd))).of_eq fun _ => by
    dsimp only
    omega

/-- Negation of integers is primitive recursive. -/
theorem int_neg : Primrec fun c : ℤ => -c :=
  (int_natCast_sub.comp int_neg_toNat int_toNat).of_eq fun _ => by omega

/-- The difference of integers is primitive recursive. -/
theorem int_sub : Primrec₂ fun a b : ℤ => a - b :=
  (int_natCast_sub.comp (nat_add.comp (int_toNat.comp fst) (int_neg_toNat.comp snd))
    (nat_add.comp (int_neg_toNat.comp fst) (int_toNat.comp snd))).of_eq fun _ => by
    dsimp only
    omega

/-- The product of integers is primitive recursive: `a * b` is computed from the positive and
negative parts of `a` and `b`. -/
theorem int_mul : Primrec₂ fun a b : ℤ => a * b := by
  have hp := int_toNat
  have hn := int_neg_toNat
  refine (int_natCast_sub.comp
    (nat_add.comp (nat_mul.comp (hp.comp fst) (hp.comp snd))
      (nat_mul.comp (hn.comp fst) (hn.comp snd)))
    (nat_add.comp (nat_mul.comp (hp.comp fst) (hn.comp snd))
      (nat_mul.comp (hn.comp fst) (hp.comp snd)))).of_eq fun x => ?_
  push_cast
  conv_rhs => rw [← Int.toNat_sub_toNat_neg x.1, ← Int.toNat_sub_toNat_neg x.2]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega

/-- The absolute value of an integer, as a natural number, is primitive recursive. -/
theorem int_natAbs : Primrec Int.natAbs :=
  (nat_add.comp int_toNat int_neg_toNat).of_eq Int.toNat_add_toNat_neg_eq_natAbs

/-- The absolute value of an integer is primitive recursive. -/
theorem int_abs : Primrec fun c : ℤ => |c| :=
  (int_natCast.comp int_natAbs).of_eq Int.natCast_natAbs

/-- The order `≤` on integers is primitive recursive. -/
theorem int_le : PrimrecRel fun a b : ℤ => a ≤ b :=
  (nat_le.comp (nat_add.comp (int_toNat.comp fst) (int_neg_toNat.comp snd))
    (nat_add.comp (int_toNat.comp snd) (int_neg_toNat.comp fst))).of_eq fun _ => by omega

/-- The order `<` on integers is primitive recursive. -/
theorem int_lt : PrimrecRel fun a b : ℤ => a < b :=
  (int_le.comp snd fst).not.of_eq fun _ => not_le

/-- The integer cast of a power of a natural number is primitive recursive. -/
theorem int_natCast_pow : Primrec₂ fun b k : ℕ => (b : ℤ) ^ k :=
  (int_natCast.comp₂ (Primrec₂.unpaired'.1 Nat.Primrec.pow : Primrec₂ fun b k : ℕ => b ^ k)).of_eq
    fun b k => Int.natCast_pow b k

/-- The sum of a list of integers is primitive recursive. -/
theorem int_list_sum : Primrec (List.sum : List ℤ → ℤ) :=
  list_sum_of_add int_add

/-- The product of a list of integers is primitive recursive. -/
theorem int_list_prod : Primrec (List.prod : List ℤ → ℤ) :=
  list_prod_of_mul int_mul

/-- Euclidean division of integers, as a case split on a zero divisor and on the signs. -/
private theorem int_div_eq_cases (a b : ℤ) :
    a / b = if b = 0 then 0
      else if 0 ≤ a then (if 0 ≤ b then ((a.natAbs / b.natAbs : ℕ) : ℤ)
        else -((a.natAbs / b.natAbs : ℕ) : ℤ))
      else if 0 < b then -(((a.natAbs - 1) / b.natAbs : ℕ) : ℤ) - 1
      else ((a.natAbs - 1) / b.natAbs : ℕ) + 1 := by
  by_cases hb : b = 0
  · simp [hb]
  rcases a with m | m <;> rcases b with n | n
  · have hn : n ≠ 0 := fun h => hb (by simp [h])
    simp [hn]
  · rw [Int.ofNat_ediv_negSucc]
    simp
  · have hn : n ≠ 0 := fun h => hb (by simp [h])
    simp only [Int.ofNat_eq_natCast]
    rw [Int.negSucc_ediv m (Int.natCast_pos.2 (Nat.pos_of_ne_zero hn))]
    simp only [neg_add_rev, Int.reduceNeg, Int.natCast_eq_zero, Int.negSucc_not_nonneg,
      ↓reduceIte, Int.natCast_pos, Int.natAbs_negSucc, Nat.succ_eq_add_one, add_tsub_cancel_right,
      Int.natAbs_natCast, Int.natCast_ediv, hn, Nat.pos_of_ne_zero hn]
    exact (add_comm _ _).trans (sub_eq_add_neg _ _).symm
  · rw [Int.negSucc_ediv_negSucc]
    simp

/-- The integer quotient `a.natAbs / b.natAbs`, cast to `ℤ`, is primitive recursive. -/
private theorem int_div_abs : Primrec fun p : ℤ × ℤ => ((p.1.natAbs / p.2.natAbs : ℕ) : ℤ) :=
  int_natCast.comp (nat_div.comp (int_natAbs.comp fst) (int_natAbs.comp snd))

/-- The natural quotient `(a.natAbs - 1) / b.natAbs` is primitive recursive. -/
private theorem int_div_abs_pred : Primrec fun p : ℤ × ℤ => (p.1.natAbs - 1) / p.2.natAbs :=
  nat_div.comp (nat_sub.comp (int_natAbs.comp fst) (const 1)) (int_natAbs.comp snd)

/-- Euclidean division of integers is primitive recursive. -/
theorem int_div : Primrec₂ ((· / ·) : ℤ → ℤ → ℤ) :=
  (Primrec.ite (Primrec.eq.comp snd (const 0)) (const 0)
    (Primrec.ite (int_le.comp (const 0) fst)
      (Primrec.ite (int_le.comp (const 0) snd) int_div_abs (int_neg.comp int_div_abs))
      (Primrec.ite (int_lt.comp (const 0) snd)
        (int_sub.comp (int_neg.comp (int_natCast.comp int_div_abs_pred)) (const 1))
        (int_add.comp (int_natCast.comp int_div_abs_pred) (const 1))))).of_eq
    fun p => (int_div_eq_cases p.1 p.2).symm

/-- The sign of an integer is primitive recursive. -/
theorem int_sign : Primrec Int.sign :=
  (Primrec.ite (int_lt.comp (const 0) Primrec.id) (const 1)
    (Primrec.ite (Primrec.eq.comp Primrec.id (const 0)) (const 0) (const (-1)))).of_eq fun z => by
    rcases lt_trichotomy 0 z with h | rfl | h
    · simp [h, Int.sign_eq_one_of_pos h]
    · simp
    · simp [not_lt.2 h.le, h.ne, Int.sign_eq_neg_one_of_neg h]

end Primrec
