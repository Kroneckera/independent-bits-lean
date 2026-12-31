/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Ring
public import ComputableAnalysis.Computability.Rat.Basic

/-!
# Rational arithmetic is primitive recursive

For Mathlib's `Primcodable ℚ`, the field operations, the order, the lattice operations, the
absolute value, natural powers, `n ↦ 2⁻ⁿ`, floor and ceiling, and sums and products of lists of
rationals are primitive recursive. Each operation is written in terms of numerators and
denominators and `Rat.divInt` (`ComputableAnalysis.Computability.Rat.Basic`), so no proof here
looks at the code of a rational.

## Main statements

* `Primrec.rat_add`, `rat_neg`, `rat_sub`, `rat_mul`, `rat_inv`, `rat_div`.
* `Primrec.rat_le`, `rat_lt` (`PrimrecRel`), `rat_max`, `rat_min`, `rat_abs`.
* `Primrec.rat_pow`, `rat_inv_two_pow`, `rat_floor`, `rat_ceil`, `rat_list_sum`,
  `rat_list_prod`.
* `Rat.listMin`: the least entry of a list, primitive recursive (`Primrec.rat_listMin`).

## References

* `Mathlib/Data/Rat/Defs.lean` (arithmetic on numerators and denominators).
-/

@[expose] public section

namespace Primrec

/-- Sum of rationals in terms of numerators and denominators. -/
private theorem rat_add_eq (q r : ℚ) :
    q + r = Rat.divInt (q.num * r.den + r.num * q.den) ((q.den * r.den : ℕ) : ℤ) := by
  rw [Rat.add_num_den]
  congr 1
  ring

/-- Addition of rationals is primitive recursive. -/
theorem rat_add : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ) :=
  (rat_divInt.comp
    (int_add.comp (int_mul.comp (rat_num.comp fst) (int_natCast.comp (rat_den.comp snd)))
      (int_mul.comp (rat_num.comp snd) (int_natCast.comp (rat_den.comp fst))))
    (int_natCast.comp (nat_mul.comp (rat_den.comp fst) (rat_den.comp snd)))).of_eq
    fun p => (rat_add_eq p.1 p.2).symm

/-- Negation of rationals is primitive recursive. -/
theorem rat_neg : Primrec (Neg.neg : ℚ → ℚ) :=
  (rat_divInt.comp (int_neg.comp rat_num) (int_natCast.comp rat_den)).of_eq fun q =>
    (Rat.neg_def q).symm

/-- Subtraction of rationals is primitive recursive. -/
theorem rat_sub : Primrec₂ ((· - ·) : ℚ → ℚ → ℚ) :=
  (rat_add.comp fst (rat_neg.comp snd)).of_eq fun _ => (sub_eq_add_neg _ _).symm

/-- Product of rationals in terms of numerators and denominators. -/
private theorem rat_mul_eq (q r : ℚ) :
    q * r = Rat.divInt (q.num * r.num) ((q.den * r.den : ℕ) : ℤ) := by
  conv_lhs => rw [← Rat.num_divInt_den q, ← Rat.num_divInt_den r]
  rw [Rat.divInt_mul_divInt, Nat.cast_mul]

/-- Multiplication of rationals is primitive recursive. -/
theorem rat_mul : Primrec₂ ((· * ·) : ℚ → ℚ → ℚ) :=
  (rat_divInt.comp (int_mul.comp (rat_num.comp fst) (rat_num.comp snd))
    (int_natCast.comp (nat_mul.comp (rat_den.comp fst) (rat_den.comp snd)))).of_eq
    fun p => (rat_mul_eq p.1 p.2).symm

/-- Inversion of rationals is primitive recursive. -/
theorem rat_inv : Primrec (Inv.inv : ℚ → ℚ) :=
  (rat_divInt.comp (int_natCast.comp rat_den) rat_num).of_eq fun q => by
    conv_rhs => rw [← Rat.num_divInt_den q]
    rw [Rat.inv_divInt]

/-- Division of rationals is primitive recursive. -/
theorem rat_div : Primrec₂ ((· / ·) : ℚ → ℚ → ℚ) :=
  (rat_mul.comp fst (rat_inv.comp snd)).of_eq fun _ => (div_eq_mul_inv _ _).symm

/-- The order `≤` on rationals is primitive recursive. -/
theorem rat_le : PrimrecRel ((· ≤ ·) : ℚ → ℚ → Prop) :=
  PrimrecPred.of_eq
    (int_le.comp (int_mul.comp (rat_num.comp fst) (int_natCast.comp (rat_den.comp snd)))
      (int_mul.comp (rat_num.comp snd) (int_natCast.comp (rat_den.comp fst))))
    fun p => (Rat.le_iff p.1 p.2).symm

/-- The order `<` on rationals is primitive recursive. -/
theorem rat_lt : PrimrecRel ((· < ·) : ℚ → ℚ → Prop) :=
  (rat_le.comp snd fst).not.of_eq fun _ => not_le

/-- The maximum of two rationals is primitive recursive. -/
theorem rat_max : Primrec₂ (max : ℚ → ℚ → ℚ) :=
  (Primrec.ite (rat_le.comp fst snd) snd fst).of_eq fun _ => by
    split_ifs with h
    · exact (max_eq_right h).symm
    · exact (max_eq_left (le_of_not_ge h)).symm

/-- The minimum of two rationals is primitive recursive. -/
theorem rat_min : Primrec₂ (min : ℚ → ℚ → ℚ) :=
  (Primrec.ite (rat_le.comp fst snd) fst snd).of_eq fun _ => by
    split_ifs with h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (le_of_not_ge h)).symm

/-- The absolute value of a rational is primitive recursive. -/
theorem rat_abs : Primrec fun q : ℚ => |q| :=
  (rat_max.comp Primrec.id rat_neg).of_eq fun _ => rfl

/-- Powers of a rational as the `n`-fold iterate of multiplication by it. -/
private theorem rat_pow_eq_iterate (q : ℚ) (n : ℕ) : (fun x => x * q)^[n] 1 = q ^ n := by
  induction n with
  | zero => simp only [Function.iterate_zero, id_eq, pow_zero]
  | succ k ih => simp only [Function.iterate_succ_apply', ih, pow_succ]

/-- Natural powers of rationals are primitive recursive. -/
theorem rat_pow : Primrec₂ ((· ^ ·) : ℚ → ℕ → ℚ) :=
  (nat_iterate (f := fun a : ℚ × ℕ => a.2) (g := fun _ => (1 : ℚ))
    (h := fun a x => x * a.1) snd (const 1)
    (rat_mul.comp snd (fst.comp fst))).of_eq fun a => rat_pow_eq_iterate a.1 a.2

/-- `n ↦ 2⁻ⁿ` is primitive recursive. -/
theorem rat_inv_two_pow : Primrec fun n : ℕ => ((2 : ℚ) ^ n)⁻¹ :=
  rat_inv.comp (rat_pow.comp (const 2) Primrec.id)

/-- The floor of a rational is primitive recursive. -/
theorem rat_floor : Primrec (Int.floor : ℚ → ℤ) :=
  (int_div.comp rat_num (int_natCast.comp rat_den)).of_eq fun _ => Rat.floor_def'.symm

/-- The ceiling of a rational is primitive recursive. -/
theorem rat_ceil : Primrec (Int.ceil : ℚ → ℤ) :=
  (int_neg.comp (rat_floor.comp rat_neg)).of_eq fun q => by simp [Int.floor_neg]

/-- The sum of a list of rationals is primitive recursive. -/
theorem rat_list_sum : Primrec (List.sum : List ℚ → ℚ) :=
  list_sum_of_add rat_add

/-- The product of a list of rationals is primitive recursive. -/
theorem rat_list_prod : Primrec (List.prod : List ℚ → ℚ) :=
  list_prod_of_mul rat_mul

end Primrec

/-! ### The least entry of a list -/

namespace Rat

/-- The least entry of a list of rationals; `0` for the empty list. -/
def listMin (l : List ℚ) : ℚ :=
  l.min?.getD 0

/-- The least entry belongs to a nonempty list. -/
theorem listMin_mem {l : List ℚ} (hl : l ≠ []) : listMin l ∈ l := by
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 (List.min?_eq_none_iff.not.2 hl)
  rw [listMin, hm, Option.getD_some]
  exact List.min?_mem hm

/-- The least entry is below every entry. -/
theorem listMin_le {l : List ℚ} {x : ℚ} (hx : x ∈ l) : listMin l ≤ x := by
  obtain ⟨m, hm⟩ :=
    Option.ne_none_iff_exists'.1 (List.min?_eq_none_iff.not.2 (List.ne_nil_of_mem hx))
  rw [listMin, hm, Option.getD_some]
  exact (List.min?_eq_some_iff.1 hm).2 x hx

/-- The least entry of the empty list is `0`. -/
@[simp]
theorem listMin_nil : listMin [] = 0 :=
  rfl

end Rat

/-- The least entry of a list of rationals is primitive recursive. -/
theorem Primrec.rat_listMin : Primrec Rat.listMin :=
  Primrec.option_getD.comp (Primrec.list_min? Primrec.rat_min) (Primrec.const 0)
