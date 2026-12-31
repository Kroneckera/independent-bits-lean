/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Computability.Primrec.List
public import ComputableAnalysis.Computability.Primrec.Int
public import ComputableAnalysis.Computability.Primrec.Nat

/-!
# The numerator and denominator of a rational are primitive recursive

Mathlib codes `ℚ` by `Primcodable.ofDenumerable ℚ`: the code of `q` is the rank of its raw code
`Nat.pair (encode q.num) q.den` (`Rat.instEncodable`) among all raw codes. This file proves that
the numerator, the denominator and `Rat.divInt` are primitive recursive for this coding, using the
two lemmas of `ComputableAnalysis.Computability.Rat.Bridge` that unfold the rank. It is the only
file of the library that reasons about the code of a rational: everything else reaches `ℚ`
through the lemmas below.

The raw codes form a primitive recursive set (`0 < d` and `n.natAbs` coprime to `d`). The `n`-th
rational has the `n`-th raw code (`Primrec.nat_subtype_ofNat`, with the bound `pair n 1 + 1`); the
code of `n /. d` is the number of raw codes below the raw code of its normal form.

## Main statements

* `Primrec.rat_num`, `Primrec.rat_den`: numerator and denominator.
* `Primrec.rat_divInt`: the rational `n / d` of two integers.
* `Primrec.rat_intCast`, `Primrec.rat_natCast`: the casts from `ℤ` and `ℕ`.

## References

* `Mathlib/Data/Rat/Encodable.lean`, `Mathlib/Data/Rat/Denumerable.lean`,
  `Mathlib/Logic/Denumerable.lean` (the coding of `ℚ`).
-/

@[expose] public section

open Encodable

namespace Primrec

/-- The integer coded by the first component of the raw code of `q` is `q.num`. -/
private theorem rat_ofNat_unpair_encode_fst (q : ℚ) :
    Denumerable.ofNat ℤ (@encode ℚ Rat.instEncodable q).unpair.1 = q.num := by
  change Denumerable.ofNat ℤ (Nat.pair (encode q.num) q.den).unpair.1 = q.num
  rw [Nat.unpair_pair]
  exact Denumerable.ofNat_encode q.num

/-- The second component of the raw code of `q` is `q.den`. -/
private theorem rat_unpair_encode_snd (q : ℚ) :
    (@encode ℚ Rat.instEncodable q).unpair.2 = q.den := by
  change (Nat.pair (encode q.num) q.den).unpair.2 = q.den
  rw [Nat.unpair_pair]

/-- A natural is a raw code of a rational iff its second component is positive and coprime to the
absolute value of the integer coded by its first component. -/
private theorem rat_mem_range_encode_iff (r : ℕ) :
    r ∈ Set.range (@encode ℚ Rat.instEncodable) ↔
      0 < r.unpair.2 ∧ Nat.gcd (Denumerable.ofNat ℤ r.unpair.1).natAbs r.unpair.2 = 1 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [rat_ofNat_unpair_encode_fst, rat_unpair_encode_snd]
    exact ⟨q.den_pos, q.reduced⟩
  · rintro ⟨h0, h1⟩
    refine ⟨⟨Denumerable.ofNat ℤ r.unpair.1, r.unpair.2, h0.ne', h1⟩, ?_⟩
    change Nat.pair (encode (Denumerable.ofNat ℤ r.unpair.1)) r.unpair.2 = r
    rw [show encode (Denumerable.ofNat ℤ r.unpair.1) = r.unpair.1 from
      Denumerable.encode_ofNat _, Nat.pair_unpair]

/-- Being a raw code of a rational is primitive recursive. -/
private theorem primrecPred_mem_range_rat_encode :
    PrimrecPred (· ∈ Set.range (@encode ℚ Rat.instEncodable)) :=
  (PrimrecPred.and (nat_lt.comp (const 0) (snd.comp unpair))
    (Primrec.eq.comp (nat_gcd.comp (int_natAbs.comp ((Primrec.ofNat ℤ).comp (fst.comp unpair)))
      (snd.comp unpair)) (const 1))).of_eq fun r => (rat_mem_range_encode_iff r).symm

/-- The raw code of the `n`-th rational of `Primcodable ℚ` is primitive recursive in `n`. -/
private theorem rat_encode_ofNat :
    Primrec fun n => @encode ℚ Rat.instEncodable (Denumerable.ofNat ℚ n) := by
  let _ : DecidablePred (· ∈ Set.range (@encode ℚ Rat.instEncodable)) :=
    decidableRangeEncode ℚ
  have _ : Infinite (Set.range (@encode ℚ Rat.instEncodable)) :=
    Infinite.of_injective _ (Equiv.ofInjective _ Encodable.encode_injective).injective
  have hmem : ∀ k, Nat.pair k 1 ∈ Set.range (@encode ℚ Rat.instEncodable) := fun k =>
    (rat_mem_range_encode_iff _).2 (by simp [Nat.unpair_pair])
  have hsb : ∀ n, n < Nat.count (· ∈ Set.range (@encode ℚ Rat.instEncodable))
      (Nat.pair n 1 + 1) := by
    intro n
    induction n with
    | zero => rw [Nat.count_succ_eq_succ_count (p := (· ∈ _)) (hmem 0)]; omega
    | succ n ih =>
      have h := Nat.count_monotone (· ∈ Set.range (@encode ℚ Rat.instEncodable))
        (a := Nat.pair n 1 + 1) (Nat.pair_lt_pair_left 1 (Nat.lt_add_one n))
      rw [Nat.count_succ_eq_succ_count (p := (· ∈ _)) (hmem (n + 1))]
      omega
  refine (nat_subtype_ofNat (b := fun n => Nat.pair n 1 + 1) primrecPred_mem_range_rat_encode
    (nat_add.comp (Primrec₂.natPair.comp Primrec.id (const 1)) (const 1)) hsb).of_eq
    fun n => ?_
  rw [← Nat.Subtype.denumerable_ofNat]
  rw [show Denumerable.ofNat ℚ n = (equivRangeEncode ℚ).symm (@Denumerable.ofNat _
      (Nat.Subtype.denumerable (Set.range (@encode ℚ Rat.instEncodable))) n) from
    @Denumerable.ofEquiv_ofNat _ _ (Nat.Subtype.denumerable _) _ n]
  exact (congrArg Subtype.val ((equivRangeEncode ℚ).apply_symm_apply _)).symm

/-- The numerator of a rational number is primitive recursive (for `Primcodable ℚ`). -/
theorem rat_num : Primrec Rat.num :=
  ofNat_iff.2 (((Primrec.ofNat ℤ).comp (fst.comp (unpair.comp rat_encode_ofNat))).of_eq
    fun _ => rat_ofNat_unpair_encode_fst _)

/-- The denominator of a rational number is primitive recursive. -/
theorem rat_den : Primrec Rat.den :=
  ofNat_iff.2 ((snd.comp (unpair.comp rat_encode_ofNat)).of_eq fun _ => rat_unpair_encode_snd _)

/-- `Rat.divInt`, the rational `n / d` from integers `n` and `d`, is primitive recursive. -/
theorem rat_divInt : Primrec₂ Rat.divInt := by
  let _ : DecidablePred (· ∈ Set.range (@encode ℚ Rat.instEncodable)) :=
    decidableRangeEncode ℚ
  have _ : Infinite (Set.range (@encode ℚ Rat.instEncodable)) :=
    Infinite.of_injective _ (Equiv.ofInjective _ Encodable.encode_injective).injective
  have henc : ∀ q : ℚ, @encode ℚ Primcodable.toEncodable q =
      Nat.count (· ∈ Set.range (@encode ℚ Rat.instEncodable)) (@encode ℚ Rat.instEncodable q) :=
    fun q =>
    Nat.Subtype.denumerable_encode _ ((equivRangeEncode ℚ) q)
  have hg : Primrec fun p : ℤ × ℤ => Int.gcd p.2 p.1 :=
    (nat_gcd.comp (int_natAbs.comp snd) (int_natAbs.comp fst)).of_eq fun _ => rfl
  have hN : Primrec fun p : ℤ × ℤ => (Rat.divInt p.1 p.2).num :=
    (int_div.comp (int_mul.comp (int_sign.comp snd) fst) (int_natCast.comp hg)).of_eq
      fun p => (Rat.num_divInt p.1 p.2).symm
  have hD : Primrec fun p : ℤ × ℤ => (Rat.divInt p.1 p.2).den :=
    (Primrec.ite (Primrec.eq.comp snd (const 0)) (const 1)
      (nat_div.comp (int_natAbs.comp snd) hg)).of_eq fun p => (Rat.den_divInt p.1 p.2).symm
  have hcode :
      Primrec fun p : ℤ × ℤ => @encode ℚ Primcodable.toEncodable (Rat.divInt p.1 p.2) :=
    ((nat_count primrecPred_mem_range_rat_encode).comp
      (Primrec₂.natPair.comp (Primrec.encode.comp hN) hD)).of_eq fun p => (henc _).symm
  exact Primrec.encode_iff.1 hcode

/-- The cast `ℤ → ℚ` is primitive recursive. -/
theorem rat_intCast : Primrec (Int.cast : ℤ → ℚ) :=
  (rat_divInt.comp Primrec.id (const 1)).of_eq fun z => by simp

/-- The cast `ℕ → ℚ` is primitive recursive. -/
theorem rat_natCast : Primrec (Nat.cast : ℕ → ℚ) :=
  (rat_intCast.comp int_natCast).of_eq fun n => by simp

end Primrec
