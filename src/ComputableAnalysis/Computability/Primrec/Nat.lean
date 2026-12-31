/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Nat.Count
public import Mathlib.Data.Nat.Size
public import ComputableAnalysis.Computability.Rat.Bridge

/-!
# Primitive recursive functions on naturals: powers, digits, gcd and enumerations of sets

Exponentiation is primitive recursive (Mathlib's `Nat.Primrec.pow`, stated for `Primrec₂`), and so
are the binary digits. The greatest common divisor is primitive recursive (as the greatest common
divisor below the sum of the arguments, by bounded search). The `n`-th element, in increasing
order, of an infinite primitive recursive set `s ⊆ ℕ` (`Nat.Subtype.ofNat s n`) is primitive
recursive as soon as a primitive recursive bound with more than `n` elements of `s` below it is
known: it is the greatest `x` below the bound with at most `n` elements of `s` below `x`.

## Main statements

* `Primrec.nat_pow`: `(a, b) ↦ a ^ b` is primitive recursive.
* `Primrec.nat_testBit`: `(a, b) ↦ a.testBit b` is primitive recursive.
* `Primrec.nat_size`: the number of binary digits is primitive recursive.
* `Primrec.nat_gcd`: `Nat.gcd` is primitive recursive.
* `Primrec.nat_count`: `Nat.count p` is primitive recursive for a primitive recursive `p`.
* `Nat.Subtype.count_ofNat`: there are `n` elements of `s` below its `n`-th element.
* `Primrec.nat_subtype_ofNat`: the enumeration of `s` in increasing order is primitive recursive,
  given a primitive recursive bound.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter I (bounded
  search).
* `Mathlib/Logic/Denumerable.lean`, section `Nat.Subtype`.
-/

@[expose] public section

namespace Nat.Subtype

/-- There are exactly `n` elements of `s` below the `n`-th element of `s`. -/
theorem count_ofNat (s : Set ℕ) [DecidablePred (· ∈ s)] [Infinite s] (n : ℕ) :
    Nat.count (· ∈ s) (Nat.Subtype.ofNat s n) = n := by
  have h := @Denumerable.encode_ofNat s (Nat.Subtype.denumerable s) n
  rw [Nat.Subtype.denumerable_encode, Nat.Subtype.denumerable_ofNat] at h
  exact h

end Nat.Subtype

namespace Primrec

/-- Exponentiation of naturals is primitive recursive. -/
theorem nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

/-- The binary digits of a natural number are primitive recursive. -/
theorem nat_testBit : Primrec₂ Nat.testBit :=
  (Primrec.eq.comp (nat_mod.comp (nat_div.comp fst (nat_pow.comp (const 2) snd)) (const 2))
    (const 1)).decide.of_eq fun _ => Nat.testBit_eq_decide_div_mod_eq.symm

/-- The number of binary digits is primitive recursive. -/
theorem nat_size : Primrec Nat.size := by
  have h : PrimrecRel fun k n : ℕ => 2 ^ k ≤ n :=
    nat_le.comp (nat_pow.comp (const 2) fst) snd
  refine (list_length.comp (h.listFilter.comp (list_range.comp succ) Primrec.id)).of_eq fun n => ?_
  have hle : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  have hf : ((List.range (n + 1)).filter fun k => decide (2 ^ k ≤ n)).toFinset =
      Finset.range n.size := by
    ext k
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Finset.mem_range, ← Nat.lt_size]
    omega
  have h := congrArg Finset.card hf
  rwa [List.toFinset_card_of_nodup (List.nodup_range.filter _), Finset.card_range] at h

/-- Divisibility `d ∣ a`, as a relation between `a` and `d`, is primitive recursive. -/
private theorem nat_dvd_rel : PrimrecRel fun (a d : ℕ) => d ∣ a :=
  PrimrecPred.of_eq (Primrec.eq.comp (nat_mod.comp fst snd) (const 0))
    fun _ => Nat.dvd_iff_mod_eq_zero.symm

/-- Being a common divisor of a pair of naturals is a primitive recursive relation. -/
private theorem nat_common_dvd_rel :
    PrimrecRel fun (x : ℕ × ℕ) (d : ℕ) => d ∣ x.1 ∧ d ∣ x.2 :=
  PrimrecPred.and (nat_dvd_rel.comp (fst.comp fst) snd) (nat_dvd_rel.comp (snd.comp fst) snd)

/-- The gcd is the largest common divisor not exceeding the sum of the two numbers. -/
private theorem nat_gcd_eq_findGreatest (a b : ℕ) :
    Nat.gcd a b = Nat.findGreatest (fun d => d ∣ a ∧ d ∣ b) (a + b) := by
  symm
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, fun _ => ⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · exact le_trans (Nat.gcd_le_left b ha) (Nat.le_add_right a b)
  · rintro k hk hkn ⟨h1, h2⟩
    rcases Nat.eq_zero_or_pos (Nat.gcd a b) with h0 | hpos
    · have := Nat.gcd_eq_zero_iff.1 h0
      omega
    · exact absurd (Nat.le_of_dvd hpos (Nat.dvd_gcd h1 h2)) (by omega)

/-- The greatest common divisor of two naturals is primitive recursive. -/
theorem nat_gcd : Primrec₂ Nat.gcd :=
  (nat_findGreatest (f := fun x : ℕ × ℕ => x.1 + x.2)
    (p := fun (x : ℕ × ℕ) (d : ℕ) => d ∣ x.1 ∧ d ∣ x.2) (nat_add.comp fst snd)
    nat_common_dvd_rel).of_eq fun x => (nat_gcd_eq_findGreatest x.1 x.2).symm

/-- Counting the naturals below `m` with a primitive recursive property is primitive recursive. -/
theorem nat_count {p : ℕ → Prop} [DecidablePred p] (hp : PrimrecPred p) : Primrec (Nat.count p) :=
  (list_length.comp ((listFilter hp).comp list_range)).of_eq fun m => by
    rw [Nat.count, List.countP_eq_length_filter]

/-- The `n`-th element (in increasing order) of an infinite primitive recursive set of naturals
is primitive recursive, provided a primitive recursive `b` with more than `n` elements of the set
below `b n` is known. -/
theorem nat_subtype_ofNat {s : Set ℕ} [DecidablePred (· ∈ s)] [Infinite s]
    (hs : PrimrecPred (· ∈ s)) {b : ℕ → ℕ} (hb : Primrec b)
    (hsb : ∀ n, n < Nat.count (· ∈ s) (b n)) :
    Primrec fun n => (Nat.Subtype.ofNat s n : ℕ) := by
  have hp : PrimrecRel fun n x => Nat.count (· ∈ s) x ≤ n :=
    nat_le.comp ((nat_count hs).comp snd) fst
  refine (nat_findGreatest hb hp).of_eq fun n => ?_
  have hyc := Nat.Subtype.count_ofNat s n
  have hy1 : Nat.count (· ∈ s) (Nat.Subtype.ofNat s n + 1) = n + 1 := by
    rw [Nat.count_succ_eq_succ_count (p := (· ∈ s)) (Nat.Subtype.ofNat s n).property, hyc]
  have hyb : (Nat.Subtype.ofNat s n : ℕ) < b n := by
    by_contra h
    have := Nat.count_monotone (· ∈ s) (not_lt.1 h)
    have := hsb n
    omega
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hyb.le, fun _ => hyc.le, fun k hk _ hkn => ?_⟩
  have := Nat.count_monotone (· ∈ s) (a := (Nat.Subtype.ofNat s n : ℕ) + 1) hk
  omega

end Primrec
