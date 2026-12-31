/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Wildness.SamplerDefs
public import PosetLaws.Undecidability.FourPortPrice.Basic
public import ComputableAnalysis.Computability.Primrec.Int

/-!
# The fixed table of the readers

The table read by the fixed-quadratic readers: at the odd address `2i + 1` the records whose code
is in the domain of `φ_i`, and at the even address `2⟨i, n, r⟩` (for every `r`), when
`Φ(i, n) = k`, the single record `(-1, b, p)` with `b = 2^(2M(e+k+1) - 3e - 5)` and `p` the
integer nearest to `b √(k+1)` (GUIDE.md §11.8).

Outline: GUIDE.md §11.8.

## Main definitions

* `Record.IsValid`, `Record.equivValid`: a record is a valid triple `(a, b, p)`; the triples form
  a primitive recursive subset of `ℤ × ℕ × ℕ`, which gives the `Primcodable Record` instance.
* `recordsOf i`: `Rec_i`, the records whose code is in the domain of `φ_i`.
* `readScale e k`, `readNum e k`, `readRecord e k`: the record `(-1, b, p)` at the even address `e`
  that reads the value `k`.
* `fixedTable`: the table.

## Implementation notes

* `Rec_i` is the preimage of `dom φ_i` under the code `Encodable.encode` of the
  `Primcodable Record` instance, an injection with primitive recursive decoding. The readers only
  need that each c.e. set of records is some `Rec_i`, with `i` computable from an enumeration, and
  this holds (run `φ_i` on the decoding of its input).
* `p = ⌊b √(k+1) + 1/2⌋` is written `(⌊√(4 b² (k+1))⌋ + 1) / 2` with `Nat.sqrt`, which is the same
  integer and is primitive recursive. Since `b √(k+1)` is an integer or irrational, there are no
  ties.
-/

@[expose] public section

namespace PosetLaws.Undecidability.Wildness

open Set FourPortPrice

/-! ### Records as data -/

namespace Record

/-- A triple `(a, b, p)` is a valid record: `b ≥ 8`, `p ≥ 1` and `-1 ≤ a ≤ b - 1`. -/
def IsValid (x : ℤ × ℕ × ℕ) : Prop :=
  8 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ -1 ≤ x.1 ∧ x.1 < x.2.1

/-- Validity of a triple is decidable. -/
instance : DecidablePred IsValid := fun x => by
  unfold IsValid
  infer_instance

/-- Validity of a triple is primitive recursive. -/
theorem primrecPred_isValid : PrimrecPred IsValid :=
  ((Primrec.nat_le.comp (Primrec.const 8) (Primrec.fst.comp Primrec.snd)).and
    ((Primrec.nat_le.comp (Primrec.const 1) (Primrec.snd.comp Primrec.snd)).and
      ((Primrec.int_le.comp (Primrec.const (-1)) Primrec.fst).and
        (Primrec.int_lt.comp Primrec.fst
          (Primrec.int_natCast.comp (Primrec.fst.comp Primrec.snd)))))).of_eq
    fun _ => Iff.rfl

/-- Valid triples are primcodable, as a primitive recursive subtype. -/
instance : Primcodable {x : ℤ × ℕ × ℕ // IsValid x} :=
  Primcodable.subtype primrecPred_isValid

/-- A record is the same as a valid triple `(a, b, p)`. -/
def equivValid : Record ≃ {x : ℤ × ℕ × ℕ // IsValid x} where
  toFun ρ := ⟨(ρ.a, ρ.b, ρ.p), ρ.eight_le_b, ρ.one_le_p, ρ.neg_one_le_a, ρ.a_lt_b⟩
  invFun x := ⟨x.val.1, x.val.2.1, x.val.2.2, x.property.1, x.property.2.1, x.property.2.2.1,
    x.property.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Records are coded through their triples. -/
instance : Primcodable Record :=
  Primcodable.ofEquiv _ equivValid

@[simp]
theorem equivValid_apply_coe (ρ : Record) : (equivValid ρ : ℤ × ℕ × ℕ) = (ρ.a, ρ.b, ρ.p) :=
  rfl

/-- Two records with the same triple are equal. -/
@[ext]
theorem ext {ρ σ : Record} (ha : ρ.a = σ.a) (hb : ρ.b = σ.b) (hp : ρ.p = σ.p) : ρ = σ := by
  cases ρ
  cases σ
  simp_all

end Record

/-! ### The records at the odd addresses -/

/-- `Rec_i`: the records whose code is in the domain of `φ_i`. -/
def recordsOf (i : ℕ) : Set Record :=
  {ρ | (phi i (Encodable.encode ρ)).Dom}

/-- A record lies in `Rec_i` when `φ_i` halts on its code. -/
theorem mem_recordsOf {i : ℕ} {ρ : Record} :
    ρ ∈ recordsOf i ↔ (phi i (Encodable.encode ρ)).Dom :=
  Iff.rfl

/-! ### The records at the even addresses -/

/-- The scale `b = 2^(2M(e+k+1) - 3e - 5)` of the record at the even address `e` reading `k`
(`M = priceExp`). -/
def readScale (e k : ℕ) : ℕ :=
  2 ^ (2 * priceExp * (e + k + 1) - (3 * e + 5))

/-- The numerator `p = ⌊b √(k+1) + 1/2⌋`, the integer nearest to `b √(k+1)`, written
`(⌊√(4 b² (k+1))⌋ + 1) / 2`. -/
def readNum (e k : ℕ) : ℕ :=
  (Nat.sqrt (4 * readScale e k ^ 2 * (k + 1)) + 1) / 2

/-- The exponent of the scale is at least `3`. -/
theorem three_le_readScale_exp (e k : ℕ) : 3 ≤ 2 * priceExp * (e + k + 1) - (3 * e + 5) := by
  have h : 4 * (e + k + 1) ≤ priceExp * (e + k + 1) :=
    Nat.mul_le_mul_right _ four_le_priceExp
  rw [mul_assoc]
  omega

/-- The scale is at least `8`. -/
theorem eight_le_readScale (e k : ℕ) : 8 ≤ readScale e k := by
  rw [readScale]
  exact (Nat.pow_le_pow_right two_pos (three_le_readScale_exp e k)).trans_eq' (by norm_num)

/-- The numerator is at least the scale, since `k + 1 ≥ 1`. -/
theorem readScale_le_readNum (e k : ℕ) : readScale e k ≤ readNum e k := by
  have h : 2 * readScale e k ≤ Nat.sqrt (4 * readScale e k ^ 2 * (k + 1)) :=
    Nat.le_sqrt.2 (by nlinarith)
  unfold readNum
  omega

/-- The record `(-1, b, p)` at the even address `e` reading the value `k`. -/
def readRecord (e k : ℕ) : Record where
  a := -1
  b := readScale e k
  p := readNum e k
  eight_le_b := eight_le_readScale e k
  one_le_p := (Nat.one_le_iff_ne_zero.2 (by have := eight_le_readScale e k; omega)).trans
    (readScale_le_readNum e k)
  neg_one_le_a := le_rfl
  a_lt_b := by have := eight_le_readScale e k; omega

/-- The offset of the reading record is `-1`. -/
@[simp] theorem readRecord_a (e k : ℕ) : (readRecord e k).a = -1 := rfl

/-- The scale of the reading record is `readScale e k`. -/
@[simp] theorem readRecord_b (e k : ℕ) : (readRecord e k).b = readScale e k := rfl

/-- The numerator of the reading record is `readNum e k`. -/
@[simp] theorem readRecord_p (e k : ℕ) : (readRecord e k).p = readNum e k := rfl

/-- The first label of the reading record is `N_e b = 2^(2M(e+k+1))`. -/
theorem addrScale_mul_readScale (e k : ℕ) :
    addrScale e * readScale e k = 2 ^ (2 * priceExp * (e + k + 1)) := by
  have := three_le_readScale_exp e k
  rw [addrScale, readScale, ← pow_add]
  congr 1
  omega

/-! ### The table -/

/-- **The fixed table**: the pairs `(2i + 1, ρ)` with `ρ ∈ Rec_i`, and the pairs
`(2⟨i, n, r⟩, readRecord (2⟨i, n, r⟩) k)` with `Φ(i, n) = k`, for every offset `r`. -/
def fixedTable : Set (ℕ × Record) :=
  {x | (∃ i, x.1 = 2 * i + 1 ∧ x.2 ∈ recordsOf i) ∨
    ∃ i n r k, k ∈ phi i n ∧ x.1 = 2 * readAddress r i n ∧ x.2 = readRecord x.1 k}

/-- The records of the fixed table at the odd address `2i + 1` are those of `Rec_i`. -/
theorem mem_fixedTable_odd {i : ℕ} {ρ : Record} :
    (2 * i + 1, ρ) ∈ fixedTable ↔ ρ ∈ recordsOf i := by
  constructor
  · rintro (⟨i', hi, hρ⟩ | ⟨i', n, r, k, -, he, -⟩)
    · obtain rfl : i = i' := by simp only at hi; omega
      exact hρ
    · simp only at he; omega
  · exact fun h => Or.inl ⟨i, rfl, h⟩

end PosetLaws.Undecidability.Wildness
