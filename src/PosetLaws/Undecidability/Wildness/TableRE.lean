/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Wildness.Table
public import PosetLaws.Undecidability.Wildness.SamplerDefs
public import ComputableAnalysis.Computability.RE
public import Mrdp.Data.Nat.CantorPair
public import ComputableAnalysis.Computability.Primrec.Nat
public import ComputableAnalysis.Computability.Primrec.Int

/-!
# The fixed table is computably enumerable

The table `fixedTable` of the fifty-five-bit reader is computably enumerable
(`rePred_mem_fixedTable`), and so is the set of its address tuples
(`rePred_mem_tableTuples_fixedTable`); more generally the tuples of any computably enumerable
table form a computably enumerable set (`rePred_mem_tableTuples`).

The odd rows `(2i + 1, ρ)` list the records `ρ ∈ Rec_i`, the domain of `φ_i` read through the
code of `ρ`; the even rows `(2⟨r, i, n⟩, ρ_k)` list the reading records of the outputs
`k ∈ φ_i(n)`. Both are projections of computably enumerable relations, since `Φ(i, n) = φ_i(n)`
is partial computable (`partrec₂_phi`) and records, their reading records (`primrec₂_readRecord`),
the addresses (`primrec_readAddress`) and the tuples (`Record.primrec₂_tuple`) are primitive
recursive. A record is primitive recursive in a parameter when its triple `(a, b, p)` is
(`Record.primrec_of_triple`).

Outline: GUIDE.md §11.10.
-/

@[expose] public section

namespace PosetLaws.Undecidability.Wildness

/-- The triple of a record is a valid triple. -/
theorem Record.isValid_triple (ρ : Record) : Record.IsValid (ρ.a, ρ.b, ρ.p) :=
  ⟨ρ.eight_le_b, ρ.one_le_p, ρ.neg_one_le_a, ρ.a_lt_b⟩

/-- A record depends primitive recursively on a parameter when its triple does. -/
theorem Record.primrec_of_triple {α : Type*} [Primcodable α] {g : α → Record}
    (hg : Primrec fun x => ((g x).a, (g x).b, (g x).p)) : Primrec g := by
  have hv := Primrec.subtype_mk (p := Record.IsValid) (hp := Record.primrecPred_isValid)
    (h := fun x => Record.isValid_triple (g x)) hg
  exact ((Primrec.of_equiv_symm (e := Record.equivValid)).comp hv).of_eq fun x => rfl

/-- The triple of a record is primitive recursive. -/
theorem Record.primrec_triple : Primrec fun ρ : Record => (ρ.a, ρ.b, ρ.p) := by
  have h1 : Primrec (fun ρ : Record => Record.equivValid ρ) := Primrec.of_equiv
  have h2 : Primrec (fun x : {x : ℤ × ℕ × ℕ // Record.IsValid x} => x.val) := Primrec.subtypeVal
  exact (h2.comp h1).of_eq fun _ => rfl

/-- The offset `a` of a record is primitive recursive. -/
theorem Record.primrec_a : Primrec fun ρ : Record => ρ.a :=
  Primrec.fst.comp Record.primrec_triple

/-- The scale `b` of a record is primitive recursive. -/
theorem Record.primrec_b : Primrec fun ρ : Record => ρ.b :=
  Primrec.fst.comp (Primrec.snd.comp Record.primrec_triple)

/-- The numerator `p` of a record is primitive recursive. -/
theorem Record.primrec_p : Primrec fun ρ : Record => ρ.p :=
  Primrec.snd.comp (Primrec.snd.comp Record.primrec_triple)

/-- The scale of the reading record is primitive recursive. -/
theorem primrec₂_readScale : Primrec₂ readScale := by
  have hs : Primrec fun p : ℕ × ℕ => p.1 + p.2 + 1 :=
    Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd) (Primrec.const 1)
  have ht : Primrec fun p : ℕ × ℕ => 2 * FourPortPrice.priceExp * (p.1 + p.2 + 1) :=
    Primrec.nat_mul.comp (Primrec.const (2 * FourPortPrice.priceExp)) hs
  have hu : Primrec fun p : ℕ × ℕ => 3 * p.1 + 5 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst) (Primrec.const 5)
  exact (Primrec.nat_pow.comp (Primrec.const 2)
    (Primrec.nat_sub.comp ht hu)).of_eq fun _ => rfl

/-- The numerator of the reading record is primitive recursive. -/
theorem primrec₂_readNum : Primrec₂ readNum := by
  have hw : Primrec fun p : ℕ × ℕ => 4 * readScale p.1 p.2 ^ 2 * (p.2 + 1) :=
    Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec.nat_pow.comp (primrec₂_readScale.comp Primrec.fst Primrec.snd)
          (Primrec.const 2)))
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
  exact (Primrec.nat_div.comp
    (Primrec.nat_add.comp (Primrec.nat_sqrt.comp hw) (Primrec.const 1)) (Primrec.const 2)).of_eq
    fun _ => rfl

/-- The reading record is primitive recursive. -/
theorem primrec₂_readRecord : Primrec₂ readRecord :=
  Record.primrec_of_triple (((Primrec.const (-1 : ℤ)).pair
    ((primrec₂_readScale.comp Primrec.fst Primrec.snd).pair
      (primrec₂_readNum.comp Primrec.fst Primrec.snd))).of_eq fun _ => rfl)

/-- The addresses `⟨i, n, r⟩` are primitive recursive. -/
theorem primrec_readAddress : Primrec fun x : ℕ × ℕ × ℕ => readAddress x.1 x.2.1 x.2.2 :=
  (Primrec₂.cantorPair.comp
    (Primrec₂.cantorPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    Primrec.fst).of_eq fun _ => rfl

/-- `Φ(i, n) = φ_i(n)` is partial computable. -/
theorem partrec₂_phi : Partrec₂ phi :=
  Nat.Partrec.Code.eval_part.comp ((Computable.ofNat Nat.Partrec.Code).comp Computable.fst)
    Computable.snd

/-- **The fixed table is computably enumerable.** -/
theorem rePred_mem_fixedTable : REPred fun x : ℕ × Record => x ∈ fixedTable := by
  have hΦ : Partrec fun x : ℕ × Record => phi ((x.1 - 1) / 2) (Encodable.encode x.2) :=
    partrec₂_phi.comp
      (Primrec.nat_div.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))
        (Primrec.const 2)).to_comp
      (Primrec.encode.comp Primrec.snd).to_comp
  have hmod : PrimrecPred fun x : ℕ × Record => x.1 % 2 = 1 :=
    (Primrec.eq (α := ℕ)).comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
      (Primrec.const 1)
  have hodd : REPred fun x : ℕ × Record => ∃ i, x.1 = 2 * i + 1 ∧ x.2 ∈ recordsOf i := by
    refine (REPred.and (ComputablePred.to_re (PrimrecPred.computablePred hmod))
      (Partrec.dom_re hΦ)).of_eq fun x => ?_
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(x.1 - 1) / 2, by omega, h2⟩
    · rintro ⟨i, hi, h2⟩
      have h3 : (x.1 - 1) / 2 = i := by omega
      refine ⟨by omega, ?_⟩
      show (phi ((x.1 - 1) / 2) (Encodable.encode x.2)).Dom
      rw [h3]
      exact h2
  have g1 : Primrec fun z : (ℕ × Record) × (ℕ × ℕ × ℕ × ℕ) => z.2.1 :=
    Primrec.fst.comp Primrec.snd
  have g2 : Primrec fun z : (ℕ × Record) × (ℕ × ℕ × ℕ × ℕ) => z.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have g3 : Primrec fun z : (ℕ × Record) × (ℕ × ℕ × ℕ × ℕ) => z.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have g4 : Primrec fun z : (ℕ × Record) × (ℕ × ℕ × ℕ × ℕ) => z.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hΦ2 : Partrec fun p : ℕ × ℕ => phi p.1 p.2 := partrec₂_phi
  have hr := Partrec.rePred_mem hΦ2
  have hg : Computable fun z : (ℕ × Record) × (ℕ × ℕ × ℕ × ℕ) =>
      ((z.2.1, z.2.2.1), z.2.2.2.2) :=
    (Primrec.pair (Primrec.pair g1 g2) g4).to_comp
  have hkmem := hr.preimage hg
  have hra := primrec_readAddress.comp (Primrec.pair g3 (Primrec.pair g1 g2))
  have hm := Primrec.nat_mul.comp (Primrec.const 2) hra
  have hp1 := (Primrec.eq (α := ℕ)).comp (Primrec.fst.comp Primrec.fst) hm
  have heq1 := ComputablePred.to_re (PrimrecPred.computablePred hp1)
  have heq2 : REPred fun z : (ℕ × Record) × (ℕ × ℕ × ℕ × ℕ) =>
      z.1.2 = readRecord z.1.1 z.2.2.2.2 :=
    (ComputablePred.to_re (PrimrecPred.computablePred
      ((Primrec.eq (α := ℕ)).comp (Primrec.encode.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.encode.comp (primrec₂_readRecord.comp (Primrec.fst.comp Primrec.fst) g4))))).of_eq
      fun z => Encodable.encode_injective.eq_iff
  have hpair := REPred.and hkmem (REPred.and heq1 heq2)
  have heven : REPred fun x : ℕ × Record =>
      ∃ i n r k, k ∈ phi i n ∧ x.1 = 2 * readAddress r i n ∧ x.2 = readRecord x.1 k :=
    (REPred.exists (p := fun (x : ℕ × Record) (y : ℕ × ℕ × ℕ × ℕ) =>
      y.2.2.2 ∈ phi y.1 y.2.1 ∧ x.1 = 2 * readAddress y.2.2.1 y.1 y.2.1 ∧
        x.2 = readRecord x.1 y.2.2.2) hpair).of_eq fun x =>
      ⟨fun ⟨⟨i, n, r, k⟩, h⟩ => ⟨i, n, r, k, h⟩, fun ⟨i, n, r, k, h⟩ => ⟨(i, n, r, k), h⟩⟩
  exact (REPred.or hodd heven).of_eq fun x => Iff.rfl

/-- The tuple of a record at an address is primitive recursive. -/
theorem Record.primrec₂_tuple : Primrec₂ Record.tuple := by
  have ha : Primrec fun p : Record × ℕ => p.1.a := Record.primrec_a.comp Primrec.fst
  have hb : Primrec fun p : Record × ℕ => p.1.b := Record.primrec_b.comp Primrec.fst
  have hp : Primrec fun p : Record × ℕ => p.1.p := Record.primrec_p.comp Primrec.fst
  have hsc : Primrec fun p : Record × ℕ => addrScale p.2 :=
    Primrec.nat_pow.comp (Primrec.const 2)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd)
        (Primrec.const 5))
  have hc0 : Primrec fun p : Record × ℕ => (4 * ((p.1.b : ℕ) : ℤ) + p.1.a).toNat :=
    Primrec.int_toNat.comp
      (Primrec.int_add.comp (Primrec.int_mul.comp (Primrec.const (4 : ℤ))
        (Primrec.int_natCast.comp hb)) ha)
  have hc1 : Primrec fun p : Record × ℕ => addrScale p.2 * p.1.b :=
    Primrec.nat_mul.comp hsc hb
  have hc2 : Primrec fun p : Record × ℕ => addrScale p.2 * p.1.p :=
    Primrec.nat_mul.comp hsc hp
  have hc3 : Primrec fun p : Record × ℕ =>
      2 ^ (addrScale p.2 * p.1.b + addrScale p.2 * p.1.p) :=
    Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_add.comp hc1 hc2)
  have hf : ∀ i : Fin 4, Primrec fun p : Record × ℕ => Record.tuple p.1 p.2 i := by
    intro i
    fin_cases i
    exacts [hc0, hc1, hc2, hc3]
  have hv := Primrec.vector_ofFn (f := fun i (p : Record × ℕ) => Record.tuple p.1 p.2 i) hf
  exact ((Primrec.of_equiv_symm (e := (Equiv.vectorEquivFin ℕ 4).symm)).comp hv).of_eq
    fun p => funext fun i => List.Vector.get_ofFn _ _

/-- The tuples of a computably enumerable table form a computably enumerable set. -/
theorem rePred_mem_tableTuples {T : Set (ℕ × Record)} (hT : REPred fun x => x ∈ T) :
    REPred fun j => j ∈ tableTuples T := by
  have h1 : REPred fun z : (Fin 4 → ℕ) × (ℕ × Record) => z.2 ∈ T :=
    hT.preimage Computable.snd
  have h2 : REPred fun z : (Fin 4 → ℕ) × (ℕ × Record) => z.1 = z.2.2.tuple z.2.1 :=
    ComputablePred.to_re (PrimrecPred.computablePred
      ((Primrec.eq (α := Fin 4 → ℕ)).comp Primrec.fst
        (Record.primrec₂_tuple.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))))
  exact (REPred.exists (p := fun (j : Fin 4 → ℕ) (x : ℕ × Record) => x ∈ T ∧ j = x.2.tuple x.1)
    (REPred.and h1 h2)).of_eq fun j => Iff.rfl

/-- **The tuples of the fixed table form a computably enumerable set.** -/
theorem rePred_mem_tableTuples_fixedTable : REPred fun j => j ∈ tableTuples fixedTable :=
  rePred_mem_tableTuples rePred_mem_fixedTable

end PosetLaws.Undecidability.Wildness
