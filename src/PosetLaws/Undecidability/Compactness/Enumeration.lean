/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Compactness.FairReadings
public import ComputableAnalysis.Computability.Primrec.List
public import ComputableAnalysis.Computability.Primrec.Nat
public import Mrdp.NumberTheory.Dioph.REPred
public import Mathlib.Data.List.GetD

/-!
# The open sets meeting the closure of the finite image laws are computably enumerable

Outline: GUIDE.md §6.10.

Statement in words: let `P` be a nonempty finite poset and `U a`, for instances `a`, open sets
of laws on `P` whose membership is decided computably on the empirical laws of lists (the law of
a uniformly chosen entry, `empiricalLaw`). Then the instances whose open set meets `U(P)` form a
computably enumerable set (`rePred_exists_mem_closure_finiteImageLaws`).
Route: an open set meets `U(P)` iff it contains the fair image law of a monotone map
`f : Cube k → P` (`exists_monotone_fairImageLaw_mem`). Such a map is given by its table, the
list of its values in the order of the binary numbering of `Cube k` (`tableOf`, read back by
`tableFun`), whose empirical law is the fair image law (`empiricalLaw_tableOf`,
`fairImageLaw_tableFun`). Monotonicity of a table is a bounded test of binary digits
(`TableMono`, `monotone_tableFun_iff`), primitive recursive in the table
(`primrecPred_tableMono`).
So the instances are the projection of a computable predicate of the instance and a table.
-/

@[expose] public section

open Finset Primrec

namespace PosetLaws.Undecidability

variable {P : Type*}

/-! ### Empirical laws and tables -/

/-- The empirical law of a list: the law of a uniformly chosen entry. -/
noncomputable def empiricalLaw [DecidableEq P] (t : List P) (v : P) : ℝ :=
  t.count v / t.length

/-- The table of a map `Cube k → P`: its values in the order of the binary numbering. -/
def tableOf {k : ℕ} (f : Cube k → P) : List P :=
  List.ofFn fun i => f ((Cube.equivFin k).symm i)

/-- The map `Cube k → P` read from a table: `ω` reads the entry at its binary number. -/
def tableFun [Inhabited P] (k : ℕ) (t : List P) (ω : Cube k) : P :=
  t.getI (Cube.equivFin k ω)

/-- A table of a map on `Cube k` has `2 ^ k` entries. -/
theorem length_tableOf {k : ℕ} (f : Cube k → P) : (tableOf f).length = 2 ^ k :=
  List.length_ofFn

/-- The empirical law of the table of a map is its fair image law. -/
theorem empiricalLaw_tableOf [DecidableEq P] {k : ℕ} (f : Cube k → P) :
    empiricalLaw (tableOf f) = fairImageLaw f := by
  funext v
  rw [empiricalLaw, fairImageLaw, length_tableOf, tableOf, List.count_ofFn,
    card_equiv (Cube.equivFin k).symm (t := {ω | f ω = v}) fun _ => by simp]
  rw [Nat.cast_pow, Nat.cast_ofNat]

section Inhabited

variable [Inhabited P]

/-- Reading the table of a map gives the map back. -/
theorem tableFun_tableOf {k : ℕ} (f : Cube k → P) : tableFun k (tableOf f) = f := by
  funext ω
  simp [tableFun, tableOf, List.getI_eq_getElem]

/-- A list of length `2 ^ k` is the table of the map read from it. -/
theorem tableOf_tableFun {k : ℕ} {t : List P} (ht : t.length = 2 ^ k) :
    tableOf (tableFun k t) = t :=
  List.ext_getElem (by simp [ht, length_tableOf]) fun _ _ h => by
    simp [tableOf, tableFun, List.getI_eq_getElem _ h]

/-- A table of length `2 ^ k` lists the values of a map whose fair reading law is its empirical
law. -/
theorem fairImageLaw_tableFun [DecidableEq P] {k : ℕ} {t : List P} (ht : t.length = 2 ^ k) :
    fairImageLaw (tableFun k t) = empiricalLaw t := by
  rw [← empiricalLaw_tableOf, tableOf_tableFun ht]

/-- The digit test of a table for a relation `r`: entry `i` is related to entry `j` whenever the
binary digits of `i < 2 ^ k` lie below those of `j < 2 ^ k`. -/
def TableMono (r : P → P → Prop) (k : ℕ) (t : List P) : Prop :=
  ∀ i < 2 ^ k, ∀ j < 2 ^ k, (∀ b < k, i.testBit b ≤ j.testBit b) → r (t.getI i) (t.getI j)

instance (r : P → P → Prop) [DecidableRel r] (k : ℕ) : DecidablePred (TableMono r k) :=
  fun _ => inferInstanceAs (Decidable (∀ i < 2 ^ k, ∀ j < 2 ^ k, _))

/-- The map read from a table relates comparable points of the cube iff the table passes the
digit test. -/
theorem forall_le_tableFun_iff {r : P → P → Prop} {k : ℕ} {t : List P} :
    (∀ ω ω' : Cube k, ω ≤ ω' → r (tableFun k t ω) (tableFun k t ω')) ↔ TableMono r k t := by
  constructor
  · intro h i hi j hj hij
    simpa [tableFun] using h _ _ (Cube.equivFin_symm_le_iff.2 hij :
      (Cube.equivFin k).symm ⟨i, hi⟩ ≤ (Cube.equivFin k).symm ⟨j, hj⟩)
  · intro h ω ω' hωω'
    rw [← (Cube.equivFin k).symm_apply_apply ω, ← (Cube.equivFin k).symm_apply_apply ω',
      Cube.equivFin_symm_le_iff] at hωω'
    exact h _ (Cube.equivFin k ω).isLt _ (Cube.equivFin k ω').isLt hωω'

/-- Monotonicity of a table is its digit test for the order. -/
theorem monotone_tableFun_iff [Preorder P] {k : ℕ} {t : List P} :
    Monotone (tableFun k t) ↔ TableMono (· ≤ ·) k t :=
  forall_le_tableFun_iff

/-- The digit test is primitive recursive in a parameter `a`, the dimension and the table, for a
relation `r a` primitive recursive in the parameter and the pair of entries. -/
theorem primrecPred_tableMono {α : Type*} [Primcodable α] [Primcodable P]
    {r : α → P → P → Prop} (hr : PrimrecPred fun x : α × P × P => r x.1 x.2.1 x.2.2) :
    PrimrecPred fun x : (α × ℕ) × List P => TableMono (r x.1.1) x.1.2 x.2 := by
  have hB : PrimrecRel ((· ≤ ·) : Bool → Bool → Prop) := ⟨inferInstance, dom_finite _⟩
  -- the digit test over `b < k` and the body, in the context `((x, i), j)`
  have hD : PrimrecRel fun (y : ((((α × ℕ) × List P) × ℕ) × ℕ)) (b : ℕ) =>
      y.1.2.testBit b ≤ y.2.testBit b :=
    hB.comp (Primrec.nat_testBit.comp (snd.comp (fst.comp fst)) snd)
      (Primrec.nat_testBit.comp (snd.comp fst) snd)
  have hbody : PrimrecRel fun (y : ((α × ℕ) × List P) × ℕ) (j : ℕ) =>
      (∀ b < y.1.1.2, y.2.testBit b ≤ j.testBit b) → r y.1.1.1 (y.1.2.getI y.2) (y.1.2.getI j) :=
    ((PrimrecRel.forall_lt_comp (snd.comp (fst.comp (fst.comp fst))) hD).not.or
      (hr.comp ((fst.comp (fst.comp (fst.comp fst))).pair
        ((list_getI.comp (snd.comp (fst.comp fst)) (snd.comp fst)).pair
          (list_getI.comp (snd.comp (fst.comp fst)) snd))))).of_eq fun _ => imp_iff_not_or.symm
  -- the bounded quantifiers over `j < 2 ^ k` and `i < 2 ^ k`
  exact PrimrecRel.forall_lt_comp (Primrec.nat_pow.comp (const 2) (snd.comp fst))
    (PrimrecRel.forall_lt_comp
      (Primrec.nat_pow.comp (const 2) (snd.comp (fst.comp fst))) hbody)

end Inhabited

/-! ### Enumeration -/

/-- **The open sets meeting `U(P)` are computably enumerable**: if membership of the empirical
laws of nonempty lists in open sets `U a` is decidable, the instances `a` whose open set meets the
closure of the finite image laws form a computably enumerable set. -/
theorem rePred_exists_mem_closure_finiteImageLaws {α : Type*} [Primcodable α] [PartialOrder P]
    [Finite P] [DecidableEq P] [Nonempty P] [MeasurableSpace P] [Primcodable P]
    {U : α → Set (P → ℝ)} (hU : ∀ a, IsOpen (U a)) {T : α → List P → Prop}
    (hT : ComputablePred fun x : α × List P => T x.1 x.2)
    (hTU : ∀ a t, t ≠ [] → (T a t ↔ empiricalLaw t ∈ U a)) :
    REPred fun a => ∃ ν ∈ closure (finiteImageLaws P), ν ∈ U a := by
  cases nonempty_fintype P
  inhabit P
  have hle : PrimrecPred fun x : Unit × P × P => x.2.1 ≤ x.2.2 :=
    ⟨Classical.decPred _, dom_finite _⟩
  obtain ⟨_, hM⟩ : PrimrecPred fun w : ℕ × List P =>
      w.2.length = 2 ^ w.1 ∧ TableMono (· ≤ ·) w.1 w.2 :=
    (Primrec.eq.comp (list_length.comp snd) (Primrec.nat_pow.comp (const 2) fst)).and
      ((primrecPred_tableMono (r := fun _ a b => a ≤ b) hle).comp (((const ()).pair fst).pair snd))
  obtain ⟨g, hg, hgT⟩ := ComputablePred.computable_iff.1 hT
  -- a witness is a monotone table of length `2 ^ k` passing the test
  refine (ComputablePred.exists_re (p := fun a (w : ℕ × List P) =>
    (w.2.length = 2 ^ w.1 ∧ TableMono (· ≤ ·) w.1 w.2) ∧ T a w.2)
    (ComputablePred.computable_iff.2 ⟨_, Primrec.and.to_comp.comp
      (hM.to_comp.comp Computable.snd) (hg.comp (Computable.fst.pair
        (Computable.snd.comp Computable.snd))),
      funext fun x => by simp [congrFun hgT (x.1, x.2.2)]⟩)).of_eq fun a => ⟨?_, ?_⟩
  · rintro ⟨⟨k, t⟩, ⟨ht, hmono⟩, hTa⟩
    refine ⟨_, subset_closure (fairImageLaw_mem_finiteImageLaws (monotone_tableFun_iff.2 hmono)),
      ?_⟩
    rw [fairImageLaw_tableFun ht]
    exact (hTU a t (List.ne_nil_of_length_pos (ht ▸ Nat.two_pow_pos k))).1 hTa
  · rintro ⟨ν, hν, hνU⟩
    obtain ⟨k, f, hf, hfU⟩ := exists_monotone_fairImageLaw_mem (hU a) hν hνU
    refine ⟨(k, tableOf f),
      ⟨length_tableOf f, monotone_tableFun_iff.1 ((tableFun_tableOf f).symm ▸ hf)⟩, ?_⟩
    rw [hTU a _ (List.ne_nil_of_length_pos ((length_tableOf f).symm ▸ Nat.two_pow_pos k)),
      empiricalLaw_tableOf]
    exact hfU

end PosetLaws.Undecidability
