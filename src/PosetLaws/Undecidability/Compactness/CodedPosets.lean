/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Compactness.Statements
public import PosetLaws.Undecidability.Compactness.Enumeration
public import PosetLaws.Undecidability.Compactness.RationalTest
public import ComputableAnalysis.Computability.Primrec.List
public import ComputableAnalysis.Computability.Primrec.Nat

/-!
# Coded posets and the tables of maps into them

Outline: GUIDE.md §7.

Statement in words: a poset code `c` (a size `m` and a list of order pairs on `Fin m`) is valid
iff three bounded tests on its list pass (`isPartialOrder_iff`), a decidable and primitive
recursive predicate (`primrecPred_isPartialOrder`). Every finite poset `P` is order isomorphic,
through its numbering `Fintype.equivFin P`, to the poset of its code (`posetCodeOf`,
`posetCodeIso`), and rational vectors on `P` and on `ℕ` are renumbered along it by primitive
recursive maps (`RatVec.ofNat`, `RatVec.toNat`, `onPoset_comp_posetCodeIso`,
`onPoset_toNat_comp_posetCodeIso`). More generally a rational vector on `ℕ` is read on `P`
through any map `f : P → ℕ` (`RatVec.comap`, `RatVec.toFun_comap`, `primrec_ratVec_comap`).
A map `f : Cube N → c.Poset h` is given by its table, the list of the numbers of its values in
the binary numbering of the cube (`codedTableOf`). The tables are the lists of length `2 ^ N`
with entries `< m` (`List.listsOver`, `List.mem_listsOver`), and a table is the table of a monotone
map iff it passes the digit test against the coded relation (`TableMono`; `tableMono_codedTableOf`,
`exists_codedTableOf_eq`). The rational vector of a table, one term `(a, 1)` for each entry `a`
over the denominator `2 ^ N` (`tableVec`), is the fair image law of the map
(`onPoset_tableVec_codedTableOf`). The list of the tables and the vector are primitive recursive
(`Primrec.list_listsOver`, `primrec_tableVec`).
-/

@[expose] public section

open Finset Primrec

namespace PosetLaws.Undecidability

/-! ### Valid codes -/

namespace PosetCode

/-- The poset of a code `c` has `c.1` elements. -/
theorem card_poset (c : PosetCode) (h : c.IsPartialOrder) : Fintype.card (c.Poset h) = c.1 :=
  Fintype.card_fin c.1

/-- Validity of a code as three bounded tests on its list. -/
theorem isPartialOrder_iff (c : PosetCode) : c.IsPartialOrder ↔
    (∀ i < c.1, (i, i) ∈ c.2) ∧
      (∀ i < c.1, ∀ j < c.1, (i, j) ∈ c.2 → (j, i) ∈ c.2 → i = j) ∧
        ∀ i < c.1, ∀ j < c.1, ∀ k < c.1, (i, j) ∈ c.2 → (j, k) ∈ c.2 → (i, k) ∈ c.2 := by
  simp only [PosetCode.IsPartialOrder, PosetCode.le, Fin.forall_iff, Fin.ext_iff]

instance : DecidablePred PosetCode.IsPartialOrder := fun c =>
  have _ : ∀ i j : ℕ, Decidable ((i, j) ∈ c.2 → (j, i) ∈ c.2 → i = j) := fun _ _ => inferInstance
  have _ : ∀ i j k : ℕ, Decidable ((i, j) ∈ c.2 → (j, k) ∈ c.2 → (i, k) ∈ c.2) :=
    fun _ _ _ => inferInstance
  decidable_of_iff _ (isPartialOrder_iff c).symm

end PosetCode

open PrimrecRel in
/-- Validity of a code is primitive recursive. -/
theorem primrecPred_isPartialOrder : PrimrecPred PosetCode.IsPartialOrder := by
  have hmem := PrimrecRel.list_mem (α := ℕ × ℕ)
  -- reflexivity, in the context `(c, i)`
  have hR : PrimrecRel fun (c : PosetCode) (i : ℕ) => (i, i) ∈ c.2 :=
    hmem.comp (snd.pair snd) (snd.comp fst)
  -- antisymmetry, in the context `((c, i), j)`
  have hA : PrimrecRel fun (y : PosetCode × ℕ) (j : ℕ) =>
      (y.2, j) ∈ y.1.2 → (j, y.2) ∈ y.1.2 → y.2 = j := by
    have hc : Primrec fun w : (PosetCode × ℕ) × ℕ => w.1.1.2 := snd.comp (fst.comp fst)
    have hi : Primrec fun w : (PosetCode × ℕ) × ℕ => w.1.2 := snd.comp fst
    exact ((hmem.comp (hi.pair snd) hc).not.or ((hmem.comp (snd.pair hi) hc).not.or
      (Primrec.eq.comp hi snd))).of_eq fun _ => by simp only [imp_iff_not_or]
  have hA' : PrimrecRel fun (c : PosetCode) (i : ℕ) =>
      ∀ j < c.1, (i, j) ∈ c.2 → (j, i) ∈ c.2 → i = j :=
    forall_lt_comp (fst.comp fst) hA
  -- transitivity, in the context `(((c, i), j), k)`
  have hT : PrimrecRel fun (y : (PosetCode × ℕ) × ℕ) (k : ℕ) =>
      (y.1.2, y.2) ∈ y.1.1.2 → (y.2, k) ∈ y.1.1.2 → (y.1.2, k) ∈ y.1.1.2 := by
    have hc : Primrec fun w : ((PosetCode × ℕ) × ℕ) × ℕ => w.1.1.1.2 :=
      snd.comp (fst.comp (fst.comp fst))
    have hi : Primrec fun w : ((PosetCode × ℕ) × ℕ) × ℕ => w.1.1.2 := snd.comp (fst.comp fst)
    have hj : Primrec fun w : ((PosetCode × ℕ) × ℕ) × ℕ => w.1.2 := snd.comp fst
    exact ((hmem.comp (hi.pair hj) hc).not.or ((hmem.comp (hj.pair snd) hc).not.or
      (hmem.comp (hi.pair snd) hc))).of_eq fun _ => by simp only [imp_iff_not_or]
  have hT' : PrimrecRel fun (y : PosetCode × ℕ) (j : ℕ) =>
      ∀ k < y.1.1, (y.2, j) ∈ y.1.2 → (j, k) ∈ y.1.2 → (y.2, k) ∈ y.1.2 :=
    forall_lt_comp (fst.comp (fst.comp fst)) hT
  have hT'' : PrimrecRel fun (c : PosetCode) (i : ℕ) =>
      ∀ j < c.1, ∀ k < c.1, (i, j) ∈ c.2 → (j, k) ∈ c.2 → (i, k) ∈ c.2 :=
    forall_lt_comp (fst.comp fst) hT'
  exact ((forall_lt_comp fst hR).and ((forall_lt_comp fst hA').and
    (forall_lt_comp fst hT''))).of_eq fun c => (PosetCode.isPartialOrder_iff c).symm

/-! ### The code of a finite poset -/

section Fixed

variable (P : Type*) [PartialOrder P] [Fintype P]

open Classical in
/-- The code of a finite poset numbered by `Fintype.equivFin`. -/
noncomputable def posetCodeOf : PosetCode :=
  (Fintype.card P, ((univ.filter fun ij : Fin (Fintype.card P) × Fin (Fintype.card P) =>
    (Fintype.equivFin P).symm ij.1 ≤ (Fintype.equivFin P).symm ij.2).toList.map
      fun ij => ((ij.1 : ℕ), (ij.2 : ℕ))))

variable {P} in
/-- The code of `P` relates two numbers iff the elements they number are ordered. -/
theorem mem_posetCodeOf {i j : Fin (Fintype.card P)} :
    ((i : ℕ), (j : ℕ)) ∈ (posetCodeOf P).2 ↔
      (Fintype.equivFin P).symm i ≤ (Fintype.equivFin P).symm j := by
  simp only [posetCodeOf, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, hab, ha, hb⟩
    rwa [Fin.val_injective ha, Fin.val_injective hb] at hab
  · intro hij
    exact ⟨(i, j), hij, rfl, rfl⟩

/-- The code of a finite poset is valid. -/
theorem isPartialOrder_posetCodeOf : (posetCodeOf P).IsPartialOrder :=
  ⟨fun _ => mem_posetCodeOf.2 le_rfl,
    fun _ _ hij hji => (Fintype.equivFin P).symm.injective
      (le_antisymm (mem_posetCodeOf.1 hij) (mem_posetCodeOf.1 hji)),
    fun _ _ _ hij hjk => mem_posetCodeOf.2 ((mem_posetCodeOf.1 hij).trans (mem_posetCodeOf.1 hjk))⟩

/-- The numbering of `P` as an order isomorphism onto the poset of its code. -/
noncomputable def posetCodeIso : P ≃o (posetCodeOf P).Poset (isPartialOrder_posetCodeOf P) where
  toEquiv := Fintype.equivFin P
  map_rel_iff' {a b} := by
    change (((Fintype.equivFin P a : ℕ)), ((Fintype.equivFin P b : ℕ))) ∈ (posetCodeOf P).2 ↔ a ≤ b
    rw [mem_posetCodeOf, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end Fixed

/-! ### Renumbering rational vectors -/

section Numbering

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- A rational vector on `ℕ` read on `P` through a map `f : P → ℕ`: one term `(a, num q (f a))`
for each `a : P`, over `den q`, so that the value at `a` is the value of `q` at `f a`
(`RatVec.toFun_comap`). -/
noncomputable def RatVec.comap (f : P → ℕ) (q : RatVec ℕ) : RatVec P :=
  ((univ : Finset P).toList.map fun a => (a, q.num (f a)), q.den)

/-- A rational vector read through `f` takes the values of the vector at the images. -/
theorem RatVec.toFun_comap (f : P → ℕ) (q : RatVec ℕ) (a : P) :
    (q.comap f).toFun a = q.toFun (f a) := by
  have h : (((univ : Finset P).toList.map fun b => (b, q.num (f b))).filter fun t => t.1 = a) =
      [(a, q.num (f a))] := by
    rw [List.filter_map]
    change ((univ : Finset P).toList.filter (· = a)).map _ = _
    rw [List.filter_eq, (nodup_toList _).count_of_mem (mem_toList.2 (mem_univ a))]
    rfl
  rw [RatVec.toFun_eq_num_div_den]
  simp only [RatVec.toFun, RatVec.comap, h, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]

omit [DecidableEq P] in
/-- Reading a rational vector through a map is primitive recursive. -/
theorem primrec_ratVec_comap [Primcodable P] (f : P → ℕ) : Primrec (RatVec.comap f) :=
  ((list_map (const _) (snd.pair (primrec_ratVec_num.comp fst ((dom_finite f).comp snd))).to₂).pair
    primrec_ratVec_den).of_eq fun _ => rfl

variable (P) in
/-- A rational vector on `ℕ` read on `P` through the numbering `Fintype.equivFin P`. -/
noncomputable def RatVec.ofNat (q : RatVec ℕ) : RatVec P :=
  q.comap fun a => (Fintype.equivFin P a : ℕ)

/-- A rational vector on `P` written on `ℕ` through the numbering `Fintype.equivFin P`. -/
noncomputable def RatVec.toNat (q : RatVec P) : RatVec ℕ :=
  (q.1.map fun t => ((Fintype.equivFin P t.1 : ℕ), t.2), q.2)

/-- A rational vector read on `P` takes the values of the vector at the numbers. -/
theorem RatVec.toFun_ofNat (q : RatVec ℕ) (a : P) :
    (RatVec.ofNat P q).toFun a = q.toFun (Fintype.equivFin P a) :=
  RatVec.toFun_comap _ q a

/-- A rational vector written on `ℕ` takes its values at the numbers. -/
theorem RatVec.toFun_toNat (q : RatVec P) (a : P) :
    (RatVec.toNat q).toFun (Fintype.equivFin P a) = q.toFun a := by
  simp [RatVec.toFun, RatVec.toNat, List.filter_map, Function.comp_def, Fin.val_inj]

omit [DecidableEq P] in
/-- Reading a rational vector on `P` is primitive recursive. -/
theorem primrec_ratVec_ofNat [Primcodable P] : Primrec (RatVec.ofNat P) :=
  primrec_ratVec_comap _

omit [DecidableEq P] in
/-- Writing a rational vector on `ℕ` is primitive recursive. -/
theorem primrec_ratVec_toNat [Primcodable P] : Primrec (RatVec.toNat (P := P)) :=
  (list_map fst (((dom_finite fun a : P => (Fintype.equivFin P a : ℕ)).comp
    (fst.comp snd)).pair (snd.comp snd)).to₂).pair snd

variable [PartialOrder P]

theorem onPoset_comp_posetCodeIso (q : RatVec ℕ) :
    q.onPoset (posetCodeOf P) (isPartialOrder_posetCodeOf P) ∘ posetCodeIso P =
      (RatVec.ofNat P q).toFun :=
  funext fun a => (RatVec.toFun_ofNat q a).symm

theorem onPoset_toNat_comp_posetCodeIso (q : RatVec P) :
    (RatVec.toNat q).onPoset (posetCodeOf P) (isPartialOrder_posetCodeOf P) ∘ posetCodeIso P =
      q.toFun :=
  funext fun a => RatVec.toFun_toNat q a

end Numbering

/-! ### Tables over `ℕ` -/

/-- The rational vector of a table of length `2 ^ N`: one term `(a, 1)` for each entry `a`, over
the denominator `2 ^ N`. -/
def tableVec (N : ℕ) (t : List ℕ) : RatVec ℕ :=
  (t.map fun a => (a, 1), 2 ^ N)

/-- The rational vector of a table is primitive recursive. -/
theorem primrec_tableVec : Primrec₂ tableVec :=
  (list_map snd (snd.pair (const (1 : ℤ))).to₂).pair (Primrec.nat_pow.comp (const 2) fst)

/-- The rational vector of a table counts the entries. -/
theorem toFun_tableVec (N : ℕ) (t : List ℕ) (a : ℕ) :
    (tableVec N t).toFun a = (t.count a : ℝ) / 2 ^ N := by
  have hsum : (((t.map fun b => (b, (1 : ℤ))).filter fun x => x.1 = a).map
      fun x => (x.2 : ℝ)).sum = t.count a := by
    induction t with
    | nil => simp
    | cons b s ih => by_cases hb : b = a <;> simp [hb, ih, add_comm]
  rw [RatVec.toFun, tableVec, hsum, Nat.cast_pow, Nat.cast_ofNat]

section Coded

variable {c : PosetCode} {h : c.IsPartialOrder} {N : ℕ}

/-- The table of a map `Cube N → c.Poset h`, as a list of naturals. -/
def codedTableOf (f : Cube N → c.Poset h) : List ℕ :=
  (tableOf f).map fun a => Fin.val (n := c.1) a

theorem length_codedTableOf (f : Cube N → c.Poset h) : (codedTableOf f).length = 2 ^ N :=
  (List.length_map _).trans (length_tableOf f)

/-- The map read from the table of `f` gives the numbers of the values of `f`. -/
theorem tableFun_codedTableOf (f : Cube N → c.Poset h) :
    tableFun N (codedTableOf f) = fun ω => Fin.val (n := c.1) (f ω) :=
  (congrArg (tableFun N) (List.map_ofFn)).trans
    (tableFun_tableOf fun ω => Fin.val (n := c.1) (f ω))

theorem codedTableOf_mem_listsOver (f : Cube N → c.Poset h) :
    codedTableOf f ∈ (List.range c.1).listsOver (2 ^ N) := by
  refine List.mem_listsOver.2 ⟨length_codedTableOf f, fun a ha => List.mem_range.2 ?_⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
  exact Fin.isLt (n := c.1) x

/-- The table of a monotone map passes the digit test of the coded relation. -/
theorem tableMono_codedTableOf {f : Cube N → c.Poset h} (hf : Monotone f) :
    TableMono (fun a b => (a, b) ∈ c.2) N (codedTableOf f) :=
  forall_le_tableFun_iff.1 fun _ _ hω => by
    rw [tableFun_codedTableOf]
    exact hf hω

/-- The rational vector of the table of a map is its fair image law. -/
theorem onPoset_tableVec_codedTableOf (f : Cube N → c.Poset h) :
    (tableVec N (codedTableOf f)).onPoset c h = fairImageLaw f := by
  funext v
  have hc : (codedTableOf f).count (Fin.val (n := c.1) v) = (tableOf f).count v :=
    List.count_map_of_injective _ _ Fin.val_injective v
  change (tableVec N (codedTableOf f)).toFun (Fin.val (n := c.1) v) = _
  rw [toFun_tableVec, hc, ← empiricalLaw_tableOf, empiricalLaw, length_tableOf, Nat.cast_pow,
    Nat.cast_ofNat]

/-- A table passing the digit test is the table of a monotone map. -/
theorem exists_codedTableOf_eq {t : List ℕ} (ht : t ∈ (List.range c.1).listsOver (2 ^ N))
    (hm : TableMono (fun a b => (a, b) ∈ c.2) N t) :
    ∃ f : Cube N → c.Poset h, Monotone f ∧ codedTableOf f = t := by
  obtain ⟨hlen, hlt⟩ := List.mem_listsOver.1 ht
  let f : Cube N → c.Poset h := fun ω => (⟨tableFun N t ω, List.mem_range.1 <| hlt _ <| by
    rw [tableFun, List.getI_eq_getElem _ (hlen.symm ▸ (Cube.equivFin N ω).isLt)]
    exact List.getElem_mem _⟩ : Fin c.1)
  refine ⟨f, fun ω ω' hω => forall_le_tableFun_iff.2 hm ω ω' hω, ?_⟩
  exact (List.map_ofFn).trans (tableOf_tableFun hlen)

end Coded

end PosetLaws.Undecidability
