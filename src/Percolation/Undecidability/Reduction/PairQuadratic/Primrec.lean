/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Primrec.Int
public import ComputableAnalysis.Computability.Primrec.List
public import Percolation.Undecidability.Reduction.PairQuadratic.Compiler

/-!
# Primitive recursiveness of quadratic compilation

The table, the lexicographic insertion sort and the integer coefficients are
primitive recursive jointly in the arity, the degree bound and the polynomial.
See `GUIDE.md` §10, quadratic inequalities in pair probabilities.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws
open scoped Percolation.Partitions

namespace Percolation

local notation "sortedPairs" => List.insertionSort (fun a b : ℕ × ℕ => toLex a ≤ toLex b)


private theorem lexComparison : PrimrecRel fun a b : ℕ × ℕ => toLex a ≤ toLex b := by
  have h : PrimrecRel fun a b : ℕ × ℕ => a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 ≤ b.2 :=
    (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).or
      ((Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).and
        (Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
  exact PrimrecPred.of_eq h fun _ => Prod.Lex.toLex_le_toLex.symm

private theorem primrec_orderedInsert {α : Type*} [Primcodable α] {f : α → ℕ × ℕ}
    {g : α → List (ℕ × ℕ)} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => List.orderedInsert (fun x y => toLex x ≤ toLex y) (f a) (g a) := by
  have h := Primrec.list_rec (f := g) (g := fun a => [f a])
    (h := fun a (p : (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) =>
      if toLex (f a) ≤ toLex p.1 then f a :: p.1 :: p.2.1 else p.1 :: p.2.2) hg
    (Primrec.list_cons.comp hf (Primrec.const []))
    (Primrec.ite (lexComparison.comp (hf.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (by primrec) (by primrec))
  refine h.of_eq fun a => ?_
  induction g a with
  | nil => rw [List.orderedInsert_nil]
  | cons b l ih => rw [List.orderedInsert_cons, ← ih]

private theorem primrec_sortedPairs {α : Type*} [Primcodable α] {f : α → List (ℕ × ℕ)}
    (hf : Primrec f) : Primrec fun a => sortedPairs (f a) := by
  have h := Primrec.list_foldr (f := f) (g := fun _ => ([] : List (ℕ × ℕ)))
    (h := fun _ (p : (ℕ × ℕ) × List (ℕ × ℕ)) =>
      List.orderedInsert (fun x y => toLex x ≤ toLex y) p.1 p.2) hf (Primrec.const [])
    (primrec_orderedInsert (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  refine h.of_eq fun a => ?_
  induction f a with
  | nil => rw [List.insertionSort_nil]; rfl
  | cons x xs ih => rw [List.insertionSort_cons, ← ih]; rfl

/-- Filtering a list is a flat map with the singleton of each kept entry. -/
private theorem filter_eq_flatMap_ite {β : Type*} (l : List β) (p : β → Bool) :
    l.filter p = l.flatMap (fun b => if p b = true then [b] else []) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hpx : p x <;> simp [List.flatMap_cons, hpx, ih]

/-- Filtering a list by a primitive recursive predicate is primitive recursive. -/
@[fun_prop]
private theorem fun_listFilter {α β : Type*} [Primcodable α] [Primcodable β] {f : α → List β}
    {p : α → β → Bool} (hf : Primrec f) (hp : Primrec fun x : α × β => p x.1 x.2) :
    Primrec fun a => (f a).filter (p a) := by
  have hite : Primrec fun x : α × β => if p x.1 x.2 = true then [x.2] else [] := by
    refine Primrec.ite ⟨inferInstance, hp.of_eq fun x => by simp⟩
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])) (Primrec.const [])
  exact (Primrec.list_flatMap hf hite.to₂).of_eq fun a => (filter_eq_flatMap_ite (f a) (p a)).symm

/-- Strict comparison of natural numbers, as a Boolean, is primitive recursive. -/
@[fun_prop]
private theorem fun_decideNatLt {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => decide (f a < g a) := by
  obtain ⟨_, h⟩ :=
    (PrimrecRel.comp (f := fun a : α => f a) (g := fun a => g a) Primrec.nat_lt hf hg)
  exact h.of_eq fun a => decide_eq_decide.2 Iff.rfl

/-- The off-diagonal pairs are primitive recursive in the number of labels. -/
@[fun_prop]
private theorem fun_offDiagPairs {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => offDiagPairs (f a) := by
  unfold offDiagPairs
  primrec

/-- The extension step of `nondecPairs` is primitive recursive. -/
private theorem primrec_extendNondecPairs :
    Primrec fun x : List (ℕ × ℕ) × List (List (ℕ × ℕ)) => extendNondecPairs x.1 x.2 := by
  have htest : Primrec fun z : (ℕ × ℕ) × List (ℕ × ℕ) => canPrepend z.1 z.2 := by
    have hc := lexComparison.comp (Primrec.fst.comp (Primrec.fst (β := (ℕ × ℕ) × List (ℕ × ℕ))
      (α := (ℕ × ℕ) × List (ℕ × ℕ)))) (Primrec.fst.comp Primrec.snd)
    obtain ⟨_, hd⟩ := hc
    have h := Primrec.list_casesOn (f := fun z : (ℕ × ℕ) × List (ℕ × ℕ) => z.2)
      (g := fun _ => true) (h := fun z (q : (ℕ × ℕ) × List (ℕ × ℕ)) =>
        decide (toLex z.1 ≤ toLex q.1)) Primrec.snd (Primrec.const true)
        (hd.of_eq fun _ => decide_eq_decide.mpr Iff.rfl)
    exact h.of_eq fun z => by cases z.2 <;> rfl
  have hfilt : Primrec fun y : (List (ℕ × ℕ) × List (List (ℕ × ℕ))) × (ℕ × ℕ) =>
      y.1.2.filter (canPrepend y.2) :=
    fun_listFilter (Primrec.snd.comp Primrec.fst)
      (htest.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hbody : Primrec fun y : (List (ℕ × ℕ) × List (List (ℕ × ℕ))) × (ℕ × ℕ) =>
      (y.1.2.filter (canPrepend y.2)).map
        (fun m => y.2 :: m) :=
    Primrec.list_map hfilt (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact Primrec.list_flatMap Primrec.fst hbody

/-- The lists of length `k` are obtained by `k` extension steps from `[[]]`. -/
private theorem nondecPairs_eq_natRec (pairs : List (ℕ × ℕ)) (k : ℕ) :
    nondecPairs pairs k = Nat.rec (motive := fun _ => List (List (ℕ × ℕ))) [[]]
      (fun _ IH => extendNondecPairs pairs IH) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nondecPairs, ih]

/-- The nondecreasing lists are primitive recursive in the pairs and the length. -/
private theorem primrec_nondecPairs :
    Primrec fun x : List (ℕ × ℕ) × ℕ => nondecPairs x.1 x.2 := by
  have h : Primrec₂ fun (pairs : List (ℕ × ℕ)) (k : ℕ) =>
      Nat.rec (motive := fun _ => List (List (ℕ × ℕ))) [[]]
        (fun _ IH => extendNondecPairs pairs IH) k :=
    Primrec.nat_rec (f := fun _ => ([[]] : List (List (ℕ × ℕ))))
      (g := fun pairs (p : ℕ × List (List (ℕ × ℕ))) => extendNondecPairs pairs p.2)
      (Primrec.const _)
      (primrec_extendNondecPairs.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd)))
  exact Primrec.of_eq h fun x => (nondecPairs_eq_natRec x.1 x.2).symm

/-- The gate table is primitive recursive in `(n, D)`. -/
@[fun_prop]
private theorem fun_allPairGates {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => allPairGates (f a) (g a) := by
  unfold allPairGates
  have hF : Primrec₂ fun a (s : ℕ) => nondecPairs (offDiagPairs (f a)) (s + 2) :=
    primrec_nondecPairs.comp (Primrec.pair (fun_offDiagPairs (hf.comp Primrec.fst))
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 2)))
  exact Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.nat_sub.comp hg (Primrec.const 1))) hF

/-- The output pair of a monomial, read off from its sorted form. -/
private theorem gateOutPair_eq_ite (n : ℕ) (gates : List (List (ℕ × ℕ))) (m : List (ℕ × ℕ)) :
    gateOutPair n gates m =
      if (sortedPairs m).length = 0 then (0, n + 1)
      else if (sortedPairs m).length = 1 then (sortedPairs m).headI
      else (n + 3 + 2 * gates.idxOf (sortedPairs m),
        n + 3 + 2 * gates.idxOf (sortedPairs m) + 1) := by
  unfold gateOutPair
  rcases hs : sortedPairs m with _ | ⟨e, _ | ⟨e', rest⟩⟩ <;> simp

/-- The output pair of a monomial is primitive recursive in its inputs. -/
@[fun_prop]
private theorem fun_gateOutPair {α : Type*} [Primcodable α] {n : α → ℕ}
    {gates : α → List (List (ℕ × ℕ))} {m : α → List (ℕ × ℕ)} (hn : Primrec n)
    (hg : Primrec gates) (hm : Primrec m) : Primrec fun a => gateOutPair (n a) (gates a) (m a) := by
  have hs : Primrec fun a => sortedPairs (m a) := primrec_sortedPairs hm
  have c0 : PrimrecPred fun a => (sortedPairs (m a)).length = 0 :=
    PrimrecRel.comp (f := fun a => (sortedPairs (m a)).length) (g := fun _ => 0) Primrec.eq
      (Primrec.list_length.comp hs) (Primrec.const 0)
  have c1 : PrimrecPred fun a => (sortedPairs (m a)).length = 1 :=
    PrimrecRel.comp (f := fun a => (sortedPairs (m a)).length) (g := fun _ => 1) Primrec.eq
      (Primrec.list_length.comp hs) (Primrec.const 1)
  have hidx : Primrec fun a => (gates a).idxOf (sortedPairs (m a)) :=
    (Primrec.list_idxOf.comp hs hg).of_eq fun a => by
      induction gates a with
      | nil => simp
      | cons x xs ih => simp only [List.idxOf_cons, beq_iff_eq, ih]
  have hA : Primrec fun a => n a + 3 + 2 * (gates a).idxOf (sortedPairs (m a)) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp hn (Primrec.const 3))
      (Primrec.nat_mul.comp (Primrec.const 2) hidx)
  have hpair : Primrec fun a => (n a + 3 + 2 * (gates a).idxOf (sortedPairs (m a)),
      n a + 3 + 2 * (gates a).idxOf (sortedPairs (m a)) + 1) :=
    Primrec.pair hA (Primrec.nat_add.comp hA (Primrec.const 1))
  have hbr := Primrec.ite c1 (Primrec.list_headI.comp hs) hpair
  have hall := Primrec.ite c0 (Primrec.pair (Primrec.const 0)
    (Primrec.nat_add.comp hn (Primrec.const 1))) hbr
  exact hall.of_eq fun a => (gateOutPair_eq_ite (n a) (gates a) (m a)).symm


@[fun_prop]
private theorem primrec_squareForm {α : Type*} [Primcodable α] {L : α → LinForm (ℕ × ℕ)}
    (hL : Primrec L) : Primrec fun a => squareForm (L a) := LinForm.primrec₂_mul.comp hL hL

/-- The square of an integer-valued primitive recursive function is primitive recursive. -/
@[fun_prop]
private theorem fun_intSq {α : Type*} [Primcodable α] {f : α → ℤ} (hf : Primrec f) :
    Primrec fun a => f a ^ 2 :=
  (Primrec.int_mul.comp hf hf).of_eq fun a => (sq (f a)).symm

/-- Taking the entry of a list at an index, with a default, is primitive recursive. -/
@[fun_prop]
private theorem fun_getD {α β : Type*} [Primcodable α] [Primcodable β] {l : α → List β}
    {n : α → ℕ} (d : β) (hl : Primrec l) (hn : Primrec n) :
    Primrec fun a => (l a).getD (n a) d :=
  (Primrec.list_getD d).comp hl hn

/-- Taking a prefix of a list is primitive recursive. -/
@[fun_prop]
private theorem fun_listTake {α β : Type*} [Primcodable α] [Primcodable β] {l : α → List β}
    {n : α → ℕ} (hn : Primrec n) (hl : Primrec l) : Primrec fun a => (l a).take (n a) :=
  Primrec.list_take.comp hn hl

/-- Dropping a prefix of a list is primitive recursive. -/
@[fun_prop]
private theorem fun_listDrop {α β : Type*} [Primcodable α] [Primcodable β] {l : α → List β}
    {n : α → ℕ} (hn : Primrec n) (hl : Primrec l) : Primrec fun a => (l a).drop (n a) :=
  Primrec.list_drop.comp hn hl

/-- `pairQuadraticPoly` is primitive recursive in `(n, D, Q)`. -/
theorem primrec_pairQuadraticPoly :
    Primrec fun x : (ℕ × ℕ) × PolyList (ℕ × ℕ) => pairQuadraticPoly x.1.1 x.1.2 x.2 := by
  unfold pairQuadraticPoly
  dsimp only
  primrec

/-- `pairQuadraticPoly` is computable in `(n, D, Q)`. -/
theorem computable_pairQuadraticPoly :
    Computable fun x : (ℕ × ℕ) × PolyList (ℕ × ℕ) => pairQuadraticPoly x.1.1 x.1.2 x.2 :=
  primrec_pairQuadraticPoly.to_comp

end Percolation
