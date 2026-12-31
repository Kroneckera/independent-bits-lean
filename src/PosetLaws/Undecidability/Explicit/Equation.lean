/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.Equation
public import PosetLaws.Tools.Combinatorics.ListPieces
public import PosetLaws.Undecidability.Registers

/-!
# From an equation to a quadratic system of bounded size

`equationSystem P` turns an integer polynomial `P`, with any number of unknowns and of any degree,
into a system of quadratic equations with at most `475` unknowns and `455` products
(`small_equationSystem`), which has a solution in natural numbers exactly if `P` has a zero in
positive integers (`soluble_equationSystem_iff`). The map is primitive recursive.

Construction. A positive unknown is `zᵢ = yᵢ + 1`. The *digits* are: digit `0`, which is `1`; digit
`i + 1`, which is `yᵢ`, for the `v` unknowns of `P`; and one digit for the product of the first `j`
factors of the `m`-th monomial, `j ≥ 1` (`prodDigit`). A partial product is the previous one times
`yᵢ + 1`, which is an equation between two quadratic forms with natural coefficients
(`factorEq`), and one more equation says that the sum of the monomials with a positive coefficient
equals the sum of the others (`sumEq`). The number of digits is one plus the number of unknowns plus
the number of factors of all monomials (`digitCount`). The packing of `Registers/Packing` puts all
digits into a bounded number of unknowns.
-/

@[expose] public section

namespace PosetLaws.Undecidability

namespace Equation

variable (P : PolyList ℕ)

/-! ### The digits and the equations -/

/-- The number of factors of the monomials before the `m`-th one. -/
def factorOffset (m : ℕ) : ℕ := ((P.take m).map fun t => t.2.length).sum

/-- The digit for the product of the first `j` factors of the `m`-th monomial; for `j = 0` it is
the digit `0`, which is `1`. -/
def prodDigit (m j : ℕ) : ℕ := if j = 0 then 0 else P.varBound + factorOffset P m + j

/-- The factors of the `m`-th monomial. -/
def factors (m : ℕ) : List ℕ := (P.getD m (0, [])).2

/-- The number of digits. -/
def digitCount : ℕ := P.varBound + factorOffset P P.length + 1

/-- The product of `j + 1` factors is the product of `j` factors times `y + 1`. -/
def factorEq (m j : ℕ) : NatQuadEq :=
  ([(1, prodDigit P m (j + 1), 0)],
    [(1, prodDigit P m j, (factors P m).getD j 0 + 1), (1, prodDigit P m j, 0)])

/-- The monomials with a positive coefficient have the same sum as the others. -/
def sumEq : NatQuadEq :=
  ((List.range P.length).map fun m =>
      ((P.getD m (0, [])).1.toNat, prodDigit P m (factors P m).length, 0),
    (List.range P.length).map fun m =>
      ((-(P.getD m (0, [])).1).toNat, prodDigit P m (factors P m).length, 0))

/-- The equations of `P`. -/
def equations : List NatQuadEq :=
  sumEq P :: (List.range P.length).flatMap fun m =>
    (List.range (factors P m).length).map (factorEq P m)

variable {P}

theorem factors_eq {m : ℕ} (hm : m < P.length) : factors P m = P[m].2 := by
  rw [factors, List.getD_eq_getElem _ _ hm]

theorem factorOffset_add_le {m : ℕ} (hm : m < P.length) :
    factorOffset P m + (factors P m).length ≤ factorOffset P P.length := by
  have h : (P.take (m + 1)).Sublist P := List.take_sublist _ _
  have h1 : factorOffset P (m + 1) = factorOffset P m + (factors P m).length := by
    rw [factorOffset, List.take_succ_eq_append_getElem hm, List.map_append, List.sum_append,
      factors_eq hm]
    simp [factorOffset]
  rw [← h1, factorOffset, factorOffset, List.take_length]
  exact List.Sublist.sum_le_sum (h.map _) fun _ _ => Nat.zero_le _

theorem prodDigit_lt {m j : ℕ} (hm : m < P.length) (hj : j ≤ (factors P m).length) :
    prodDigit P m j < digitCount P := by
  have := factorOffset_add_le hm
  unfold prodDigit digitCount
  split_ifs <;> omega

theorem getD_factors_lt {m j : ℕ} (hm : m < P.length) (hj : j < (factors P m).length) :
    (factors P m).getD j 0 < P.varBound := by
  rw [List.getD_eq_getElem _ _ hj]
  simp only [factors_eq hm] at hj ⊢
  exact PolyList.lt_varBound (List.getElem_mem hm) (List.getElem_mem hj)

/-- All digits of the equations are below `digitCount`. -/
theorem indicesLT_equations :
    ∀ e ∈ equations P, e.1.IndicesLT (digitCount P) ∧ e.2.IndicesLT (digitCount P) := by
  have h0 : 0 < digitCount P := Nat.succ_pos _
  simp only [equations, List.forall_mem_cons, List.forall_mem_flatMap, List.forall_mem_map,
    List.mem_range, NatQuad.IndicesLT, sumEq, factorEq, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨⟨fun m hm => ⟨prodDigit_lt hm le_rfl, h0⟩, fun m hm => ⟨prodDigit_lt hm le_rfl, h0⟩⟩,
    fun m hm j hj => ⟨⟨prodDigit_lt hm hj, h0⟩, ⟨prodDigit_lt hm hj.le, ?_⟩,
      prodDigit_lt hm hj.le, h0⟩⟩
  have := getD_factors_lt hm hj
  unfold digitCount
  omega

/-! ### The meaning of the equations -/

/-- The equations of the factors say that the digits of the partial products are the partial
products. -/
theorem forall_eval_factorEq_iff {n : ℕ → ℕ} (h0 : n 0 = 1) :
    (∀ m < P.length, ∀ j < (factors P m).length,
        (factorEq P m j).1.eval n = (factorEq P m j).2.eval n) ↔
      ∀ m < P.length, ∀ j ≤ (factors P m).length,
        n (prodDigit P m j) = (((factors P m).take j).map fun i => n (i + 1) + 1).prod := by
  have heq : ∀ m j, (factorEq P m j).1.eval n = (factorEq P m j).2.eval n ↔
      n (prodDigit P m (j + 1)) =
        n (prodDigit P m j) * (n ((factors P m).getD j 0 + 1) + 1) := fun m j => by
    simp only [factorEq, NatQuad.eval_cons, NatQuad.eval_nil, h0, one_mul, mul_one, add_zero,
      mul_add]
  have hstep : ∀ m j, j < (factors P m).length →
      (((factors P m).take (j + 1)).map fun i => n (i + 1) + 1).prod =
        (((factors P m).take j).map fun i => n (i + 1) + 1).prod *
          (n ((factors P m).getD j 0 + 1) + 1) := fun m j hj => by
    rw [List.take_succ_eq_append_getElem hj, List.map_append, List.prod_append,
      List.getD_eq_getElem _ _ hj]
    simp
  simp only [heq]
  constructor
  · intro h m hm j
    induction j with
    | zero => simp [prodDigit, h0]
    | succ j ih =>
      intro hj
      rw [h m hm j hj, ih (Nat.le_of_succ_le hj), hstep m j hj]
  · intro h m hm j hj
    rw [h m hm _ hj, h m hm _ hj.le, hstep m j hj]

/-- If the digits of the partial products are the partial products, the equation of the sum says
that `P` vanishes at `zᵢ = yᵢ + 1`. -/
theorem eval_sumEq_iff {n : ℕ → ℕ} (h0 : n 0 = 1)
    (h : ∀ m < P.length, ∀ j ≤ (factors P m).length,
      n (prodDigit P m j) = (((factors P m).take j).map fun i => n (i + 1) + 1).prod) :
    (sumEq P).1.eval n = (sumEq P).2.eval n ↔
      P.eval (fun i => ((n (i + 1) + 1 : ℕ) : ℤ)) = 0 := by
  have hsum (c : ℤ × List ℕ → ℕ) :
      NatQuad.eval ((List.range P.length).map fun m =>
        (c (P.getD m (0, [])), prodDigit P m (factors P m).length, 0)) n =
      (P.map fun t => c t * (t.2.map fun i => n (i + 1) + 1).prod).sum := by
    rw [← List.map_range_getD P (0, []), NatQuad.eval, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
    rw [Function.comp_apply, h m (List.mem_range.1 hm) _ le_rfl, List.take_length, h0, mul_one,
      factors]
  have key : ∀ Q : PolyList ℕ, Q.eval (fun i => ((n (i + 1) + 1 : ℕ) : ℤ)) =
      (((Q.map fun t => t.1.toNat * (t.2.map fun i => n (i + 1) + 1).prod).sum : ℕ) : ℤ) -
        ((Q.map fun t => (-t.1).toNat * (t.2.map fun i => n (i + 1) + 1).prod).sum : ℕ) := by
    intro Q
    induction Q with
    | nil => simp
    | cons t Q ih =>
      have hc : t.1 = (t.1.toNat : ℤ) - ((-t.1).toNat : ℤ) := by omega
      have hp : (t.2.map fun i => ((n (i + 1) + 1 : ℕ) : ℤ)).prod =
          (((t.2.map fun i => n (i + 1) + 1).prod : ℕ) : ℤ) := by
        rw [Nat.cast_list_prod, List.map_map]
        rfl
      rw [PolyList.eval_cons, ih, hp, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Int.cast_id]
      linear_combination (((t.2.map fun i => n (i + 1) + 1).prod : ℕ) : ℤ) * hc
  rw [show (sumEq P).1.eval n = _ from hsum fun t => t.1.toNat,
    show (sumEq P).2.eval n = _ from hsum fun t => (-t.1).toNat, key P, sub_eq_zero]
  exact Nat.cast_inj.symm

/-- **The equations have a solution exactly if `P` has a zero in positive integers.** -/
theorem exists_eval_equations_iff :
    (∃ n : ℕ → ℕ, n 0 = 1 ∧ ∀ e ∈ equations P, e.1.eval n = e.2.eval n) ↔
      P.HasPosRoot := by
  have hsplit : ∀ n : ℕ → ℕ, (∀ e ∈ equations P, e.1.eval n = e.2.eval n) ↔
      (sumEq P).1.eval n = (sumEq P).2.eval n ∧ ∀ m < P.length, ∀ j < (factors P m).length,
        (factorEq P m j).1.eval n = (factorEq P m j).2.eval n := fun n => by
    simp only [equations, List.forall_mem_cons, List.forall_mem_flatMap, List.forall_mem_map,
      List.mem_range]
  constructor
  · rintro ⟨n, h0, h⟩
    obtain ⟨hs, hf⟩ := (hsplit n).1 h
    exact ⟨fun i => n (i + 1) + 1, fun i => Nat.succ_pos _,
      (eval_sumEq_iff h0 ((forall_eval_factorEq_iff h0).1 hf)).1 hs⟩
  · rintro ⟨z, hz, h⟩
    -- the digits after those of the unknowns: the partial products, one monomial after the other
    let f : ℤ × List ℕ → List ℕ := fun t =>
      (List.range t.2.length).map fun j => ((t.2.take (j + 1)).map z).prod
    let n : ℕ → ℕ := fun k => if k = 0 then 1 else if k ≤ P.varBound then z (k - 1) - 1 else
      (P.flatMap f).getD (k - P.varBound - 1) 0
    have hn0 : n 0 = 1 := rfl
    have hnv : ∀ i < P.varBound, n (i + 1) + 1 = z i := fun i hi => by
      have := hz i
      simp only [n, Nat.succ_ne_zero, ite_false, Nat.succ_le_of_lt hi, ite_true,
        Nat.add_sub_cancel]
      omega
    have hval : ∀ m < P.length, ∀ l : List ℕ, l ⊆ factors P m →
        (l.map fun i => n (i + 1) + 1) = l.map z := fun m hm l hl =>
      List.map_congr_left fun i hi => hnv i (PolyList.lt_varBound (List.getElem_mem hm)
        (factors_eq hm ▸ hl hi))
    have hprod : ∀ m < P.length, ∀ j ≤ (factors P m).length,
        n (prodDigit P m j) = (((factors P m).take j).map fun i => n (i + 1) + 1).prod := by
      intro m hm j hj
      rcases j with _ | j
      · simp [prodDigit, hn0]
      have hlen : factorOffset P m = ((P.take m).map fun t => (f t).length).sum := by
        simp [factorOffset, f]
      rw [hval m hm _ (List.take_subset _ _)]
      simp only [prodDigit, Nat.succ_ne_zero, ite_false, n,
        show ¬P.varBound + factorOffset P m + (j + 1) = 0 by omega,
        show ¬P.varBound + factorOffset P m + (j + 1) ≤ P.varBound by omega,
        show P.varBound + factorOffset P m + (j + 1) - P.varBound - 1 = factorOffset P m + j by
          omega]
      rw [factors_eq hm] at hj ⊢
      rw [hlen, (List.getD_flatMap_offset f 0 hm (by simpa [f] using hj)).2]
      simp [f, List.getD_eq_getElem?_getD, List.getElem?_range (show j < P[m].2.length from hj)]
    refine ⟨n, hn0, (hsplit n).2 ⟨(eval_sumEq_iff hn0 hprod).2 ?_,
      (forall_eval_factorEq_iff hn0).2 hprod⟩⟩
    rw [← h]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    congr 2
    exact List.map_congr_left fun i hi => by rw [hnv i (PolyList.lt_varBound ht hi)]

/-! ### Computability -/

theorem primrec₂_factorOffset : Primrec₂ factorOffset :=
  Primrec.list_sum (Primrec.list_map (Primrec.list_take.comp Primrec.snd Primrec.fst)
    (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)).to₂)

theorem primrec₂_monomial :
    Primrec₂ fun (P : PolyList ℕ) (m : ℕ) => P.getD m (0, []) :=
  Primrec.list_getD _

theorem primrec₂_factors : Primrec₂ factors :=
  Primrec.snd.comp primrec₂_monomial

theorem primrec_prodDigit {α : Type*} [Primcodable α] {f : α → PolyList ℕ} {g h : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => prodDigit (f a) (g a) (h a) :=
  Primrec.ite (Primrec.eq.comp hh (Primrec.const 0)) (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.nat_add.comp (PolyList.primrec_varBound.comp hf)
      (primrec₂_factorOffset.comp hf hg)) hh)

theorem primrec_digitCount : Primrec digitCount :=
  Primrec.succ.comp (Primrec.nat_add.comp PolyList.primrec_varBound
    (primrec₂_factorOffset.comp Primrec.id Primrec.list_length))

theorem primrec_equations : Primrec equations := by
  have hterm {c : ℤ → ℕ} (hc : Primrec c) : Primrec fun P : PolyList ℕ =>
      (List.range P.length).map fun m =>
        (c (P.getD m (0, [])).1, prodDigit P m (factors P m).length, 0) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
      (Primrec.pair (hc.comp (Primrec.fst.comp primrec₂_monomial))
        (Primrec.pair (primrec_prodDigit Primrec.fst Primrec.snd
          (Primrec.list_length.comp primrec₂_factors)) (Primrec.const 0))).to₂
  have hP : Primrec fun x : (PolyList ℕ × ℕ) × ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  have hm : Primrec fun x : (PolyList ℕ × ℕ) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have hd := primrec_prodDigit hP hm Primrec.snd
  have hd' := primrec_prodDigit hP hm (Primrec.succ.comp Primrec.snd)
  have hi : Primrec fun x : (PolyList ℕ × ℕ) × ℕ => (factors x.1.1 x.1.2).getD x.2 0 + 1 :=
    Primrec.succ.comp ((Primrec.list_getD 0).comp (primrec₂_factors.comp hP hm) Primrec.snd)
  have hfac : Primrec fun x : (PolyList ℕ × ℕ) × ℕ => factorEq x.1.1 x.1.2 x.2 :=
    Primrec.pair (Primrec.list_singleton (Primrec.pair (Primrec.const 1)
      (Primrec.pair hd' (Primrec.const 0))))
      (Primrec.list_pair (Primrec.pair (Primrec.const 1) (Primrec.pair hd hi))
        (Primrec.pair (Primrec.const 1) (Primrec.pair hd (Primrec.const 0))))
  exact Primrec.list_cons.comp (Primrec.pair (hterm Primrec.int_toNat)
      (hterm (Primrec.int_toNat.comp Primrec.int_neg)))
    (Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length)
      (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp primrec₂_factors))
        hfac.to₂).to₂)

end Equation

open Equation

/-- **The quadratic system of an equation.** For an integer polynomial `P`, a system of quadratic
equations of bounded size that has a solution in natural numbers exactly if `P` has a zero in
positive integers. -/
def equationSystem (P : PolyList ℕ) : QuadSystem :=
  Packing.pack (quarticDatum (digitCount P) (equations P))

/-- The system has at most `475` unknowns and `455` products, for every polynomial `P`. -/
theorem small_equationSystem (P : PolyList ℕ) : (equationSystem P).Small :=
  Packing.small_pack _

/-- The system of `P` has a solution exactly if `P` has a zero in positive integers. -/
theorem soluble_equationSystem_iff (P : PolyList ℕ) :
    (equationSystem P).Soluble ↔ P.HasPosRoot :=
  (Packing.soluble_pack_iff (d := quarticDatum (digitCount P) (equations P)) (Nat.succ_pos _)
    (length_quarticDatum _ _)).trans
    ((quarticQuestion_quarticDatum_iff indicesLT_equations).trans exists_eval_equations_iff)

theorem primrec_equationSystem : Primrec equationSystem :=
  Packing.primrec_pack.comp (primrec₂_quarticDatum.comp primrec_digitCount primrec_equations)

end PosetLaws.Undecidability
