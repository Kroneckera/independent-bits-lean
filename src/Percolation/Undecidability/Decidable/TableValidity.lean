/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.PolyList
public import PosetLaws.Undecidability.Decision.Main
public import PosetLaws.Undecidability.Membership.FixedInputs

/-!
# Validity for a fixed number of bits is decidable

A map `{0, 1} ^ N → ℕ` is given by its table `t`, the list of its `2 ^ N` values. Its *table law*
`tableLaw N t p` at the biases `p` gives every number the probability that the map takes this value.
The masses are polynomials in the biases, so Tarski's theorem decides whether an integer polynomial
`Q` in the masses is nonnegative at the table laws for all biases in `[0, 1]`: one algorithm
receives `N`, `t` and `Q` (`computablePred_forall_nonneg_tableLaw`).

In particular the validity of a polynomial inequality on the set `F_m(P)` of the laws of increasing
functions of `m` independent bits with values in a finite ordered set `P` is decidable, with `P`,
`m` and `Q` as input (`computablePred_forall_nonneg_finiteImageLawsDim`). The set `P` is given by a
code (`PosetLaws.Undecidability.PosetCode`), and `Q` is a polynomial in the masses of the elements
`0, 1, …` of `P`.

Tool: `PolyList.toExpr` inserts polynomial expressions for the variables of a polynomial.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open PosetLaws.Undecidability Mrdp

/-! ### Polynomials: inserting expressions -/

namespace PosetLaws.PolyList

variable {P : Type*}

/-- Insert the polynomial expressions `f a` for the variables `a` of a polynomial. -/
def toExpr (f : P → PolyExpr) (Q : PolyList P) : PolyExpr :=
  Q.foldr (fun m s => .add (m.2.foldr (fun a t => .mul (f a) t) (.const m.1)) s) (.const 0)

/-- The value after inserting expressions. -/
theorem eval_toExpr (f : P → PolyExpr) (Q : PolyList P) (x : ℕ → ℝ) :
    (Q.toExpr f).eval x = Q.eval fun a => (f a).eval x := by
  have hmon (c : ℤ) (l : List P) : (l.foldr (fun a t => PolyExpr.mul (f a) t) (.const c)).eval x =
      c * (l.map fun a => (f a).eval x).prod := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, mul_left_comm]
  induction Q with
  | nil => simp [toExpr]
  | cons m Q ih =>
    rw [PolyList.eval_cons, ← ih, ← hmon]
    rfl

/-- Inserting expressions is primitive recursive, also in a parameter of the expressions. -/
theorem primrec₂_toExpr {α : Type*} [Primcodable α] [Primcodable P] {f : α → P → PolyExpr}
    (hf : Primrec₂ f) : Primrec₂ fun (a : α) (Q : PolyList P) => Q.toExpr (f a) := by
  -- the expression of a monomial
  have hmon : Primrec fun z : α × (ℤ × List P) =>
      z.2.2.foldr (fun a t => PolyExpr.mul (f z.1 a) t) (.const z.2.1) :=
    Primrec.list_foldr (Primrec.snd.comp Primrec.snd)
      (PolyExpr.primrec_const.comp (Primrec.fst.comp Primrec.snd))
      (PolyExpr.primrec₂_mul.comp (hf.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
  have hstep : Primrec₂ fun (x : α × PolyList P) (y : (ℤ × List P) × PolyExpr) =>
      PolyExpr.add (y.1.2.foldr (fun a t => .mul (f x.1 a) t) (.const y.1.1)) y.2 :=
    PolyExpr.primrec₂_add.comp (hmon.comp ((Primrec.fst.comp Primrec.fst).pair
      (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.snd (Primrec.const _) hstep

end PosetLaws.PolyList

open PosetLaws

namespace Percolation

/-! ### Table laws -/

/-- The law of the map `{0, 1} ^ N → ℕ` with the table `t` at the biases `p`: the probability of
every value. -/
noncomputable def tableLaw (N : ℕ) (t : List ℕ) (p : Fin N → ℝ) (a : ℕ) : ℝ :=
  ∑ ω : Cube N, if tableFun N t ω = a then bernWeight p ω else 0

/-- The masses of a table law are the values of the polynomials `cubeMass`. -/
theorem eval_cubeMass_eq_tableLaw (N : ℕ) (t : List ℕ) (a : ℕ) (x : ℕ → ℝ) :
    (cubeMass N t a).eval x = tableLaw N t (fun b => x b) a :=
  eval_cubeMass N t a x

/-- The conditions on `N` biases in `[0, 1]` at which `Q` is negative at the law of the table
`t`. -/
def violationSystem (N : ℕ) (t : List ℕ) (Q : PolyList ℕ) : PosetLaws.Tools.PolySystem :=
  ([], (List.range N).flatMap fun b => [.var b, .add (.const 1) (.mul (.const (-1)) (.var b))],
    [.mul (.const (-1)) (Q.toExpr (cubeMass N t))])

/-- The violation system is feasible if and only if `Q` is negative at a table law. -/
theorem realFeasible_violationSystem_iff (N : ℕ) (t : List ℕ) (Q : PolyList ℕ) :
    (violationSystem N t Q).RealFeasible ↔
      ∃ p : Fin N → ℝ, IsBias p ∧ Q.eval (tableLaw N t p) < 0 := by
  simp only [violationSystem, PosetLaws.Tools.PolySystem.RealFeasible, List.not_mem_nil,
    false_implies, implies_true, true_and, List.mem_flatMap, List.mem_range, List.mem_cons,
    or_false, forall_eq, PolyExpr.eval_mul, PolyExpr.eval_const, PolyList.eval_toExpr,
    eval_cubeMass_eq_tableLaw]
  constructor
  · rintro ⟨x, hw, hx⟩
    refine ⟨fun b => x b, fun b => ?_, by push_cast at hx; linarith⟩
    have h₁ := hw _ ⟨b, b.isLt, Or.inl rfl⟩
    have h₂ := hw _ ⟨b, b.isLt, Or.inr rfl⟩
    simp only [PolyExpr.eval_var, PolyExpr.eval_add, PolyExpr.eval_mul, PolyExpr.eval_const,
      Int.cast_one, Int.cast_neg] at h₁ h₂
    exact ⟨h₁, by linarith⟩
  · rintro ⟨p, hp, hQ⟩
    have hx : (fun b : Fin N => (fun b : ℕ => if h : b < N then p ⟨b, h⟩ else 0) b) = p :=
      funext fun b => by simp [b.isLt]
    refine ⟨fun b => if h : b < N then p ⟨b, h⟩ else 0, ?_, by rw [hx]; push_cast; linarith⟩
    rintro _ ⟨b, hb, rfl | rfl⟩
    · simpa [hb] using (hp ⟨b, hb⟩).1
    · have := (hp ⟨b, hb⟩).2
      simp only [PolyExpr.eval_var, PolyExpr.eval_add, PolyExpr.eval_mul, PolyExpr.eval_const,
        Int.cast_one, Int.cast_neg, dite_eq_left hb]
      linarith

/-- The violation system is primitive recursive in the number of bits, the table and the
polynomial. -/
theorem primrec_violationSystem :
    Primrec fun x : (ℕ × List ℕ) × PolyList ℕ => violationSystem x.1.1 x.1.2 x.2 := by
  refine (Primrec.const []).pair (Primrec.pair ?_ ?_)
  · exact Primrec.list_flatMap (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_pair (PolyExpr.primrec_var.comp Primrec.snd)
        (PolyExpr.primrec₂_add.comp (Primrec.const _) (PolyExpr.primrec₂_mul.comp (Primrec.const _)
          (PolyExpr.primrec_var.comp Primrec.snd)))).to₂
  · refine Primrec.list_cons.comp (PolyExpr.primrec₂_mul.comp (Primrec.const _) ?_)
      (Primrec.const [])
    exact (PolyList.primrec₂_toExpr (f := fun (y : ℕ × List ℕ) a => cubeMass y.1 y.2 a)
      primrec_cubeMass).comp Primrec.fst Primrec.snd

/-- **Validity on the laws of one table is decidable**: one algorithm receives the number `N` of
bits, the table `t` of a map `{0, 1} ^ N → ℕ` and an integer polynomial `Q` in the masses, and
decides whether `Q` is nonnegative at the law of the map for all biases in `[0, 1]`. -/
theorem computablePred_forall_nonneg_tableLaw :
    ComputablePred fun x : (ℕ × List ℕ) × PolyList ℕ =>
      ∀ p : Fin x.1.1 → ℝ, IsBias p → 0 ≤ x.2.eval (tableLaw x.1.1 x.1.2 p) :=
  ((ComputablePred.comp realFeasibilityDecidable
    primrec_violationSystem.to_comp).not).of_eq fun x => by
      rw [realFeasible_violationSystem_iff]
      push Not
      rfl

/-! ### Laws from a fixed number of bits -/

/-- A vector on the poset of a code, extended by zero to all numbers. -/
noncomputable def extendPoset {c : PosetCode} {h : c.IsPartialOrder} (ν : c.Poset h → ℝ) (i : ℕ) :
    ℝ :=
  if hi : i < c.1 then ν (⟨i, hi⟩ : Fin c.1) else 0

/-- The law of the table of a map into a coded poset is the law of the map, extended by zero. -/
theorem tableLaw_codedTableOf {c : PosetCode} {h : c.IsPartialOrder} {N : ℕ} (p : Fin N → ℝ)
    (f : Cube N → c.Poset h) : tableLaw N (codedTableOf f) p = extendPoset (readingLaw p f) := by
  funext i
  by_cases hi : i < c.1
  · rw [extendPoset, dite_eq_left hi]
    exact (readingLaw_eq_sum_tableFun p f (⟨i, hi⟩ : Fin c.1)).symm
  · rw [extendPoset, dite_eq_right hi, tableLaw]
    refine sum_eq_zero fun ω _ => ite_eq_right fun hω => hi ?_
    rw [tableFun_codedTableOf] at hω
    exact hω ▸ Fin.isLt (n := c.1) (f ω)

/-- **Validity for a fixed number of bits is decidable.** One algorithm receives a finite ordered
set `P`, given by a code, a number `m` and an integer polynomial `Q` in the masses of the elements
`0, 1, …` of `P`, and decides whether `Q` is nonnegative at the laws of all increasing functions of
`m` independent bits with values in `P`. -/
theorem computablePred_forall_nonneg_finiteImageLawsDim :
    ComputablePred fun x : (PosetCode × ℕ) × PolyList ℕ => ∃ h : x.1.1.IsPartialOrder,
      ∀ ν ∈ finiteImageLawsDim (x.1.1.Poset h) x.1.2, 0 ≤ x.2.eval (extendPoset ν) := by
  -- some table of an increasing map violates the inequality; the data `x = ((c, m), Q)` and the
  -- table `t` stand in the context `(x, t)`
  have hmono : ComputablePred fun z : ((PosetCode × ℕ) × PolyList ℕ) × List ℕ =>
      TableMono (fun a b => (a, b) ∈ z.1.1.1.2) z.1.1.2 z.2 := by
    have hle : PrimrecPred fun y : List (ℕ × ℕ) × ℕ × ℕ => (y.2.1, y.2.2) ∈ y.1 :=
      PrimrecRel.list_mem.comp Primrec.snd Primrec.fst
    exact ((primrecPred_tableMono (r := fun (l : List (ℕ × ℕ)) a b => (a, b) ∈ l) hle).comp
      (((Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair Primrec.snd)).computablePred
  have hviol : ComputablePred fun z : ((PosetCode × ℕ) × PolyList ℕ) × List ℕ =>
      (violationSystem z.1.1.2 z.2 z.1.2).RealFeasible :=
    ComputablePred.comp realFeasibilityDecidable (primrec_violationSystem.comp
      (((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd).pair
        (Primrec.snd.comp Primrec.fst))).to_comp
  have hL : Computable fun x : (PosetCode × ℕ) × PolyList ℕ =>
      (List.range x.1.1.1).listsOver (2 ^ x.1.2) :=
    (Primrec.list_listsOver.comp
      (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.snd.comp Primrec.fst))).to_comp
  have hex := ComputablePred.exists_mem_list hL (p := fun x t =>
    TableMono (fun a b => (a, b) ∈ x.1.1.2) x.1.2 t ∧ (violationSystem x.1.2 t x.2).RealFeasible)
    (ComputablePred.and hmono hviol)
  have hV : ComputablePred fun x : (PosetCode × ℕ) × PolyList ℕ => x.1.1.IsPartialOrder :=
    (primrecPred_isPartialOrder.comp (Primrec.fst.comp Primrec.fst)).computablePred
  refine (ComputablePred.and hV hex.not).of_eq fun x => ?_
  obtain ⟨⟨c, m⟩, Q⟩ := x
  rw [← exists_prop]
  refine exists_congr fun h => ?_
  simp only [realFeasible_violationSystem_iff, not_exists, not_and, not_lt]
  constructor
  · intro hall ν hν
    obtain ⟨p, f, hp, hf, rfl⟩ := mem_finiteImageLawsDim_iff_readingLaw.1 hν
    rw [← tableLaw_codedTableOf]
    exact hall _ (codedTableOf_mem_listsOver f) (tableMono_codedTableOf hf) p hp
  · intro hall t ht hm p hp
    obtain ⟨f, hf, rfl⟩ := exists_codedTableOf_eq (h := h) ht hm
    rw [tableLaw_codedTableOf]
    exact hall _ (mem_finiteImageLawsDim_iff_readingLaw.2 ⟨p, f, hp, hf, rfl⟩)

end Percolation
