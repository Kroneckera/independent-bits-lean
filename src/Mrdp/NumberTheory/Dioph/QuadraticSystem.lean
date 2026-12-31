/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.NumberTheory.Dioph.PolyMvPolynomial
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Finsupp.Weight

/-!
# Monomial registers: a polynomial equation as a quadratic system

Let `P` be a polynomial in the variables `σ` of total degree at most `δ`. Introduce one *register*
`w_α` for **every** monomial `α` of degree `2, …, δ` in the variables `σ` (a multiset of
variables of size between `2` and `δ`), whatever the coefficients of `P`. Order the variables,
and let `last α` be the largest variable of `α` and `α'` the rest (`α` minus one copy of
`last α`). The *register equations*

  `w_α = w_{α'} · y_{last α}`  (with `w_{α'} = y_j` when `α' = {j}` is a single variable)

are quadratic, and they force `w_α = y^α` for every `α` (by induction on the degree). After the
substitution `y^α ↦ w_α`, `P` becomes an affine polynomial `linearize δ P` in the variables and
the registers. So `P(y) = 0` if and only if the quadratic system (the register equations and
`linearize δ P = 0`) has a solution `w`, which is then unique.

The shape of the system — which registers exist, and which pairs of unknowns are multiplied —
does not depend on the coefficients of `P`; there are exactly `∑_{t=2}^{δ} C(n + t - 1, t)`
registers for `n` variables (stars and bars, `Sym.card_sym_eq_choose`). The compiler gives the
degree-four normal form of J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47
(1982), §3 and §5 (`Mrdp.NumberTheory.Dioph.DegreeFour`).

## Main declarations

* `MvPolynomial.MonomialRegister σ δ`: the registers, `Σ t : Finset.Icc 2 δ, Sym σ t`;
* `MvPolynomial.MonomialRegister.card_eq_sum_choose`: their number;
* `MvPolynomial.MonomialRegister.last`, `MvPolynomial.MonomialRegister.parent`;
* `MvPolynomial.MonomialRegister.forall_eq_parent_mul_iff`: the register equations force the
  monomial values;
* `MvPolynomial.linearize δ P`, `MvPolynomial.totalDegree_linearize_le`,
  `MvPolynomial.eval_linearize`;
* `MvPolynomial.registerEquation`, `MvPolynomial.registerSystem_iff`: the quadratic system.
-/

@[expose] public section

open Finset

namespace MvPolynomial

/-- The **monomial registers** of degree `2, …, δ` in the variables `σ`: a register is a multiset
of `t` variables, `2 ≤ t ≤ δ`, i.e. a monomial of degree `t`. -/
abbrev MonomialRegister (σ : Type*) (δ : ℕ) : Type _ := Σ t : Icc 2 δ, Sym σ t

namespace MonomialRegister

variable {σ : Type*} {δ : ℕ}

/-- The multiset of variables of a register. -/
def toMultiset (α : MonomialRegister σ δ) : Multiset σ := α.2

/-- A register of degree `t` is a multiset of `t` variables. -/
@[simp]
theorem card_toMultiset (α : MonomialRegister σ δ) : α.toMultiset.card = α.1 := α.2.property

/-- A register has at least two variables. -/
theorem two_le_card_toMultiset (α : MonomialRegister σ δ) : 2 ≤ α.toMultiset.card := by
  rw [card_toMultiset]
  exact (mem_Icc.1 α.1.property).1

/-- The value of the monomial of a register at a point `y`: `y^α = ∏_{i ∈ α} y_i`. -/
def eval {R : Type*} [CommMonoid R] (y : σ → R) (α : MonomialRegister σ δ) : R :=
  (α.toMultiset.map y).prod

/-- Monoid homomorphisms commute with the values of registers. -/
theorem map_eval {R S F : Type*} [CommMonoid R] [CommMonoid S] [FunLike F R S]
    [MonoidHomClass F R S] (f : F) (y : σ → R) (α : MonomialRegister σ δ) :
    f (α.eval y) = α.eval (fun i => f (y i)) := by
  simp [eval, map_multiset_prod, Multiset.map_map]

/-- **Stars and bars**: the number of registers is `∑_{t=2}^{δ} C(n + t - 1, t)` for `n`
variables. -/
theorem card_eq_sum_choose [Fintype σ] [DecidableEq σ] :
    Fintype.card (MonomialRegister σ δ) =
      ∑ t ∈ Icc 2 δ, (Fintype.card σ + t - 1).choose t := by
  rw [Fintype.card_sigma]
  simp only [Sym.card_sym_eq_choose]
  exact Finset.sum_coe_sort (Icc 2 δ) (fun t => (Fintype.card σ + t - 1).choose t)

/-- The degree of a register of degree `t ≠ 2` minus one is again a register degree. -/
theorem sub_one_mem_Icc (α : MonomialRegister σ δ) (h : (α.1 : ℕ) ≠ 2) :
    (α.1 : ℕ) - 1 ∈ Icc 2 δ := by
  have h1 := Finset.mem_Icc.1 α.1.property
  rw [Finset.mem_Icc]
  omega

variable [LinearOrder σ]

/-- A register has a variable. -/
theorem toFinset_nonempty (α : MonomialRegister σ δ) : α.toMultiset.toFinset.Nonempty := by
  rw [← Finset.ne_empty_iff_nonempty, Ne, Multiset.toFinset_eq_empty]
  intro h
  have := α.two_le_card_toMultiset
  rw [h, Multiset.card_zero] at this
  omega

/-- The *last variable* of a register: its largest variable. -/
def last (α : MonomialRegister σ δ) : σ :=
  α.toMultiset.toFinset.max' α.toFinset_nonempty

/-- The last variable of a register occurs in it. -/
theorem last_mem (α : MonomialRegister σ δ) : α.last ∈ α.toMultiset :=
  Multiset.mem_toFinset.1 (Finset.max'_mem _ _)

/-- The register minus one copy of its last variable. -/
def rest (α : MonomialRegister σ δ) : Multiset σ := α.toMultiset.erase α.last

/-- `α` minus its last variable has one variable fewer. -/
theorem card_rest (α : MonomialRegister σ δ) : α.rest.card = α.1 - 1 := by
  rw [rest, Multiset.card_erase_of_mem α.last_mem, card_toMultiset]
  rfl

/-- `α` minus its last variable still has a variable. -/
theorem rest_toFinset_nonempty (α : MonomialRegister σ δ) : α.rest.toFinset.Nonempty := by
  rw [← Finset.ne_empty_iff_nonempty, Ne, Multiset.toFinset_eq_empty]
  intro h
  have h1 := α.card_rest
  have h2 := Finset.mem_Icc.1 α.1.property
  rw [h, Multiset.card_zero] at h1
  omega

/-- The *parent* of a register `α`: the monomial `α' = α - last α`, as a variable if it has
degree `1` and as a register otherwise. -/
def parent (α : MonomialRegister σ δ) : σ ⊕ MonomialRegister σ δ :=
  if h : (α.1 : ℕ) = 2 then Sum.inl (α.rest.toFinset.max' α.rest_toFinset_nonempty)
  else Sum.inr ⟨⟨α.1 - 1, α.sub_one_mem_Icc h⟩, ⟨α.rest, α.card_rest⟩⟩

/-- A register of degree `t ≠ 2` has a parent register, of degree `t - 1`. -/
theorem parent_eq_inr_card {α β : MonomialRegister σ δ} (h : α.parent = Sum.inr β) :
    (β.1 : ℕ) = α.1 - 1 := by
  unfold parent at h
  split at h
  · cases h
  · cases h
    rfl

/-- The value of a register is the value of its parent times its last variable. -/
theorem eval_eq_parent_mul {R : Type*} [CommMonoid R] (y : σ → R) (α : MonomialRegister σ δ) :
    α.eval y = Sum.elim y (fun β => β.eval y) α.parent * y α.last := by
  have e : y α.last * (α.rest.map y).prod = (α.toMultiset.map y).prod :=
    Multiset.prod_map_erase α.last_mem
  by_cases h : (α.1 : ℕ) = 2
  · have hc : α.rest.card = 1 := by rw [card_rest, h]
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 hc
    have hj : α.rest.toFinset.max' α.rest_toFinset_nonempty = a := by simp [ha]
    have hp : α.parent = Sum.inl (α.rest.toFinset.max' α.rest_toFinset_nonempty) := by
      unfold parent
      exact dite_eq_left h
    rw [hp, Sum.elim_inl, hj, eval, ← e, ha, Multiset.map_singleton, Multiset.prod_singleton,
      mul_comm]
  · have hp : α.parent = Sum.inr ⟨⟨α.1 - 1, α.sub_one_mem_Icc h⟩, ⟨α.rest, α.card_rest⟩⟩ := by
      unfold parent
      exact dite_eq_right h
    rw [hp, Sum.elim_inr, eval, ← e, mul_comm]
    rfl

/-- The **register equations** `w_α = (parent α) · y_{last α}` hold if and only if every register
carries the value of its monomial. -/
theorem forall_eq_parent_mul_iff {R : Type*} [CommMonoid R] (y : σ → R)
    (w : MonomialRegister σ δ → R) :
    (∀ α, w α = Sum.elim y w α.parent * y α.last) ↔ ∀ α, w α = α.eval y := by
  refine ⟨fun h => ?_, fun h α => ?_⟩
  · suffices ∀ k, ∀ α : MonomialRegister σ δ, (α.1 : ℕ) = k → w α = α.eval y from
      fun α => this _ α rfl
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro α hk
      rw [h α, eval_eq_parent_mul]
      congr 1
      rcases hp : α.parent with i | β
      · rfl
      · have h1 := parent_eq_inr_card hp
        have h2 := (Finset.mem_Icc.1 α.1.property).1
        exact ih _ (by omega) β rfl
  · rw [h α, eval_eq_parent_mul]
    rw [← _root_.funext h]

end MonomialRegister

variable {σ R : Type*} {δ : ℕ}

section CommSemiring

variable [CommSemiring R]

/-- A monomial (with coefficient `1`) after the substitution of registers: a register variable if
its degree is between `2` and `δ`, and the monomial itself otherwise. -/
noncomputable def linearizeMonomial (δ : ℕ) (m : σ →₀ ℕ) :
    MvPolynomial (σ ⊕ MonomialRegister σ δ) R :=
  if h : m.degree ∈ Icc 2 δ then
    X (Sum.inr ⟨⟨m.degree, h⟩, ⟨Finsupp.toMultiset m, by
      rw [Finsupp.card_toMultiset]; rfl⟩⟩)
  else rename Sum.inl (monomial m 1)

/-- The **linearization** of `P`: every monomial of degree `2, …, δ` replaced by its register. If
`P` has total degree at most `δ`, it is affine (`totalDegree_linearize_le`). -/
noncomputable def linearize (δ : ℕ) (P : MvPolynomial σ R) :
    MvPolynomial (σ ⊕ MonomialRegister σ δ) R :=
  ∑ m ∈ P.support, C (P.coeff m) * linearizeMonomial δ m

/-- A monomial of degree at most `δ` linearizes to an affine polynomial. -/
theorem totalDegree_linearizeMonomial_le {m : σ →₀ ℕ} (hm : m.degree ≤ δ) :
    (linearizeMonomial (R := R) δ m).totalDegree ≤ 1 := by
  unfold linearizeMonomial
  split_ifs with h
  · exact totalDegree_X_le_one _
  · refine (totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_)
    rw [Finset.mem_Icc] at h
    have h2 : m.degree ≤ 1 := by omega
    exact h2

/-- The linearization of a polynomial of total degree at most `δ` is affine. -/
theorem totalDegree_linearize_le {P : MvPolynomial σ R} (hP : P.totalDegree ≤ δ) :
    (linearize δ P).totalDegree ≤ 1 := by
  unfold linearize
  refine totalDegree_finsetSum_le fun m hm => ?_
  refine (totalDegree_mul _ _).trans ?_
  have hmδ : m.degree ≤ δ := (le_totalDegree hm).trans hP
  rw [totalDegree_C, zero_add]
  exact totalDegree_linearizeMonomial_le hmδ

/-- At the monomial values of the registers, a linearized monomial takes the value of the
monomial. -/
theorem eval_linearizeMonomial (y : σ → R) (m : σ →₀ ℕ) :
    eval (Sum.elim y fun α => α.eval y) (linearizeMonomial (R := R) δ m) =
      m.prod fun i k => y i ^ k := by
  unfold linearizeMonomial
  split_ifs with h
  · rw [eval_X, Sum.elim_inr]
    change ((Finsupp.toMultiset m).map y).prod = _
    rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
      Finsupp.prod_mapDomain_index (h := fun a n => a ^ n) (fun _ => pow_zero _)
        (fun _ _ _ => pow_add _ _ _)]
  · rw [eval_rename, Sum.elim_comp_inl, eval_monomial, one_mul]

/-- At the monomial values of the registers, the linearization of `P` takes the value of `P`. -/
theorem eval_linearize (y : σ → R) (P : MvPolynomial σ R) :
    eval (Sum.elim y fun α => α.eval y) (linearize δ P) = eval y P := by
  unfold linearize
  rw [map_sum, eval_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, eval_C, eval_linearizeMonomial]
  rfl

end CommSemiring

section CommRing

variable [CommRing R] [LinearOrder σ]

/-- The **register equation** of `α`: `w_α - (parent α) · y_{last α}`. -/
noncomputable def registerEquation (α : MonomialRegister σ δ) :
    MvPolynomial (σ ⊕ MonomialRegister σ δ) R :=
  X (Sum.inr α) - X α.parent * X (Sum.inl α.last)

/-- The register equations are quadratic. -/
theorem totalDegree_registerEquation_le (α : MonomialRegister σ δ) :
    (registerEquation (R := R) α).totalDegree ≤ 2 :=
  totalDegree_sub_le_of_le (totalDegree_X_le _ one_le_two)
    (totalDegree_mul_le_of_le (totalDegree_X_le_one _) (totalDegree_X_le_one _) le_rfl)

/-- The monomials of the register equation of `α` are `w_α` and `(parent α) · y_{last α}`. -/
theorem support_registerEquation_subset (α : MonomialRegister σ δ) :
    (registerEquation (R := R) α).support ⊆
      {Finsupp.single (Sum.inr α) 1,
        Finsupp.single α.parent 1 + Finsupp.single (Sum.inl α.last) 1} := by
  classical
  refine (support_sub _ _ _).trans (Finset.union_subset ?_ ?_)
  · rw [X]
    exact support_monomial_subset.trans (by simp)
  · rw [X, X, monomial_mul_monomial, one_mul]
    exact support_monomial_subset.trans (by simp)

/-- The value of a register equation. -/
@[simp]
theorem eval_registerEquation (v : σ ⊕ MonomialRegister σ δ → R) (α : MonomialRegister σ δ) :
    eval v (registerEquation α) = v (Sum.inr α) - v α.parent * v (Sum.inl α.last) := by
  simp [registerEquation]

/-- The register equations hold at `(y, w)` if and only if every register carries the value of
its monomial. -/
theorem forall_eval_registerEquation_eq_zero_iff (y : σ → R) (w : MonomialRegister σ δ → R) :
    (∀ α, eval (Sum.elim y w) (registerEquation α) = 0) ↔ ∀ α, w α = α.eval y := by
  rw [← MonomialRegister.forall_eq_parent_mul_iff]
  refine forall_congr' fun α => ?_
  rw [eval_registerEquation, sub_eq_zero]
  rcases α.parent with i | β <;> rfl

/-- **The quadratic system of `P`.** The register equations and the affine equation
`linearize δ P = 0` hold at `(y, w)` if and only if `w` is the vector of monomial values of `y` and
`P(y) = 0`. -/
theorem registerSystem_iff (P : MvPolynomial σ R) (y : σ → R) (w : MonomialRegister σ δ → R) :
    ((∀ α, eval (Sum.elim y w) (registerEquation α) = 0) ∧
        eval (Sum.elim y w) (linearize δ P) = 0) ↔
      (∀ α, w α = α.eval y) ∧ eval y P = 0 := by
  rw [forall_eval_registerEquation_eq_zero_iff]
  refine and_congr_right fun hw => ?_
  obtain rfl : w = fun α => α.eval y := _root_.funext hw
  rw [eval_linearize]

/-- **Natural solutions of the register system.** At natural values `y` of the variables, the
register equations and the linearized equations `linearize δ (P k) = 0` of a family of polynomials
have a solution `w` in natural numbers if and only if `y` is a common zero of the family (and then
`w` is the vector of monomial values of `y`). -/
theorem exists_natCast_registerSystem_iff {ι : Type*} (P : ι → MvPolynomial σ R) (y : σ → ℕ) :
    (∃ w : MonomialRegister σ δ → ℕ,
      (∀ α, eval (Sum.elim (fun i => (y i : R)) fun α => (w α : R)) (registerEquation α) = 0) ∧
        ∀ k, eval (Sum.elim (fun i => (y i : R)) fun α => (w α : R)) (linearize δ (P k)) = 0) ↔
      ∀ k, eval (fun i => (y i : R)) (P k) = 0 := by
  have hcast (α : MonomialRegister σ δ) : ((α.eval y : ℕ) : R) = α.eval fun i => (y i : R) := by
    simpa using MonomialRegister.map_eval (Nat.castRingHom R) y α
  simp_rw [forall_eval_registerEquation_eq_zero_iff]
  constructor
  · rintro ⟨w, hw, hP⟩ k
    rw [← eval_linearize (δ := δ), ← _root_.funext hw]
    exact hP k
  · intro hP
    refine ⟨fun α => α.eval y, hcast, fun k => ?_⟩
    rw [_root_.funext hcast, eval_linearize]
    exact hP k

end CommRing

end MvPolynomial
