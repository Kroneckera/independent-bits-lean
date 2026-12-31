/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Laws.SiteLaws
public import Percolation.Undecidability.Codes
public import Percolation.Undecidability.Decidable.FormulaValidity
public import Tarski.RealAlgebraicGeometry.Semialgebraic.FiniteType

/-!
# Nonnegativity of polynomials on the site laws of three terminals is decidable

Outline: `GUIDE.md` §10.8. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
§6.1, item 1. Source: the decidability of validity on $\mathcal S_3$ in the three-terminal site
framework, through Tarski's theorem.

The five partitions of three terminals are `⊥`, `alone 0`, `alone 1`, `alone 2`, `⊤`
(`setoidFinThreeEquiv`), and `cubicRegion` is defined by an explicit quantifier-free formula
(`cubicFormula`), the maximum in its cubic inequality split into two cases. Hence nonnegativity on
`cubicRegion` is decidable by Tarski's theorem (`computablePred_forall_mem_cubicRegion_nonneg`,
from `PolyList.computablePred_forall_nonneg_of_holds_iff`) and `cubicRegion` is
semialgebraic with rational coefficients (`isSemialgebraicSet_cubicRegion`), and so are the site
laws of three terminals, which form `cubicRegion` (`siteLaws_fin_three`):
`computablePred_forall_mem_siteLaws_fin_three_nonneg`, `isSemialgebraicSet_siteLaws_fin_three`.
-/

@[expose] public section

open Tarski
open scoped Percolation.Partitions Percolation.Codes
open PosetLaws

namespace Percolation

/-- The five partitions of three terminals are `⊥`, `alone 0`, `alone 1`, `alone 2`, `⊤`. -/
theorem bijective_setoidFinThree :
    Function.Bijective (![⊥, alone 0, alone 1, alone 2, ⊤] : Fin 5 → Setoid (Fin 3)) := by
  have h : Function.Bijective (![.bot, .atom 0, .atom 1, .atom 2, .top] : Fin 5 → Mk 3) := by
    decide
  convert setoidFinThreeOrderIso.symm.bijective.comp h using 1
  funext i
  fin_cases i <;> rfl

/-- The partitions of three terminals numbered `⊥ ↦ 0`, `alone 0 ↦ 1`, `alone 1 ↦ 2`,
`alone 2 ↦ 3`, `⊤ ↦ 4`. -/
noncomputable def setoidFinThreeEquiv : Setoid (Fin 3) ≃ Fin 5 :=
  (Equiv.ofBijective _ bijective_setoidFinThree).symm

/-- The partition numbered `i`. -/
@[simp]
theorem setoidFinThreeEquiv_symm_apply (i : Fin 5) :
    setoidFinThreeEquiv.symm i = (![⊥, alone 0, alone 1, alone 2, ⊤] : Fin 5 → Setoid (Fin 3)) i :=
  rfl

@[simp] theorem setoidFinThreeEquiv_bot : setoidFinThreeEquiv ⊥ = 0 :=
  setoidFinThreeEquiv.eq_symm_apply.1 rfl

@[simp] theorem setoidFinThreeEquiv_alone_zero : setoidFinThreeEquiv (alone 0) = 1 :=
  setoidFinThreeEquiv.eq_symm_apply.1 rfl

@[simp] theorem setoidFinThreeEquiv_alone_one : setoidFinThreeEquiv (alone 1) = 2 :=
  setoidFinThreeEquiv.eq_symm_apply.1 rfl

@[simp] theorem setoidFinThreeEquiv_alone_two : setoidFinThreeEquiv (alone 2) = 3 :=
  setoidFinThreeEquiv.eq_symm_apply.1 rfl

@[simp] theorem setoidFinThreeEquiv_top : setoidFinThreeEquiv ⊤ = 4 :=
  setoidFinThreeEquiv.eq_symm_apply.1 rfl

/-- The cubic inequality `∏ᵢ (s + aᵢ) ≤ s²` of `cubicRegion` for a term `s`, with
`aᵢ = var (i + 1)` the mass of `alone i`. -/
def cubicAtom (s : Term) : Formula :=
  Formula.le (.mul (.mul (.add s (.var 1)) (.add s (.var 2))) (.add s (.var 3))) (.mul s s)

/-- The formula in the variables `var 0, …, var 4` (the masses of `⊥`, `alone 0`, `alone 1`,
`alone 2`, `⊤`) that defines `cubicRegion`: nonnegative masses of sum one,
`a₀a₁ + a₀a₂ + a₁a₂ ≤ b t`, and the cubic inequality at `max b t`, split into the cases
`b ≤ t` and `t ≤ b`. -/
def cubicFormula : Formula :=
  Formula.conj
    [Formula.le (.const 0) (.var 0), Formula.le (.const 0) (.var 1),
      Formula.le (.const 0) (.var 2), Formula.le (.const 0) (.var 3),
      Formula.le (.const 0) (.var 4),
      .eqZero ((((((Term.var 0).add (.var 1)).add (.var 2)).add (.var 3)).add (.var 4)).sub
        (.const 1)),
      Formula.le (((Term.mul (.var 1) (.var 2)).add (.mul (.var 1) (.var 3))).add
        (.mul (.var 2) (.var 3))) (.mul (.var 0) (.var 4)),
      ((Formula.le (.var 0) (.var 4)).and (cubicAtom (.var 4))).or
        ((Formula.le (.var 4) (.var 0)).and (cubicAtom (.var 0)))]

/-- `cubicFormula` is quantifier-free. -/
theorem isQF_cubicFormula : cubicFormula.IsQF := by
  simp [cubicFormula, cubicAtom, Formula.isQF_conj]

/-- The maximum split into the cases `b ≤ t` and `t ≤ b` gives the predicate at `max b t`. -/
private theorem cubic_max_iff (b t : ℝ) (C : ℝ → Prop) :
    (b ≤ t ∧ C t) ∨ (t ≤ b ∧ C b) ↔ C (max b t) := by
  rcases le_total b t with h | h
  · rw [max_eq_right h]
    exact ⟨fun h' => h'.elim And.right fun ⟨h'', hc⟩ => le_antisymm h h'' ▸ hc,
      fun hc => .inl ⟨h, hc⟩⟩
  · rw [max_eq_left h]
    exact ⟨fun h' => h'.elim (fun ⟨h'', hc⟩ => le_antisymm h h'' ▸ hc) And.right,
      fun hc => .inr ⟨h, hc⟩⟩

/-- `cubicFormula` defines `cubicRegion`. -/
theorem holds_cubicFormula_iff (x : Fin 5 → ℝ) (c : ℕ → ℝ) :
    cubicFormula.Holds (joinEnv x c) ↔ x ∘ setoidFinThreeEquiv ∈ cubicRegion := by
  have h0 : joinEnv x c 0 = x 0 := joinEnv_of_lt x c (by norm_num)
  have h1 : joinEnv x c 1 = x 1 := joinEnv_of_lt x c (by norm_num)
  have h2 : joinEnv x c 2 = x 2 := joinEnv_of_lt x c (by norm_num)
  have h3 : joinEnv x c 3 = x 3 := joinEnv_of_lt x c (by norm_num)
  have h4 : joinEnv x c 4 = x 4 := joinEnv_of_lt x c (by norm_num)
  have hC := cubic_max_iff (x 0) (x 4) fun m => (m + x 1) * (m + x 2) * (m + x 3) ≤ m * m
  rw [mem_cubicRegion_iff_coords]
  simp only [cubicFormula, cubicAtom, Formula.holds_conj, List.mem_cons, List.not_mem_nil,
    forall_eq_or_imp, Formula.holds_le, Formula.holds_and, Formula.holds_or, Formula.holds_eqZero,
    Term.eval_var, Term.eval_const, Term.eval_add, Term.eval_mul, Term.eval_sub, Int.cast_zero,
    Int.cast_one, h0, h1, h2, h3, h4, Function.comp_apply, setoidFinThreeEquiv_bot,
    setoidFinThreeEquiv_top, Fin.forall_fin_succ, Fin.succ_zero_eq_one', Fin.succ_one_eq_two',
    setoidFinThreeEquiv_alone_zero, setoidFinThreeEquiv_alone_one, setoidFinThreeEquiv_alone_two,
    IsEmpty.forall_iff, implies_true, and_true, sub_eq_zero, sq, hC]
  constructor
  · rintro ⟨a0, a1, a2, a3, a4, hS, hP, hC⟩
    exact ⟨a0, a4, ⟨a1, a2, a3⟩, by linarith, hP, hC⟩
  · rintro ⟨a0, a4, ⟨a1, a2, a3⟩, hS, hP, hC⟩
    exact ⟨a0, a1, a2, a3, a4, by linarith, hP, hC⟩

/-- **Nonnegativity on `cubicRegion` is decidable** for integer polynomials in the masses. -/
theorem computablePred_forall_mem_cubicRegion_nonneg :
    ComputablePred fun Q : PolyList (Setoid (Fin 3)) => ∀ μ ∈ cubicRegion, 0 ≤ Q.eval μ :=
  PolyList.computablePred_forall_nonneg_of_holds_iff setoidFinThreeEquiv holds_cubicFormula_iff

/-- **Nonnegativity on the site laws of three terminals is decidable** for integer polynomials in
the masses, since the site laws form `cubicRegion` (`siteLaws_fin_three`). -/
theorem computablePred_forall_mem_siteLaws_fin_three_nonneg :
    ComputablePred fun Q : PolyList (Setoid (Fin 3)) => ∀ μ ∈ siteLaws (Fin 3), 0 ≤ Q.eval μ :=
  siteLaws_fin_three ▸ computablePred_forall_mem_cubicRegion_nonneg

/-- **The cubic region is semialgebraic**, with rational coefficients: it is defined by the
quantifier-free formula `cubicFormula`. -/
theorem isSemialgebraicSet_cubicRegion : IsSemialgebraicSet ℚ cubicRegion :=
  isSemialgebraicSet_of_holds_iff setoidFinThreeEquiv isQF_cubicFormula holds_cubicFormula_iff

/-- **The site laws of three terminals are semialgebraic** with rational coefficients, since they
form the cubic region (`siteLaws_fin_three`). -/
theorem isSemialgebraicSet_siteLaws_fin_three : IsSemialgebraicSet ℚ (siteLaws (Fin 3)) :=
  siteLaws_fin_three ▸ isSemialgebraicSet_cubicRegion

end Percolation
