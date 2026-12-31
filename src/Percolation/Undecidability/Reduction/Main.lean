/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Reduction.Networks
public import Percolation.Undecidability.Reduction.Statements

/-!
# Equations as inequalities: the theorems and their corollaries

The statements of `Percolation.Undecidability.Reduction.Statements` for the functions
`hubInequality`, `hubQuadratic`, `siteInequality` and `siteQuadratic` (`hubEquationReduction`,
`hubQuadraticReduction`, `siteEquationReduction`, `siteQuadraticReduction`), and every program as an
inequality (`hubInequalityOfProgram`, `siteInequalityOfProgram`).

**Corollaries.** Let the equations of degree at most `g` in `b` unknowns describe all computably
enumerable sets, for instance `(b, g) = (58, 4)`, `(14, 226572)`, or `b = 9` and some `g`
(`EquationsUniversal`). Then for the inequalities of the bounded degree of the reduction the
violated ones form a c.e.-complete set, the valid ones do not form a computably enumerable set, and
validity is not decidable: `hubInequality_complete`, `siteInequality_complete`, and for the
inequalities `∑ⱼ Lⱼ² ≥ Z²` `hubQuadratic_complete`, `siteQuadratic_complete`, together with the
solvability of systems of linear conditions with one strict inequality.
-/

@[expose] public section

open Nat.Partrec (Code)
open scoped Percolation.Partitions Percolation.Codes
open PosetLaws

namespace Percolation

/-- Not violated means valid. -/
private theorem not_exists_lt_iff {X : Type*} {V : Set X} {φ : X → ℝ} :
    (¬∃ μ ∈ V, φ μ < 0) ↔ ∀ μ ∈ V, 0 ≤ φ μ := by
  push Not
  rfl

/-! ### Hub networks -/

section Hub

variable {n b g : ℕ} {V : Set (Setoid (Fin n) → ℝ)}

/-- **Equations become inequalities for hub networks.** -/
theorem hubEquationReduction : HubEquationReduction := fun n =>
  ⟨fun x => hubInequality n x.1 x.2.1 x.2.2, Primrec.to_comp (by primrec),
    fun _ _ hb hn hg₁ _ hP hg => ⟨degree_hubInequality_le hP hg, fun _ h₁ h₂ =>
      exists_eval_hubInequality_neg_iff hb hn hg₁ hP hg h₁ h₂⟩⟩

/-- **Equations become inequalities `∑ⱼ Lⱼ² ≥ Z²` for hub networks.** -/
theorem hubQuadraticReduction : HubQuadraticReduction := fun n =>
  ⟨fun x => hubQuadratic n x.1 x.2.1 x.2.2, Primrec.to_comp (by primrec),
    fun _ _ hn hg₁ _ hP hg => ⟨nonneg_of_mem_hubQuadratic n _ _ _, fun _ h₁ h₂ =>
      tfae_hubQuadratic hn hg₁ hP hg h₁ h₂⟩⟩

/-- The polynomials of hub networks as a reduction from equations. -/
theorem isEquationReduction_hubInequality (hb : 1 ≤ b) (hn : 4 * b ≤ n) (hg₁ : 1 ≤ g)
    (h₁ : hubLaws (Fin n) ⊆ V) (h₂ : V ⊆ closure (hubLaws (Fin n))) :
    IsEquationReduction b g (hubInequality n b g)
      (fun Q => Q.degree ≤ 100 * b * g + 9652 * b + 8) fun Q => ∃ μ ∈ V, Q.eval μ < 0 :=
  fun _ hP hg => ⟨degree_hubInequality_le hP hg,
    exists_eval_hubInequality_neg_iff hb hn hg₁ hP hg h₁ h₂⟩

/-- The inequalities `∑ⱼ Lⱼ² ≥ Z²` of hub networks as a reduction from equations. -/
theorem isEquationReduction_hubQuadratic (hn : b * (5 + max 4 g) + g + 25 ≤ n) (hg₁ : 1 ≤ g)
    (h₁ : hubLaws (Fin n) ⊆ V) (h₂ : V ⊆ closure (hubLaws (Fin n))) :
    IsEquationReduction b g (hubQuadratic n b g) (fun e => ∀ t ∈ e.2, 0 ≤ t.2)
      fun e => ∃ μ ∈ V, oneNegSquare e μ < 0 :=
  fun _ hP hg => ⟨nonneg_of_mem_hubQuadratic n b g _,
    ((tfae_hubQuadratic hn hg₁ hP hg h₁ h₂).out 1 2).symm⟩

/-- **Validity on hub networks is undecidable**, with an explicit degree and for all sets `V`
between the laws of hub networks and their closure. -/
theorem hubInequality_complete (hU : EquationsUniversal b g) (hb : 1 ≤ b) (hn : 4 * b ≤ n)
    (hg₁ : 1 ≤ g) (h₁ : hubLaws (Fin n) ⊆ V) (h₂ : V ⊆ closure (hubLaws (Fin n))) :
    (REPred fun Q : PolyList (Setoid (Fin n)) =>
        Q.degree ≤ 100 * b * g + 9652 * b + 8 ∧ ∃ μ ∈ V, Q.eval μ < 0) ∧
      (∀ W : ℕ → Prop, REPred W → W ≤₀ fun Q : PolyList (Setoid (Fin n)) =>
        Q.degree ≤ 100 * b * g + 9652 * b + 8 ∧ ∃ μ ∈ V, Q.eval μ < 0) ∧
      (¬REPred fun Q : PolyList (Setoid (Fin n)) =>
        Q.degree ≤ 100 * b * g + 9652 * b + 8 ∧ ∀ μ ∈ V, 0 ≤ Q.eval μ) ∧
      ¬ComputablePred fun Q : PolyList (Setoid (Fin n)) => ∀ μ ∈ V, 0 ≤ Q.eval μ :=
  polynomial_of_reduction (rePred_exists_mem_hubLaws_eval_neg n)
    ((isEquationReduction_hubInequality hb hn hg₁ subset_rfl subset_closure).exists_reduction
      (primrec_hubInequality (.const b) (.const g) .id).to_comp hU) h₁ h₂

/-- Every computably enumerable set reduces to the inequalities `∑ⱼ Lⱼ² ≥ Z²` of hub networks, in
the form that `quadratic_of_reduction` needs. -/
theorem exists_hubQuadratic_reduction (hU : EquationsUniversal b g)
    (hn : b * (5 + max 4 g) + g + 25 ≤ n) (hg₁ : 1 ≤ g)
    (W : ℕ → Prop) (hW : REPred W) :
    ∃ f : ℕ → List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)), Computable f ∧ ∀ j,
      (∀ t ∈ (f j).2, 0 ≤ t.2) ∧
      (W j → ∃ μ ∈ hubLaws (Fin n),
        ((f j).1.map fun L => L.eval μ ^ 2).sum < (f j).2.eval μ ^ 2) ∧
      ((∃ μ ∈ closure (hubLaws (Fin n)), 0 < (f j).2.eval μ ∧
        ∀ L ∈ (f j).1, |L.eval μ| ≤ (f j).2.eval μ) → W j) :=
  hU.exists_quadratic_reduction (primrec_hubQuadratic (.const b) (.const g) .id).to_comp
    (nonneg_of_mem_hubQuadratic n b g)
    (fun _ hP hg _ h₁ h₂ => tfae_hubQuadratic hn hg₁ hP hg h₁ h₂) W hW

/-- **Validity of the inequalities `∑ⱼ Lⱼ² ≥ Z²` on hub networks is undecidable**, and so is the
question whether a system of linear equalities, weak inequalities and one strict inequality has a
solution, for all sets `V` between the laws of hub networks and their closure. -/
theorem hubQuadratic_complete (hU : EquationsUniversal b g)
    (hn : b * (5 + max 4 g) + g + 25 ≤ n) (hg₁ : 1 ≤ g) (h₁ : hubLaws (Fin n) ⊆ V)
    (h₂ : V ⊆ closure (hubLaws (Fin n))) :
    (REPred fun e : List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)) =>
        (∀ t ∈ e.2, 0 ≤ t.2) ∧ ∃ μ ∈ V, oneNegSquare e μ < 0) ∧
      (∀ W : ℕ → Prop, REPred W →
        W ≤₀ fun e : List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)) =>
          (∀ t ∈ e.2, 0 ≤ t.2) ∧ ∃ μ ∈ V, oneNegSquare e μ < 0) ∧
      (¬REPred fun e : List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)) =>
        (∀ t ∈ e.2, 0 ≤ t.2) ∧ ∀ μ ∈ V, 0 ≤ oneNegSquare e μ) ∧
      (¬ComputablePred fun e : List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)) =>
        ∀ μ ∈ V, 0 ≤ oneNegSquare e μ) ∧
      ¬ComputablePred fun s : LinSystem (Setoid (Fin n)) => s.Feasible V :=
  (quadratic_of_reduction (fun _ => nonneg_of_mem_hubLaws) (rePred_exists_mem_hubLaws_eval_neg n)
    (exists_hubQuadratic_reduction hU hn hg₁)).1 V h₁ h₂

/-- **Every program as an inequality for hub networks.** -/
theorem hubInequalityOfProgram : HubInequalityOfProgram := by
  constructor
  · obtain ⟨F, hF, h⟩ := (isEquationReduction_hubInequality (n := 232) (b := 58) (g := 4)
      (by norm_num) le_rfl (by norm_num) subset_rfl subset_closure).exists_program
        (primrec_hubInequality (.const 58) (.const 4) .id).to_comp equationsUniversal_fiftyEight
    exact ⟨F, hF, fun c => ⟨(h c).1, by rw [← (h c).2, not_exists_lt_iff]⟩⟩
  · obtain ⟨F, hF, h⟩ := (isEquationReduction_hubQuadratic (n := 551) (b := 58) (g := 4)
      (by norm_num) (by norm_num) subset_rfl subset_closure).exists_program
        (primrec_hubQuadratic (.const 58) (.const 4) .id).to_comp equationsUniversal_fiftyEight
    exact ⟨F, hF, fun c => ⟨(h c).1, by rw [← (h c).2, not_exists_lt_iff]⟩⟩

end Hub

/-! ### All networks -/

section Site

variable {n q m b g : ℕ} {V : Set (Setoid (Fin n) → ℝ)}

/-- **Equations become inequalities for all networks.** -/
theorem siteEquationReduction : SiteEquationReduction := fun n =>
  ⟨fun x => siteInequality n x.1 x.2.1 x.2.2, Primrec.to_comp (by primrec),
    fun _ _ hn hg₁ _ hP hg => ⟨degree_siteInequality_le n _ _ _, fun _ h₁ h₂ =>
      exists_eval_siteInequality_neg_iff hn hg₁ hP hg h₁ h₂⟩⟩

/-- **Equations become inequalities `∑ⱼ Lⱼ² ≥ Z²` for all networks.** -/
theorem siteQuadraticReduction : SiteQuadraticReduction := fun n =>
  ⟨fun x => siteQuadratic n x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2, Primrec.to_comp (by primrec),
    fun _ _ _ _ hq hgq hm hn hg₁ _ hP hg => ⟨nonneg_of_mem_siteQuadratic n _ _ _ _ _, fun _ h₁ h₂ =>
      tfae_siteQuadratic hq hgq hm hn hg₁ hP hg h₁ h₂⟩⟩

/-- The polynomials of site percolation as a reduction from equations. -/
theorem isEquationReduction_siteInequality (hn : 313 * b + 4 ≤ n) (hg₁ : 1 ≤ g)
    (h₁ : siteLaws (Fin n) ⊆ V) (h₂ : V ⊆ closure (siteLaws (Fin n))) :
    IsEquationReduction b g (siteInequality n b g)
      (fun Q => Q.degree ≤ 2 ^ 31 * (g + 4098) + 2 * b * (g + 1) + 322)
        fun Q => ∃ μ ∈ V, Q.eval μ < 0 :=
  fun P hP hg => ⟨degree_siteInequality_le n b g P,
    exists_eval_siteInequality_neg_iff hn hg₁ hP hg h₁ h₂⟩

/-- The inequalities `∑ⱼ Lⱼ² ≥ Z²` of site percolation as a reduction from equations. -/
theorem isEquationReduction_siteQuadratic (hq : 7 ≤ q) (hgq : g < 2 ^ (q + 1))
    (hm : g + 4098 < 2 ^ m) (hn : (314 + 3 * q) * b + 3 * m + 92 ≤ n) (hg₁ : 1 ≤ g)
    (h₁ : siteLaws (Fin n) ⊆ V) (h₂ : V ⊆ closure (siteLaws (Fin n))) :
    IsEquationReduction b g (siteQuadratic n q m b g) (fun e => ∀ t ∈ e.2, 0 ≤ t.2)
      fun e => ∃ μ ∈ V, oneNegSquare e μ < 0 :=
  fun _ hP hg => ⟨nonneg_of_mem_siteQuadratic n q m b g _,
    ((tfae_siteQuadratic hq hgq hm hn hg₁ hP hg h₁ h₂).out 1 2).symm⟩

/-- **Validity on all networks is undecidable**, with an explicit degree and for all sets `V`
between the laws of site percolation and their closure. -/
theorem siteInequality_complete (hU : EquationsUniversal b g) (hn : 313 * b + 4 ≤ n)
    (hg₁ : 1 ≤ g) (h₁ : siteLaws (Fin n) ⊆ V) (h₂ : V ⊆ closure (siteLaws (Fin n))) :
    (REPred fun Q : PolyList (Setoid (Fin n)) =>
        Q.degree ≤ 2 ^ 31 * (g + 4098) + 2 * b * (g + 1) + 322 ∧ ∃ μ ∈ V, Q.eval μ < 0) ∧
      (∀ W : ℕ → Prop, REPred W → W ≤₀ fun Q : PolyList (Setoid (Fin n)) =>
        Q.degree ≤ 2 ^ 31 * (g + 4098) + 2 * b * (g + 1) + 322 ∧ ∃ μ ∈ V, Q.eval μ < 0) ∧
      (¬REPred fun Q : PolyList (Setoid (Fin n)) =>
        Q.degree ≤ 2 ^ 31 * (g + 4098) + 2 * b * (g + 1) + 322 ∧ ∀ μ ∈ V, 0 ≤ Q.eval μ) ∧
      ¬ComputablePred fun Q : PolyList (Setoid (Fin n)) => ∀ μ ∈ V, 0 ≤ Q.eval μ :=
  polynomial_of_reduction (rePred_exists_mem_siteLaws_eval_neg n)
    ((isEquationReduction_siteInequality hn hg₁ subset_rfl subset_closure).exists_reduction
      (primrec_siteInequality (.const b) (.const g) .id).to_comp hU) h₁ h₂

/-- Every computably enumerable set reduces to the inequalities `∑ⱼ Lⱼ² ≥ Z²` of site percolation,
in the form that `quadratic_of_reduction` needs. -/
theorem exists_siteQuadratic_reduction (hU : EquationsUniversal b g) (hq : 7 ≤ q)
    (hgq : g < 2 ^ (q + 1)) (hm : g + 4098 < 2 ^ m) (hn : (314 + 3 * q) * b + 3 * m + 92 ≤ n)
    (hg₁ : 1 ≤ g)
    (W : ℕ → Prop) (hW : REPred W) :
    ∃ f : ℕ → List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)), Computable f ∧ ∀ j,
      (∀ t ∈ (f j).2, 0 ≤ t.2) ∧
      (W j → ∃ μ ∈ siteLaws (Fin n),
        ((f j).1.map fun L => L.eval μ ^ 2).sum < (f j).2.eval μ ^ 2) ∧
      ((∃ μ ∈ closure (siteLaws (Fin n)), 0 < (f j).2.eval μ ∧
        ∀ L ∈ (f j).1, |L.eval μ| ≤ (f j).2.eval μ) → W j) :=
  hU.exists_quadratic_reduction
    (primrec_siteQuadratic (.const q) (.const m) (.const b) (.const g) .id).to_comp
    (nonneg_of_mem_siteQuadratic n q m b g)
    (fun _ hP hg _ h₁ h₂ => tfae_siteQuadratic hq hgq hm hn hg₁ hP hg h₁ h₂) W hW

/-- **Validity of the inequalities `∑ⱼ Lⱼ² ≥ Z²` on all networks is undecidable**, and so is the
question whether a system of linear equalities, weak inequalities and one strict inequality has a
solution, for all sets `V` between the laws of site percolation and their closure. -/
theorem siteQuadratic_complete (hU : EquationsUniversal b g) (hq : 7 ≤ q) (hgq : g < 2 ^ (q + 1))
    (hm : g + 4098 < 2 ^ m) (hn : (314 + 3 * q) * b + 3 * m + 92 ≤ n) (hg₁ : 1 ≤ g)
    (h₁ : siteLaws (Fin n) ⊆ V) (h₂ : V ⊆ closure (siteLaws (Fin n))) :
    (REPred fun e : List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)) =>
        (∀ t ∈ e.2, 0 ≤ t.2) ∧ ∃ μ ∈ V, oneNegSquare e μ < 0) ∧
      (∀ W : ℕ → Prop, REPred W →
        W ≤₀ fun e : List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)) =>
          (∀ t ∈ e.2, 0 ≤ t.2) ∧ ∃ μ ∈ V, oneNegSquare e μ < 0) ∧
      (¬REPred fun e : List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)) =>
        (∀ t ∈ e.2, 0 ≤ t.2) ∧ ∀ μ ∈ V, 0 ≤ oneNegSquare e μ) ∧
      (¬ComputablePred fun e : List (LinForm (Setoid (Fin n))) × LinForm (Setoid (Fin n)) =>
        ∀ μ ∈ V, 0 ≤ oneNegSquare e μ) ∧
      ¬ComputablePred fun s : LinSystem (Setoid (Fin n)) => s.Feasible V :=
  (quadratic_of_reduction (fun _ => nonneg_of_mem_siteLaws) (rePred_exists_mem_siteLaws_eval_neg n)
    (exists_siteQuadratic_reduction hU hq hgq hm hn hg₁)).1 V h₁ h₂

/-- **Every program as an inequality for all networks.** -/
theorem siteInequalityOfProgram : SiteInequalityOfProgram := by
  constructor
  · obtain ⟨F, hF, h⟩ := (isEquationReduction_siteInequality (n := 18158) (b := 58) (g := 4)
      le_rfl (by norm_num) subset_rfl subset_closure).exists_program
        (primrec_siteInequality (.const 58) (.const 4) .id).to_comp equationsUniversal_fiftyEight
    exact ⟨F, hF, fun c => ⟨(h c).1.trans_eq (by norm_num), by
      rw [← (h c).2, not_exists_lt_iff]⟩⟩
  · obtain ⟨F, hF, h⟩ := (isEquationReduction_siteQuadratic (n := 5256) (q := 17) (m := 18)
      (b := 14) (g := 226572) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
        subset_rfl subset_closure).exists_program
          (primrec_siteQuadratic (.const 17) (.const 18) (.const 14) (.const 226572) .id).to_comp
            equationsUniversal_fourteen
    exact ⟨F, hF, fun c => ⟨(h c).1, by rw [← (h c).2, not_exists_lt_iff]⟩⟩

end Site

end Percolation
