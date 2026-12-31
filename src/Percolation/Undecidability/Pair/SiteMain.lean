/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.NineUnknowns
public import Percolation.Undecidability.Pair.SiteMain.Compiler.Degree
public import Percolation.Undecidability.Pair.SiteMain.Complete.Main
public import Percolation.Undecidability.Pair.SiteMain.Sound.Rounding
public import Percolation.Undecidability.Reduction.PairQuadratic.Matrix

/-!
# Diophantine equations and site pair probabilities

For the site pair reduction in `GUIDE.md` §10, strict negativity is invariant under passing
from the finite networks to any intermediate class of pair matrices. Quadratic compilation
uses only increasing pairs and preserves the sign test in both directions.
-/

@[expose] public section

open PosetLaws
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation

open SiteMain

/-- A computable reduction from `b` positive unknowns and degree `g` to a strict violation
on pair matrices with `b + 276000` or more terminals, of degree at most `max 8 (2 * g + 2)`. -/
theorem sitePairEquationReduction : SitePairEquationReduction := by
  intro n
  by_cases hn0 : n = 0
  · exact ⟨fun _ => [], Computable.const _, fun b g hb hn => by omega⟩
  let : NeZero n := ⟨hn0⟩
  refine ⟨fun x => (sitePairEquationPoly x).relabel (toFinPair n),
    (PolyList.primrec_relabel (primrec_toFinPair n)).to_comp.comp computable_sitePairEquationPoly,
    fun b g hb hn P hP hg => ?_⟩
  have hsize : b + siteMainOverhead ≤ n := hn
  refine ⟨(PolyList.degree_relabel _ _).trans_le (degree_sitePairEquationPoly_le hg),
    fun X h₁ h₂ => ?_⟩
  rw [exists_mem_neg_iff_of_pairLaws h₁ h₂]
  simp only [eval_relabel_toFinPair (usesLabels_sitePairEquationPoly hsize hP hg)]
  exact ⟨sound_sitePairEquationPoly hb hsize hP hg subset_closure,
    complete_sitePairEquationPoly hb hsize hP hg⟩

/-- One degree bound suffices for input equations of arbitrary degree and arity. The
computed polynomial does not depend on the intermediate class of pair matrices. -/
theorem exists_sitePair_reduction :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ n : ℕ, 276009 ≤ n → ∃ F : PolyList ℕ → PolyList (Fin n × Fin n),
      Computable F ∧ ∀ P, (F P).degree ≤ D ∧ ∀ X : Set (Fin n × Fin n → ℝ),
        sitePairLaws (Fin n) ⊆ X → X ⊆ closure (sitePairLaws (Fin n)) →
          ((∃ x ∈ X, (F P).eval x < 0) ↔ P.HasPosRoot) := by
  obtain ⟨g, G, hG, h⟩ := PolyList.exists_computable_nine_unknowns
  refine ⟨max 8 (2 * g + 2), le_max_of_le_left (by omega), fun n hn => ?_⟩
  obtain ⟨F, hF, hred⟩ := sitePairEquationReduction n
  refine ⟨fun P => F (9, g, G P), hF.comp ((Computable.const 9).pair
    ((Computable.const g).pair hG)), fun P => ?_⟩
  obtain ⟨hp, hd, he⟩ := h P
  obtain ⟨hdeg, hv⟩ := hred 9 g (by omega) (by omega) _ hp hd
  exact ⟨hdeg, fun X h₁ h₂ => (hv X h₁ h₂).trans he⟩

private theorem violation_of_equations {n b g : ℕ} {X : Set (Fin n × Fin n → ℝ)}
    (h₁ : sitePairLaws (Fin n) ⊆ X) (h₂ : X ⊆ closure (sitePairLaws (Fin n)))
    {S : PolyList (Fin n × Fin n) → Prop} (hS : PrimrecPred S)
    (hU : EquationsUniversal b g) {F : PolyList ℕ → PolyList (Fin n × Fin n)} (hF : Computable F)
    (h : IsEquationReduction b g F S fun Q => ∃ x ∈ sitePairLaws (Fin n), Q.eval x < 0) :
    IsViolationComplete S X := by
  have hX (Q : PolyList (Fin n × Fin n)) :
      (∃ x ∈ X, Q.eval x < 0) ↔ ∃ x ∈ sitePairLaws (Fin n), Q.eval x < 0 :=
    exists_mem_lt_zero_iff_of_subset_closure Q.continuous_eval h₁ h₂
  have hred : IsEquationReduction b g F S fun Q => ∃ x ∈ X, Q.eval x < 0 :=
    fun P hp hd => ⟨(h P hp hd).1, (hX _).trans (h P hp hd).2⟩
  obtain ⟨hcomplete, hne, hnc, -⟩ := hred.complete hF hU
  refine ⟨hS.computablePred.to_re.and ((rePred_exists_mem_sitePairLaws_eval_neg n).of_eq
    fun Q => (hX Q).symm), hcomplete, ?_, ?_⟩
  · simpa only [not_exists, not_and, not_lt] using hne
  · simpa only [not_exists, not_and, not_lt] using hnc

/-- Strict violation is c.e.-complete at one fixed degree from 276009 terminals onwards. -/
theorem sitePairPolynomialComplete : SitePairPolynomialComplete := by
  obtain ⟨D, -, hD⟩ := exists_sitePair_reduction
  refine ⟨D, fun n hn X h₁ h₂ => ?_⟩
  obtain ⟨F, hF, h⟩ := hD n hn
  exact violation_of_equations h₁ h₂ (Primrec.nat_le.comp PolyList.primrec_degree
    (Primrec.const D)) equationsUniversal_fiftyEight hF fun P _ _ =>
      ⟨(h P).1, (h P).2 _ subset_rfl subset_closure⟩

/-- Compile the reduction at a fixed size to a quadratic, then extend by unused labels. -/
private theorem quadratic_at_larger_size {b g m D : ℕ} (hU : EquationsUniversal b g)
    (hm : 1 ≤ m) (hD : 1 ≤ D) {F : PolyList ℕ → PolyList (Fin m × Fin m)} (hF : Computable F)
    (h : IsEquationReduction b g F (fun Q => Q.degree ≤ D)
      fun Q => ∃ x ∈ sitePairLaws (Fin m), Q.eval x < 0) : SitePairQuadraticUndecidable := by
  refine ⟨pairQuadraticLabels m D, fun n hn X h₁ h₂ => ?_⟩
  let ι := Prod.map (Fin.castLE hn) (Fin.castLE hn)
  have hc := (primrec_compilePairQuadratic m D).to_comp.comp hF
  refine violation_of_equations h₁ h₂ (primrecPred_isPairQuadratic n) hU
    ((PolyList.primrec_relabel (Primrec.dom_finite ι)).to_comp.comp hc) ?_
  intro P hp hd
  obtain ⟨hdeg, he⟩ := h P hp hd
  refine ⟨(isPairQuadratic_compilePairQuadratic hm hdeg).relabel_castLE hn, ?_⟩
  exact (isPairLawFamily_siteLaws.exists_mem_relabel_castLE hn _).trans
    ((isPairLawFamily_siteLaws.exists_eval_pairQuadraticMatrix_neg_iff hm hD hdeg
      subset_rfl subset_closure subset_rfl subset_closure).trans he)

/-- Strict violation of reduced quadratics is c.e.-complete for all sufficiently large sizes. -/
theorem sitePairQuadraticUndecidable : SitePairQuadraticUndecidable := by
  obtain ⟨D, hpos, hD⟩ := exists_sitePair_reduction
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 276009 ≤ m := ⟨_, le_rfl⟩
  obtain ⟨F, hF, h⟩ := hD m hm
  exact quadratic_at_larger_size equationsUniversal_fiftyEight (by omega) hpos hF fun P _ _ =>
    ⟨(h P).1, (h P).2 _ subset_rfl subset_closure⟩

end Percolation
