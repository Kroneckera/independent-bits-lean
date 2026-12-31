/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Reduction.PairQuadratic.Matrix
public import Percolation.Undecidability.Pair.Bond.Compile.TwoMonitors

/-!
# From strict violation on eight terminals to pair inequalities

The source of the reduction is a zero face of the eight-terminal bond laws. Padding and
strictness allow the target to be any intermediate set of pair matrices. See `GUIDE.md` §10.
-/

@[expose] public section

open PosetLaws
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation

/-- A computable translation of equations into strict violations on a given face. -/
def BondPair.HasFaceReduction (E : Set (Setoid (Fin 8))) : Prop :=
  ∃ (D : ℕ) (F : PolyList ℕ → PolyList (Setoid (Fin 8))), Computable F ∧
    ∀ P, (F P).degree ≤ D ∧
      ((∃ μ ∈ bondLaws (Fin 8), μ ∈ zeroFace E ∧ (F P).eval μ < 0) ↔ P.HasPosRoot)

namespace BondPair

/-- The uniform strict-violation reduction at a fixed matrix size. -/
def HasMatrixReduction (n : ℕ) (A : PolyList (Fin n × Fin n) → Prop) : Prop :=
  ∃ F : PolyList ℕ → PolyList (Fin n × Fin n), Computable F ∧
    ∀ P, A (F P) ∧ ((∃ x ∈ bondPairLaws (Fin n), (F P).eval x < 0) ↔ P.HasPosRoot)

variable {m n D : ℕ}

/-- Unused terminals do not affect the reduction. -/
theorem HasMatrixReduction.pad {A : PolyList (Fin m × Fin m) → Prop}
    {B : PolyList (Fin n × Fin n) → Prop} (h : HasMatrixReduction m A) (hmn : m ≤ n)
    (hAB : ∀ Q, A Q → B (Q.relabel (Prod.map (Fin.castLE hmn) (Fin.castLE hmn)))) :
    HasMatrixReduction n B := by
  obtain ⟨F, hF, h⟩ := h
  let f := Prod.map (Fin.castLE hmn) (Fin.castLE hmn)
  exact ⟨fun P => (F P).relabel f,
    (PolyList.primrec_relabel (Primrec.dom_finite f)).to_comp.comp hF,
    fun P => ⟨hAB _ (h P).1,
      (isPairLawFamily_bondLaws.exists_mem_relabel_castLE hmn _).trans (h P).2⟩⟩

/-- Quadratic compilation uses a single symbolic number of labels for all inputs. -/
theorem HasMatrixReduction.quadratic (h : HasMatrixReduction m (fun Q => Q.degree ≤ D))
    (hm : 1 ≤ m) : HasMatrixReduction (pairQuadraticLabels m (max D 1)) IsPairQuadratic := by
  obtain ⟨F, hF, h⟩ := h
  refine ⟨fun P => compilePairQuadratic (max D 1) (F P),
    (primrec_compilePairQuadratic _ _).to_comp.comp hF, fun P => ?_⟩
  have hd := (h P).1.trans (le_max_left D 1)
  exact ⟨isPairQuadratic_compilePairQuadratic hm hd,
    (isPairLawFamily_bondLaws.exists_eval_pairQuadraticMatrix_neg_iff hm (le_max_right D 1)
      hd subset_rfl subset_closure subset_rfl subset_closure).trans (h P).2⟩

/-- For a strict violation the same translation works throughout the closure interval. -/
theorem HasMatrixReduction.intermediate {A : PolyList (Fin n × Fin n) → Prop}
    (h : HasMatrixReduction n A) :
    ∃ F : PolyList ℕ → PolyList (Fin n × Fin n), Computable F ∧
      ∀ P, A (F P) ∧ ∀ X, bondPairLaws (Fin n) ⊆ X → X ⊆ closure (bondPairLaws (Fin n)) →
        ((∃ x ∈ X, (F P).eval x < 0) ↔ P.HasPosRoot) := by
  obtain ⟨F, hF, h⟩ := h
  exact ⟨F, hF, fun P => ⟨(h P).1, fun _ h₁ h₂ =>
    (exists_mem_lt_zero_iff_of_subset_closure (F P).continuous_eval h₁ h₂).trans (h P).2⟩⟩

/-- Enumerate strict violations without an oracle for the intermediate set. -/
theorem rePred_violation {X : Set (Fin n × Fin n → ℝ)} (h₁ : bondPairLaws (Fin n) ⊆ X)
    (h₂ : X ⊆ closure (bondPairLaws (Fin n))) :
    REPred fun Q : PolyList (Fin n × Fin n) => ∃ x ∈ X, Q.eval x < 0 := by
  have h := rePred_exists_mem_pairLaws_eval_neg (rePred_exists_mem_closure_rankLaws_eval_neg n 2)
  rw [rankLaws_two, ← closure_pairLaws
    (isCompact_closure_of_subset_hyperLaws (bondLaws_subset_hyperLaws _))] at h
  refine h.of_eq fun Q => ?_
  exact (exists_mem_lt_zero_iff_of_subset_closure Q.continuous_eval subset_closure
    (subset_refl (closure (bondPairLaws (Fin n))))).trans
      (exists_mem_lt_zero_iff_of_subset_closure Q.continuous_eval h₁ h₂).symm

/-- A decidable target syntax gives completeness of strict violation. -/
theorem HasMatrixReduction.complete {A : PolyList (Fin n × Fin n) → Prop}
    (h : HasMatrixReduction n A) (hA : ComputablePred A) {X : Set (Fin n × Fin n → ℝ)}
    (h₁ : bondPairLaws (Fin n) ⊆ X) (h₂ : X ⊆ closure (bondPairLaws (Fin n))) :
    IsViolationComplete A X := by
  obtain ⟨F, hF, h⟩ := h.intermediate
  have red : IsEquationReduction 58 4 F A (fun Q => ∃ x ∈ X, Q.eval x < 0) :=
    fun P _ _ => ⟨(h P).1, (h P).2 X h₁ h₂⟩
  obtain ⟨ha, hb, hc, -⟩ := red.complete hF equationsUniversal_fiftyEight
  exact ⟨hA.to_re.and (rePred_violation h₁ h₂), ha, by simpa using hb, by simpa using hc⟩

/-- Consequences of a bounded-degree reduction at the compiler's output size. -/
theorem consequences (h : HasMatrixReduction 6451 (fun Q => Q.degree ≤ D)) :
    BondPairEquationReduction ∧ BondPairPolynomialComplete ∧ BondPairInequalityOfProgram ∧
    BondPairQuadraticReduction ∧ BondPairQuadraticUndecidable := by
  have poly (n : ℕ) (hn : 6451 ≤ n) : HasMatrixReduction n (fun Q => Q.degree ≤ D) :=
    h.pad hn fun Q hQ => (PolyList.degree_relabel _ Q).trans_le hQ
  have quad (n : ℕ) (hn : pairQuadraticLabels 6451 (max D 1) ≤ n) :
      HasMatrixReduction n IsPairQuadratic :=
    (h.quadratic (by omega)).pad hn fun _ hQ => hQ.relabel_castLE hn
  refine ⟨⟨D, fun n hn => (poly n hn).intermediate⟩,
    ⟨D, fun n hn _ h₁ h₂ => (poly n hn).complete
      (Primrec.nat_le.comp PolyList.primrec_degree (Primrec.const D)).computablePred h₁ h₂⟩,
    ⟨D, fun n hn => ?_⟩, ⟨_, fun n hn => (quad n hn).intermediate⟩,
    ⟨_, fun n hn _ h₁ h₂ => (quad n hn).complete
      (primrecPred_isPairQuadratic n).computablePred h₁ h₂⟩⟩
  obtain ⟨F, hF, hr⟩ := (poly n hn).intermediate
  obtain ⟨P, hP, -, hp⟩ := equationsUniversal_fiftyEight.exists_program
  refine ⟨F ∘ P, hF.comp hP, fun c => ⟨(hr _).1, fun X h₁ h₂ => ?_⟩⟩
  simpa only [Function.comp_apply, not_exists, not_and, not_lt] using
    not_congr (((hr (P c)).2 X h₁ h₂).trans (hp c))

end BondPair

/-- **From an arbitrary eight-terminal zero face to pair matrices.** The same degree bound
works at every size from 6451 onwards. The reduced quadratic reduction has its own threshold. -/
theorem bondPair_of_eight_zeroFace {E : Set (Setoid (Fin 8))}
    (h : BondPair.HasFaceReduction E) :
    BondPairEquationReduction ∧ BondPairPolynomialComplete ∧ BondPairInequalityOfProgram ∧
    BondPairQuadraticReduction ∧ BondPairQuadraticUndecidable := by
  obtain ⟨D, F, hF, hf⟩ := h
  obtain ⟨D', M, hM, hm⟩ := BondPair.exists_eight_face_compiler E D
  refine BondPair.consequences (D := D') ⟨M ∘ F, hM.to_comp.comp hF, fun P => ?_⟩
  obtain ⟨hd, he⟩ := hm (F P) (hf P).1
  exact ⟨hd, he.trans (hf P).2⟩

end Percolation
