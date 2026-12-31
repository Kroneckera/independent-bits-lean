/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.NineUnknowns
public import Percolation.Undecidability.Bond.Definability
public import Percolation.Undecidability.Bond.FaceConverse
public import Percolation.Undecidability.Bond.FaceForward
public import Percolation.Undecidability.Bond.Statements
public import Percolation.Undecidability.Enumeration.ZeroFace
public import Percolation.Undecidability.Reduction.Monitor.Anchor

/-!
# Polynomial violation on bond laws at eight and nine terminals

See `GUIDE.md` §10. The eight-terminal compiler vanishes on the boundary where the discrete
partition has zero mass. This allows one extra terminal to remove the face restriction.
Restriction to nine labels gives the same degree bound at every larger arity.
-/

@[expose] public section

open PosetLaws Tarski
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation

open BondChain

/-- The same safety factor works for all nine-variable equations of a given degree. -/
theorem exists_faceScaleH (g : ℕ) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ Q : PolyList ℕ, Q.UsesOnly {i | i < 9} → Q.degree ≤ g →
      ((∃ μ ∈ bondLaws (Fin 8), μ ∈ zeroFace (anchorForbiddenEvent (0 : Fin 8) 1) ∧
        0 < (clearFacePosPoly g H Q).eval μ) ↔ Q.HasPosRoot) := by
  obtain ⟨H, hH, hs⟩ := faceScaleH_forward g
  exact ⟨H, hH, fun Q hU hd =>
    ⟨fun ⟨_, hμ, hz, hp⟩ => hs hU hd hμ hz hp, faceScaleH_converse hH hU hd⟩⟩

private theorem exists_face_compiler :
    ∃ (D : ℕ) (F : PolyList ℕ → PolyList (Setoid (Fin 8))), Computable F ∧
      ∀ P, (F P).degree ≤ D ∧
        (∀ μ ∈ simplex (Setoid (Fin 8)), μ ⊥ = 0 → (F P).eval μ = 0) ∧
        ((∃ μ ∈ bondLaws (Fin 8), μ ∈ zeroFace (anchorForbiddenEvent 0 1) ∧
          0 < (F P).eval μ) ↔ P.HasPosRoot) := by
  obtain ⟨g, f, hf, hspec⟩ := PolyList.exists_computable_nine_unknowns
  obtain ⟨H, hH, hroot⟩ := exists_faceScaleH g
  refine ⟨clearFacePosDeg g, clearFacePosPoly g H ∘ f,
    (primrec_clearFacePosPoly g H).to_comp.comp hf, fun P => ?_⟩
  obtain ⟨hU, hd, he⟩ := hspec P
  obtain ⟨hD, hbot, -⟩ := clearFacePosPoly_spec hH hU hd
  exact ⟨hD, hbot, (hroot (f P) hU hd).trans he⟩

private theorem neg_eval {σ : Type*} (P : PolyList σ) (x : σ → ℝ) :
    (P.smul (-1)).eval x < 0 ↔ 0 < P.eval x := by
  simp only [PolyList.eval_smul, Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg_iff_pos]

private theorem face_neg_iff (P : PolyList (Setoid (Fin 8))) {V : Set (Setoid (Fin 8) → ℝ)}
    (h₁ : bondLaws (Fin 8) ⊆ V) (h₂ : V ⊆ bondClosure (Fin 8)) :
    (∃ μ ∈ V, (∀ π ∈ anchorForbiddenEvent 0 1, μ π = 0) ∧ P.eval μ < 0) ↔
      ∃ μ ∈ bondLaws (Fin 8), μ ∈ zeroFace (anchorForbiddenEvent 0 1) ∧ P.eval μ < 0 := by
  have hsub : V ∩ zeroFace (anchorForbiddenEvent (0 : Fin 8) 1) ⊆
      closure (bondLaws (Fin 8) ∩ zeroFace (anchorForbiddenEvent (0 : Fin 8) 1)) := by
    rw [← bondClosure_inter_zeroFace]
    exact Set.inter_subset_inter_left _ h₂
  have key := exists_mem_lt_zero_iff_of_subset_closure (PolyList.continuous_eval P)
    (Set.inter_subset_inter_left _ h₁) hsub
  simpa only [Set.mem_inter_iff, and_assoc, mem_zeroFace] using key

private theorem lift_neg_iff {n : ℕ} (hn : 9 ≤ n) (P : PolyList (Setoid (Fin 9)))
    {V : Set (Setoid (Fin n) → ℝ)} (h₁ : bondLaws (Fin n) ⊆ V) (h₂ : V ⊆ bondClosure (Fin n)) :
    (∃ μ ∈ V, (P.pullback (Setoid.comap (Fin.castLE hn))).eval μ < 0) ↔
      ∃ μ ∈ bondLaws (Fin 9), P.eval μ < 0 := by
  let ι : Fin 9 ↪ Fin n := ⟨Fin.castLE hn, Fin.castLE_injective hn⟩
  obtain ⟨hlo, hhi⟩ := bondLaws_subset_image_lawComap_subset ι h₁ h₂
  have h := exists_mem_lt_zero_iff_of_subset_closure P.continuous_eval hlo hhi
  rw [Set.exists_mem_image] at h
  simp only [PolyList.eval_pullback, ← lawComap_eq_pushMass]
  exact h

private theorem anchorLabels_injective : Function.Injective ![(0 : Fin 8), 1, 2, 3] := by
  decide

/-- On the eight-terminal anchor face strict violation codes positive integral solvability. -/
theorem bondFaceEquationReduction : BondFaceEquationReduction := by
  obtain ⟨D, F, hF, hs⟩ := exists_face_compiler
  refine ⟨D, fun P => (F P).smul (-1),
    (PolyList.primrec_smul (Primrec.const (-1)) Primrec.id).to_comp.comp hF, fun P => ?_⟩
  obtain ⟨hd, -, hroot⟩ := hs P
  refine ⟨(PolyList.degree_smul _ _).trans_le hd, fun V h₁ h₂ => ?_⟩
  rw [face_neg_iff _ h₁ h₂]
  simp only [neg_eval, hroot]

/-- Polynomial violation on unrestricted bond laws codes equations from nine terminals on. -/
theorem bondEquationReduction : BondEquationReduction := by
  obtain ⟨D, F, hF, hs⟩ := exists_face_compiler
  obtain ⟨H, _, hmon⟩ := exists_anchor_monitor 8 (by decide)
  let M := anchorMonitorPoly 8 H 0 1 2 3
  have hM : Primrec M := primrec_monitorPoly _ _ _ _ _
  refine ⟨max D 1 + 4, fun n hn => ?_⟩
  let g := Setoid.comap (Fin.castLE hn)
  refine ⟨fun P => ((M (F P)).smul (-1)).pullback g,
    (PolyList.primrec_pullback g).to_comp.comp
      ((PolyList.primrec_smul (Primrec.const (-1)) hM).to_comp.comp hF), fun P => ?_⟩
  obtain ⟨hd, hbot, hroot⟩ := hs P
  refine ⟨(PolyList.degree_pullback_le g _).trans ?_, fun V h₁ h₂ => ?_⟩
  · rw [PolyList.degree_smul]
    exact (degree_monitorPoly_le _ _ _ _ _ _).trans (Nat.add_le_add_right (max_le_max_right 1 hd) _)
  · rw [lift_neg_iff hn _ h₁ h₂]
    simp only [neg_eval]
    exact (hmon anchorLabels_injective (F P) hbot).symm.trans hroot

private theorem complete_of_compiler {σ : Type*} [Primcodable σ] {X : Set (σ → ℝ)}
    {D : ℕ} {F : PolyList ℕ → PolyList σ} (hF : Computable F)
    (hs : ∀ P, (F P).degree ≤ D ∧ ((∃ μ ∈ X, (F P).eval μ < 0) ↔ P.HasPosRoot))
    (hre : REPred fun Q : PolyList σ => ∃ μ ∈ X, Q.eval μ < 0) :
    IsViolationComplete (fun Q => Q.degree ≤ D) X := by
  obtain ⟨_, hU⟩ := exists_equationsUniversal_nine
  have hred (W : ℕ → Prop) (hW : REPred W) : ∃ f : ℕ → PolyList σ, Computable f ∧
      ∀ j, (f j).degree ≤ D ∧ (W j ↔ ∃ μ ∈ X, (f j).eval μ < 0) := by
    obtain ⟨G, hG, _, hWG⟩ := hU W hW
    exact ⟨F ∘ G, hF.comp hG, fun j => ⟨(hs _).1, (hWG j).trans (hs _).2.symm⟩⟩
  obtain ⟨hen, hc, hn, -⟩ := polynomial_of_reduction hre hred subset_rfl subset_closure
  exact ⟨hen, hc, hn, fun h => hn h.to_re⟩

/-- Fixed-degree strict violation is c.e.-complete on the anchor face of eight terminals. -/
theorem bondFacePolynomialComplete :
    ∃ D : ℕ, ∀ V : Set (Setoid (Fin 8) → ℝ), bondLaws (Fin 8) ⊆ V → V ⊆ bondClosure (Fin 8) →
      IsViolationComplete (fun Q => Q.degree ≤ D) (V ∩ zeroFace (anchorForbiddenEvent 0 1)) := by
  obtain ⟨D, F, hF, hs⟩ := bondFaceEquationReduction
  refine ⟨D, fun V h₁ h₂ => complete_of_compiler hF (fun P => ⟨(hs P).1, ?_⟩) ?_⟩
  · simpa only [Set.mem_inter_iff, and_assoc, mem_zeroFace] using (hs P).2 V h₁ h₂
  · rw [← rankLaws_two] at h₁
    have hv : V ⊆ closure (rankLaws (Fin 8) 2) := by rwa [rankLaws_two]
    simpa only [Set.mem_inter_iff, and_assoc] using
      rePred_exists_mem_rankLaws_zeroFace_eval_neg 8 2 (anchorForbiddenEvent 0 1) h₁ hv

/-- A uniform degree bounds the complete violation problems at all arities at least nine. -/
theorem bondPolynomialComplete : BondPolynomialComplete := by
  obtain ⟨D, hD⟩ := bondEquationReduction
  refine ⟨D, fun n hn V h₁ h₂ => ?_⟩
  obtain ⟨F, hF, hs⟩ := hD n hn
  apply complete_of_compiler hF (fun P => ⟨(hs P).1, (hs P).2 V h₁ h₂⟩)
  have h := rePred_exists_mem_closure_rankLaws_eval_neg n 2
  rw [rankLaws_two] at h
  exact h.of_eq fun Q =>
    (exists_mem_lt_zero_iff_of_subset_closure Q.continuous_eval subset_closure subset_rfl).trans
      (exists_mem_lt_zero_iff_of_subset_closure Q.continuous_eval h₁ h₂).symm

/-- A program gives a valid inequality at nine terminals exactly if it fails to halt on zero. -/
theorem bondInequalityOfProgram : BondInequalityOfProgram := by
  obtain ⟨D, hD⟩ := bondEquationReduction
  obtain ⟨F, hF, hs⟩ := hD 9 le_rfl
  obtain ⟨_, hU⟩ := exists_equationsUniversal_nine
  obtain ⟨P, hP, _, hp⟩ := hU.exists_program
  refine ⟨D, F ∘ P, hF.comp hP, fun c => ⟨(hs _).1, ?_⟩⟩
  have h := ((hs (P c)).2 _ subset_rfl subset_closure).trans (hp c)
  rw [← h]
  push Not
  rfl

/-- The integers are definable from the law predicate, and positive primitive
satisfiability is c.e.-hard, for every finite terminal type of cardinality at least eight. -/
theorem bondIntegersDefinable.{u} : BondIntegersDefinable.{u} := by
  intro T _ hT V h₁ h₂
  exact ⟨isDefinableFrom_intCast_of_bondLaws_subset hT h₁ h₂,
    bondFaceEquationReduction.positivePrimitive hT h₁ h₂⟩

end Percolation
