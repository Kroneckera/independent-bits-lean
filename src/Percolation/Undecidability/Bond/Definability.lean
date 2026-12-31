/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Bond.ExactFace.Criterion
public import Percolation.Undecidability.Bond.Statements
public import Percolation.Undecidability.Syntax.LawProbPoly

/-!
# Defining integers using the bond-law predicate

See `GUIDE.md` §10. Project the law onto eight terminals and ask for a witness on the
anchor-forbidden face at every positive tolerance. Squaring the cleared inequalities allows
either sign of every nonzero denominator. This gives a parameter-free definition of positive
integer reciprocals, hence of the integers, and undecidability of universal truth.
-/

@[expose] public section

open PosetLaws Tarski
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation

open BondChain

variable {T : Type*} [Finite T] {V : Set (Setoid T → ℝ)}

-- Read the coordinates of the marginal from the first block of variables.
private noncomputable def marginalTerm {S : Type*} (ι : S → T) (Q : PolyList (Setoid S)) : Term :=
  (Q.pullback (Setoid.comap ι)).toTerm fun π => (Fintype.equivFin (Setoid T) π).val

private theorem eval_marginalTerm {S : Type*} (ι : S → T) (Q : PolyList (Setoid S))
    (v : Fin (Fintype.card (Setoid T)) → ℝ) (env : ℕ → ℝ) :
    (marginalTerm ι Q).eval (joinEnv v env) = Q.eval (lawComap ι (v ∘ Fintype.equivFin _)) := by
  rw [marginalTerm, PolyList.eval_toTerm, PolyList.eval_pullback, lawComap_eq_pushMass]
  have hv : joinEnv v env ∘ (fun π => (Fintype.equivFin (Setoid T) π).val) =
      v ∘ Fintype.equivFin (Setoid T) := funext fun π => joinEnv_of_lt _ _ (Fin.isLt _)
  rw [hv]

private theorem cleared_bound_iff {n d t y : ℝ} (hd : d ≠ 0) :
    0 < (y ^ 2 * (240 * d)) ^ 2 - (240 * n - t * d) ^ 2 ↔ |n / d - t / 240| < y ^ 2 := by
  have he : 240 * n - t * d = (n / d - t / 240) * (240 * d) := by field_simp
  rw [sub_pos, sq_lt_sq, he, abs_mul, abs_mul (y ^ 2), abs_of_nonneg (sq_nonneg y)]
  exact mul_lt_mul_iff_left₀ (abs_pos.mpr (mul_ne_zero (by norm_num) hd))

-- The two variables following the masses are the tolerance and the proposed mesh.
private noncomputable def readingBound (ι : Fin 8 ↪ T)
    (p : RatForm (Setoid (Fin 8)) × PolyList Unit) : Formula :=
  let m := Fintype.card (Setoid T)
  let d := marginalTerm ι p.1.den
  let n := marginalTerm ι p.1.num
  let t := p.2.toTerm fun _ => m + 1
  let bound := ((Term.var m).pow 2).mul ((Term.const 240).mul d)
  let diff := ((Term.const 240).mul n).sub (t.mul d)
  .pos ((bound.pow 2).sub (diff.pow 2))

private theorem holds_readingBound (ι : Fin 8 ↪ T) (p : RatForm (Setoid (Fin 8)) × PolyList Unit)
    (v : Fin (Fintype.card (Setoid T)) → ℝ) (y s : ℝ) (env : ℕ → ℝ)
    (hd : p.1.Defined (lawComap ι (v ∘ Fintype.equivFin (Setoid T)))) :
    (readingBound ι p).Holds (joinEnv v (consEnv y (consEnv s env))) ↔
      |p.1.eval (lawComap ι (v ∘ Fintype.equivFin (Setoid T))) - p.2.eval (fun _ => s) / 240| <
        y ^ 2 := by
  let c := consEnv y (consEnv s env)
  have hy : joinEnv v c (Fintype.card (Setoid T)) = y := joinEnv_add v c 0
  have hs : joinEnv v c ∘ (fun _ : Unit => Fintype.card (Setoid T) + 1) = fun _ => s :=
    funext fun _ => joinEnv_add v c 1
  change (readingBound ι p).Holds (joinEnv v c) ↔ _
  simp only [readingBound, Formula.holds_pos, Term.eval_sub, Term.eval_pow, Term.eval_mul,
    Term.eval_const, Term.eval_var, eval_marginalTerm, PolyList.eval_toTerm, hy, hs]
  norm_cast
  exact cleared_bound_iff hd

private noncomputable def faceFormula (ι : Fin 8 ↪ T) : Formula :=
  let posO := Formula.pos (marginalTerm ι (PolyList.var ⊥))
  let posA := Formula.pos (marginalTerm ι (PolyList.var anchorPairPart))
  let zeroZ := Formula.eqZero (marginalTerm ι (lawProbPoly (anchorForbiddenEvent anchorA anchorB)))
  posO.and (posA.and (zeroZ.and (Formula.conj (exactFaceTests.map (readingBound ι)))))

private theorem holds_faceFormula (ι : Fin 8 ↪ T) (v : Fin (Fintype.card (Setoid T)) → ℝ)
    (y s : ℝ) (env : ℕ → ℝ) (hμ : v ∘ Fintype.equivFin (Setoid T) ∈ bondClosure T) :
    let ν := lawComap ι (v ∘ Fintype.equivFin (Setoid T))
    (faceFormula ι).Holds (joinEnv v (consEnv y (consEnv s env))) ↔
      0 < massO ν ∧ 0 < massA ν ∧ massZ ν = 0 ∧
      ∀ e ∈ exactFaceResiduals ν s, |e| < y ^ 2 := by
  intro ν
  have hν := bondClosure_subset_simplex (lawComap_mem_bondClosure ι hμ)
  simp only [faceFormula, Formula.holds_and, Formula.holds_pos, Formula.holds_eqZero,
    eval_marginalTerm, PolyList.eval_var, eval_lawProbPoly, Formula.holds_conj, List.forall_mem_map]
  refine and_congr_right fun hO => and_congr_right fun hA => and_congr_right fun _ => ?_
  obtain ⟨hd, he⟩ := exactFaceTests_spec hν hA hO s
  rw [← he, List.forall_mem_map]
  exact forall₂_congr fun p hp => holds_readingBound ι p v y s env (hd p hp)

private noncomputable def existsLaw (T : Type*) [Finite T] (φ : Formula) : SetFormula :=
  let m := Fintype.card (Setoid T)
  .exN m (.and (.mem (List.range m)) (.real φ))

private theorem holds_existsLaw {S : Type*} (ι : S ↪ T) (φ : Formula)
    (env : ℕ → ℝ) (P : (Setoid S → ℝ) → Prop)
    (h : ∀ v : Fin (Fintype.card (Setoid T)) → ℝ, v ∘ Fintype.equivFin (Setoid T) ∈ V →
      (φ.Holds (joinEnv v env) ↔ P (lawComap ι (v ∘ Fintype.equivFin (Setoid T))))) :
    (existsLaw T φ).Holds V env ↔ ∃ ν ∈ lawComap ι '' V, P ν := by
  let m := Fintype.card (Setoid T)
  let e := Fintype.equivFin (Setoid T)
  have hmem (v : Fin m → ℝ) :
      (SetFormula.mem (List.range m)).Holds V (joinEnv v env) ↔ v ∘ e ∈ V := by
    have he (π : Setoid T) : joinEnv v env ((List.range m).getD (e π) 0) = v (e π) := by
      rw [List.getD_eq_getElem _ _ (by simp [m]), List.getElem_range, joinEnv_of_lt _ _ (e π).isLt]
    rw [SetFormula.holds_mem, funext he]
    rfl
  rw [existsLaw, SetFormula.holds_exN, Set.exists_mem_image]
  simp only [SetFormula.holds_and, SetFormula.holds_real]
  constructor
  · rintro ⟨v, hv, hf⟩
    have hv' := (hmem v).mp hv
    exact ⟨v ∘ e, hv', (h v hv').mp hf⟩
  · rintro ⟨μ, hμ, hf⟩
    have he : (μ ∘ e.symm) ∘ e = μ := funext fun π => by simp
    have hv : (μ ∘ e.symm) ∘ e ∈ V := he.symm ▸ hμ
    refine ⟨μ ∘ e.symm, (hmem _).mpr hv, (h _ hv).mpr ?_⟩
    rwa [he]

private noncomputable def existsFaceLaw (ι : Fin 8 ↪ T) : SetFormula :=
  existsLaw T (faceFormula ι)

private theorem holds_existsFaceLaw (ι : Fin 8 ↪ T) (h₂ : V ⊆ bondClosure T)
    (y s : ℝ) (env : ℕ → ℝ) :
    (existsFaceLaw ι).Holds V (consEnv y (consEnv s env)) ↔
      ∃ ν ∈ lawComap ι '' V, 0 < massO ν ∧ 0 < massA ν ∧ massZ ν = 0 ∧
        ∀ e ∈ exactFaceResiduals ν s, |e| < y ^ 2 :=
  holds_existsLaw ι _ _ _ fun v hv => holds_faceFormula ι v y s env (h₂ hv)

/-- Restricting to the embedded labels preserves the two inclusions for the law class. -/
theorem bondLaws_subset_image_lawComap_subset {S : Type*} [Finite S] (ι : S ↪ T)
    (h₁ : bondLaws T ⊆ V) (h₂ : V ⊆ bondClosure T) :
    bondLaws S ⊆ lawComap ι '' V ∧ lawComap ι '' V ⊆ bondClosure S := by
  refine ⟨fun ν hν => ⟨lawMap ι ν, h₁ (lawMap_mem_bondLaws ι hν),
    lawComap_lawMap ι.injective ν⟩, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact lawComap_mem_bondClosure ι (h₂ hμ)

private noncomputable def violationFormula (ι : Fin 8 ↪ T) (Q : PolyList (Setoid (Fin 8))) :
    SetFormula :=
  let Z := lawProbPoly (anchorForbiddenEvent (0 : Fin 8) 1)
  existsLaw T ((Formula.eqZero (marginalTerm ι Z)).and (.pos (marginalTerm ι Q).neg))

private theorem primrec_violationFormula (ι : Fin 8 ↪ T) : Primrec (violationFormula ι) := by
  let _ : Primcodable (Setoid T) := Primcodable.ofEquiv _ (Fintype.equivFin _)
  have hm : Primrec (marginalTerm ι) :=
    (PolyList.primrec_toTerm (Primrec.dom_finite _)).comp
      (PolyList.primrec_pullback (Setoid.comap ι))
  exact (SetFormula.primrec_exN _).comp (SetFormula.primrec₂_and.comp (Primrec.const _)
    (SetFormula.primrec_real.comp (Formula.primrec₂_and.comp (Primrec.const _)
      (Formula.primrec_pos.comp (Term.primrec_neg.comp hm)))))

private theorem holds_violationFormula (ι : Fin 8 ↪ T) (h₂ : V ⊆ bondClosure T)
    (Q : PolyList (Setoid (Fin 8))) (env : ℕ → ℝ) :
    (violationFormula ι Q).Holds V env ↔ ∃ ν ∈ lawComap ι '' V,
      (∀ π ∈ anchorForbiddenEvent 0 1, ν π = 0) ∧ Q.eval ν < 0 := by
  unfold violationFormula
  refine holds_existsLaw ι _ env _ fun v hv => ?_
  have hν := bondClosure_subset_simplex (lawComap_mem_bondClosure ι (h₂ hv))
  simp only [Formula.holds_and, Formula.holds_eqZero, Formula.holds_pos, Term.eval_neg,
    eval_marginalTerm, eval_lawProbPoly, neg_pos, lawProb_eq_zero_iff hν.1]

/-- A computable equation reduction on the face yields positive primitive satisfiability
hardness. The formulas produced here bind every mass coordinate. -/
theorem BondFaceEquationReduction.positivePrimitive (h : BondFaceEquationReduction)
    (hT : 8 ≤ Nat.card T) (h₁ : bondLaws T ⊆ V) (h₂ : V ⊆ bondClosure T)
    (W : ℕ → Prop) (hW : REPred W) :
    W ≤₀ fun φ : SetFormula => φ.IsPositivePrimitive ∧ ∃ env : ℕ → ℝ, φ.Holds V env := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_fin_of_le_natCard hT
  obtain ⟨hlo, hhi⟩ := bondLaws_subset_image_lawComap_subset ι h₁ h₂
  obtain ⟨_, F, hF, hf⟩ := h
  obtain ⟨_, hU⟩ := exists_equationsUniversal_nine
  obtain ⟨P, hP, _, hWP⟩ := hU W hW
  refine ⟨violationFormula ι ∘ F ∘ P, (primrec_violationFormula ι).to_comp.comp (hF.comp hP),
    fun j => ?_⟩
  have hpp : (violationFormula ι (F (P j))).IsPositivePrimitive := by
    unfold violationFormula existsLaw
    apply SetFormula.IsPositivePrimitive.exN
    exact ⟨trivial, Formula.isQF_eqZero _, Formula.isQF_pos _⟩
  simp only [Function.comp_apply, hpp, true_and, holds_violationFormula ι h₂, exists_const]
  exact (hWP j).trans ((hf _).2 _ hlo hhi).symm

/-- From eight terminals on, every class between finite bond laws and their closure defines
all positive integer reciprocals without parameters. -/
theorem isDefinableFrom_inv_natCast_of_bondLaws_subset (hT : 8 ≤ Nat.card T) (h₁ : bondLaws T ⊆ V)
    (h₂ : V ⊆ bondClosure T) :
    IsDefinableFrom V {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = (k : ℝ)⁻¹} := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_fin_of_le_natCard hT
  obtain ⟨hlo, hhi⟩ := bondLaws_subset_image_lawComap_subset ι h₁ h₂
  let unitMesh := (Formula.pos (.var 0)).and (Formula.le (.var 0) (.const 1))
  refine ⟨.and (.real unitMesh) (.all (.or (.real (Formula.le (.var 0) (.const 0)))
    (existsFaceLaw ι))), fun s env => ?_⟩
  simp only [SetFormula.holds_and, SetFormula.holds_real, SetFormula.holds_all, SetFormula.holds_or,
    holds_existsFaceLaw ι h₂, unitMesh, Formula.holds_and, Formula.holds_pos, Formula.holds_le]
  simp only [Term.eval_var, Term.eval_const, consEnv, Int.cast_one, Int.cast_zero,
    or_iff_not_imp_left, not_le, Set.mem_ofPred_eq]
  constructor
  · exact fun h => (forall_exists_exactFace_iff hlo hhi h.1).mp h.2
  · rintro ⟨k, hk, rfl⟩
    have hs : (k : ℝ)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨inv_pos.mpr (Nat.cast_pos.mpr hk), inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hk)⟩
    exact ⟨hs, (forall_exists_exactFace_iff hlo hhi hs).mpr ⟨k, hk, rfl⟩⟩

/-- The integers are parameter-free definable from any such bond-law predicate. -/
theorem isDefinableFrom_intCast_of_bondLaws_subset (hT : 8 ≤ Nat.card T) (h₁ : bondLaws T ⊆ V)
    (h₂ : V ⊆ bondClosure T) : IsDefinableFrom V (Set.range ((↑) : ℤ → ℝ)) :=
  (isDefinableFrom_inv_natCast_of_bondLaws_subset hT h₁ h₂).intCast

/-- No algorithm decides whether a formula with the bond-law predicate holds for every
real assignment, for any intermediate class on at least eight terminals. -/
theorem not_computablePred_setFormula_holds_bond (hT : 8 ≤ Nat.card T) (h₁ : bondLaws T ⊆ V)
    (h₂ : V ⊆ bondClosure T) :
    ¬ComputablePred fun φ : SetFormula => ∀ env : ℕ → ℝ, φ.Holds V env :=
  (isDefinableFrom_inv_natCast_of_bondLaws_subset hT h₁ h₂).not_computablePred_holds

end Percolation
