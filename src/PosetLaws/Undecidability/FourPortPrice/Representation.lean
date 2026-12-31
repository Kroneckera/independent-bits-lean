/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.FourPortPrice.Program
public import PosetLaws.Tools.Algebra.MvPolynomial.Homogenize
public import Mrdp.NumberTheory.Dioph.Partrec
public import Mrdp.NumberTheory.Dioph.PolyMvPolynomial
public import Mrdp.NumberTheory.Dioph.QuadraticSystem

/-!
# Representations exist: the register compiler

A system of integer polynomial equations `P(j, y) = 0`, `P ∈ Ps`, of total degree at most `δ` in
the four ports `j` and `n` further unknowns `y`, becomes a representation of the four-port price
(`Representation`) whose shape does not depend on the coefficients of the system
(`Representation.ofPolySystem`): one register `w_α` for **every** monomial `α` of degree
`2, …, δ` in the `4 + n` variables, the register equations `n₀ w_α - w_{α'} y_{last α} = 0` and
the linearized equations of the system, homogenized with the digit `n₀`. These are the monomial
registers of `Mrdp.NumberTheory.Dioph.QuadraticSystem` and the homogenization
`MvPolynomial.homogenize`. The certificates of `j` are the natural solutions `y` of the system
(`Representation.exists_isCertificate_ofPolySystem_iff`); there are
`k = 4 + n + #registers` unknowns besides `n₀` and at most `1 + k + #registers` pairs
(`Representation.pairCount_ofPolySystem_le`), with `#registers = ∑_{t=2}^{δ} C(4 + n + t - 1, t)`.

Every computably enumerable set `W` of natural quadruples is Diophantine (DPRM,
`Dioph.of_rePred`), so the register compiler applied to one defining polynomial gives a
representation of `W` (`exists_representation`).

Also: representations from forms in an arbitrary finite type of unknowns
(`Representation.ofForms`).

Outline: GUIDE.md §11.5 and §11.14.
-/

@[expose] public section

namespace PosetLaws.Undecidability.FourPortPrice

open MvPolynomial Finset

namespace Representation

/-! ### Pair counts -/

/-- If every form of `E` has its monomials in `S`, then `E` has at most `|S|` pairs. -/
theorem pairCount_le_of_support_subset (E : Representation) {S : Finset (Fin (E.k + 1) →₀ ℕ)}
    (h : ∀ F ∈ E.forms, F.support ⊆ S) : E.pairCount ≤ S.card := by
  refine card_le_card fun m hm => ?_
  obtain ⟨F, hF, hmF⟩ := mem_pairs.1 hm
  exact h F hF hmF

/-! ### Representations from forms in any finite type of unknowns -/

/-- The unknowns `n₀, n₁, …, n_k` (`k = 4 + |ι|`) as `none` (the digit `n₀`), the ports
`some (inl i)` and the other unknowns `some (inr a)`, `a ∈ ι`. -/
noncomputable def unknownEquiv (ι : Type*) [Fintype ι] :
    Fin (4 + Fintype.card ι + 1) ≃ Option (Fin 4 ⊕ ι) :=
  (finSuccEquiv _).trans
    (Equiv.optionCongr (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin ι).symm)))

/-- The digit `n₀` is `none`. -/
@[simp]
theorem unknownEquiv_zero (ι : Type*) [Fintype ι] : unknownEquiv ι 0 = none := by
  simp [unknownEquiv, finSuccEquiv_zero]

variable {ι : Type*} [Fintype ι]

/-- The representation with the homogeneous quadratic forms `forms` in the unknowns
`Option (Fin 4 ⊕ ι)`: `none` is `n₀`, `some (inl i)` the port `i`. -/
noncomputable def ofForms (ι : Type*) [Fintype ι]
    (forms : List (MvPolynomial (Option (Fin 4 ⊕ ι)) ℤ))
    (hforms : ∀ F ∈ forms, F.IsHomogeneous 2) : Representation where
  k := 4 + Fintype.card ι
  four_le := Nat.le_add_right 4 _
  forms := forms.map (rename (unknownEquiv ι).symm)
  isHomogeneous := by
    intro F hF
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hF
    exact (hforms G hG).rename_isHomogeneous

variable {forms : List (MvPolynomial (Option (Fin 4 ⊕ ι)) ℤ)}
  {hforms : ∀ F ∈ forms, F.IsHomogeneous 2}

@[simp]
theorem ofForms_k : (ofForms ι forms hforms).k = 4 + Fintype.card ι :=
  rfl

/-- The port `i` of `ofForms` is the unknown `some (inl i)`. -/
@[simp]
theorem unknownEquiv_port (i : Fin 4) :
    unknownEquiv ι ((ofForms ι forms hforms).port i) = some (Sum.inl i) := by
  have h : (ofForms ι forms hforms).port i = (Fin.castAdd (Fintype.card ι) i).succ :=
    Fin.ext rfl
  rw [h]
  simp only [unknownEquiv, Equiv.trans_apply, finSuccEquiv_succ, Equiv.optionCongr_apply,
    Option.map_some, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.refl_apply]

/-- The unknown `none` is the digit `n₀`. -/
@[simp]
theorem unknownEquiv_symm_none : (unknownEquiv ι).symm none = 0 :=
  (Equiv.symm_apply_eq _).2 (unknownEquiv_zero ι).symm

/-- The certificates of `j` for `ofForms` are the natural zeros of the forms with `n₀ = 1` and
the ports `j`. -/
theorem exists_isCertificate_ofForms_iff (j : Fin 4 → ℕ) :
    (∃ n, (ofForms ι forms hforms).IsCertificate j n) ↔
      ∃ y : ι → ℕ, ∀ F ∈ forms, eval (fun o => ((o.elim 1 (Sum.elim j y) : ℕ) : ℤ)) F = 0 := by
  have hport (i : Fin 4) :
      (unknownEquiv ι).symm (some (Sum.inl i)) = (ofForms ι forms hforms).port i :=
    (Equiv.symm_apply_eq _).2 (unknownEquiv_port i).symm
  constructor
  · rintro ⟨n, h0, hj, hF⟩
    refine ⟨fun a => n ((unknownEquiv ι).symm (some (Sum.inr a))), fun G hG => ?_⟩
    have h := (eval_rename _ _ _).symm.trans (hF _ (List.mem_map_of_mem hG))
    convert h using 3
    funext o
    rcases o with _ | i | a
    · exact congrArg Nat.cast ((congrArg n (unknownEquiv_symm_none (ι := ι))).trans h0).symm
    · exact congrArg Nat.cast ((congrArg n (hport i)).trans (hj i)).symm
    · rfl
  · rintro ⟨y, hy⟩
    refine ⟨fun x => (unknownEquiv ι x).elim 1 (Sum.elim j y),
      congrArg (Option.elim · 1 (Sum.elim j y)) (unknownEquiv_zero ι), fun i => by simp [← hport],
      fun F hF => ?_⟩
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hF
    exact (eval_rename _ _ _).trans (by simpa [Function.comp_def] using hy G hG)

/-- If every form has its monomials in `S`, then `ofForms` has at most `|S|` pairs. -/
theorem pairCount_ofForms_le {S : Finset (Option (Fin 4 ⊕ ι) →₀ ℕ)}
    (hS : ∀ F ∈ forms, F.support ⊆ S) : (ofForms ι forms hforms).pairCount ≤ S.card := by
  classical
  refine le_trans (pairCount_le_of_support_subset (ofForms ι forms hforms)
    (S := S.image (Finsupp.mapDomain (unknownEquiv ι).symm)) ?_) Finset.card_image_le
  intro F hF
  have hF' : F ∈ forms.map (rename (unknownEquiv ι).symm) := hF
  obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hF'
  have hsupp : (rename (unknownEquiv ι).symm G).support ⊆
      Finset.image (Finsupp.mapDomain (unknownEquiv ι).symm) S := by
    rw [support_rename_of_injective (unknownEquiv ι).symm.injective]
    exact Finset.image_subset_image (hS G hG)
  exact hsupp

/-! ### The register compiler -/

variable (n δ : ℕ)

/-- The unknowns of the polynomial system other than the ports, and the registers: the variable
`4 + a` of the system is `inl a`, the register `α` is `inr α`. -/
abbrev SystemUnknown : Type :=
  Fin n ⊕ MonomialRegister (Fin (4 + n)) δ

/-- The variables `Fin (4 + n)` of the system and its registers among the ports and the other
unknowns. -/
def systemEquiv : Fin (4 + n) ⊕ MonomialRegister (Fin (4 + n)) δ ≃ Fin 4 ⊕ SystemUnknown n δ :=
  (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)

/-- The register equation `n₀ w_α - w_{α'} y_{last α}` of the register `α`. -/
noncomputable def registerForm (α : MonomialRegister (Fin (4 + n)) δ) :
    MvPolynomial (Option (Fin (4 + n) ⊕ MonomialRegister (Fin (4 + n)) δ)) ℤ :=
  (registerEquation α).homogenize 2

/-- The equation `P = 0` of the system, linearized by the registers and homogenized with `n₀`. -/
noncomputable def systemForm (P : MvPolynomial (Fin (4 + n)) ℤ) :
    MvPolynomial (Option (Fin (4 + n) ⊕ MonomialRegister (Fin (4 + n)) δ)) ℤ :=
  (linearize δ P).homogenize 2

variable {n δ}

/-- The register form is homogeneous of degree `2`. -/
theorem isHomogeneous_registerForm (α : MonomialRegister (Fin (4 + n)) δ) :
    (registerForm n δ α).IsHomogeneous 2 := by
  unfold registerForm
  exact isHomogeneous_homogenize (totalDegree_registerEquation_le α)

/-- The system form is homogeneous of degree `2`. -/
theorem isHomogeneous_systemForm {P : MvPolynomial (Fin (4 + n)) ℤ} (hP : P.totalDegree ≤ δ) :
    (systemForm n δ P).IsHomogeneous 2 := by
  unfold systemForm
  exact isHomogeneous_homogenize ((totalDegree_linearize_le hP).trans (by norm_num))

/-- The value of a register form at `n₀ = 1`. -/
theorem eval_registerForm (v : Fin (4 + n) ⊕ MonomialRegister (Fin (4 + n)) δ → ℤ)
    (α : MonomialRegister (Fin (4 + n)) δ) :
    eval (fun o => o.elim 1 v) (registerForm n δ α) = eval v (registerEquation α) :=
  eval_homogenize_of_eq_one _ _ (x := fun o => o.elim 1 v) rfl

/-- The value of a system form at `n₀ = 1`. -/
theorem eval_systemForm (v : Fin (4 + n) ⊕ MonomialRegister (Fin (4 + n)) δ → ℤ)
    (P : MvPolynomial (Fin (4 + n)) ℤ) :
    eval (fun o => o.elim 1 v) (systemForm n δ P) = eval v (linearize δ P) :=
  eval_homogenize_of_eq_one _ _ (x := fun o => o.elim 1 v) rfl

/-- The monomials of a register form: `n₀ w_α` and `w_{α'} y_{last α}`. -/
theorem support_registerForm_subset (α : MonomialRegister (Fin (4 + n)) δ) :
    (registerForm n δ α).support ⊆
      {Finsupp.single none 1 + Finsupp.single (some (Sum.inr α)) 1,
        Finsupp.single (some α.parent) 1 + Finsupp.single (some (Sum.inl α.last)) 1} := by
  unfold registerForm
  refine (support_homogenize_subset _ 2).trans ?_
  intro d hd
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hd
  have hm' := support_registerEquation_subset α hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
  rcases hm' with rfl | rfl
  · simp [homogenizeMonomial_single]
  · rw [homogenizeMonomial_of_degree_eq (by simp)]
    simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single]

/-- The monomials of a system form are `n₀ u` for unknowns `u` (`n₀` included). -/
theorem support_systemForm_subset {P : MvPolynomial (Fin (4 + n)) ℤ} (hP : P.totalDegree ≤ δ) :
    (systemForm n δ P).support ⊆
      univ.image fun u => Finsupp.single none 1 + Finsupp.single u 1 := by
  unfold systemForm
  refine (support_homogenize_subset _ 2).trans ?_
  intro d hd
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hd
  have h1 : m.degree ≤ 1 := le_trans (le_totalDegree hm) (totalDegree_linearize_le hP)
  rcases (show m.degree = 0 ∨ m.degree = 1 by omega) with h0 | h0
  · rw [Finsupp.degree_eq_zero_iff] at h0
    subst h0
    refine Finset.mem_image.2 ⟨none, Finset.mem_univ _, ?_⟩
    rw [← Finsupp.single_add]
    simp [homogenizeMonomial]
  · obtain ⟨v, rfl⟩ := (Finsupp.sum_eq_one_iff m).1 h0
    refine Finset.mem_image.2 ⟨some v, Finset.mem_univ _, ?_⟩
    simp [homogenizeMonomial_single]

/-- The forms of the register compiler, before the reindexing by `ofForms`. -/
noncomputable def systemForms (Ps : List (MvPolynomial (Fin (4 + n)) ℤ)) :
    List (MvPolynomial (Option (Fin 4 ⊕ SystemUnknown n δ)) ℤ) :=
  ((univ : Finset (MonomialRegister (Fin (4 + n)) δ)).toList.map (registerForm n δ) ++
      Ps.map (systemForm n δ)).map (rename (Option.map (systemEquiv n δ)))

/-- The forms of the register compiler are homogeneous of degree `2`. -/
theorem isHomogeneous_systemForms {Ps : List (MvPolynomial (Fin (4 + n)) ℤ)}
    (hPs : ∀ P ∈ Ps, P.totalDegree ≤ δ) :
    ∀ F ∈ systemForms (δ := δ) Ps, F.IsHomogeneous 2 := by
  intro F hF
  simp only [systemForms, List.mem_map, List.mem_append, Finset.mem_toList, Finset.mem_univ,
    true_and] at hF
  obtain ⟨G, hG, rfl⟩ := hF
  rcases hG with ⟨α, rfl⟩ | ⟨P, hP, rfl⟩
  · exact (isHomogeneous_registerForm α).rename_isHomogeneous
  · exact (isHomogeneous_systemForm (hPs P hP)).rename_isHomogeneous

variable (n δ) in
/-- **The register compiler.** The representation of the system `Ps` (polynomials in the ports
`0, 1, 2, 3` and the unknowns `4, …, 4 + n - 1`, of total degree at most `δ`): the register
equations of all monomials of degree `2, …, δ` and the linearized equations of `Ps`, homogenized
with `n₀`. -/
noncomputable def ofPolySystem (Ps : List (MvPolynomial (Fin (4 + n)) ℤ))
    (hPs : ∀ P ∈ Ps, P.totalDegree ≤ δ) : Representation :=
  ofForms (SystemUnknown n δ) (systemForms Ps) (isHomogeneous_systemForms hPs)

variable {Ps : List (MvPolynomial (Fin (4 + n)) ℤ)} {hPs : ∀ P ∈ Ps, P.totalDegree ≤ δ}

/-- A condition on all forms of the register compiler is a condition on the register forms and
on the system forms. -/
private theorem forall_mem_systemForms_iff
    (p : MvPolynomial (Option (Fin 4 ⊕ SystemUnknown n δ)) ℤ → Prop) :
    (∀ F ∈ systemForms (δ := δ) Ps, p F) ↔
      (∀ α, p (rename (Option.map (systemEquiv n δ)) (registerForm n δ α))) ∧
        ∀ P ∈ Ps, p (rename (Option.map (systemEquiv n δ)) (systemForm n δ P)) := by
  simp only [systemForms, List.forall_mem_map, List.forall_mem_append, Finset.mem_toList,
    Finset.mem_univ, true_implies]

/-- Evaluating a renamed form at `n₀ = 1` and the unknowns `G` is evaluating at
`G ∘ systemEquiv`. -/
private theorem eval_rename_systemEquiv (G : Fin 4 ⊕ SystemUnknown n δ → ℕ)
    (F : MvPolynomial (Option (Fin (4 + n) ⊕ MonomialRegister (Fin (4 + n)) δ)) ℤ) :
    eval (fun o => ((o.elim 1 G : ℕ) : ℤ)) (rename (Option.map (systemEquiv n δ)) F) =
      eval (fun o => o.elim 1 (fun u => ((G (systemEquiv n δ u) : ℕ) : ℤ))) F := by
  have hf : ((fun o => ((o.elim 1 G : ℕ) : ℤ)) ∘ Option.map (systemEquiv n δ)) =
      fun o => o.elim 1 (fun u => ((G (systemEquiv n δ u) : ℕ) : ℤ)) := by
    funext o
    cases o <;> rfl
  rw [eval_rename, hf]

/-- The unknowns `G = (j, y, w)` read through `systemEquiv`: the variables `Fin.append j y` and
the registers `w`. -/
private theorem natCast_sumElim_systemEquiv (j : Fin 4 → ℕ) (y : Fin n → ℕ)
    (w : MonomialRegister (Fin (4 + n)) δ → ℕ) :
    (fun u => ((Sum.elim j (Sum.elim y w) (systemEquiv n δ u) : ℕ) : ℤ)) =
      Sum.elim (fun i => ((Fin.append j y i : ℕ) : ℤ)) fun α => (w α : ℤ) := by
  funext u
  rcases u with i | α
  · refine Fin.addCases (fun p => ?_) (fun a => ?_) i <;>
      simp [systemEquiv, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  · rfl

/-- The certificates of `j` for the register compiler are the natural solutions of the system
with the ports `j`. -/
theorem exists_isCertificate_ofPolySystem_iff (j : Fin 4 → ℕ) :
    (∃ c, (ofPolySystem n δ Ps hPs).IsCertificate j c) ↔
      ∃ y : Fin n → ℕ, ∀ P ∈ Ps, eval (fun i => ((Fin.append j y i : ℕ) : ℤ)) P = 0 := by
  have hcert (y : Fin n → ℕ) (w : MonomialRegister (Fin (4 + n)) δ → ℕ) :
      (∀ F ∈ systemForms (δ := δ) Ps,
        eval (fun o => ((o.elim 1 (Sum.elim j (Sum.elim y w)) : ℕ) : ℤ)) F = 0) ↔
      (∀ α, eval (Sum.elim (fun i => ((Fin.append j y i : ℕ) : ℤ)) fun α => (w α : ℤ))
          (registerEquation α) = 0) ∧
        ∀ P : {P // P ∈ Ps}, eval (Sum.elim (fun i => ((Fin.append j y i : ℕ) : ℤ))
          fun α => (w α : ℤ)) (linearize δ P.val) = 0 := by
    rw [forall_mem_systemForms_iff, Subtype.forall]
    simp only [eval_rename_systemEquiv, eval_registerForm, eval_systemForm,
      natCast_sumElim_systemEquiv]
  unfold ofPolySystem
  rw [exists_isCertificate_ofForms_iff]
  constructor
  · rintro ⟨y, hy⟩
    rw [← Sum.elim_comp_inl_inr y, hcert] at hy
    exact ⟨_, Subtype.forall.1 ((exists_natCast_registerSystem_iff _ _).1 ⟨_, hy⟩)⟩
  · rintro ⟨y, hy⟩
    obtain ⟨w, hw⟩ := (exists_natCast_registerSystem_iff (δ := δ)
      (fun P : {P // P ∈ Ps} => P.val) _).2 (Subtype.forall.2 hy)
    exact ⟨Sum.elim y w, (hcert y w).2 hw⟩

/-- The register compiler has `4 + n + ∑_{t=2}^{δ} C(4 + n + t - 1, t)` unknowns besides `n₀`. -/
theorem ofPolySystem_k :
    (ofPolySystem n δ Ps hPs).k = 4 + n + ∑ t ∈ Icc 2 δ, (4 + n + t - 1).choose t := by
  unfold ofPolySystem
  rw [ofForms_k]
  simp only [SystemUnknown, Fintype.card_sum, Fintype.card_fin,
    MonomialRegister.card_eq_sum_choose]
  omega

/-- The register compiler has at most `1 + k + #registers` pairs: `n₀ u` for the unknowns `u`
and one product for each register. -/
theorem pairCount_ofPolySystem_le :
    (ofPolySystem n δ Ps hPs).pairCount ≤
      1 + (ofPolySystem n δ Ps hPs).k + ∑ t ∈ Icc 2 δ, (4 + n + t - 1).choose t := by
  rw [ofPolySystem_k]
  unfold ofPolySystem
  set T : Finset (Option (Fin (4 + n) ⊕ MonomialRegister (Fin (4 + n)) δ) →₀ ℕ) :=
    (univ.image fun u => Finsupp.single none 1 + Finsupp.single u 1) ∪
      (univ.image fun α : MonomialRegister (Fin (4 + n)) δ =>
        Finsupp.single (some α.parent) 1 + Finsupp.single (some (Sum.inl α.last)) 1) with hT
  set emb : (Option (Fin (4 + n) ⊕ MonomialRegister (Fin (4 + n)) δ) →₀ ℕ) ↪
      (Option (Fin 4 ⊕ SystemUnknown n δ) →₀ ℕ) :=
    ⟨Finsupp.mapDomain (Option.map (systemEquiv n δ)),
      Finsupp.mapDomain_injective (Option.map_injective (systemEquiv n δ).injective)⟩ with hemb
  refine le_trans (pairCount_ofForms_le (S := T.map emb) ?_) ?_
  · let _inst : DecidableEq (Option (Fin 4 ⊕ SystemUnknown n δ) →₀ ℕ) :=
      Finsupp.instDecidableEq
    intro F hF
    unfold systemForms at hF
    obtain ⟨G0, hG0, rfl⟩ := List.mem_map.1 hF
    rw [support_rename_of_injective (Option.map_injective (systemEquiv n δ).injective)]
    intro m hm
    obtain ⟨m0, hm0, rfl⟩ := Finset.mem_image.1 hm
    refine Finset.mem_map.2 ⟨m0, ?_, rfl⟩
    rcases List.mem_append.1 hG0 with hA | hB
    · obtain ⟨α, -, rfl⟩ := List.mem_map.1 hA
      rcases Finset.mem_insert.1 (support_registerForm_subset α hm0) with rfl | h
      · rw [hT]
        exact Finset.mem_union_left _
          (Finset.mem_image.2 ⟨some (Sum.inr α), Finset.mem_univ _, rfl⟩)
      · rw [Finset.mem_singleton.1 h, hT]
        exact Finset.mem_union_right _
          (Finset.mem_image.2 ⟨α, Finset.mem_univ _, rfl⟩)
    · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hB
      rw [hT]
      exact Finset.mem_union_left _ (support_systemForm_subset (hPs P hP) hm0)
  · rw [Finset.card_map]
    refine (Finset.card_union_le _ _).trans ?_
    refine (add_le_add Finset.card_image_le Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_option, Fintype.card_sum,
      Fintype.card_fin, MonomialRegister.card_eq_sum_choose]
    simp only [Fintype.card_fin]
    omega

end Representation

/-! ### Representations exist -/

/-- **Representations exist**: every computably enumerable set of
natural quadruples has a representation, by the register compiler applied to a polynomial that
defines it (DPRM). -/
theorem exists_representation {W : Set (Fin 4 → ℕ)} (hW : REPred (· ∈ W)) :
    ∃ E : Representation, E.Represents W := by
  obtain ⟨m, p, hp⟩ := Dioph.exists_poly_fin (Dioph.of_rePred hW)
  obtain ⟨Q, hQ⟩ := Poly.exists_mvPolynomial p
  let P : MvPolynomial (Fin (4 + m)) ℤ := rename finSumFinEquiv Q
  refine ⟨Representation.ofPolySystem m P.totalDegree [P] (by simp), fun j => ?_⟩
  rw [Representation.exists_isCertificate_ofPolySystem_iff, hp]
  refine exists_congr fun t => ?_
  have hv : (fun i => ((Fin.append j t i : ℕ) : ℤ)) ∘ finSumFinEquiv =
      fun i => ((Sum.elim j t i : ℕ) : ℤ) := by
    funext i
    rcases i with i | i <;> simp
  simp only [List.forall_mem_singleton, P, eval_rename, hv, hQ]

end PosetLaws.Undecidability.FourPortPrice
