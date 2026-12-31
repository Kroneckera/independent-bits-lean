/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.NumberTheory.Dioph.Basic
public import Mrdp.NumberTheory.Dioph.Partrec
public import Mrdp.NumberTheory.Dioph.PolyMvPolynomial
public import Mrdp.NumberTheory.Dioph.QuadraticSystem

/-!
# Diophantine sets in degree two and four

Every Diophantine set `S ⊆ ℕ^α` (`α` finite) is the projection of the natural-number solutions
of a finite system of integer polynomial equations of total degree at most `2`
(`Dioph.exists_degree_two_system`), and of one equation `P = 0` of total degree at most `4` with
`P ≥ 0` at every integer point and `P(x, 0) ≥ 1` (`Dioph.exists_degree_four`). In particular this
holds for every recursively enumerable set of natural numbers
(`Dioph.exists_degree_four_of_rePred`).

This is the starting representation of J. P. Jones, *Universal Diophantine equation*,
J. Symbolic Logic 47 (1982), 549–571: §3 (p. 560, after (3.2): "we may suppose that, for all
`x ≥ 0`, `P(x, 0, …, 0) ≠ 0` and hence that `P(x, 0, …, 0) ≥ 1`"; `δ ≥ 4` is used only as a
bound) and §4–§5 ((4.0); "here we again take `δ = 4` but require only the existence of a
corresponding `ν`", p. 568). Jones takes it from Skolem's reduction to degree four; here it is
the monomial-register compiler of `Mrdp.NumberTheory.Dioph.QuadraticSystem` applied to a defining
polynomial (`Dioph.exists_poly_fin`, `Poly.mvPolynomialEquiv`), followed by a sum of squares. The
normalization adds one unknown `u` and the summand `(u - 1)²`.
-/

@[expose] public section

open MvPolynomial

universe u

namespace Dioph

variable {α : Type u}

/-- Reindexing the unknowns of a system along an equivalence does not change the set it
defines. -/
theorem exists_forall_eval_rename_iff {β γ ι : Type*} (e : β ≃ γ)
    (E : ι → MvPolynomial (α ⊕ β) ℤ) (x : α → ℕ) :
    (∃ z : γ → ℕ, ∀ j, eval (Sum.elim (fun i => (x i : ℤ)) fun i => (z i : ℤ))
        (rename (Sum.map id e) (E j)) = 0) ↔
      ∃ z : β → ℕ, ∀ j, eval (Sum.elim (fun i => (x i : ℤ)) fun i => (z i : ℤ)) (E j) = 0 := by
  have hv (z : γ → ℕ) : (Sum.elim (fun i => (x i : ℤ)) fun i => (z i : ℤ)) ∘ Sum.map id e =
      Sum.elim (fun i => (x i : ℤ)) fun i => ((z ∘ e) i : ℤ) := by
    funext i
    rcases i with i | i <;> rfl
  simp only [eval_rename, hv]
  refine ⟨fun ⟨z, hz⟩ => ⟨z ∘ e, hz⟩, fun ⟨z, hz⟩ => ⟨z ∘ e.symm, ?_⟩⟩
  simpa [Function.comp_def] using hz

/-- The register system of an integer polynomial `Q` (the register equations and the
linearization of `Q`, with the registers as additional unknowns) defines the projection of the
natural-number zeros of `Q`. -/
theorem exists_eval_registerSystem_iff {β : Type*} [LinearOrder (α ⊕ β)]
    (Q : MvPolynomial (α ⊕ β) ℤ) (δ : ℕ) (x : α → ℕ) :
    (∃ z : β ⊕ MonomialRegister (α ⊕ β) δ → ℕ, ∀ o : Option (MonomialRegister (α ⊕ β) δ),
      eval (Sum.elim (fun i => (x i : ℤ)) fun i => (z i : ℤ))
        (rename (Equiv.sumAssoc _ _ _) (o.elim (linearize δ Q) registerEquation)) = 0) ↔
      ∃ t : β → ℕ, eval (Sum.elim (fun i => (x i : ℤ)) fun i => (t i : ℤ)) Q = 0 := by
  have hz (z : β ⊕ MonomialRegister (α ⊕ β) δ → ℕ) :
      (Sum.elim (fun i => (x i : ℤ)) fun i => (z i : ℤ)) ∘ Equiv.sumAssoc _ _ _ =
        Sum.elim (fun i => ((Sum.elim x (z ∘ Sum.inl) i : ℕ) : ℤ))
          fun r => (z (Sum.inr r) : ℤ) := by
    funext i
    rcases i with (a | b) | r <;> rfl
  have hy (t : β → ℕ) : (fun i => ((Sum.elim x t i : ℕ) : ℤ)) =
      Sum.elim (fun i => (x i : ℤ)) fun i => (t i : ℤ) := by
    funext i
    rcases i with i | i <;> rfl
  simp only [Option.forall, Option.elim, eval_rename, hz]
  constructor
  · rintro ⟨z, hL, hR⟩
    refine ⟨z ∘ Sum.inl, ?_⟩
    rw [← hy]
    exact (exists_natCast_registerSystem_iff (fun _ : Unit => Q) _).1
      ⟨z ∘ Sum.inr, hR, fun _ => hL⟩ ()
  · rintro ⟨t, ht⟩
    rw [← hy] at ht
    obtain ⟨w, hR, hL⟩ :=
      (exists_natCast_registerSystem_iff (δ := δ) (fun _ : Unit => Q) (Sum.elim x t)).2 fun _ => ht
    exact ⟨Sum.elim t w, hL (), hR⟩

/-- **Degree two, finite types.** A Diophantine set is defined by a system of equations of total
degree at most `2`, with finitely many unknowns and equations. -/
private theorem exists_degree_two_system_of_finite [Finite α] {S : Set (α → ℕ)} (d : Dioph S) :
    ∃ (β : Type u) (_ : Fintype β) (ι : Type u) (_ : Fintype ι)
      (E : ι → MvPolynomial (α ⊕ β) ℤ), (∀ j, (E j).totalDegree ≤ 2) ∧
      ∀ x : α → ℕ, x ∈ S ↔
        ∃ z : β → ℕ, ∀ j, eval (Sum.elim (fun i => (x i : ℤ)) fun i => (z i : ℤ)) (E j) = 0 := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨m, p, hp⟩ := d.exists_poly_fin
  let : LinearOrder (α ⊕ Fin m) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  set Q : MvPolynomial (α ⊕ Fin m) ℤ := Poly.mvPolynomialEquiv.symm p
  set δ := Q.totalDegree
  refine ⟨Fin m ⊕ MonomialRegister (α ⊕ Fin m) δ, inferInstance,
    Option (MonomialRegister (α ⊕ Fin m) δ), inferInstance,
    fun o => rename (Equiv.sumAssoc _ _ _) (o.elim (linearize δ Q) registerEquation),
    fun o => ?_, fun x => ?_⟩
  · refine (totalDegree_rename_le _ _).trans ?_
    rcases o with _ | r
    · exact (totalDegree_linearize_le le_rfl).trans (by norm_num)
    · exact totalDegree_registerEquation_le r
  · rw [exists_eval_registerSystem_iff, hp]
    refine exists_congr fun t => ?_
    rw [← Poly.eval_mvPolynomialEquiv_symm]
    have : (fun i => ((Sum.elim x t i : ℕ) : ℤ)) =
        Sum.elim (fun i => (x i : ℤ)) fun i => (t i : ℤ) := by
      funext i
      rcases i with i | i <;> rfl
    rw [this]

/-- **Degree two.** Every Diophantine set `S ⊆ ℕ^α`, `α` finite, is the projection of the
natural-number solutions of a finite system of integer polynomial equations of total degree at
most `2`. -/
theorem exists_degree_two_system [Finite α] {S : Set (α → ℕ)} (d : Dioph S) :
    ∃ (m k : ℕ) (E : Fin k → MvPolynomial (α ⊕ Fin m) ℤ), (∀ j, (E j).totalDegree ≤ 2) ∧
      ∀ x : α → ℕ, x ∈ S ↔
        ∃ z : Fin m → ℕ,
          ∀ j, eval (Sum.elim (fun i => (x i : ℤ)) fun i => (z i : ℤ)) (E j) = 0 := by
  obtain ⟨β, _, ι, _, E, hE, hS⟩ := exists_degree_two_system_of_finite d
  let eβ := Fintype.equivFin β
  let eι := Fintype.equivFin ι
  refine ⟨Fintype.card β, Fintype.card ι, fun j => rename (Sum.map id eβ) (E (eι.symm j)),
    fun j => (totalDegree_rename_le _ _).trans (hE _), fun x => ?_⟩
  rw [hS x, ← exists_forall_eval_rename_iff eβ]
  refine exists_congr fun z => ?_
  exact ⟨fun h j => h _, fun h j => by simpa using h (eι j)⟩

/-- **Degree four, normalized.** Every Diophantine set `S ⊆ ℕ^α`, `α` finite, is
`{x | ∃ z, P(x, z) = 0}` for an integer polynomial `P` of total degree at most `4` that is
nonnegative at every integer point and satisfies `P(x, 0) ≥ 1` for every natural `x`. -/
theorem exists_degree_four [Finite α] {S : Set (α → ℕ)} (d : Dioph S) :
    ∃ (m : ℕ) (P : MvPolynomial (α ⊕ Fin m) ℤ), P.totalDegree ≤ 4 ∧
      (∀ v, 0 ≤ eval v P) ∧
      (∀ x : α → ℕ, 1 ≤ eval (Sum.elim (fun i => (x i : ℤ)) 0) P) ∧
      ∀ x : α → ℕ, x ∈ S ↔
        ∃ z : Fin m → ℕ, eval (Sum.elim (fun i => (x i : ℤ)) fun i => (z i : ℤ)) P = 0 := by
  obtain ⟨m, k, E, hE, hS⟩ := exists_degree_two_system d
  set F : Option (Fin k) → MvPolynomial (α ⊕ Fin (m + 1)) ℤ := fun o =>
    o.elim (X (Sum.inr (Fin.last m)) - 1) fun j => rename (Sum.map id Fin.castSucc) (E j) with hFdef
  have hF : ∀ o, (F o).totalDegree ≤ 2 := by
    intro o
    rcases o with _ | j
    · exact totalDegree_sub_le_of_le ((totalDegree_X_le_one _).trans (by norm_num))
        (by simp)
    · exact totalDegree_rename_le_of_le _ (hE j)
  refine ⟨m + 1, ∑ o, F o ^ 2, ?_, fun v => eval_sum_sq_nonneg _ _ _, fun x => ?_, fun x => ?_⟩
  · exact (totalDegree_sum_sq_le Finset.univ F (fun o _ => hF o)).trans (by norm_num)
  · rw [map_sum, Fintype.sum_option]
    simp only [map_pow]
    have h0 : eval (Sum.elim (fun i => (x i : ℤ)) 0) (F none) = -1 := by
      simp [hFdef]
    have hs : 0 ≤ ∑ i : Fin k, eval (Sum.elim (fun i => (x i : ℤ)) 0) (F (some i)) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [h0]
    linarith
  · rw [hS x]
    have hc : ∀ z' : Fin (m + 1) → ℕ,
        (Sum.elim (fun i => (x i : ℤ)) fun i => (z' i : ℤ)) ∘ Sum.map id Fin.castSucc =
          Sum.elim (fun i => (x i : ℤ)) fun i => (z' (Fin.castSucc i) : ℤ) := by
      intro z'
      funext i
      rcases i with i | i <;> rfl
    have hzero : ∀ z' : Fin (m + 1) → ℕ,
        eval (Sum.elim (fun i => (x i : ℤ)) fun i => (z' i : ℤ)) (∑ o, F o ^ 2) = 0 ↔
          ((z' (Fin.last m) : ℤ) = 1 ∧ ∀ j, eval (Sum.elim (fun i => (x i : ℤ))
            fun i => (z' (Fin.castSucc i) : ℤ)) (E j) = 0) := by
      intro z'
      rw [eval_sum_sq_eq_zero_iff]
      simp only [Finset.mem_univ, true_implies, Option.forall, hFdef, Option.elim,
        eval_rename, hc z', map_sub, eval_X, map_one]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨sub_eq_zero.mp h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨sub_eq_zero.mpr h1, h2⟩
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨Fin.snoc (α := fun _ => ℕ) z 1, ?_⟩
      rw [hzero]
      refine ⟨by simp, fun j => ?_⟩
      have hv : (Sum.elim (fun i => (x i : ℤ)) fun i =>
          ((Fin.snoc (α := fun _ => ℕ) z 1 (Fin.castSucc i) : ℕ) : ℤ))
          = Sum.elim (fun i => (x i : ℤ)) fun i => (z i : ℤ) := by
        funext i
        rcases i with i | i <;> simp
      rw [hv]
      exact hz j
    · rintro ⟨z', hz'⟩
      refine ⟨fun i => z' (Fin.castSucc i), fun j => ?_⟩
      exact ((hzero z').mp hz').2 j

/-- **Degree-four normal form** (Jones (1982), §3 after (3.2) and §4 (4.0), with `δ = 4`): every
recursively enumerable set `W` of natural numbers has, for some `ν`, an integer polynomial
`P(x, z₁, …, z_ν)` of total degree at most `4` counting `x`, nonnegative at every integer point,
with `P(x, 0, …, 0) ≥ 1` for every natural `x`, such that for every natural `x`, `x ∈ W` if and
only if `P(x, z) = 0` for some natural numbers `z₁, …, z_ν`. The variable `0` is `x`. -/
theorem exists_degree_four_of_rePred {W : Set ℕ} (hW : REPred (· ∈ W)) :
    ∃ (ν : ℕ) (P : MvPolynomial (Fin (ν + 1)) ℤ), P.totalDegree ≤ 4 ∧
      (∀ v : Fin (ν + 1) → ℤ, 0 ≤ eval v P) ∧
      (∀ x : ℕ, 1 ≤ eval (Fin.cons (x : ℤ) fun _ => 0) P) ∧
      ∀ x : ℕ,
        (x ∈ W ↔ ∃ z : Fin ν → ℕ, eval (Fin.cons (x : ℤ) fun i => (z i : ℤ)) P = 0) := by
  have hd : Dioph {v : Fin 1 → ℕ | v 0 ∈ W} :=
    of_rePred (Partrec.comp hW (Computable.fin_app.comp Computable.id (Computable.const 0)))
  obtain ⟨m, P, hdeg, hnn, hone, hrep⟩ := exists_degree_four hd
  have hval : ∀ (x : ℤ) (z : Fin m → ℤ),
      (Fin.cons x z : Fin (m + 1) → ℤ) ∘ Sum.elim (fun _ : Fin 1 => 0) Fin.succ =
        Sum.elim (fun _ => x) z := by
    intro x z
    funext i
    rcases i with i | i <;> simp
  refine ⟨m, rename (Sum.elim (fun _ => 0) Fin.succ) P,
    (totalDegree_rename_le _ _).trans hdeg, fun v => ?_, fun x => ?_, fun x => ?_⟩
  · rw [eval_rename]
    exact hnn _
  · rw [eval_rename, hval]
    exact hone fun _ => x
  · refine (hrep fun _ => x).trans (exists_congr fun z => ?_)
    rw [eval_rename, hval]

end Dioph
