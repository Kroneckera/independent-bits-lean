/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Jones.Statements
public import Mrdp.NumberTheory.Dioph.Hilbert10
public import Mrdp.NumberTheory.Dioph.PolyMvPolynomial

/-!
# Diophantine representations with bounded degree

Tools for representations `x ∈ W ↔ ∃ z, P(x, z) = 0` by integer polynomials of bounded total
degree, and the basic API of Jones's universal pairs `Mrdp.IsUniversalPair` (J. P. Jones,
*Universal Diophantine equation*, J. Symbolic Logic 47 (1982), 549–571, (3.1)):

* `Mrdp.IsUniversalPair.mono`: more unknowns (dummy unknowns, by `rename`) and a larger degree;
* `Mrdp.isUniversalPair_iff_forall`: the representation for every natural `x`, not only `x > 0`
  (the shift `x ↦ x + 1`);
* `Mrdp.isUniversalPair_iff_pos`: positive unknowns instead of natural ones (`z ↦ z + 1`);
* `Mrdp.IsUniversalPair.of_system`: universal systems of degree `d` give universal pairs of degree
  `2 d`.
-/

@[expose] public section

open MvPolynomial

namespace Mrdp

variable {ν δ : ℕ}

/-- Extending the unknowns by `Fin.castLE` commutes with `Fin.cons` in the variable `x`. -/
private theorem fin_cons_comp_castLE {ν ν' : ℕ} (x : ℤ) (f : Fin ν' → ℤ) (hν : ν ≤ ν') :
    (Fin.cons x f : Fin (ν' + 1) → ℤ) ∘ Fin.castLE (Nat.succ_le_succ hν) =
      Fin.cons x (f ∘ Fin.castLE hν) := by
  funext i
  cases i using Fin.cases <;> simp

/-- A universal pair stays universal with more unknowns and a larger degree. -/
theorem IsUniversalPair.mono {ν' δ' : ℕ} (h : IsUniversalPair ν δ) (hν : ν ≤ ν')
    (hδ : δ ≤ δ') : IsUniversalPair ν' δ' := by
  intro W hW
  obtain ⟨P, hP, hrep⟩ := h W hW
  refine ⟨rename (Fin.castLE (Nat.succ_le_succ hν)) P,
    (totalDegree_rename_le _ _).trans (hP.trans hδ), fun x hx => ?_⟩
  constructor
  · intro hxW
    obtain ⟨z, hz⟩ := (hrep x hx).mp hxW
    refine ⟨fun j => if h : (j : ℕ) < ν then z ⟨j, h⟩ else 0, ?_⟩
    rw [eval_rename, fin_cons_comp_castLE _ _ hν]
    have hfun :
        ((fun j : Fin ν' => ((if h : (j : ℕ) < ν then z ⟨j, h⟩ else 0 : ℕ) : ℤ)) ∘
          Fin.castLE hν) = fun i => (z i : ℤ) := by
      funext i
      simp
    rw [hfun]
    exact hz
  · rintro ⟨z, hz⟩
    refine (hrep x hx).mpr ⟨fun i => z (Fin.castLE hν i), ?_⟩
    rw [eval_rename, fin_cons_comp_castLE _ _ hν] at hz
    exact hz

/-- A universal pair represents every recursively enumerable set for every natural `x`, `0`
included (by the shift `x ↦ x + 1`). -/
theorem isUniversalPair_iff_forall :
    IsUniversalPair ν δ ↔ ∀ W : Set ℕ, REPred (· ∈ W) →
      ∃ P : MvPolynomial (Fin (ν + 1)) ℤ, P.totalDegree ≤ δ ∧ ∀ x : ℕ,
        (x ∈ W ↔
          ∃ z : Fin ν → ℕ, eval (Fin.cons (x : ℤ) fun i => (z i : ℤ)) P = 0) := by
  constructor
  · intro h W hW
    have hW' : REPred (· ∈ {x : ℕ | x - 1 ∈ W}) :=
      hW.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)).to_comp
    obtain ⟨P', hP', hrep⟩ := h _ hW'
    refine ⟨aeval (fun i => (X i + C ((Fin.cons (1:ℤ) (fun _ : Fin ν => (0:ℤ)) :
      Fin (ν + 1) → ℤ) i) : MvPolynomial (Fin (ν + 1)) ℤ)) P',
      (totalDegree_aeval_X_add_C_le _ _).trans hP', fun x => ?_⟩
    have key : ∀ z : Fin ν → ℕ,
        eval (Fin.cons (x : ℤ) fun i => (z i : ℤ))
          (aeval (fun i => (X i + C ((Fin.cons (1:ℤ) (fun _ : Fin ν => (0:ℤ)) :
            Fin (ν + 1) → ℤ) i) : MvPolynomial (Fin (ν + 1)) ℤ)) P') =
        eval (Fin.cons ((x + 1 : ℕ) : ℤ) fun i => (z i : ℤ)) P' := by
      intro z
      rw [eval_aeval_X_add_C]
      refine congrArg (fun f => eval f P') ?_
      funext i
      cases i using Fin.cases <;> simp
    have hx := hrep (x + 1) (Nat.succ_pos x)
    simp only [Set.mem_ofPred_eq, Nat.add_sub_cancel] at hx
    simp only [key]
    exact hx
  · intro h W hW
    obtain ⟨P, hP, hrep⟩ := h W hW
    exact ⟨P, hP, fun x _ => hrep x⟩

/-- Universal pairs with positive unknowns are universal pairs with natural unknowns (by the shift
`z ↦ z + 1` of the unknowns). -/
theorem isUniversalPair_iff_pos :
    IsUniversalPair ν δ ↔ ∀ W : Set ℕ, REPred (· ∈ W) →
      ∃ P : MvPolynomial (Fin (ν + 1)) ℤ, P.totalDegree ≤ δ ∧ ∀ x : ℕ, 0 < x →
        (x ∈ W ↔ ∃ z : Fin ν → ℕ, (∀ i, 0 < z i) ∧
          eval (Fin.cons (x : ℤ) fun i => (z i : ℤ)) P = 0) := by
  constructor
  · intro h W hW
    obtain ⟨P, hP, hrep⟩ := h W hW
    refine ⟨aeval (fun i => (X i + C ((Fin.cons (0:ℤ) (fun _ : Fin ν => (-1:ℤ)) :
      Fin (ν + 1) → ℤ) i) : MvPolynomial (Fin (ν + 1)) ℤ)) P,
      (totalDegree_aeval_X_add_C_le _ _).trans hP, fun x hx => ?_⟩
    have key : ∀ z : Fin ν → ℕ,
        eval (Fin.cons (x : ℤ) fun i => (z i : ℤ))
          (aeval (fun i => (X i + C ((Fin.cons (0:ℤ) (fun _ : Fin ν => (-1:ℤ)) :
            Fin (ν + 1) → ℤ) i) : MvPolynomial (Fin (ν + 1)) ℤ)) P) =
        eval (Fin.cons (x : ℤ) fun i => (z i : ℤ) - 1) P := by
      intro z
      rw [eval_aeval_X_add_C]
      refine congrArg (fun f => eval f P) ?_
      funext i
      cases i using Fin.cases <;> simp [sub_eq_add_neg]
    constructor
    · intro hxW
      obtain ⟨w, hw⟩ := (hrep x hx).mp hxW
      refine ⟨fun i => w i + 1, fun i => Nat.succ_pos _, ?_⟩
      rw [key]
      simpa using hw
    · rintro ⟨z, hz, hzeq⟩
      refine (hrep x hx).mpr ⟨fun i => z i - 1, ?_⟩
      have hf : (fun i : Fin ν => ((z i - 1 : ℕ) : ℤ)) = fun i => (z i : ℤ) - 1 :=
        funext fun i => by have := hz i; omega
      have hf' : eval (Fin.cons (x : ℤ) fun i : Fin ν => ((z i - 1 : ℕ) : ℤ)) P =
          eval (Fin.cons (x : ℤ) fun i : Fin ν => (z i : ℤ) - 1) P := by
        rw [hf]
      exact hf'.trans (((key z).symm).trans hzeq)
  · intro h W hW
    obtain ⟨P, hP, hrep⟩ := h W hW
    refine ⟨aeval (fun i => (X i + C ((Fin.cons (0:ℤ) (fun _ : Fin ν => (1:ℤ)) :
      Fin (ν + 1) → ℤ) i) : MvPolynomial (Fin (ν + 1)) ℤ)) P,
      (totalDegree_aeval_X_add_C_le _ _).trans hP, fun x hx => ?_⟩
    have key : ∀ z : Fin ν → ℕ,
        eval (Fin.cons (x : ℤ) fun i => (z i : ℤ))
          (aeval (fun i => (X i + C ((Fin.cons (0:ℤ) (fun _ : Fin ν => (1:ℤ)) :
            Fin (ν + 1) → ℤ) i) : MvPolynomial (Fin (ν + 1)) ℤ)) P) =
        eval (Fin.cons (x : ℤ) fun i => ((z i + 1 : ℕ) : ℤ)) P := by
      intro z
      rw [eval_aeval_X_add_C]
      refine congrArg (fun f => eval f P) ?_
      funext i
      cases i using Fin.cases <;> simp
    constructor
    · intro hxW
      obtain ⟨z, hz, hzeq⟩ := (hrep x hx).mp hxW
      refine ⟨fun i => z i - 1, ?_⟩
      have hf : (fun i : Fin ν => ((z i - 1 + 1 : ℕ) : ℤ)) = fun i => (z i : ℤ) :=
        funext fun i => by have := hz i; omega
      have hf' : eval (Fin.cons (x : ℤ) fun i : Fin ν => ((z i - 1 + 1 : ℕ) : ℤ)) P =
          eval (Fin.cons (x : ℤ) fun i : Fin ν => (z i : ℤ)) P := by
        rw [hf]
      exact (key (fun i => z i - 1)).trans (hf'.trans hzeq)
    · rintro ⟨w, hw⟩
      exact (hrep x hx).mpr ⟨fun i => w i + 1, fun i => Nat.succ_pos _, (key w).symm.trans hw⟩

/-- **Systems to one equation.** If every recursively enumerable set is represented by a finite
system of equations of total degree at most `d` in `ν` unknowns, then `(ν, 2 d)` is a universal
pair: take the sum of the squares. -/
theorem IsUniversalPair.of_system {d : ℕ}
    (h : ∀ W : Set ℕ, REPred (· ∈ W) →
      ∃ (k : ℕ) (E : Fin k → MvPolynomial (Fin (ν + 1)) ℤ), (∀ j, (E j).totalDegree ≤ d) ∧
        ∀ x : ℕ, 0 < x → (x ∈ W ↔
          ∃ z : Fin ν → ℕ, ∀ j, eval (Fin.cons (x : ℤ) fun i => (z i : ℤ)) (E j) = 0)) :
    IsUniversalPair ν (2 * d) := by
  intro W hW
  obtain ⟨k, E, hE, hrep⟩ := h W hW
  refine ⟨∑ j, E j ^ 2, totalDegree_sum_sq_le _ _ fun j _ => hE j, fun x hx => ?_⟩
  rw [hrep x hx]
  simp only [eval_sum_sq_eq_zero_iff, Finset.mem_univ, true_imp_iff]

end Mrdp
