/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.RealAlgebraicGeometry.Semialgebraic.Defs
public import Tarski.ModelTheory.Formula.MvPolynomial
public import Mathlib.Data.Set.Countable

/-!
# Semialgebraic sets are the sets defined by quantifier-free formulas

Let `K` be a commutative ring with an order relation and `R` a commutative ring with a ring map to
`K`. A quantifier-free formula of ordered rings (`Tarski.Formula`), whose variables
`var 0, …, var (n - 1)` are the coordinates of `Kⁿ` and whose other variables `var (n + j)` are
parameters `c j ∈ R`, defines the set `{x | φ.Holds (joinEnv x (algebraMap R K ∘ c))}`. These sets
are exactly the `R`-semialgebraic subsets of `Kⁿ` (`isSemialgebraicIn_iff_exists_isQF`): a term
evaluates at `x` to the value of a polynomial with coefficients in `R`, and conversely a polynomial
is a term whose coefficients are parameters (`Tarski.Term.ofMvPolynomial`).

With quantifier elimination, this gives the projection theorem
(`Tarski.RealAlgebraicGeometry.Semialgebraic.TarskiSeidenberg`).

## Main results

* `IsSemialgebraicIn.setOf_holds`: a quantifier-free formula with parameters in `R` defines an
  `R`-semialgebraic set.
* `IsSemialgebraicIn.exists_isQF_eq_setOf_holds`: every `R`-semialgebraic set is so defined.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §2.3 and
  §2.5.1 (semi-algebraic sets are the realizations of quantifier-free formulas with coefficients
  in the ring).
-/

@[expose] public section

open MvPolynomial Tarski

variable {K : Type*} [CommRing K] {R : Type*} [CommRing R] [Algebra R K] {n : ℕ}

/-- The value of a term at `joinEnv x (algebraMap R K ∘ c)` is the value at `x` of the polynomial
obtained by evaluating the term at the variables `X i` and the constants `C (c j)`. -/
theorem Tarski.Term.eval_joinEnv_algebraMap (t : Term) (x : Fin n → K) (c : ℕ → R) :
    t.eval (joinEnv x (algebraMap R K ∘ c)) =
      aeval x (t.eval (joinEnv (X : Fin n → MvPolynomial (Fin n) R) (C ∘ c))) := by
  rw [← AlgHom.coe_toRingHom, ← Term.eval_comp_ringHom, comp_joinEnv]
  congr 2 <;> funext i <;> simp

variable [LT K]

namespace IsSemialgebraicIn

/-- A quantifier-free formula with parameters `c` in `R` defines an `R`-semialgebraic set. -/
theorem setOf_holds {φ : Formula} (hφ : φ.IsQF) (c : ℕ → R) :
    IsSemialgebraicIn K R {x : Fin n → K | φ.Holds (joinEnv x (algebraMap R K ∘ c))} := by
  induction φ with
  | eqZero t =>
    simpa only [Formula.holds_eqZero, Term.eval_joinEnv_algebraMap] using zero (K := K) _
  | pos t => simpa only [Formula.holds_pos, Term.eval_joinEnv_algebraMap] using pos (K := K) _
  | not φ ih => exact (ih hφ).compl
  | and φ ψ ih₁ ih₂ => exact (ih₁ hφ.1).inter (ih₂ hφ.2)
  | ex φ _ => exact hφ.elim

/-- An `R`-semialgebraic set is defined by a quantifier-free formula whose parameters `c` list a
finite set `C` of elements of `R` (`c (idx a) = a` for `a ∈ C`), for any such listing. -/
private theorem exists_finset_isQF_eq_setOf_holds {s : Set (Fin n → K)}
    (hs : IsSemialgebraicIn K R s) :
    ∃ C : Finset R, ∀ (idx : R → ℕ) (c : ℕ → R), Set.LeftInvOn c idx C →
      ∃ φ : Formula, φ.IsQF ∧ s = {x | φ.Holds (joinEnv x (algebraMap R K ∘ c))} := by
  classical
  induction hs with
  | pos p =>
    refine ⟨p.coeffs, fun idx c hc => ⟨.pos (Term.ofMvPolynomial idx p), trivial, ?_⟩⟩
    simp only [Formula.holds_pos, Term.eval_ofMvPolynomial_algebraMap hc]
  | zero p =>
    refine ⟨p.coeffs, fun idx c hc => ⟨.eqZero (Term.ofMvPolynomial idx p), trivial, ?_⟩⟩
    simp only [Formula.holds_eqZero, Term.eval_ofMvPolynomial_algebraMap hc]
  | compl _ ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C, fun idx c hc => ?_⟩
    obtain ⟨φ, hφ, rfl⟩ := hC idx c hc
    exact ⟨φ.not, hφ, rfl⟩
  | inter _ _ ih₁ ih₂ =>
    obtain ⟨C₁, hC₁⟩ := ih₁
    obtain ⟨C₂, hC₂⟩ := ih₂
    refine ⟨C₁ ∪ C₂, fun idx c hc => ?_⟩
    obtain ⟨φ, hφ, rfl⟩ := hC₁ idx c (hc.mono (by simp))
    obtain ⟨ψ, hψ, rfl⟩ := hC₂ idx c (hc.mono (by simp))
    exact ⟨φ.and ψ, ⟨hφ, hψ⟩, rfl⟩

/-- Every `R`-semialgebraic set is defined by a quantifier-free formula with parameters in `R`. -/
theorem exists_isQF_eq_setOf_holds {s : Set (Fin n → K)} (hs : IsSemialgebraicIn K R s) :
    ∃ (φ : Formula) (c : ℕ → R), φ.IsQF ∧ s = {x | φ.Holds (joinEnv x (algebraMap R K ∘ c))} := by
  obtain ⟨C, hC⟩ := exists_finset_isQF_eq_setOf_holds hs
  obtain ⟨idx, hinj⟩ := Set.countable_iff_exists_injOn.mp C.countable_toSet
  obtain ⟨φ, hφ, hs⟩ := hC idx (Function.invFunOn idx C) hinj.leftInvOn_invFunOn
  exact ⟨φ, _, hφ, hs⟩

end IsSemialgebraicIn

/-- The `R`-semialgebraic subsets of `Kⁿ` are the sets defined by quantifier-free formulas with
parameters in `R`. -/
theorem isSemialgebraicIn_iff_exists_isQF {s : Set (Fin n → K)} :
    IsSemialgebraicIn K R s ↔
      ∃ (φ : Formula) (c : ℕ → R), φ.IsQF ∧ s = {x | φ.Holds (joinEnv x (algebraMap R K ∘ c))} :=
  ⟨IsSemialgebraicIn.exists_isQF_eq_setOf_holds, fun ⟨_, c, hφ, hs⟩ =>
    hs ▸ IsSemialgebraicIn.setOf_holds hφ c⟩
