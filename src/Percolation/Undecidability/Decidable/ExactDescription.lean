/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.ChainVariables
public import PosetLaws.Laws.TwoChains
public import Percolation.ThreePoint.Laws.ImageLaws
public import Percolation.Undecidability.Decidable.FormulaValidity
public import Percolation.Undecidability.Decidable.SiteThree

/-!
# Sets of laws with an exact description

If a set of real vectors is described by a first-order formula about real numbers, then it is
decidable whether an integer polynomial is nonnegative on it, also if its minimum is zero, and
whether a rational vector belongs to it (`Percolation.Undecidability.Decidable.FormulaValidity`).

**Small worlds.** This applies to the laws that are described by finitely many polynomial
inequalities, joined by "and" and "or" (`computablePred_of_mem_iff`), in particular to the laws of
increasing functions of finitely many independent bits with values

* in a chain (`computablePred_finiteImageLaws_linearOrder`);
* in two parallel chains between a bottom and a top (`computablePred_finiteImageLaws_twoChains`),
  for instance in the square;
* in the partitions of three points, that is, in the star `M₃`; these are also the laws of three
  terminals in all networks (`computablePred_finiteImageLaws_setoid_three`).
-/

@[expose] public section

open Finset Tarski
open PosetLaws.Undecidability (RatVec)
open scoped Percolation.Partitions Percolation.Codes
open PosetLaws

namespace Percolation

/-! ### Small worlds -/

section SmallWorlds

variable {P : Type*} [Fintype P]

/-- The total mass as a polynomial. -/
private noncomputable def massSum (P : Type*) [Fintype P] : PolyList P :=
  (univ : Finset P).toList.map fun a => (1, [a])

/-- The value of the total mass. -/
private theorem eval_massSum (ν : P → ℝ) : (massSum P).eval ν = ∑ a, ν a := by
  simp [massSum, PolyList.eval, Function.comp_def, sum_map_toList]

/-- **Small worlds.** Let a set `K` of laws on a finite type be described by a finite list of
conditions, each of which says that one of finitely many integer polynomials in the masses is
nonnegative. Then it is decidable whether an integer polynomial is nonnegative on `K`, and whether a
rational vector belongs to `K`. -/
theorem computablePred_of_mem_iff [DecidableEq P] [Primcodable P] {K : Set (P → ℝ)}
    (L : List (List (PolyList P)))
    (hK : ∀ ν, ν ∈ K ↔ ν ∈ simplex P ∧ ∀ l ∈ L, ∃ Q ∈ l, 0 ≤ Q.eval ν) :
    (ComputablePred fun Q : PolyList P => ∀ ν ∈ K, 0 ≤ Q.eval ν) ∧
      ComputablePred fun q : RatVec P => q.toFun ∈ K := by
  let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let idx : P → ℕ := fun a => e a
  let φ : Formula := (Formula.conj ((univ : Finset P).toList.map fun a =>
    Formula.le (.const 0) (.var (idx a)))).and
      ((Formula.eqZero (((massSum P).toTerm idx).sub (.const 1))).and
        (Formula.conj (L.map fun l => Formula.disj (l.map fun Q =>
          Formula.le (.const 0) (Q.toTerm idx)))))
  have hφ (x : Fin (Fintype.card P) → ℝ) (c : ℕ → ℝ) : φ.Holds (joinEnv x c) ↔ x ∘ e ∈ K := by
    have hg : joinEnv x c ∘ idx = x ∘ e := funext fun a => joinEnv_of_lt _ _ (e a).isLt
    have hg' (a : P) : joinEnv x c (idx a) = (x ∘ e) a := congrFun hg a
    simp only [φ, hK, simplex, Set.mem_ofPred_eq, Formula.holds_and, Formula.holds_conj,
      Formula.holds_disj, Formula.holds_eqZero, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, exists_exists_and_eq_and, Formula.holds_le, Term.eval_const,
      Term.eval_var, Term.eval_sub, PolyList.eval_toTerm, hg, hg', eval_massSum, mem_toList,
      mem_univ, forall_const, Int.cast_zero, Int.cast_one, sub_eq_zero, and_assoc,
      forall_apply_eq_imp_iff]
  exact ⟨PolyList.computablePred_forall_nonneg_of_holds_iff e hφ,
    computablePred_mem_of_holds_iff e hφ⟩

/-- **Chains.** On a finite chain every law comes from independent bits. So validity on these laws
and membership of rational vectors are decidable. -/
theorem computablePred_finiteImageLaws_linearOrder {P : Type*} [Finite P] [LinearOrder P]
    [MeasurableSpace P] [Primcodable P] :
    (ComputablePred fun Q : PolyList P => ∀ ν ∈ finiteImageLaws P, 0 ≤ Q.eval ν) ∧
      ComputablePred fun q : RatVec P => q.toFun ∈ finiteImageLaws P := by
  cases nonempty_fintype P
  refine computablePred_of_mem_iff [] fun ν => ⟨fun hν =>
    ⟨finiteImageLaws_subset_simplex P hν, by simp⟩, fun ⟨hν, _⟩ => ?_⟩
  rw [finiteImageLaws_eq_iUnion]
  exact Set.mem_iUnion.2 ⟨_, PosetLaws.Laws.mem_finiteImageLawsDim_of_linearOrder hν le_rfl⟩

open PosetLaws.Laws.TwoChains in
/-- **Two parallel chains** between a bottom and a top: the only condition on a law is that the
product of the total masses of the two chains is at most the product of the masses of the bottom
and the top. So validity on the laws from independent bits and membership of rational vectors are
decidable. For one point in each chain this is the square. -/
theorem computablePred_finiteImageLaws_twoChains (r q : ℕ)
    [MeasurableSpace (PosetLaws.Laws.TwoChains r q)] [Primcodable (PosetLaws.Laws.TwoChains r q)] :
    (ComputablePred fun Q : PolyList (PosetLaws.Laws.TwoChains r q) =>
      ∀ ν ∈ finiteImageLaws (PosetLaws.Laws.TwoChains r q), 0 ≤ Q.eval ν) ∧
      ComputablePred fun ν : RatVec (PosetLaws.Laws.TwoChains r q) =>
        ν.toFun ∈ finiteImageLaws (PosetLaws.Laws.TwoChains r q) := by
  let Q₀ : PolyList (PosetLaws.Laws.TwoChains r q) := (1, [⊥, ⊤]) ::
    (univ : Finset (Fin r × Fin q)).toList.map fun x => (-1, [mid (.inl x.1), mid (.inr x.2)])
  have hQ₀ (ν : PosetLaws.Laws.TwoChains r q → ℝ) : Q₀.eval ν = ν ⊥ * ν ⊤ -
      (∑ i, ν (mid (.inl i))) * ∑ j, ν (mid (.inr j)) := by
    simp only [Q₀, PolyList.eval_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, Int.cast_one, one_mul, sub_eq_add_neg]
    congr 1
    simp [PolyList.eval, Function.comp_def, sum_map_toList, Fintype.sum_prod_type, sum_mul_sum]
  refine computablePred_of_mem_iff [[Q₀]] fun ν => ?_
  simp only [List.mem_singleton, forall_eq, exists_eq_left, hQ₀, sub_nonneg]
  exact ⟨fun hν => ⟨finiteImageLaws_subset_simplex _ hν,
    ((PosetLaws.Laws.tfae_twoChains (finiteImageLaws_subset_simplex _ hν)).out 2 4).1 hν⟩,
    fun ⟨hν, h⟩ => ((PosetLaws.Laws.tfae_twoChains hν).out 2 4).2 h⟩

/-- **Three points, three terminals.** The laws from independent bits on the partitions of three
points, the star `M₃`, are the laws of three terminals in all networks. Validity on this set and
membership of rational vectors are decidable. -/
theorem computablePred_finiteImageLaws_setoid_three :
    ((ComputablePred fun Q : PolyList (Setoid (Fin 3)) =>
      ∀ ν ∈ finiteImageLaws (Setoid (Fin 3)), 0 ≤ Q.eval ν) ∧
      ComputablePred fun q : RatVec (Setoid (Fin 3)) =>
        q.toFun ∈ finiteImageLaws (Setoid (Fin 3))) ∧
    (ComputablePred fun Q : PolyList (Setoid (Fin 3)) => ∀ ν ∈ hyperLaws (Fin 3), 0 ≤ Q.eval ν) ∧
      ComputablePred fun q : RatVec (Setoid (Fin 3)) => q.toFun ∈ hyperLaws (Fin 3) := by
  have hmem := computablePred_mem_of_holds_iff setoidFinThreeEquiv holds_cubicFormula_iff
  rw [← siteLaws_eq_hyperLaws, siteLaws_fin_three, finiteImageLaws_fin_three]
  exact ⟨⟨computablePred_forall_mem_cubicRegion_nonneg, hmem⟩,
    computablePred_forall_mem_cubicRegion_nonneg, hmem⟩

end SmallWorlds

end Percolation
