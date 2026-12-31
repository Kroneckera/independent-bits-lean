/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.CapCompiler.Thinning
public import Percolation.Law.TwoValues
public import Percolation.Undecidability.Codes

/-!
# Linear inequalities are trivial

A polynomial inequality of degree at most one is valid on a set of laws that contains all point
masses if and only if it holds at the point masses (`forall_nonneg_linear_iff`,
`PolyList.forall_nonneg_iff_of_degree_le_one`). So its validity is decidable
(`computablePred_degree_le_one_and_forall_nonneg`), for instance

* on every set between the laws of increasing functions of finitely many independent bits with
  values in a finite poset, and their closure (`computablePred_linear_of_finiteImageLaws_subset`);
* on every set between the laws of `n` terminals in bond networks and the closure of the laws in all
  networks (`computablePred_linear_of_bondLaws_subset`).
-/

@[expose] public section

open Finset PosetLaws.Laws
open PosetLaws.Undecidability (RatVec)
open scoped Percolation.Codes Percolation.Partitions
open PosetLaws

namespace Percolation

variable {P : Type*} [Fintype P]

section

variable [DecidableEq P]

/-- **Linear inequalities are trivial.** Let `K` be a set of laws on a finite set that contains all
point masses. Then `c + ∑ₐ q a * ν a ≥ 0` for all `ν ∈ K` if and only if `c + q a ≥ 0` for all
`a`. -/
theorem forall_nonneg_linear_iff {K : Set (P → ℝ)} (h0 : ∀ ν ∈ K, ∀ a, 0 ≤ ν a)
    (h1 : ∀ ν ∈ K, ∑ a, ν a = 1) (hK : ∀ a, Pi.single a 1 ∈ K) (c : ℝ) (q : P → ℝ) :
    (∀ ν ∈ K, 0 ≤ c + ∑ a, q a * ν a) ↔ ∀ a, 0 ≤ c + q a := by
  refine ⟨fun h a => by simpa [Pi.single_apply] using h _ (hK a), fun h ν hν => ?_⟩
  calc 0 ≤ ∑ a, (c + q a) * ν a := sum_nonneg fun a _ => mul_nonneg (h a) (h0 ν hν a)
    _ = c + ∑ a, q a * ν a := by
        simp only [add_mul, sum_add_distrib, ← mul_sum, h1 ν hν, mul_one]

/-- A polynomial of degree at most one, at a vector of total mass one, is the mean of its values at
the point masses. -/
theorem _root_.PosetLaws.PolyList.eval_eq_sum_of_degree_le_one {Q : PolyList P}
    (hQ : Q.degree ≤ 1) {ν : P → ℝ} (hν : ∑ a, ν a = 1) :
    Q.eval ν = ∑ a, ν a * Q.eval (Pi.single a 1) := by
  induction Q with
  | nil => simp
  | cons m Q ih =>
    rw [PolyList.degree_cons, max_le_iff] at hQ
    simp only [PolyList.eval_cons, mul_add, sum_add_distrib, ← ih hQ.2]
    congr 1
    obtain ⟨c, l⟩ := m
    match l, hQ.1 with
    | [], _ => simp [← sum_mul, hν]
    | [b], _ => simp [Pi.single_apply, mul_comm]
    | _ :: _ :: _, h => simp at h

/-- **Validity in degree one**: on a set of laws that contains all point masses, a polynomial of
degree at most one is nonnegative if and only if it is nonnegative at the point masses. -/
theorem _root_.PosetLaws.PolyList.forall_nonneg_iff_of_degree_le_one {K : Set (P → ℝ)}
    (h0 : ∀ ν ∈ K, ∀ a, 0 ≤ ν a) (h1 : ∀ ν ∈ K, ∑ a, ν a = 1) (hK : ∀ a, Pi.single a 1 ∈ K)
    {Q : PolyList P} (hQ : Q.degree ≤ 1) :
    (∀ ν ∈ K, 0 ≤ Q.eval ν) ↔ ∀ a, 0 ≤ Q.eval (Pi.single a (1 : ℝ)) :=
  ⟨fun h a => h _ (hK a), fun h ν hν => by
    rw [PolyList.eval_eq_sum_of_degree_le_one hQ (h1 ν hν)]
    exact sum_nonneg fun a _ => mul_nonneg (h0 ν hν a) (h a)⟩

end

/-- **Validity in degree one is decidable** on every set of laws that contains all point masses. -/
theorem computablePred_degree_le_one_and_forall_nonneg [Primcodable P] [DecidableEq P]
    {K : Set (P → ℝ)} (h0 : ∀ ν ∈ K, ∀ a, 0 ≤ ν a) (h1 : ∀ ν ∈ K, ∑ a, ν a = 1)
    (hK : ∀ a, Pi.single a 1 ∈ K) :
    ComputablePred fun Q : PolyList P => Q.degree ≤ 1 ∧ ∀ ν ∈ K, 0 ≤ Q.eval ν := by
  -- the point masses as rational vectors
  let pointMass (a : P) : RatVec P := ([(a, 1)], 1)
  have hpoint (a : P) : (pointMass a).toFun = Pi.single a 1 := by
    funext b
    by_cases h : a = b
    · subst h; simp [pointMass, RatVec.toFun]
    · simp [pointMass, RatVec.toFun, h, Ne.symm h]
  have hpred : PrimrecPred fun Q : PolyList P =>
      Q.degree ≤ 1 ∧ ∀ a ∈ (univ : Finset P).toList, 0 ≤ Q.eval (pointMass a).toRatFun := by
    refine (Primrec.nat_le.comp PolyList.primrec_degree (Primrec.const 1)).and ?_
    exact PrimrecRel.forall_mem_list
      (R := fun (a : P) (Q : PolyList P) => 0 ≤ Q.eval (pointMass a).toRatFun)
      (Primrec.rat_le.comp (Primrec.const 0) (PolyList.primrec₂_eval_toRatFun.comp Primrec.snd
        (((Primrec.list_cons.comp (Primrec.fst.pair (Primrec.const 1)) (Primrec.const [])).pair
          (Primrec.const 1))))) |>.comp (Primrec.const _) Primrec.id
  refine hpred.computablePred.of_eq fun Q => and_congr_right fun hQ => ?_
  rw [PolyList.forall_nonneg_iff_of_degree_le_one h0 h1 hK hQ]
  simp only [mem_toList, mem_univ, forall_const]
  exact forall_congr' fun a => by rw [← hpoint, ← PolyList.cast_eval_toRatFun, Rat.cast_nonneg]

/-! ### Image laws and networks -/

/-- **Image laws**: on every set between the laws of increasing functions of finitely many
independent bits with values in a finite poset, and their closure, validity in degree one is
decidable. -/
theorem computablePred_linear_of_finiteImageLaws_subset {P : Type*} [Finite P] [PartialOrder P]
    [MeasurableSpace P] [Primcodable P] {K : Set (P → ℝ)} (h₁ : finiteImageLaws P ⊆ K)
    (h₂ : K ⊆ closure (finiteImageLaws P)) :
    ComputablePred fun Q : PolyList P => Q.degree ≤ 1 ∧ ∀ ν ∈ K, 0 ≤ Q.eval ν := by
  classical
  cases nonempty_fintype P
  exact computablePred_degree_le_one_and_forall_nonneg
    (fun ν hν => PosetLaws.Laws.nonneg_of_mem_closure (h₂ hν))
    (fun ν hν => PosetLaws.Laws.sum_eq_one_of_mem_closure (h₂ hν))
    fun a => h₁ (pi_single_mem_finiteImageLaws a)

/-- **Networks**: on every set between the laws of `n` terminals in bond networks and the closure of
the laws in all networks, validity in degree one is decidable. -/
theorem computablePred_linear_of_bondLaws_subset {n : ℕ} {K : Set (Setoid (Fin n) → ℝ)}
    (h₁ : bondLaws (Fin n) ⊆ K) (h₂ : K ⊆ closure (hyperLaws (Fin n))) :
    ComputablePred fun Q : PolyList (Setoid (Fin n)) => Q.degree ≤ 1 ∧ ∀ ν ∈ K, 0 ≤ Q.eval ν := by
  classical
  have h₂' := h₂.trans (closure_mono (hyperLaws_subset_finiteImageLaws (Fin n)))
  exact computablePred_degree_le_one_and_forall_nonneg
    (fun ν hν => PosetLaws.Laws.nonneg_of_mem_closure (h₂' hν))
    (fun ν hν => PosetLaws.Laws.sum_eq_one_of_mem_closure (h₂' hν))
    fun π => h₁ (single_mem_rankLaws le_rfl π)

end Percolation
