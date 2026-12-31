/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.RE
public import PosetLaws.Undecidability.Compactness.Main
public import Percolation.Undecidability.Codes

/-!
# Violations can be listed

Let `V` be a set of real vectors, and let an algorithm print rational vectors `v 0, v 1, …` of `V`
that are dense in `V`.

* `forall_nonneg_tfae_of_dense`: a continuous function is nonnegative on `V` if and only if it is
  nonnegative on the closure of `V`, if and only if it is nonnegative at all points `v i`.
* `rePred_exists_mem_closure_eval_neg_of_dense`: the integer polynomials that are negative at some
  point of the closure of `V` form a computably enumerable set: compute the values at `v 0, v 1, …`
  exactly and wait for a negative one. The set `V` may depend on an instance `a` that is a part of
  the input.
* `exists_computable_dense_finiteImageLaws`: such an algorithm exists for the laws of increasing
  functions of independent bits. It receives a nonempty finite ordered set, given by a code, and
  prints an infinite sequence of rational laws of such functions with values in this set that is
  dense in the set of all these laws.

For the laws of networks see `Percolation.Undecidability.Enumeration.Violation`.
-/

@[expose] public section

open PosetLaws.Undecidability (PosetCode RatVec)
open Set
open PosetLaws

namespace Percolation

/-- **Validity on a dense sequence.** Let the points `v i` lie in `V` and be dense in `V`. A
continuous function is nonnegative on `V` if and only if it is nonnegative on the closure of `V`, if
and only if it is nonnegative at all points `v i`. -/
theorem forall_nonneg_tfae_of_dense {X : Type*} [TopologicalSpace X] {ι : Type*} {V : Set X}
    {v : ι → X} (hv : ∀ i, v i ∈ V) (hd : V ⊆ closure (range v)) {f : X → ℝ} (hf : Continuous f) :
    [∀ x ∈ V, 0 ≤ f x, ∀ x ∈ closure V, 0 ≤ f x, ∀ i, 0 ≤ f (v i)].TFAE := by
  tfae_have 1 → 3 := fun h i => h _ (hv i)
  tfae_have 3 → 2 := fun h x hx => closure_minimal (range_subset_iff.2 h)
    (isClosed_le continuous_const hf) (closure_minimal hd isClosed_closure hx)
  tfae_have 2 → 1 := fun h x hx => h x (subset_closure hx)
  tfae_finish

/-- **Violations can be listed.** For every instance `a` let `V a` be a set of real vectors, and let
one algorithm print for every `a` rational vectors `v a 0, v a 1, …` of `V a` that are dense in
`V a`. Then the pairs of an instance `a` and an integer polynomial that is negative at some point of
the closure of `V a` form a computably enumerable set. -/
theorem rePred_exists_mem_closure_eval_neg_of_dense {α P : Type*} [Primcodable α] [Primcodable P]
    [DecidableEq P] {V : α → Set (P → ℝ)} {v : α → ℕ → RatVec P} (hv : Computable₂ v)
    (hvV : ∀ a i, (v a i).toFun ∈ V a)
    (hd : ∀ a, V a ⊆ closure (range fun i => (v a i).toFun)) :
    REPred fun x : α × PolyList P => ∃ μ ∈ closure (V x.1), x.2.eval μ < 0 := by
  have hp : ComputablePred fun y : (α × PolyList P) × ℕ =>
      y.1.2.eval (v y.1.1 y.2).toRatFun < 0 := by
    obtain ⟨hdec, h⟩ := (Primrec.rat_lt : PrimrecRel fun r s : ℚ => r < s)
    exact ⟨fun y => hdec (y.1.2.eval (v y.1.1 y.2).toRatFun, 0), h.to_comp.comp
      ((PolyList.primrec₂_eval_toRatFun.to_comp.comp (Computable.snd.comp Computable.fst)
        (hv.comp (Computable.fst.comp Computable.fst) Computable.snd)).pair (Computable.const 0))⟩
  refine (REPred.exists (p := fun (x : α × PolyList P) i => x.2.eval (v x.1 i).toRatFun < 0)
    hp.to_re).of_eq fun x => ?_
  have h := (forall_nonneg_tfae_of_dense (hvV x.1) (hd x.1) x.2.continuous_eval).out 2 3
  rw [← not_iff_not]
  push Not
  rw [h]
  refine forall_congr' fun i => ?_
  rw [← PolyList.cast_eval_toRatFun, Rat.cast_nonneg]

/-! ### Image laws -/

/-- **Counterexamples are found, for image laws.** One algorithm receives a nonempty finite ordered
set, given by a code, and prints an infinite sequence of rational laws of increasing functions of
finitely many independent bits with values in this set. The sequence is dense in the set of all
these laws. -/
theorem exists_computable_dense_finiteImageLaws :
    ∃ v : PosetCode → ℕ → RatVec ℕ, Computable₂ v ∧ ∀ (c : PosetCode) (h : c.IsPartialOrder),
      c.1 ≠ 0 → (∀ i, (v c i).onPoset c h ∈ finiteImageLaws (c.Poset h)) ∧
        finiteImageLaws (c.Poset h) ⊆ closure (range fun i => (v c i).onPoset c h) := by
  obtain ⟨net, hnet, happ⟩ := PosetLaws.Undecidability.closureComputablyCompactUniform
  -- the entry `i.unpair.2` of the net of accuracy `i.unpair.1`, or the head of the first net
  let v : PosetCode → ℕ → RatVec ℕ := fun c i =>
    ((net (c, i.unpair.1))[i.unpair.2]?).getD ((net (c, 0))[0]?.getD default)
  have hv : Computable₂ v := by
    have hu : Computable fun x : PosetCode × ℕ => x.2.unpair :=
      Primrec.unpair.to_comp.comp Computable.snd
    exact Computable.option_getD (Primrec.list_getElem?.to_comp.comp
      (hnet.comp (Computable.fst.pair (Computable.fst.comp hu))) (Computable.snd.comp hu))
      (Computable.option_getD (Primrec.list_getElem?.to_comp.comp (hnet.comp (Computable.fst.pair
        (Computable.const 0))) (Computable.const 0)) (Computable.const _))
  refine ⟨v, hv, fun c h h0 => ?_⟩
  -- the net of accuracy one is not empty, because there are laws
  have hν₀ := PosetLaws.Laws.pi_single_mem_finiteImageLaws (P := c.Poset h)
    (⟨0, Nat.pos_of_ne_zero h0⟩ : Fin c.1)
  obtain ⟨q₀, hq₀, -⟩ := (happ c h 0).2 _ (subset_closure hν₀)
  have hhead : (net (c, 0))[0]?.getD default ∈ net (c, 0) := by
    rw [List.getElem?_eq_getElem (List.length_pos_of_mem hq₀), Option.getD_some]
    exact List.getElem_mem _
  refine ⟨fun i => ?_, fun ν hν => Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  · rcases hi : (net (c, i.unpair.1))[i.unpair.2]? with _ | q
    · simp only [v, hi, Option.getD_none]
      exact (happ c h 0).1 _ hhead
    · simp only [v, hi, Option.getD_some]
      exact (happ c h _).1 q (List.mem_of_getElem? hi)
  · obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨q, hq, hd⟩ := (happ c h j).2 ν (subset_closure hν)
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hq
    refine ⟨_, ⟨Nat.pair j k, rfl⟩, (dist_pi_lt_iff hε).2 fun a => ?_⟩
    simp only [v, Nat.unpair_pair, hk, Option.getD_some]
    have := PosetLaws.Laws.abs_sub_le_two_mul_tvDist ν (q.onPoset c h) a
    rw [Real.dist_eq]
    linarith

end Percolation
