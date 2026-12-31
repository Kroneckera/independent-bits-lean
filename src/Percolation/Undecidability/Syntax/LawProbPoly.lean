/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Tools.Probability.PushForward
public import PosetLaws.Syntax.PolyList
public import Percolation.Tools.Probability.FiniteLaw

/-!
# Event probabilities as linear polynomials

The mass of an event is linear in the masses of the atoms. Pullback substitutes the
masses of the fibres of a map for its output variables. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws

namespace Percolation

variable {Ω : Type*} [Fintype Ω]

open scoped Classical in
/-- The polynomial summing the coordinates of the atoms in `E`. -/
noncomputable def lawProbPoly (E : Set Ω) : PolyList Ω :=
  (univ.filter (· ∈ E)).toList.map fun ω => (1, [ω])

/-- The event polynomial evaluates to its mass, even for signed laws. -/
@[simp] theorem eval_lawProbPoly (E : Set Ω) (μ : Ω → ℝ) :
    (lawProbPoly E).eval μ = lawProb μ E := by
  classical
  simp only [lawProbPoly, PolyList.eval, List.map_map, Function.comp_def, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, Int.cast_one, one_mul]
  rw [Finset.sum_map_toList, lawProb_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ω ∈ E <;> simp [h]

/-- Each term of the event polynomial has a single variable. -/
theorem degree_lawProbPoly_le (E : Set Ω) : (lawProbPoly E).degree ≤ 1 := by
  rw [PolyList.degree_le_iff]
  intro t ht
  obtain ⟨ω, _, rfl⟩ := List.mem_map.1 ht
  simp

end Percolation

open Percolation

namespace PosetLaws.PolyList

variable {Ω Ω' : Type*} [Fintype Ω]

/-- Pull a polynomial in the image masses back along `g`. -/
noncomputable def pullback (g : Ω → Ω') (P : PolyList Ω') : PolyList Ω :=
  P.subst fun y => lawProbPoly {x | g x = y}

/-- Evaluating the pullback amounts to pushing the masses forward. -/
@[simp] theorem eval_pullback [DecidableEq Ω'] (g : Ω → Ω') (P : PolyList Ω') (μ : Ω → ℝ) :
    (P.pullback g).eval μ = P.eval (pushMass g μ) := by
  rw [pullback, eval_subst]
  congr 1
  funext y
  rw [eval_lawProbPoly, lawProb, pushMass_eq_sum_ite]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : g x = y <;> simp [h]

/-- Substitution of fibre masses does not increase the degree. -/
theorem degree_pullback_le (g : Ω → Ω') (P : PolyList Ω') : (P.pullback g).degree ≤ P.degree :=
  (degree_subst_le (fun _ => degree_lawProbPoly_le _) P).trans_eq (mul_one _)

/-- Pullback by a fixed map between finite alphabets is primitive recursive. -/
theorem primrec_pullback [Primcodable Ω] [Primcodable Ω'] [Finite Ω'] (g : Ω → Ω') :
    Primrec (pullback g) := by
  have h : Primrec fun y : Ω' => lawProbPoly {x | g x = y} := Primrec.dom_finite _
  unfold pullback
  exact primrec_subst (τ := fun _ y => lawProbPoly {x | g x = y}) (h.comp Primrec.snd)
    Primrec.id

end PosetLaws.PolyList
