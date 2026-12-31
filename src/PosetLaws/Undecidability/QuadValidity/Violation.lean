/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Primrec.Int
public import PosetLaws.Undecidability.Compactness.Enumeration
public import PosetLaws.Undecidability.QuadValidity.Lift

/-!
# The invalid instances of quadratic validity form a computably enumerable set

Outline: GUIDE.md §6.10.

Statement in words: an instance `(L, Z)` on `B m` is invalid iff the open set where its
quadratic is negative meets `U(B m)`, so by `rePred_exists_mem_closure_finiteImageLaws` the
invalid instances are computably enumerable (`quadraticViolationRE`) once the sign of the
quadratic is decided at the empirical laws of lists `t` of points of `B m`. The quadratic is
homogeneous of degree two (`oneNegSquare_smul`), so its sign is the same at the entry counts
`t.count v` (`oneNegSquare_empiricalLaw_neg_iff`), where the quadratic is an integer. So the test is
primitive recursive in the instance and the list (`primrecRel_oneNegSquare_count_neg`).
-/

@[expose] public section

open Primrec

namespace PosetLaws.Undecidability

/-- At the empirical law of a nonempty list the quadratic is negative iff it is negative at the
entry counts. -/
theorem oneNegSquare_empiricalLaw_neg_iff {m : ℕ} (e : List (LinForm (Cube m)) × LinForm (Cube m))
    {t : List (Cube m)} (ht : t ≠ []) :
    oneNegSquare e (empiricalLaw t) < 0 ↔ oneNegSquare e (fun v => (t.count v : ℤ)) < 0 := by
  have h : empiricalLaw t = (1 / t.length : ℝ) • fun v => ((t.count v : ℤ) : ℝ) := by
    funext v
    simp [empiricalLaw, div_eq_inv_mul]
  have hlen : (0 : ℝ) < (1 / t.length) ^ 2 :=
    pow_pos (by simpa using List.length_pos_of_ne_nil ht) 2
  rw [h, oneNegSquare_smul, oneNegSquare_intCast]
  exact Iff.trans ⟨fun h' => neg_of_mul_neg_right h' hlen.le, mul_neg_of_pos_of_neg hlen⟩
    Int.cast_lt_zero

theorem primrec_eval_count {m : ℕ} :
    Primrec₂ fun (L : LinForm (Cube m)) (t : List (Cube m)) => L.eval fun v => (t.count v : ℤ) := by
  change Primrec fun x : LinForm (Cube m) × List (Cube m) =>
    (x.1.map fun s => s.2 * ((x.2.count s.1 : ℕ) : ℤ)).sum
  primrec

theorem primrecRel_oneNegSquare_count_neg {m : ℕ} :
    PrimrecRel fun (e : List (LinForm (Cube m)) × LinForm (Cube m)) (t : List (Cube m)) =>
      oneNegSquare e (fun v => (t.count v : ℤ)) < 0 := by
  have hsq : Primrec fun x : ℤ => x ^ 2 :=
    (Primrec.int_mul.comp Primrec.id Primrec.id).of_eq fun x => (sq x).symm
  have h := primrec_eval_count (m := m)
  exact Primrec.int_lt.comp (Primrec.int_sub.comp (Primrec.int_list_sum.comp
    (list_map (fst.comp fst) (hsq.comp (h.comp snd (snd.comp fst))).to₂))
    (hsq.comp (h.comp (snd.comp fst) snd))) (Primrec.const 0)

/-- **The invalid instances form a computably enumerable set.** -/
theorem quadraticViolationRE : QuadraticViolationRE := fun m =>
  (rePred_exists_mem_closure_finiteImageLaws
    (U := fun e : List (LinForm (Cube m)) × LinForm (Cube m) => {μ | oneNegSquare e μ < 0})
    (T := fun e t => oneNegSquare e (fun v => (t.count v : ℤ)) < 0)
    (fun e => isOpen_lt (continuous_oneNegSquare e) continuous_const)
    (PrimrecPred.computablePred primrecRel_oneNegSquare_count_neg)
    fun e _ ht => (oneNegSquare_empiricalLaw_neg_iff e ht).symm).of_eq fun e => by
    simp [QuadValid]

end PosetLaws.Undecidability
