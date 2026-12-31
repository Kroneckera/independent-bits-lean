/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Equality.JoinLaw
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Disjoint blocks from the product form

Suppose that the law of an increasing map `f` satisfies the product form
`o ∏ᵢ (o + νᵢ) = o ^ k` for all small biases. Then minterms of different colors are disjoint
(`disjoint_minterms_of_prod_eq`). Indeed, let the coordinate `v` belong to two such minterms. As
functions of the bias of `v` the masses are affine. The mass `o` and all `k` factors
`o + νᵢ = P(f ≤ i)` are not constant, because below the color `i` at most one of the two minterms is
possible. So the two sides of the product form are polynomials of the degrees `k + 1` and `k`.

See `GUIDE.md` §3.9–§3.12.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset BernoulliCube PosetLaws.Laws Polynomial

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Mk k}

/-- The probability of a decreasing event is not constant in the bias of a coordinate `v`, if some
set in the event leaves it when `v` is added. -/
theorem influence_ne_zero_of_isLowerSet {p : ι → ℝ} (hp : FullSupport p) {D : Set (ι → Bool)}
    [DecidablePred (· ∈ D)] (hD : IsLowerSet D) {X : Finset ι} {v : ι} (hv : v ∈ X)
    (h1 : onesPoint (X.erase v) ∈ D) (h2 : onesPoint X ∉ D) :
    influence p (fun x => if x ∈ D then 1 else 0) v ≠ 0 := by
  have hnonneg (x : ι → Bool) : 0 ≤ -coordDeriv (fun x => if x ∈ D then (1 : ℝ) else 0) v x := by
    rw [coordDeriv_apply, neg_sub, sub_nonneg]
    by_cases h1 : Function.update x v true ∈ D
    · simp [h1, hD (Function.update_mono (Bool.false_le true)) h1]
    · simpa [h1] using ite_nonneg zero_le_one le_rfl
  have hpos : 0 < bernExp p fun x => -coordDeriv (fun x => if x ∈ D then (1 : ℝ) else 0) v x := by
    refine bernExp_pos hp hnonneg (x₀ := onesPoint X) ?_
    have hon : Function.update (onesPoint X) v true = onesPoint X :=
      Function.update_eq_self_iff.2 (by simp [hv])
    have hoff : Function.update (onesPoint X) v false = onesPoint (X.erase v) :=
      funext fun a => by by_cases ha : a = v <;> simp [ha]
    rw [coordDeriv_apply, hon, hoff]
    simp [h1, h2]
  rw [bernExp_neg, neg_pos] at hpos
  exact hpos.ne

/-- **Disjoint minterms from the product form.** If `o ∏ᵢ (o + νᵢ) = o ^ k` for all small biases,
then minterms of different colors are disjoint. -/
theorem disjoint_minterms_of_prod_eq (hf : Monotone f) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hprod : ∀ p : ι → ℝ, (∀ a, 0 < p a ∧ p a < ε) →
      readingLaw p f .bot * ∏ i, (readingLaw p f .bot + readingLaw p f (.atom i)) =
        readingLaw p f .bot ^ k)
    {X Y : Finset ι} {i j : Fin k} (hX : IsMinterm f X) (hY : IsMinterm f Y)
    (hXi : f (onesPoint X) = .atom i) (hYj : f (onesPoint Y) = .atom j) (hij : i ≠ j) :
    Disjoint X Y := by
  refine disjoint_left.2 fun v hvX hvY => ?_
  let p : ι → ℝ := fun _ => ε / 2
  have hp : FullSupport p := fun _ => ⟨half_pos hε, (half_lt_self hε).trans hε1⟩
  -- the probability that the map is at most `c`, as a function of the bias of `v`
  let g (c : Mk k) (x : ι → Bool) : ℝ := if x ∈ {x | f x ≤ c} then 1 else 0
  let P (c : Mk k) : ℝ[X] :=
    C (influence p (g c) v) * Polynomial.X + C (bernExp p fun x => g c (Function.update x v false))
  have hP (c : Mk k) (t : ℝ) : (P c).eval t = bernExp (Function.update p v t) (g c) := by
    simp only [P, eval_add, eval_mul, eval_C, eval_X, bernExp_update_bias_eq]
    ring
  have hdeg {Z : Finset ι} (hZ : IsMinterm f Z) (hvZ : v ∈ Z) {c : Mk k}
      (hc : ¬f (onesPoint Z) ≤ c) : (P c).natDegree = 1 :=
    natDegree_linear (influence_ne_zero_of_isLowerSet hp (fun x y hxy hy => (hf hxy).trans hy) hvZ
      (show f _ ≤ c from hZ.eq_bot (erase_ssubset hvZ) ▸ bot_le) hc)
  have hbot : (P .bot).natDegree = 1 := hdeg hX hvX (by simp [hXi, Mk.le_def])
  have hatom (c : Fin k) : (P (.atom c)).natDegree = 1 := by
    by_cases hc : i = c
    · exact hdeg hY hvY (by simpa [hYj, Mk.le_def] using fun h => hij (hc.trans h.symm))
    · exact hdeg hX hvX (by simpa [hXi, Mk.le_def] using hc)
  have hne {Q : ℝ[X]} (hQ : Q.natDegree = 1) : Q ≠ 0 := fun h => by simp [h] at hQ
  -- the product form is an identity of polynomials
  have heq : P .bot * ∏ c, P (.atom c) = P .bot ^ k := by
    refine eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite hε).mono fun t ht => ?_)
    have h := hprod (Function.update p v t) fun a => by
      by_cases ha : a = v
      · simpa [ha] using ht
      · simpa [ha, p] using hε
    simp only [readingLaw_bot_add_atom] at h
    simpa [eval_prod, hP, g, readingLaw, le_bot_iff'] using h
  have h := congrArg natDegree heq
  rw [natDegree_mul (hne hbot) (prod_ne_zero_iff.2 fun c _ => hne (hatom c)), natDegree_pow, hbot,
    natDegree_prod _ _ fun c _ => hne (hatom c), sum_congr rfl fun c _ => hatom c] at h
  simp at h

end PosetLaws.Mk
