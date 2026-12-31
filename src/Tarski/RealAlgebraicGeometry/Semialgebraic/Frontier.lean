/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.RealAlgebraicGeometry.Semialgebraic.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The frontier of a semialgebraic subset of `ℝⁿ`

Membership in a semialgebraic subset of `ℝⁿ` is locally constant off the zero set of a nonzero
real polynomial (`IsSemialgebraic.exists_eventually_mem_iff`). Hence the frontier of the set lies
in that zero set (`IsSemialgebraic.exists_frontier_subset`).

The proof is by induction on the construction of the set. Near a point where a polynomial `p` does
not vanish, the sign of `p` is constant, so membership in `{0 < p}` and in `{p = 0}` is locally
constant off the zero set of `p` (of `1` if `p = 0`). Complements keep the polynomial, and
intersections take the product of the two polynomials. Coefficients in `R` are first replaced by
real coefficients (`IsSemialgebraicIn.of_isScalarTower`), since the image in `ℝ` of a nonzero
polynomial over `R` may vanish.

## Main results

* `IsSemialgebraic.exists_eventually_mem_iff`: membership is locally constant off the zero set of
  a nonzero real polynomial.
* `IsSemialgebraic.exists_frontier_subset`: the **frontier lemma**.
-/

@[expose] public section

open MvPolynomial Filter Topology Set

variable {R : Type*} [CommRing R] [Algebra R ℝ] {n : ℕ}

namespace IsSemialgebraic

/-- Real-coefficient case of `exists_eventually_mem_iff`, by induction on the construction. -/
private theorem exists_eventually_mem_iff_real {s : Set (Fin n → ℝ)} (hs : IsSemialgebraic ℝ s) :
    ∃ P : MvPolynomial (Fin n) ℝ, P ≠ 0 ∧ ∀ x, eval x P ≠ 0 → ∀ᶠ y in 𝓝 x, (y ∈ s ↔ x ∈ s) := by
  induction hs with
  | pos p =>
    rcases eq_or_ne p 0 with rfl | hp
    · exact ⟨1, one_ne_zero, fun x _ => .of_forall fun y => by simp⟩
    refine ⟨p, hp, fun x hx => ?_⟩
    have hc := (MvPolynomial.continuous_eval p).continuousAt (x := x)
    change ∀ᶠ y in 𝓝 x, 0 < eval y p ↔ 0 < eval x p
    rcases hx.lt_or_gt with hneg | hpos
    · filter_upwards [hc.eventually (gt_mem_nhds hneg)] with y hy
      exact iff_of_false hy.not_gt hneg.not_gt
    · filter_upwards [hc.eventually (lt_mem_nhds hpos)] with y hy
      exact iff_of_true hy hpos
  | zero p =>
    rcases eq_or_ne p 0 with rfl | hp
    · exact ⟨1, one_ne_zero, fun x _ => .of_forall fun y => by simp⟩
    exact ⟨p, hp, fun x hx =>
      ((MvPolynomial.continuous_eval p).continuousAt.eventually_ne hx).mono fun y hy =>
        iff_of_false hy hx⟩
  | compl _ ih =>
    obtain ⟨P, hP, hloc⟩ := ih
    exact ⟨P, hP, fun x hx => (hloc x hx).mono fun y hy => not_congr hy⟩
  | inter _ _ ih1 ih2 =>
    obtain ⟨P1, hP1, h1⟩ := ih1
    obtain ⟨P2, hP2, h2⟩ := ih2
    refine ⟨P1 * P2, mul_ne_zero hP1 hP2, fun x hx => ?_⟩
    obtain ⟨hx1, hx2⟩ := mul_ne_zero_iff.1 (by rwa [eval_mul] at hx)
    filter_upwards [h1 x hx1, h2 x hx2] with y hy1 hy2
    exact and_congr hy1 hy2

/-- Membership in a semialgebraic set is **locally constant off the zero set of a nonzero real
polynomial**. -/
theorem exists_eventually_mem_iff {s : Set (Fin n → ℝ)} (hs : IsSemialgebraic R s) :
    ∃ P : MvPolynomial (Fin n) ℝ, P ≠ 0 ∧ ∀ x, eval x P ≠ 0 → ∀ᶠ y in 𝓝 x, (y ∈ s ↔ x ∈ s) :=
  exists_eventually_mem_iff_real (hs.of_isScalarTower ℝ)

/-- **Frontier lemma**: the frontier of a semialgebraic set lies in the zero set of a nonzero real
polynomial. -/
theorem exists_frontier_subset {s : Set (Fin n → ℝ)} (hs : IsSemialgebraic R s) :
    ∃ P : MvPolynomial (Fin n) ℝ, P ≠ 0 ∧ frontier s ⊆ {x | eval x P = 0} := by
  obtain ⟨P, hP, hloc⟩ := hs.exists_eventually_mem_iff
  refine ⟨P, hP, fun x hx => by_contra fun h => ?_⟩
  by_cases hxs : x ∈ s
  · exact hx.2 (mem_interior_iff_mem_nhds.2 ((hloc x h).mono fun y hy => hy.2 hxs))
  · obtain ⟨y, hys, hy⟩ := ((mem_closure_iff_frequently.1 hx.1).and_eventually (hloc x h)).exists
    exact hxs (hy.1 hys)

end IsSemialgebraic
