/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.FieldTheory.IsRealClosed.Rolle
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Sample points of strict polynomial inequalities in one variable

Over a real closed ordered field `K`, finitely many polynomials `q i` are simultaneously positive
somewhere on the line if and only if one of the following holds
(`Polynomial.exists_forall_pos_iff`, and `Polynomial.exists_forall_mem_pos_iff` for a list):

* the derivative `D` of `∏ i, q i` is nonzero and all `q i` are positive at a root of `D`;
* all `q i` are positive at `+∞` (positive leading coefficients);
* all `q i` are positive at `-∞`.

Indeed a bounded connected component `(a, b)` of the set where all `q i` are positive has
`∏ q i` vanishing at `a` and `b`, so `D` vanishes inside by Rolle's theorem
(`IsRealClosed.exists_mem_Ioo_isRoot_derivative`), and the polynomials keep their signs between
roots by the intermediate value theorem (`IsRealClosed.sign_eval_eq_of_forall_ne_zero`).

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §2.4,
  Lemma 2.91 (emptiness of a strict sign condition through the roots of `C'`, `C = ∏ Q`).
-/

@[expose] public section

namespace Polynomial

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- A polynomial positive at `y` with no root above `y` has a positive leading coefficient. -/
theorem leadingCoeff_pos_of_eval_pos_of_roots_le (p : K[X]) (y : K) (hy : 0 < p.eval y)
    (hroots : ∀ r, p.IsRoot r → r ≤ y) : 0 < p.leadingCoeff := by
  by_contra h
  have hlt : p.eval y < 0 := IsRealClosed.eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos
    (fun r hr => (hroots r hr).lt_of_ne fun h' => hy.ne' (h' ▸ hr)) (not_lt.mp h)
  linarith

/-- A polynomial positive at `y` with no root below `y` is positive at `-∞`. -/
theorem neg_one_pow_mul_leadingCoeff_pos_of_eval_pos_of_roots_ge (p : K[X]) (y : K)
    (hy : 0 < p.eval y) (hroots : ∀ r, p.IsRoot r → y ≤ r) :
    0 < (-1) ^ p.natDegree * p.leadingCoeff := by
  rw [← comp_neg_X_leadingCoeff_eq]
  refine leadingCoeff_pos_of_eval_pos_of_roots_le (p.comp (-X)) (-y) ?_ fun r hr => ?_
  · simpa [eval_comp] using hy
  · have := hroots (-r) (by simpa [IsRoot, eval_comp] using hr)
    linarith

/-- Polynomials with positive leading coefficients are simultaneously positive far right. -/
theorem exists_eval_pos_of_forall_leadingCoeff_pos {ι : Type*} [Finite ι] (q : ι → K[X])
    (h : ∀ i, 0 < (q i).leadingCoeff) : ∃ y, ∀ i, 0 < (q i).eval y := by
  have := Fintype.ofFinite ι
  obtain ⟨M, hM⟩ := (Finset.univ.biUnion fun i => (q i).roots.toFinset).exists_le
  refine ⟨M + 1, fun i =>
    IsRealClosed.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (fun r hr => ?_) (h i).le⟩
  have hq : q i ≠ 0 := leadingCoeff_ne_zero.mp (h i).ne'
  have hmem : r ∈ Finset.univ.biUnion fun i => (q i).roots.toFinset :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Multiset.mem_toFinset.mpr ((mem_roots hq).mpr hr)⟩
  linarith [hM r hmem]

/-- Polynomials positive at `-∞` are simultaneously positive far left. -/
theorem exists_eval_pos_of_forall_neg_one_pow_mul_leadingCoeff_pos {ι : Type*} [Finite ι]
    (q : ι → K[X]) (h : ∀ i, 0 < (-1) ^ (q i).natDegree * (q i).leadingCoeff) :
    ∃ y, ∀ i, 0 < (q i).eval y := by
  obtain ⟨y, hy⟩ := exists_eval_pos_of_forall_leadingCoeff_pos (fun i => (q i).comp (-X))
    fun i => by rw [comp_neg_X_leadingCoeff_eq]; exact h i
  exact ⟨-y, fun i => by simpa [eval_comp] using hy i⟩

/-- Simultaneous positivity of finitely many polynomials over a real closed field is witnessed at
a root of the derivative of their product, or at `+∞`, or at `-∞`. -/
theorem exists_forall_pos_iff {ι : Type*} [Fintype ι] (q : ι → K[X]) :
    (∃ y, ∀ i, 0 < (q i).eval y) ↔
      (derivative (∏ i, q i) ≠ 0 ∧
          ∃ z, (derivative (∏ i, q i)).IsRoot z ∧ ∀ i, 0 < (q i).eval z) ∨
        (∀ i, 0 < (q i).leadingCoeff) ∨
        ∀ i, 0 < (-1) ^ (q i).natDegree * (q i).leadingCoeff := by
  refine ⟨fun ⟨y, hpos⟩ => ?_, ?_⟩
  · set P : K[X] := ∏ i, q i with hPdef
    have hPy : 0 < P.eval y := by
      rw [hPdef, eval_prod]
      exact Finset.prod_pos fun i _ => hpos i
    have hP0 : P ≠ 0 := fun h0 => by simp [h0] at hPy
    have hfac : ∀ i r, (q i).IsRoot r → P.IsRoot r := fun i r hr => by
      rw [IsRoot, hPdef, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hr
    by_cases hR : ∃ r, y < r ∧ P.IsRoot r
    swap
    · exact Or.inr (Or.inl fun i => leadingCoeff_pos_of_eval_pos_of_roots_le (q i) y (hpos i)
        fun r hr => not_lt.mp fun hlt => hR ⟨r, hlt, hfac i r hr⟩)
    by_cases hL : ∃ r, r < y ∧ P.IsRoot r
    swap
    · exact Or.inr (Or.inr fun i =>
        neg_one_pow_mul_leadingCoeff_pos_of_eval_pos_of_roots_ge (q i) y (hpos i)
          fun r hr => not_lt.mp fun hlt => hL ⟨r, hlt, hfac i r hr⟩)
    -- `y` lies in a bounded component `(a, b)`; Rolle's theorem gives a root of `P'` inside
    obtain ⟨b, hbroot, hyb, hleast⟩ := exists_least_root_above P hP0 y hR
    obtain ⟨a, haroot, hay, hgreat⟩ := exists_greatest_root_below P hP0 y hL
    have hnoroot : ∀ x, a < x → x < b → ¬ P.IsRoot x := by
      intro x hax hxb hroot
      rcases lt_trichotomy x y with h | rfl | h
      · exact absurd (hgreat x hroot h) (not_le.mpr hax)
      · exact hPy.ne' hroot
      · exact absurd (hleast x hroot h) (not_le.mpr hxb)
    obtain ⟨z, ⟨haz, hzb⟩, hz⟩ :=
      IsRealClosed.exists_mem_Ioo_isRoot_derivative (hay.trans hyb) haroot hbroot
    refine Or.inl ⟨fun hD => ?_, z, hz, fun i => ?_⟩
    · rw [IsRoot.def, eq_C_of_derivative_eq_zero hD, eval_C] at haroot
      rw [eq_C_of_derivative_eq_zero hD, eval_C] at hPy
      exact hPy.ne' haroot
    · have hsign := IsRealClosed.sign_eval_eq_of_forall_ne_zero (P := q i) (a := z) (b := y)
        fun x hx hroot => by
          rw [Set.mem_uIcc] at hx
          exact hnoroot x (by rcases hx with h | h <;> linarith [h.1])
            (by rcases hx with h | h <;> linarith [h.2]) (hfac i x hroot)
      rw [sign_pos (hpos i)] at hsign
      exact sign_eq_one_iff.mp hsign
  · rintro (⟨_, z, _, hpos⟩ | h | h)
    · exact ⟨z, hpos⟩
    · exact exists_eval_pos_of_forall_leadingCoeff_pos q h
    · exact exists_eval_pos_of_forall_neg_one_pow_mul_leadingCoeff_pos q h

/-- Polynomials in a list are simultaneously positive somewhere iff they are all positive at a
root of the derivative of their product, which does not vanish, or at `+∞`, or at `-∞`. -/
theorem exists_forall_mem_pos_iff (l : List K[X]) :
    (∃ y, ∀ q ∈ l, 0 < q.eval y) ↔
      (derivative l.prod ≠ 0 ∧ ∃ z, (derivative l.prod).IsRoot z ∧ ∀ q ∈ l, 0 < q.eval z) ∨
        (∀ q ∈ l, 0 < q.leadingCoeff) ∨ ∀ q ∈ l, 0 < (-1) ^ q.natDegree * q.leadingCoeff := by
  have h := exists_forall_pos_iff l.get
  rw [← List.prod_ofFn, List.ofFn_get] at h
  simp only [List.forall_mem_iff_get]
  exact h

end Polynomial
