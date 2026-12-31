/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Ring.Parity

/-!
# Odd-degree polynomials and sums of weighted squares

Over an ordered field `F`, no polynomial of odd degree divides a polynomial `1 + Σ cᵢ rᵢ²` with
`cᵢ ≥ 0`. This is used to show that a maximal ordered algebraic extension is real closed (the
Artin–Schreier argument). Such a polynomial is nonzero of even degree (its leading coefficient is
positive). If `q` of odd degree `d` divides it, reduce the `rᵢ` modulo `q`: then `q` divides
`1 + Σ cᵢ (rᵢ mod q)²`, of even degree at most `2 d - 2`, and the quotient has odd degree less than
`d`; induction on `d`.

## Main statements

* `Tarski.not_dvd_oneAddSumSq`

## References

* [J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*][bochnak98], Theorem 1.2.2
  (i) ⇒ (ii) (odd-degree extensions of a real field are real) and Theorem 1.3.2.
* E. Artin, O. Schreier, *Algebraische Konstruktion reeller Körper* (1926).
-/

@[expose] public section

namespace Tarski

open Polynomial

variable {F : Type*} [Field F]

/-- The polynomial `1 + Σ cᵢ rᵢ²` of a list of pairs `(cᵢ, rᵢ)`. -/
noncomputable def oneAddSumSq (l : List (F × F[X])) : F[X] :=
  1 + (l.map fun y => C y.1 * y.2 ^ 2).sum

private theorem natDegree_sum_sq_le (l : List (F × F[X])) {m : ℕ}
    (hm : ∀ y ∈ l, y.2.natDegree ≤ m) :
    ((l.map fun y : F × F[X] => C y.1 * y.2 ^ 2).sum).natDegree ≤ 2 * m := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, List.sum_cons]
    refine (natDegree_add_le _ _).trans (max_le ?_ (ih fun z hz => hm z (by simp [hz])))
    have h2 := hm y (by simp)
    calc (C y.1 * y.2 ^ 2).natDegree ≤ (y.2 ^ 2).natDegree := natDegree_C_mul_le _ _
      _ ≤ 2 * y.2.natDegree := natDegree_pow_le
      _ ≤ 2 * m := by omega

/-- The degree of `1 + Σ cᵢ rᵢ²` is at most twice the largest degree of the `rᵢ`. -/
theorem natDegree_oneAddSumSq_le (l : List (F × F[X])) {m : ℕ}
    (hm : ∀ y ∈ l, y.2.natDegree ≤ m) : (oneAddSumSq l).natDegree ≤ 2 * m := by
  unfold oneAddSumSq
  refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_sum_sq_le l hm))
  simp

private theorem dvd_sum_sq_sub_sum_sq_mod (q : F[X]) (l : List (F × F[X])) :
    q ∣ (l.map fun y : F × F[X] => C y.1 * y.2 ^ 2).sum -
      (l.map fun y : F × F[X] => C y.1 * (y.2 % q) ^ 2).sum := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hq : q ∣ y.2 - y.2 % q :=
      ⟨y.2 / q, (eq_sub_of_add_eq (EuclideanDomain.div_add_mod y.2 q)).symm⟩
    have h2 := dvd_add ((hq.mul_right (y.2 + y.2 % q)).mul_left (C y.1)) ih
    convert h2 using 1
    ring

/-- Reducing the `rᵢ` modulo a divisor `q` of `1 + Σ cᵢ rᵢ²` keeps `q` a divisor. -/
theorem dvd_oneAddSumSq_mod {q : F[X]} {l : List (F × F[X])} (h : q ∣ oneAddSumSq l) :
    q ∣ oneAddSumSq (l.map fun y => (y.1, y.2 % q)) := by
  have hmap : ((l.map fun y => (y.1, y.2 % q)).map fun y : F × F[X] => C y.1 * y.2 ^ 2) =
      l.map fun y : F × F[X] => C y.1 * (y.2 % q) ^ 2 := by
    rw [List.map_map]
    rfl
  unfold oneAddSumSq at h ⊢
  rw [hmap]
  have h2 := dvd_sub h (dvd_sum_sq_sub_sum_sq_mod q l)
  convert h2 using 1
  ring

/-- A remainder modulo `q` has degree at most `deg q - 1`. -/
theorem natDegree_mod_le_pred {q : F[X]} (hq : q.natDegree ≠ 0) (r : F[X]) :
    (r % q).natDegree ≤ q.natDegree - 1 := by
  have := natDegree_mod_lt r hq
  omega

variable [LinearOrder F] [IsStrictOrderedRing F]

/-- Over an ordered field, if `f` has a positive leading coefficient and even degree and `g` is
zero or has both, then `f + g` has both. -/
private theorem pos_even_add {f g : F[X]} (hf : 0 < f.leadingCoeff ∧ Even f.natDegree)
    (hg : g = 0 ∨ (0 < g.leadingCoeff ∧ Even g.natDegree)) :
    0 < (f + g).leadingCoeff ∧ Even (f + g).natDegree := by
  rcases hg with rfl | hg
  · rwa [add_zero]
  rcases lt_trichotomy f.natDegree g.natDegree with h | h | h
  · rwa [natDegree_add_eq_right_of_natDegree_lt h,
      leadingCoeff_add_of_degree_lt (degree_lt_degree h)]
  · have hsum : f.leadingCoeff + g.leadingCoeff ≠ 0 := (add_pos hf.1 hg.1).ne'
    have hdeg : f.degree = g.degree := by
      rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp hf.1.ne'),
        degree_eq_natDegree (leadingCoeff_ne_zero.mp hg.1.ne'), h]
    rw [leadingCoeff_add_of_degree_eq hdeg hsum, natDegree_eq_of_degree_eq
      (by rw [degree_add_eq_of_leadingCoeff_add_ne_zero hsum, hdeg, max_self] :
        (f + g).degree = g.degree)]
    exact ⟨add_pos hf.1 hg.1, hg.2⟩
  · rwa [natDegree_add_eq_left_of_natDegree_lt h,
      leadingCoeff_add_of_degree_lt' (degree_lt_degree h)]

/-- Over an ordered field, a sum of terms `c r²` with `c ≥ 0` is zero or has a positive leading
coefficient and even degree. -/
private theorem sum_sq_eq_zero_or (l : List (F × F[X])) (hl : ∀ y ∈ l, 0 ≤ y.1) :
    (l.map fun y : F × F[X] => C y.1 * y.2 ^ 2).sum = 0 ∨
      (0 < ((l.map fun y : F × F[X] => C y.1 * y.2 ^ 2).sum).leadingCoeff ∧
        Even ((l.map fun y : F × F[X] => C y.1 * y.2 ^ 2).sum).natDegree) := by
  induction l with
  | nil => exact Or.inl (by simp)
  | cons y l ih =>
    rw [List.map_cons, List.sum_cons]
    rcases (hl y (by simp)).eq_or_lt with hc | hc
    · rw [← hc, C_0, zero_mul, zero_add]
      exact ih fun z hz => hl z (by simp [hz])
    by_cases hr : y.2 = 0
    · rw [hr, zero_pow two_ne_zero, mul_zero, zero_add]
      exact ih fun z hz => hl z (by simp [hz])
    refine Or.inr (pos_even_add ⟨?_, ?_⟩ (ih fun z hz => hl z (by simp [hz])))
    · have := leadingCoeff_ne_zero.mpr hr
      rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow]
      positivity
    · rw [natDegree_C_mul hc.ne', natDegree_pow]
      exact even_two_mul _

/-- Over an ordered field, `1 + Σ cᵢ rᵢ²` with `cᵢ ≥ 0` is nonzero of even degree. -/
theorem oneAddSumSq_ne_zero_and_even (l : List (F × F[X])) (hl : ∀ y ∈ l, 0 ≤ y.1) :
    oneAddSumSq l ≠ 0 ∧ Even (oneAddSumSq l).natDegree := by
  have h := pos_even_add (f := 1) (by simp) (sum_sq_eq_zero_or l hl)
  exact ⟨leadingCoeff_ne_zero.mp h.1.ne', h.2⟩

/-- Over an ordered field, no polynomial of odd degree divides `1 + Σ cᵢ rᵢ²` with `cᵢ ≥ 0`. -/
theorem not_dvd_oneAddSumSq {q : F[X]} (hq : Odd q.natDegree) (l : List (F × F[X]))
    (hl : ∀ y ∈ l, 0 ≤ y.1) : ¬q ∣ oneAddSumSq l := by
  induction hd : q.natDegree using Nat.strong_induction_on generalizing q l with
  | _ d ih =>
  intro hdvd
  have hd0 : d ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero (hd ▸ hq))
  have hq0 : q ≠ 0 := by rintro rfl; simp at hd; exact hd0 hd.symm
  set l' := l.map fun y => (y.1, y.2 % q) with hl'_def
  have hl' : ∀ y ∈ l', 0 ≤ y.1 := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact hl z hz
  obtain ⟨hne, heven⟩ := oneAddSumSq_ne_zero_and_even l' hl'
  have hle : (oneAddSumSq l').natDegree ≤ 2 * (d - 1) := by
    refine natDegree_oneAddSumSq_le l' fun y hy => ?_
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
    rw [← hd]
    exact natDegree_mod_le_pred (hd ▸ hd0) z.2
  obtain ⟨h, hh⟩ := dvd_oneAddSumSq_mod hdvd
  rw [← hl'_def] at hh
  have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hh; exact hne hh
  have hdeg := natDegree_mul hq0 hh0
  rw [← hh, hd] at hdeg
  have hodd : Odd h.natDegree := by
    rw [hdeg] at heven
    rcases Nat.even_or_odd h.natDegree with h' | h'
    · exact absurd (hd ▸ hq) (by rw [Nat.not_odd_iff_even]; exact (Nat.even_add.mp heven).mpr h')
    · exact h'
  exact ih h.natDegree (by omega) hodd l' hl' rfl ⟨q, by rw [hh, mul_comm]⟩

end Tarski
