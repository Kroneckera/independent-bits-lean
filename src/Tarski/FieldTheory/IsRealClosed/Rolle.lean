/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.FieldTheory.IsRealClosed.IVT
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Rolle's theorem for polynomials over a real closed field

If a polynomial `p` over a real closed ordered field vanishes at `a < b`, its derivative vanishes
somewhere in `(a, b)`. The proof is algebraic: after reducing to the case where `p` has no root in
`(a, b)`, write `p = (X - a) ^ m * (X - b) ^ n * q` with `q` of constant sign on `[a, b]`; then
`p' = (X - a) ^ (m - 1) * (X - b) ^ (n - 1) * r` where `r = m (X - b) q + n (X - a) q +
(X - a) (X - b) q'` takes values of opposite signs at `a` and `b`, so `r` has a root in `(a, b)`
by the intermediate value theorem (`IsRealClosed.sign_eval_eq_of_forall_ne_zero`).

## Main statements

* `Polynomial.exists_least_root_above`, `Polynomial.exists_greatest_root_below`: the nearest root
  of a nonzero polynomial on either side of a point, over an ordered domain.
* `IsRealClosed.exists_mem_Ioo_isRoot_derivative`: Rolle's theorem.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §2.1,
  Theorem 2.31 (Rolle's theorem over a real closed field).
-/

@[expose] public section

open Polynomial

namespace Polynomial

variable {K : Type*} [CommRing K] [IsDomain K] [LinearOrder K]

/-- A nonzero polynomial with a root above `y` has a least root above `y`. -/
theorem exists_least_root_above (P : K[X]) (hP : P ≠ 0) (y : K)
    (hR : ∃ r, y < r ∧ P.IsRoot r) :
    ∃ b, P.IsRoot b ∧ y < b ∧ ∀ r, P.IsRoot r → y < r → b ≤ r := by
  obtain ⟨r0, hr0, hr0P⟩ := hR
  set F : Finset K := P.roots.toFinset.filter fun r => y < r
  have hne : F.Nonempty :=
    ⟨r0, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hr0P), hr0⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.min'_mem F hne)
  refine ⟨F.min' hne, (mem_roots hP).mp (Multiset.mem_toFinset.mp h1), h2, fun r hrP hry => ?_⟩
  exact Finset.min'_le F r
    (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hrP), hry⟩)

/-- A nonzero polynomial with a root below `y` has a greatest root below `y`. -/
theorem exists_greatest_root_below (P : K[X]) (hP : P ≠ 0) (y : K)
    (hL : ∃ r, r < y ∧ P.IsRoot r) :
    ∃ a, P.IsRoot a ∧ a < y ∧ ∀ r, P.IsRoot r → r < y → r ≤ a := by
  obtain ⟨r0, hr0, hr0P⟩ := hL
  set F : Finset K := P.roots.toFinset.filter fun r => r < y
  have hne : F.Nonempty :=
    ⟨r0, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hr0P), hr0⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.max'_mem F hne)
  refine ⟨F.max' hne, (mem_roots hP).mp (Multiset.mem_toFinset.mp h1), h2, fun r hrP hry => ?_⟩
  exact Finset.le_max' F r
    (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hrP), hry⟩)

end Polynomial

namespace IsRealClosed

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

omit [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] in
/-- Product rule for `(X - a) ^ (m + 1) * ((X - b) ^ (n + 1) * r)`. -/
private theorem derivative_factor_aux (a b : K) (m n : ℕ) (r : K[X]) :
    derivative ((X - C a) ^ (m + 1) * ((X - C b) ^ (n + 1) * r)) =
      (X - C a) ^ m * (X - C b) ^ n *
        (C ((m : K) + 1) * (X - C b) * r + C ((n : K) + 1) * (X - C a) * r +
          (X - C a) * (X - C b) * derivative r) := by
  simp only [derivative_mul, derivative_pow, derivative_X_sub_C, map_add, map_natCast, map_one,
    Nat.add_sub_cancel]
  push_cast
  ring

/-- Rolle step: `p = (X - a) ^ (m + 1) * ((X - b) ^ (n + 1) * r)` where `r` has no root in
`[a, b]`. -/
private theorem exists_isRoot_derivative_factor {a b : K} (hab : a < b) (m n : ℕ) {r : K[X]}
    (hr : ∀ x ∈ Set.uIcc a b, ¬ r.IsRoot x) :
    ∃ c ∈ Set.Ioo a b,
      (derivative ((X - C a) ^ (m + 1) * ((X - C b) ^ (n + 1) * r))).IsRoot c := by
  set R := C ((m : K) + 1) * (X - C b) * r + C ((n : K) + 1) * (X - C a) * r +
    (X - C a) * (X - C b) * derivative r with hR
  have hRa : R.eval a = ((m : K) + 1) * (a - b) * r.eval a := by simp [R]
  have hRb : R.eval b = ((n : K) + 1) * (b - a) * r.eval b := by simp [R]
  have hrb : r.eval b ≠ 0 := hr b Set.right_mem_uIcc
  -- `r` has the same sign at `a` and `b`, so `R` has opposite signs there
  have hsign : SignType.sign (R.eval a) = -SignType.sign (R.eval b) := by
    rw [hRa, hRb, sign_mul, sign_mul, sign_mul, sign_mul, sign_eval_eq_of_forall_ne_zero hr,
      sign_pos (a := (m : K) + 1) (by positivity), sign_pos (a := (n : K) + 1) (by positivity),
      sign_neg (sub_neg.mpr hab), sign_pos (sub_pos.mpr hab)]
    simp
  obtain ⟨c, hc, hRc⟩ : ∃ c ∈ Set.uIcc a b, R.IsRoot c := by
    by_contra! h
    rw [sign_eval_eq_of_forall_ne_zero h, eq_comm, SignType.neg_eq_self_iff, sign_eq_zero_iff,
      hRb] at hsign
    exact mul_ne_zero (mul_ne_zero (by positivity) (sub_pos.mpr hab).ne') hrb hsign
  rw [Set.uIcc_of_le hab.le] at hc
  refine ⟨c, ⟨hc.1.lt_of_ne ?_, hc.2.lt_of_ne ?_⟩, ?_⟩
  · rintro rfl
    rw [IsRoot, hRa] at hRc
    exact mul_ne_zero (mul_ne_zero (by positivity) (sub_neg.mpr hab).ne) (hr a Set.left_mem_uIcc)
      hRc
  · rintro rfl
    rw [IsRoot, hRb] at hRc
    exact mul_ne_zero (mul_ne_zero (by positivity) (sub_pos.mpr hab).ne') hrb hRc
  · rw [derivative_factor_aux, ← hR, IsRoot, eval_mul, hRc.eq_zero, mul_zero]

/-- Rolle's theorem when `p` has no root strictly between `a` and `b`. -/
private theorem exists_isRoot_derivative_of_no_roots {p : K[X]} (hp : p ≠ 0) {a b : K}
    (hab : a < b) (ha : p.IsRoot a) (hb : p.IsRoot b)
    (hmid : ∀ x, a < x → x < b → ¬ p.IsRoot x) :
    ∃ c ∈ Set.Ioo a b, (derivative p).IsRoot c := by
  -- `p = (X - a) ^ (m + 1) * q` with `q a ≠ 0`
  obtain ⟨q, hq, hqa⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp a
  have hm : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).mpr ha
  generalize p.rootMultiplicity a = m at hq hm
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hp)
  have hqb : q.IsRoot b := by
    rw [IsRoot, hq, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hb
    exact (mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hab.ne'))
  -- `q = (X - b) ^ (n + 1) * r` with `r b ≠ 0`
  obtain ⟨r, hr, hrb⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq0 b
  have hn : 0 < q.rootMultiplicity b := (rootMultiplicity_pos hq0).mpr hqb
  generalize q.rootMultiplicity b = n at hr hn
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  subst hq hr
  rw [dvd_iff_isRoot] at hqa hrb
  refine exists_isRoot_derivative_factor hab m n fun x hx hrx => ?_
  rw [Set.uIcc_of_le hab.le] at hx
  rcases hx.1.eq_or_lt with rfl | hax
  · exact hqa (by simp [hrx.eq_zero])
  rcases hx.2.eq_or_lt with rfl | hxb
  · exact hrb hrx
  exact hmid x hax hxb (by simp [hrx.eq_zero])

/-- **Rolle's theorem** for polynomials over a real closed field. -/
theorem exists_mem_Ioo_isRoot_derivative {p : K[X]} {a b : K} (hab : a < b) (ha : p.IsRoot a)
    (hb : p.IsRoot b) : ∃ c ∈ Set.Ioo a b, (derivative p).IsRoot c := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, by simp⟩
  -- the least root `c` of `p` above `a`
  obtain ⟨c, hc, hac, hmin⟩ := exists_least_root_above p hp a ⟨b, hab, hb⟩
  obtain ⟨d, hd, hd'⟩ := exists_isRoot_derivative_of_no_roots hp hac ha hc
    fun x hax hxc hx => (hmin x hx hax).not_gt hxc
  exact ⟨d, ⟨hd.1, hd.2.trans_le (hmin b hb hab)⟩, hd'⟩

end IsRealClosed
