/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.FieldTheory.Galois.Sylow
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.SplittingField.Construction
public import Tarski.FieldTheory.IntermediateField.Adjoin

/-!
# Irreducible polynomials over a real closed field

Over a real closed ordered field `K` (Mathlib's `IsRealClosed`), every irreducible polynomial has
degree at most two (`IsRealClosed.natDegree_le_two_of_irreducible`). Equivalently, `K(i)` is
algebraically closed; we prove the statement about `K` directly, by Artin's Galois-theoretic
argument:

* `K` has no proper finite extension of odd degree, since a primitive element of such an
  extension has a minimal polynomial of odd degree, hence a root in `K`
  (`IsRealClosed.finrank_eq_one_of_odd`);
* so, by Sylow's theorem, a finite Galois extension of `K` has degree a power of two
  (`IsRealClosed.exists_finrank_eq_two_pow`);
* every element of `K(i)` is a square (`IsRealClosed.isSquare_of_mem_adjoin`), so `K(i)` has no
  extension of degree two (`finrank_ne_two_of_forall_isSquare`); by Sylow's theorem again, a
  finite Galois extension of `K` containing `i` is `K(i)` itself
  (`IsRealClosed.finrank_eq_two_of_isGalois`);
* a root of an irreducible `p` lies in the splitting field of `p * (X ^ 2 + 1)`, which has degree
  two over `K`, so `p` has degree at most two.

## Main statements

* `Polynomial.exists_isRoot_of_natDegree_eq_two`: a quadratic polynomial whose discriminant is a
  square has a root.
* `finrank_ne_two_of_forall_isSquare`: a field of characteristic different from two in which every
  element is a square has no extension of degree two.
* `IsRealClosed.finrank_eq_one_of_odd`: a real closed field has no proper finite extension of odd
  degree.
* `IsRealClosed.natDegree_le_two_of_irreducible`: irreducible polynomials over a real closed field
  have degree at most two.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §2.1,
  Theorem 2.11 (`K[i]` is algebraically closed).
* S. Lang, *Algebra*, VI §2, Example 5 (Artin's proof of the fundamental theorem of algebra).
-/

@[expose] public section

open Polynomial Module

section Quadratic

variable {F : Type*} [Field F] [NeZero (2 : F)]

/-- A polynomial of degree two whose discriminant is a square has a root. -/
theorem Polynomial.exists_isRoot_of_natDegree_eq_two {q : F[X]} (hq : q.natDegree = 2)
    (hd : IsSquare (discrim (q.coeff 2) (q.coeff 1) (q.coeff 0))) : ∃ x, q.IsRoot x := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  have ha : q.coeff 2 ≠ 0 := by
    have h := leadingCoeff_ne_zero.mpr hq0
    rwa [leadingCoeff, hq] at h
  obtain ⟨x, hx⟩ := exists_quadratic_eq_zero ha hd
  refine ⟨x, ?_⟩
  rw [IsRoot.def, eval_eq_sum_range, hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  linear_combination hx

/-- A field of characteristic different from two in which every element is a square has no
extension of degree two. -/
theorem finrank_ne_two_of_forall_isSquare (E : Type*) [Field E] [Algebra F E]
    (h : ∀ x : F, IsSquare x) : finrank F E ≠ 2 := by
  intro hE
  have : FiniteDimensional F E := Module.finite_of_finrank_eq_succ hE
  obtain ⟨β, hβ⟩ : ∃ β : E, β ∉ (⊥ : IntermediateField F E) := by
    by_contra! hall
    have hbot : (⊥ : IntermediateField F E) = ⊤ := eq_top_iff.mpr fun x _ => hall x
    rw [IntermediateField.bot_eq_top_iff_finrank_eq_one] at hbot
    omega
  have hint : IsIntegral F β := .of_finite F β
  have hdeg : (minpoly F β).natDegree = 2 := by
    have h1 : (minpoly F β).natDegree ≤ 2 := hE ▸ minpoly.natDegree_le β
    have h2 := minpoly.natDegree_pos hint
    have h3 : (minpoly F β).natDegree ≠ 1 := fun h1 =>
      hβ (IntermediateField.mem_bot.mpr (minpoly.natDegree_eq_one_iff.mp h1))
    omega
  obtain ⟨x, hx⟩ := Polynomial.exists_isRoot_of_natDegree_eq_two hdeg (h _)
  have h1 := degree_eq_one_of_irreducible_of_root (minpoly.irreducible hint) hx
  rw [degree_eq_natDegree (minpoly.ne_zero hint), hdeg] at h1
  exact absurd h1 (by decide)

end Quadratic

namespace IntermediateField

/-- If `i ^ 2 = -1` in an extension of a semireal field `K` (for example an ordered field), then
`K(i)` has degree two. -/
theorem finrank_adjoin_eq_two_of_sq_eq_neg_one {K L : Type*} [Field K] [IsSemireal K] [Field L]
    [Algebra K L] {i : L} (hi : i ^ 2 = -1) :
    finrank K (adjoin K {i}) = 2 := by
  have hmonic : (X ^ 2 + 1 : K[X]).Monic := by
    rw [← C_1]
    exact monic_X_pow_add_C _ two_ne_zero
  have hdeg : (X ^ 2 + 1 : K[X]).natDegree = 2 := by
    rw [← C_1, natDegree_X_pow_add_C]
  have hpi : aeval i (X ^ 2 + 1 : K[X]) = 0 := by
    simp [hi]
  have hint : IsIntegral K i := ⟨X ^ 2 + 1, hmonic, hpi⟩
  have hle : (minpoly K i).natDegree ≤ 2 := hdeg ▸
    natDegree_le_natDegree (minpoly.degree_le_of_ne_zero (A := K) (x := i) hmonic.ne_zero hpi)
  have hne1 : (minpoly K i).natDegree ≠ 1 := by
    intro h
    obtain ⟨r, hr⟩ := RingHom.mem_range.mp (minpoly.natDegree_eq_one_iff.mp h)
    have h2 : algebraMap K L (r ^ 2 + 1) = 0 := by
      rw [map_add, map_pow, hr, hi, map_one]
      ring
    have h3 : r ^ 2 + 1 = 0 := (map_eq_zero_iff _ (algebraMap K L).injective).mp h2
    exact (IsSumSq.mul_self r).one_add_ne_zero (by linear_combination h3)
  have hpos : 0 < (minpoly K i).natDegree := minpoly.natDegree_pos hint
  rw [adjoin.finrank hint]
  omega

end IntermediateField

namespace IsRealClosed

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- A real closed field has no proper finite extension of odd degree. -/
theorem finrank_eq_one_of_odd (E : Type*) [Field E] [Algebra K E] [FiniteDimensional K E]
    (h : Odd (finrank K E)) : finrank K E = 1 := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K E
  have hint : IsIntegral K α := .of_finite K α
  have hfin : finrank K E = (minpoly K α).natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top']
  rw [hfin] at h ⊢
  obtain ⟨x, hx⟩ := exists_isRoot_of_odd_natDegree h
  exact natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root (minpoly.irreducible hint) hx)

/-- A finite Galois extension of a real closed field has degree a power of two. -/
theorem exists_finrank_eq_two_pow (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] : ∃ k, finrank K L = 2 ^ k := by
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (finrank_pos (R := K) (M := L)).ne'
  obtain ⟨N, hN⟩ := IsGalois.exists_intermediateField_finrank_pow_prime Nat.prime_two
    (Dvd.intro m hkm.symm)
  have hmul := Module.finrank_mul_finrank K N L
  rw [hN, hkm, mul_comm] at hmul
  have hNm : finrank K N = m := Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  refine ⟨k, ?_⟩
  rw [hkm, ← hNm, finrank_eq_one_of_odd N (hNm ▸ hm), mul_one]

/-- Every element of a real closed field `K` has a square root in `K(i)`: for `a b : K` there are
`c d : K` with `(c + d * i) ^ 2 = a + b * i`. -/
theorem exists_sq_sub_sq_eq_and_two_mul_mul_eq (a b : K) :
    ∃ c d : K, c ^ 2 - d ^ 2 = a ∧ 2 * c * d = b := by
  obtain ⟨s, hs⟩ := IsSquare.of_nonneg (show (0 : K) ≤ a ^ 2 + b ^ 2 by positivity)
  set r := |s| with hr_def
  have hr0 : 0 ≤ r := abs_nonneg s
  have hr : r * r = a ^ 2 + b ^ 2 := by rw [hr_def, abs_mul_abs_self, hs]
  have key : (r + a) * (r - a) = b ^ 2 := by linear_combination hr
  have hp : 0 ≤ (r + a) / 2 := by
    refine div_nonneg ?_ (by norm_num)
    by_contra! h
    have hra : 0 < r - a := by linarith only [h, hr0]
    linarith only [key, mul_neg_of_neg_of_pos h hra, sq_nonneg b]
  have hq : 0 ≤ (r - a) / 2 := by
    refine div_nonneg ?_ (by norm_num)
    by_contra! h
    have hra : 0 < r + a := by linarith only [h, hr0]
    linarith only [key, mul_neg_of_pos_of_neg hra h, sq_nonneg b]
  obtain ⟨c, hc⟩ := IsSquare.of_nonneg hp
  obtain ⟨e, he⟩ := IsSquare.of_nonneg hq
  have hprod : (2 * c * e - b) * (2 * c * e + b) = 0 := by
    linear_combination (-4 * (c * c)) * he + (-4 * ((r - a) / 2)) * hc + hr
  rcases mul_eq_zero.mp hprod with h | h
  · exact ⟨c, e, by linear_combination he - hc, by linear_combination h⟩
  · exact ⟨c, -e, by linear_combination he - hc, by linear_combination -h⟩

/-- In an extension of a real closed field `K` containing a square root `i` of `-1`, every
element of `K(i)` is a square in `K(i)`. -/
theorem isSquare_of_mem_adjoin {L : Type*} [Field L] [Algebra K L] {i : L} (hi : i ^ 2 = -1)
    (z : IntermediateField.adjoin K {i}) : IsSquare z := by
  obtain ⟨a, b, hab⟩ := IntermediateField.exists_eq_add_mul_of_mem_adjoin (c := -1)
    (by rw [hi, map_neg, map_one]) z.property
  obtain ⟨c, d, hc, hd⟩ := exists_sq_sub_sq_eq_and_two_mul_mul_eq a b
  have hi' : i ∈ IntermediateField.adjoin K {i} := IntermediateField.mem_adjoin_simple_self K i
  refine ⟨⟨algebraMap K L c + algebraMap K L d * i, add_mem (IntermediateField.algebraMap_mem _ c)
    (mul_mem (IntermediateField.algebraMap_mem _ d) hi')⟩, Subtype.ext ?_⟩
  simp only [IntermediateField.coe_mul, hab, ← hc, ← hd, map_sub, map_mul, map_pow, map_ofNat]
  linear_combination -(algebraMap K L d) ^ 2 * hi

/-- A finite Galois extension of a real closed field `K` containing a square root `i` of `-1`
has degree two. -/
theorem finrank_eq_two_of_isGalois (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] {i : L} (hi : i ^ 2 = -1) : finrank K L = 2 := by
  obtain ⟨k, hk⟩ := exists_finrank_eq_two_pow (K := K) L
  set C := IntermediateField.adjoin K {i}
  have hmul := Module.finrank_mul_finrank K C L
  rw [IntermediateField.finrank_adjoin_eq_two_of_sq_eq_neg_one hi, hk] at hmul
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k <;> omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk2
  have hCL : finrank C L = 2 * 2 ^ j := by
    rw [pow_add, pow_two, mul_assoc] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmul
  obtain ⟨N, hN⟩ := IsGalois.exists_intermediateField_finrank_pow_prime (K := C) Nat.prime_two
    (n := j) (Dvd.intro_left 2 hCL.symm)
  have hmul' := Module.finrank_mul_finrank C N L
  rw [hN, hCL] at hmul'
  have hCN : finrank C N = 2 := Nat.eq_of_mul_eq_mul_right (by positivity) hmul'
  have h2L : (2 : L) ≠ 0 := by
    rw [← map_ofNat (algebraMap K L) 2]
    exact (_root_.map_ne_zero _).mpr two_ne_zero
  have : NeZero (2 : C) := ⟨fun h2 => h2L (congrArg Subtype.val h2)⟩
  exact absurd hCN (finrank_ne_two_of_forall_isSquare (F := C) N (isSquare_of_mem_adjoin hi))

/-- **Artin–Schreier**: irreducible polynomials over a real closed field have degree at most
two. -/
theorem natDegree_le_two_of_irreducible {p : K[X]} (hp : Irreducible p) : p.natDegree ≤ 2 := by
  set f : K[X] := p * (X ^ 2 + 1)
  have hq0 : (X ^ 2 + 1 : K[X]) ≠ 0 := by
    intro h
    simpa using congrArg (eval 0) h
  have hf : f ≠ 0 := mul_ne_zero hp.ne_zero hq0
  let L := f.SplittingField
  have : IsGalois K L := { }
  -- every nonconstant factor of `f` has a root in `L`
  have hroot {g : K[X]} (hg : g ∣ f) (hdeg : g.degree ≠ 0) : ∃ x : L, aeval x g = 0 := by
    obtain ⟨x, hx⟩ := ((SplittingField.splits f).of_dvd
      ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr hf)
      (Polynomial.map_dvd _ hg)).exists_eval_eq_zero (by rwa [degree_map])
    exact ⟨x, by rwa [aeval_def, eval₂_eq_eval_map]⟩
  obtain ⟨i, hi⟩ : ∃ i : L, i ^ 2 = -1 := by
    obtain ⟨i, hi⟩ := hroot (dvd_mul_left _ _) (by
      rw [← C_1, degree_X_pow_add_C two_pos]
      decide)
    exact ⟨i, by simpa [eq_neg_iff_add_eq_zero] using hi⟩
  obtain ⟨α, hα⟩ := hroot (dvd_mul_right _ _) (degree_pos_of_irreducible hp).ne'
  have hle : (minpoly K α).natDegree ≤ 2 :=
    finrank_eq_two_of_isGalois (K := K) L hi ▸ minpoly.natDegree_le α
  rwa [← minpoly.eq_of_irreducible hp hα, natDegree_mul_leadingCoeff_inv _ hp.ne_zero] at hle

end IsRealClosed
