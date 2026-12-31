/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Explicit bounds for integer matrices

Outline: `GUIDE.md` §1.14.

Kernel vectors, inverses, and the stability of linear systems, for matrices whose entries are
bounded by `L`. All bounds come from cofactors and from `|det| ≥ 1` for a nonsingular integer
matrix.

* `Matrix.exists_submatrix_det_ne_zero`: a matrix with trivial kernel has a nonsingular square
  minor on all its columns.
* `Matrix.exists_mulVec_eq_zero_abs_le`: a matrix with nontrivial kernel, `n` columns and entries
  at most `L`, where `1 ≤ L`, has a kernel vector with entries at most `(n - 1)! * L ^ (n - 1)`.
* `Matrix.abs_det_le`, `Matrix.abs_adjugate_le`: `|det A| ≤ n! * L ^ n`, and the cofactors are at
  most `(n - 1)! * L ^ (n - 1)`.
* `Matrix.abs_le_of_abs_mulVec_le`: if an integer matrix has trivial kernel and `|A c| ≤ E`
  in every row, then `|c j| ≤ n! * L ^ (n - 1) * E`.
* `Matrix.sum_abs_inv_le`, `Matrix.abs_inv_mulVec_le`: the absolute row sums of the inverse of a
  nonsingular integer matrix are at most `n! * L ^ (n - 1)`.
* `Matrix.exists_intCast_eq_mul_inv_mulVec`: `U⁻¹ y` has the denominator `(n! * L ^ n)!`, the same
  for all nonsingular `U` with entries at most `L`.
-/

@[expose] public section

open Finset
open scoped Nat

namespace Matrix

variable {m n R : Type*} [Fintype n]

section Minors

variable [CommRing R]

/-- Bordering a minor: if all minors of size `r + 1` of `A` vanish, then the signed minors of size
`r` on the rows `f` and on the columns `c`, `g` without one of them form a kernel vector of `A`. -/
private theorem mulVec_sum_single_eq_zero [DecidableEq n] {A : Matrix m n R} {r : ℕ}
    (hA : ∀ (f : Fin (r + 1) → m) (g : Fin (r + 1) → n), (A.submatrix f g).det = 0)
    (f : Fin r → m) (g : Fin (r + 1) → n) :
    A *ᵥ (∑ i, Pi.single (g i) ((-1) ^ (i : ℕ) * (A.submatrix f (g ∘ i.succAbove)).det)) = 0 := by
  ext k
  rw [mulVec_sum, Finset.sum_apply, Pi.zero_apply, ← hA (Fin.cons k f) g, det_succ_row_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_single, Pi.smul_apply, op_smul_eq_mul, col_apply]
  simp only [submatrix_apply, Fin.cons_zero, submatrix_submatrix]
  have : Fin.cons k f ∘ Fin.succ = f := rfl
  rw [this]
  ring

/-- Either a matrix has a nonsingular square minor on all its columns, or it has a nonzero kernel
vector whose entries are zero or minors, up to sign, of a common size less than the number of
columns. -/
private theorem exists_submatrix_det_ne_zero_or [Nontrivial R] [DecidableEq n]
    (A : Matrix m n R) :
    (∃ f : n → m, (A.submatrix f id).det ≠ 0) ∨
      ∃ r < Fintype.card n, ∃ v : n → R, v ≠ 0 ∧ A *ᵥ v = 0 ∧ ∀ j, v j = 0 ∨
        ∃ (i : ℕ) (f : Fin r → m) (g : Fin r → n), v j = (-1) ^ i * (A.submatrix f g).det := by
  classical
  let P : ℕ → Prop := fun r => ∀ (f : Fin r → m) (g : Fin r → n), (A.submatrix f g).det = 0
  have hinj : ∀ {r : ℕ} {f : Fin r → m} {g : Fin r → n}, (A.submatrix f g).det ≠ 0 →
      Function.Injective g := fun {r f g} h i j hij => by
    by_contra hne
    exact h (det_zero_of_column_eq hne fun k => by simp only [submatrix_apply, hij])
  have hP : ∃ r, P r := ⟨Fintype.card n + 1, fun f g => by
    by_contra h
    simpa using Fintype.card_le_of_injective g (hinj h)⟩
  obtain ⟨r, hr⟩ : ∃ r, Nat.find hP = r + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    have h := Nat.find_spec hP
    rw [h0] at h
    simpa using h Fin.elim0 Fin.elim0
  have hvanish : P (r + 1) := hr ▸ Nat.find_spec hP
  obtain ⟨f, g, hfg⟩ : ∃ (f : Fin r → m) (g : Fin r → n), (A.submatrix f g).det ≠ 0 := by
    have h := Nat.find_min hP (m := r) (by lia)
    simpa only [P, not_forall] using h
  have hg := hinj hfg
  by_cases hsurj : Function.Surjective g
  · -- the minor uses all columns
    let e : Fin r ≃ n := Equiv.ofBijective g ⟨hg, hsurj⟩
    refine Or.inl ⟨f ∘ e.symm, ?_⟩
    have h : A.submatrix (f ∘ e.symm) id = (A.submatrix f g).submatrix e.symm e.symm := by
      ext i j
      simp only [submatrix_apply, Function.comp_apply, id_eq]
      exact congrArg _ (e.apply_symm_apply j).symm
    rwa [h, det_submatrix_equiv_self]
  · obtain ⟨c, hc⟩ := not_forall.1 hsurj
    have hc' : c ∉ Set.range g := hc
    have hcg : Function.Injective (Fin.cons c g : Fin (r + 1) → n) :=
      Fin.cons_injective_iff.2 ⟨hc', hg⟩
    set g' : Fin (r + 1) → n := Fin.cons c g with hg'
    set w : Fin (r + 1) → R :=
      fun i => (-1) ^ (i : ℕ) * (A.submatrix f (g' ∘ i.succAbove)).det with hw
    have hv : ∀ i, (∑ i, Pi.single (g' i) (w i) : n → R) (g' i) = w i := fun i => by
      rw [Finset.sum_apply, Finset.sum_eq_single i (fun j _ hj => Pi.single_eq_of_ne
        (fun h => hj (hcg h).symm) _) (by simp), Pi.single_eq_same]
    refine Or.inr ⟨r, by simpa using Fintype.card_le_of_injective g' hcg,
      ∑ i, Pi.single (g' i) (w i), fun h0 => hfg ?_, mulVec_sum_single_eq_zero hvanish f g',
      fun j => ?_⟩
    · have h := hv 0
      rw [h0, Pi.zero_apply, hw] at h
      have hgs : g' ∘ Fin.succ = g := funext fun i => Fin.cons_succ (α := fun _ => n) c g i
      simpa [hgs] using h.symm
    · by_cases hj : j ∈ Set.range g'
      · obtain ⟨i, rfl⟩ := hj
        exact Or.inr ⟨i, f, g' ∘ i.succAbove, hv i⟩
      · refine Or.inl ?_
        rw [Finset.sum_apply]
        exact sum_eq_zero fun i _ => Pi.single_eq_of_ne (fun h => hj ⟨i, h.symm⟩) _

/-- A matrix with trivial kernel has a nonsingular square minor on all its columns. -/
theorem exists_submatrix_det_ne_zero [Nontrivial R] [DecidableEq n] {A : Matrix m n R}
    (hA : ∀ v, A *ᵥ v = 0 → v = 0) : ∃ f : n → m, (A.submatrix f id).det ≠ 0 :=
  (exists_submatrix_det_ne_zero_or A).resolve_right fun ⟨_, _, v, hv, h, _⟩ => hv (hA v h)

end Minors

section Ordered

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The determinant of a matrix with entries at most `L` is at most `n! * L ^ n`: `Matrix.det_le`
for the usual absolute value. -/
theorem abs_det_le [DecidableEq n] {A : Matrix n n R} {L : R} (hA : ∀ i j, |A i j| ≤ L) :
    |A.det| ≤ (Fintype.card n)! * L ^ Fintype.card n := by
  simpa only [AbsoluteValue.abs_apply, nsmul_eq_mul] using
    det_le (abv := AbsoluteValue.abs) (A := A) (x := L) hA

/-- The cofactors of a matrix with entries at most `L` are at most `(n - 1)! * L ^ (n - 1)`. -/
theorem abs_adjugate_le [DecidableEq n] {A : Matrix n n R} {L : R} (hA : ∀ i j, |A i j| ≤ L)
    (i j : n) : |A.adjugate i j| ≤ (Fintype.card n - 1)! * L ^ (Fintype.card n - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card n = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨i⟩).ne'
  let e : Fin (k + 1) ≃ n := (Fintype.equivFinOfCardEq hk).symm
  have h : A.adjugate i j = (A.submatrix e e).adjugate (e.symm i) (e.symm j) := by
    rw [adjugate_submatrix_equiv_self, submatrix_apply, e.apply_symm_apply, e.apply_symm_apply]
  rw [h, adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    hk, Nat.add_sub_cancel]
  simpa using abs_det_le (A := (A.submatrix e e).submatrix (e.symm j).succAbove
    (e.symm i).succAbove) fun _ _ => hA _ _

/-- **Small kernel vectors.** A matrix with `n` columns and entries at most `L`, where `1 ≤ L`,
that has a nonzero kernel vector has one with entries at most `(n - 1)! * L ^ (n - 1)`. -/
theorem exists_mulVec_eq_zero_abs_le {A : Matrix m n R} {L : R} (hL : 1 ≤ L)
    (hA : ∀ i j, |A i j| ≤ L) (h : ∃ v ≠ 0, A *ᵥ v = 0) :
    ∃ v ≠ 0, A *ᵥ v = 0 ∧ ∀ j, |v j| ≤ (Fintype.card n - 1)! * L ^ (Fintype.card n - 1) := by
  classical
  obtain ⟨f, hf⟩ | ⟨r, hr, v, hv, hAv, hmin⟩ := exists_submatrix_det_ne_zero_or A
  · obtain ⟨v, hv, hAv⟩ := h
    exact absurd (exists_mulVec_eq_zero_iff.1 ⟨v, hv, funext fun i => congrFun hAv (f i)⟩) hf
  · refine ⟨v, hv, hAv, fun j => ?_⟩
    have hL0 : 0 ≤ L := zero_le_one.trans hL
    obtain h0 | ⟨i, f, g, hj⟩ := hmin j
    · rw [h0, abs_zero]
      positivity
    · rw [hj, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      refine (abs_det_le fun i j => hA (f i) (g j)).trans ?_
      rw [Fintype.card_fin]
      have hr' : r ≤ Fintype.card n - 1 := Nat.le_sub_one_of_lt hr
      gcongr

end Ordered

section Integer

/-- The cofactors of an integer matrix, read in a commutative ring. -/
theorem adjugate_map_intCast_apply [CommRing R] [DecidableEq n] (U : Matrix n n ℤ) (i j : n) :
    (U.map (Int.cast : ℤ → R)).adjugate i j = U.adjugate i j := by
  rw [← Int.coe_castRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
  rfl

variable {K : Type*} [Field K]

/-- The entries of the inverse of an integer matrix are the cofactors divided by the
determinant. -/
theorem inv_map_intCast_apply [DecidableEq n] (U : Matrix n n ℤ) (i j : n) :
    (U.map (Int.cast : ℤ → K))⁻¹ i j = (U.adjugate i j : K) / (U.det : K) := by
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', adjugate_map_intCast_apply,
    Int.cast_det, div_eq_inv_mul]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **Stability of a linear system with integer matrix.** Let `A` be an integer matrix with
trivial kernel, `n` columns and entries at most `L`. If `|A c| ≤ E` in every row, then
`|c j| ≤ n! * L ^ (n - 1) * E`. The number of rows does not matter. -/
theorem abs_le_of_abs_mulVec_le {A : Matrix m n ℤ} {L : ℕ} (hL : ∀ i j, |A i j| ≤ L)
    (hA : ∀ v, A *ᵥ v = 0 → v = 0) {c : n → K} {E : K}
    (hc : ∀ i, |(A.map (Int.cast : ℤ → K) *ᵥ c) i| ≤ E) (j : n) :
    |c j| ≤ (Fintype.card n)! * (L : K) ^ (Fintype.card n - 1) * E := by
  classical
  obtain ⟨f, hf⟩ := exists_submatrix_det_ne_zero hA
  set B : Matrix n n ℤ := A.submatrix f id with hB
  have hcard : Fintype.card n * (Fintype.card n - 1)! = (Fintype.card n)! :=
    Nat.mul_factorial_pred (Fintype.card_pos_iff.2 ⟨j⟩).ne'
  have hadj : ∀ i, |(B.adjugate j i : K)| ≤
      (Fintype.card n - 1)! * (L : K) ^ (Fintype.card n - 1) := fun i => by
    exact_mod_cast abs_adjugate_le (A := B) (fun i j => hL (f i) j) j i
  -- Cramer's rule: `det B * c j` is a combination of the entries of `B c` with the cofactors
  have hcramer : (B.det : K) * c j =
      ∑ i, (B.adjugate j i : K) * (A.map (Int.cast : ℤ → K) *ᵥ c) (f i) := by
    have h1 := congrArg (· *ᵥ c) (adjugate_mul (B.map (Int.cast : ℤ → K)))
    simp only [← mulVec_mulVec, smul_mulVec, one_mulVec, ← Int.cast_det] at h1
    refine (congrFun h1 j).symm.trans (sum_congr rfl fun i _ => ?_)
    exact congrArg (· * (B.map (Int.cast : ℤ → K) *ᵥ c) i) (adjugate_map_intCast_apply B j i)
  have hdet : (1 : K) ≤ |(B.det : K)| := by exact_mod_cast Int.one_le_abs hf
  calc |c j| ≤ |(B.det : K)| * |c j| := le_mul_of_one_le_left (abs_nonneg _) hdet
    _ = |∑ i, (B.adjugate j i : K) * (A.map (Int.cast : ℤ → K) *ᵥ c) (f i)| := by
        rw [← abs_mul, hcramer]
    _ ≤ ∑ i, |(B.adjugate j i : K)| * |(A.map (Int.cast : ℤ → K) *ᵥ c) (f i)| :=
        (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)
    _ ≤ ∑ _i : n, (Fintype.card n - 1)! * (L : K) ^ (Fintype.card n - 1) * E := by
        gcongr with i
        · exact hadj i
        · exact hc (f i)
    _ = (Fintype.card n)! * (L : K) ^ (Fintype.card n - 1) * E := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← hcard, Nat.cast_mul]
        ring

variable [DecidableEq n]

/-- **The inverse of an integer matrix.** The absolute row sums of the inverse of a nonsingular
integer matrix of size `n` with entries at most `L` are at most `n! * L ^ (n - 1)`. -/
theorem sum_abs_inv_le {U : Matrix n n ℤ} {L : ℕ} (hL : ∀ i j, |U i j| ≤ L) (hU : U.det ≠ 0)
    (i : n) : ∑ j, |(U.map (Int.cast : ℤ → K))⁻¹ i j| ≤
      (Fintype.card n)! * (L : K) ^ (Fintype.card n - 1) := by
  have hdet : (1 : K) ≤ |(U.det : K)| := by exact_mod_cast Int.one_le_abs hU
  have hentry : ∀ j, |(U.map (Int.cast : ℤ → K))⁻¹ i j| ≤
      (Fintype.card n - 1)! * (L : K) ^ (Fintype.card n - 1) := fun j => by
    rw [inv_map_intCast_apply, abs_div]
    refine (div_le_self (abs_nonneg _) hdet).trans ?_
    exact_mod_cast abs_adjugate_le hL i j
  refine (sum_le_sum fun j _ => hentry j).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul,
    Nat.mul_factorial_pred (Fintype.card_pos_iff.2 ⟨i⟩).ne']

/-- The solution of `U x = y` for a nonsingular integer matrix `U` of size `n` with entries at
most `L` is at most `n! * L ^ (n - 1) * B`, where `B` bounds the entries of `y`. -/
theorem abs_inv_mulVec_le {U : Matrix n n ℤ} {L : ℕ} (hL : ∀ i j, |U i j| ≤ L) (hU : U.det ≠ 0)
    {y : n → K} {B : K} (hy : ∀ j, |y j| ≤ B) (i : n) :
    |((U.map (Int.cast : ℤ → K))⁻¹ *ᵥ y) i| ≤
      (Fintype.card n)! * (L : K) ^ (Fintype.card n - 1) * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hy i)
  calc |((U.map (Int.cast : ℤ → K))⁻¹ *ᵥ y) i|
      ≤ ∑ j, |(U.map (Int.cast : ℤ → K))⁻¹ i j| * |y j| :=
        (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)
    _ ≤ ∑ j, |(U.map (Int.cast : ℤ → K))⁻¹ i j| * B := by
        gcongr with j
        exact hy j
    _ ≤ (Fintype.card n)! * (L : K) ^ (Fintype.card n - 1) * B := by
        rw [← sum_mul]
        gcongr
        exact sum_abs_inv_le hL hU i

/-- A multiple `D` of the determinant is a denominator of the solutions of `U x = y` with integral
right-hand sides. -/
theorem exists_intCast_eq_mul_inv_mulVec_of_dvd {U : Matrix n n ℤ} (hU : U.det ≠ 0) {D : ℤ}
    (hD : U.det ∣ D) (y : n → ℤ) (i : n) :
    ∃ a : ℤ, (a : K) = D * ((U.map (Int.cast : ℤ → K))⁻¹ *ᵥ fun j => (y j : K)) i := by
  obtain ⟨q, rfl⟩ := hD
  have hdet : (U.det : K) ≠ 0 := Int.cast_ne_zero.2 hU
  refine ⟨q * (U.adjugate *ᵥ y) i, ?_⟩
  simp only [mulVec, dotProduct, inv_map_intCast_apply, Int.cast_mul, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  field_simp

/-- **A common denominator.** For all nonsingular integer matrices `U` of size `n` with entries at
most `L`, and all integral `y`, the vector `(n! * L ^ n)! • U⁻¹ y` is integral. -/
theorem exists_intCast_eq_mul_inv_mulVec {U : Matrix n n ℤ} {L : ℕ} (hL : ∀ i j, |U i j| ≤ L)
    (hU : U.det ≠ 0) (y : n → ℤ) (i : n) :
    ∃ a : ℤ, (a : K) = (((Fintype.card n)! * L ^ Fintype.card n)! : ℕ) *
      ((U.map (Int.cast : ℤ → K))⁻¹ *ᵥ fun j => (y j : K)) i := by
  have hle : U.det.natAbs ≤ (Fintype.card n)! * L ^ Fintype.card n := by
    exact_mod_cast (Int.natCast_natAbs U.det).trans_le (abs_det_le hL)
  have hdvd : U.det ∣ (((Fintype.card n)! * L ^ Fintype.card n)! : ℕ) :=
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 hU) hle))
  simpa only [Int.cast_natCast] using exists_intCast_eq_mul_inv_mulVec_of_dvd (K := K) hU hdvd y i

end Integer

end Matrix
