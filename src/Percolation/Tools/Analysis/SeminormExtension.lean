/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Extension of a seminorm from the integer lattice to the real space

Outline: `GUIDE.md` §1.13.

A subadditive function on `ℤ^ι` that is homogeneous for integer multiples is a seminorm over the
normed ring `ℤ`, that is, a term of `Seminorm ℤ (ι → ℤ)`. For finite `ι` it is the restriction of a
unique seminorm on `ℝ^ι`.

* `Seminorm.ofInt p`: the seminorm on `ι → ℝ` that extends `p : Seminorm ℤ (ι → ℤ)`
  (`Seminorm.ofInt_intCast`).
* `Seminorm.le_of_intCast_le`, `Seminorm.ext_intCast`: seminorms on `ι → ℝ` are compared at integer
  points; in particular the extension is unique.
* `Seminorm.le_sum_abs_mul`: the bound `p y ≤ ∑ i, |y i| * p eᵢ`.
* `Seminorm.exists_dual_le_and_apply_eq`, `Seminorm.exists_dotProduct_le_and_eq`: a **supporting
  functional** at a point, from the Hahn–Banach theorem: a linear functional that is at most `p` and
  equal to `p` at the given point.
-/

@[expose] public section

open Finset

/-- If `n * a ≤ n * b + c` for all natural numbers `n`, then `a ≤ b`. -/
theorem le_of_forall_natCast_mul_le_add {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra! hab
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  rw [div_lt_iff₀ (sub_pos.2 hab)] at hn
  linarith [h n]

namespace Seminorm

variable {ι : Type*}

/-! ### Comparison at integer points -/

/-- The triangle inequality for finite sums. -/
private theorem apply_sum_le {R E : Type*} [SeminormedRing R] [AddCommGroup E] [Module R E]
    (p : Seminorm R E) (s : Finset ι) (f : ι → E) : p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) :=
  le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) s f

/-- A seminorm on `ℝ^ι` is at most the weighted `ℓ¹` norm with its values at the unit vectors as
weights. -/
theorem le_sum_abs_mul [Fintype ι] [DecidableEq ι] (p : Seminorm ℝ (ι → ℝ)) (y : ι → ℝ) :
    p y ≤ ∑ i, |y i| * p (Pi.single i 1) := by
  have h := p.apply_sum_le univ fun i => y i • Pi.single i (1 : ℝ)
  rw [← pi_eq_sum_univ' y] at h
  simpa only [map_smul_eq_mul, Real.norm_eq_abs] using h

/-- An inequality between two seminorms on `ℝ^ι` holds everywhere when it holds at the integer
points. -/
theorem le_of_intCast_le [Finite ι] {p q : Seminorm ℝ (ι → ℝ)}
    (h : ∀ x : ι → ℤ, p (fun i => x i) ≤ q fun i => x i) : p ≤ q := fun y => by
  classical
  cases nonempty_fintype ι
  have key : ∀ (r : Seminorm ℝ (ι → ℝ)) (n : ℕ),
      |n * r y - r fun i => (⌊n * y i⌋ : ℝ)| ≤ ∑ i, r (Pi.single i 1) := fun r n => by
    have h1 : n * r y = r ((n : ℝ) • y) := by rw [map_smul_eq_mul, Real.norm_natCast]
    rw [h1, ← Real.norm_eq_abs]
    refine ((norm_sub_map_le_sub r _ _).trans (r.le_sum_abs_mul _)).trans
      (sum_le_sum fun i _ => mul_le_of_le_one_left (apply_nonneg r _) ?_)
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.self_sub_floor, Int.abs_fract] using
      (Int.fract_lt_one _).le
  refine le_of_forall_natCast_mul_le_add
    (c := ∑ i, p (Pi.single i 1) + ∑ i, q (Pi.single i 1)) fun n => ?_
  have hp := (abs_le.1 (key p n)).2
  have hq := (abs_le.1 (key q n)).1
  have := h fun i => ⌊n * y i⌋
  linarith

/-- Two seminorms on `ℝ^ι` that agree at the integer points are equal. -/
theorem ext_intCast [Finite ι] {p q : Seminorm ℝ (ι → ℝ)}
    (h : ∀ x : ι → ℤ, p (fun i => x i) = q fun i => x i) : p = q :=
  le_antisymm (le_of_intCast_le fun x => (h x).le) (le_of_intCast_le fun x => (h x).ge)

/-! ### The extension -/

section OfInt

/-- The value of a seminorm on `ℤ^ι` at a natural multiple. -/
private theorem map_nsmul_int (p : Seminorm ℤ (ι → ℤ)) (n : ℕ) (x : ι → ℤ) :
    p (n • x) = n * p x := by
  rw [← natCast_zsmul, map_smul_eq_mul, Int.norm_natCast]

variable [Fintype ι] (p : Seminorm ℤ (ι → ℤ))

open scoped Classical in
/-- The weighted `ℓ¹` norm with the values of `p` at the unit vectors as weights. -/
private noncomputable def weightedSum (y : ι → ℝ) : ℝ := ∑ i, |y i| * p (Pi.single i 1)

private theorem weightedSum_nonneg (y : ι → ℝ) : 0 ≤ weightedSum p y :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (apply_nonneg p _)

private theorem weightedSum_add_le (y z : ι → ℝ) :
    weightedSum p (y + z) ≤ weightedSum p y + weightedSum p z := by
  simp only [weightedSum, ← sum_add_distrib, ← add_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (abs_add_le _ _) (apply_nonneg p _)

private theorem weightedSum_smul {r : ℝ} (hr : 0 ≤ r) (y : ι → ℝ) :
    weightedSum p (r • y) = r * weightedSum p y := by
  simp only [weightedSum, mul_sum, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr, mul_assoc]

private theorem weightedSum_neg (y : ι → ℝ) : weightedSum p (-y) = weightedSum p y := by
  simp only [weightedSum, Pi.neg_apply, abs_neg]

private theorem apply_le_weightedSum (x : ι → ℤ) : p x ≤ weightedSum p fun i => x i := by
  classical
  have h := p.apply_sum_le univ fun i => x i • Pi.single i (1 : ℤ)
  rw [← pi_eq_sum_univ' x] at h
  simp only [map_smul_eq_mul, Int.norm_eq_abs] at h
  exact h.trans_eq (sum_congr rfl fun i _ => by congr!)

/-- The values whose infimum is the extension of `p` at `y`: `y` is compared with the rational point
`a.2 / a.1`. -/
private noncomputable def approx (y : ι → ℝ) (a : ℕ+ × (ι → ℤ)) : ℝ :=
  (p a.2 + weightedSum p fun i => a.1 * y i - a.2 i) / a.1

private theorem approx_nonneg (y : ι → ℝ) (a : ℕ+ × (ι → ℤ)) : 0 ≤ approx p y a :=
  div_nonneg (add_nonneg (apply_nonneg p _) (weightedSum_nonneg p _)) (Nat.cast_nonneg _)

/-- The extension of `p`, as a function. -/
private noncomputable def extension (y : ι → ℝ) : ℝ := ⨅ a, approx p y a

private theorem extension_nonneg (y : ι → ℝ) : 0 ≤ extension p y :=
  Real.iInf_nonneg (approx_nonneg p y)

private theorem extension_le (y : ι → ℝ) (a : ℕ+ × (ι → ℤ)) : extension p y ≤ approx p y a :=
  ciInf_le ⟨0, Set.forall_mem_range.2 (approx_nonneg p y)⟩ a

private theorem extension_le_weightedSum (y : ι → ℝ) : extension p y ≤ weightedSum p y := by
  simpa [approx] using extension_le p y (1, 0)

private theorem extension_zero : extension p 0 = 0 :=
  le_antisymm ((extension_le_weightedSum p 0).trans_eq (by simp [weightedSum]))
    (extension_nonneg p 0)

private theorem extension_intCast (x : ι → ℤ) : extension p (fun i => x i) = p x := by
  refine le_antisymm (by simpa [approx, weightedSum] using extension_le p (fun i => x i) (1, x))
    (le_ciInf fun ⟨n, z⟩ => (le_div_iff₀ (Nat.cast_pos.2 n.pos)).2 ?_)
  calc p x * n = p ((n : ℕ) • x) := by rw [map_nsmul_int, mul_comm]
    _ = p (z + ((n : ℕ) • x - z)) := by rw [add_sub_cancel]
    _ ≤ p z + p ((n : ℕ) • x - z) := map_add_le_add p _ _
    _ ≤ _ := by
        refine add_le_add_right ((apply_le_weightedSum p _).trans_eq ?_) _
        simp

private theorem extension_add_le (y z : ι → ℝ) :
    extension p (y + z) ≤ extension p y + extension p z := by
  refine le_ciInf_add_ciInf fun ⟨n, u⟩ ⟨m, v⟩ =>
    (extension_le p _ (n * m, (m : ℕ) • u + (n : ℕ) • v)).trans ?_
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 n.pos
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 m.pos
  have h1 : p ((m : ℕ) • u + (n : ℕ) • v) ≤ m * p u + n * p v := by
    simpa only [map_nsmul_int] using map_add_le_add p ((m : ℕ) • u) ((n : ℕ) • v)
  have h2 := weightedSum_add_le p ((m : ℝ) • fun i => n * y i - u i)
    ((n : ℝ) • fun i => m * z i - v i)
  rw [weightedSum_smul p hm.le, weightedSum_smul p hn.le] at h2
  have h3 : (fun i => ((n * m : ℕ+) : ℝ) * (y + z) i - (((m : ℕ) • u + (n : ℕ) • v) i : ℤ)) =
      ((m : ℝ) • fun i => n * y i - u i) + (n : ℝ) • fun i => m * z i - v i := by
    ext i
    simp
    ring
  simp only [approx]
  rw [h3, div_add_div _ _ hn.ne' hm.ne', PNat.mul_coe, Nat.cast_mul]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private theorem natCast_mul_extension_le (n : ℕ) (y : ι → ℝ) :
    n * extension p y ≤ extension p ((n : ℝ) • y) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.cast_zero, zero_mul]
    exact extension_nonneg p _
  lift n to ℕ+ using hn
  refine le_ciInf fun ⟨m, z⟩ => ?_
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 m.pos
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 n.pos
  refine (mul_le_mul_of_nonneg_left (extension_le p y (m * n, z)) hn.le).trans_eq ?_
  simp only [approx, PNat.mul_coe, Nat.cast_mul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  field_simp

private theorem extension_natCast_smul_le (n : ℕ) (y : ι → ℝ) :
    extension p ((n : ℝ) • y) ≤ n * extension p y := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_smul, zero_mul, extension_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, add_one_mul]
    exact (extension_add_le p _ _).trans (add_le_add_left ih _)

private theorem extension_neg (y : ι → ℝ) : extension p (-y) = extension p y := by
  refine (Equiv.iInf_congr ((Equiv.refl ℕ+).prodCongr (Equiv.neg _)) fun ⟨n, z⟩ => ?_)
  have : (fun i => (n : ℝ) * (-y) i - z i) = -fun i => (n : ℝ) * y i - (-z) i := by
    ext i
    simp only [Pi.neg_apply, Int.cast_neg]
    ring
  simp only [approx, this, weightedSum_neg]
  simp

private theorem extension_smul_le (r : ℝ) (y : ι → ℝ) :
    extension p (r • y) ≤ ‖r‖ * extension p y := by
  wlog hr : 0 ≤ r generalizing r
  · simpa [neg_smul, extension_neg] using this (-r) (by linarith)
  rw [Real.norm_of_nonneg hr]
  refine le_of_forall_natCast_mul_le_add (c := weightedSum p y) fun n => ?_
  have hnr : 0 ≤ n * r := by positivity
  have h1 : (n : ℝ) • r • y = (⌊n * r⌋₊ : ℝ) • y + (n * r - ⌊n * r⌋₊) • y := by
    rw [← add_smul, add_sub_cancel, mul_smul]
  have h2 : 0 ≤ n * r - ⌊n * r⌋₊ := sub_nonneg.2 (Nat.floor_le hnr)
  have h3 : n * r - ⌊n * r⌋₊ ≤ 1 := by linarith [Nat.lt_floor_add_one (n * r)]
  calc n * extension p (r • y) ≤ extension p ((n : ℝ) • r • y) := natCast_mul_extension_le p n _
    _ ≤ ⌊n * r⌋₊ * extension p y + (n * r - ⌊n * r⌋₊) * weightedSum p y := by
        rw [h1, ← weightedSum_smul p h2]
        exact (extension_add_le p _ _).trans
          (add_le_add (extension_natCast_smul_le p _ y) (extension_le_weightedSum p _))
    _ ≤ n * (r * extension p y) + weightedSum p y := by
        rw [← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right (Nat.floor_le hnr) (extension_nonneg p y))
          (mul_le_of_le_one_left (weightedSum_nonneg p y) h3)

/-- The seminorm on `ℝ^ι` that extends a seminorm `p` on `ℤ^ι`, that is, a subadditive function on
`ℤ^ι` that is homogeneous for integer multiples. -/
@[no_expose]
noncomputable def ofInt : Seminorm ℝ (ι → ℝ) :=
  .ofSMulLE (extension p) (extension_zero p) (extension_add_le p)
    (extension_smul_le p)

/-- The seminorm `Seminorm.ofInt p` extends `p`. -/
@[simp]
theorem ofInt_intCast (x : ι → ℤ) : ofInt p (fun i => (x i : ℝ)) = p x :=
  extension_intCast p x

/-- The extension is unique. -/
theorem eq_ofInt {q : Seminorm ℝ (ι → ℝ)} (h : ∀ x : ι → ℤ, q (fun i => x i) = p x) : q = ofInt p :=
  ext_intCast fun x => (h x).trans (ofInt_intCast p x).symm

end OfInt

/-! ### Supporting functionals -/

/-- **Supporting functional** of a seminorm at a point: a linear functional that is at most the
seminorm and equal to it at the given point. -/
theorem exists_dual_le_and_apply_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E)
    (x : E) : ∃ f : Module.Dual ℝ E, (∀ y, |f y| ≤ p y) ∧ f x = p x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, fun y => by simp, by simp⟩
  let g : Module.Dual ℝ (Submodule.span ℝ {x}) :=
    p x • (LinearEquiv.toSpanNonzeroSingleton ℝ E x hx).symm.toLinearMap
  have hg : ∀ (r : ℝ) (h : r • x ∈ Submodule.span ℝ {x}), g ⟨r • x, h⟩ = p x * r := fun r h => by
    have : (LinearEquiv.toSpanNonzeroSingleton ℝ E x hx).symm ⟨r • x, h⟩ = r := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp [g, this]
  obtain ⟨f, hf, hfp⟩ := g.exists_extension_of_le_seminorm_real (Submodule.span ℝ {x}) (p := p) (by
    rintro ⟨y, hy⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [hg, map_smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_abs_self r) (apply_nonneg p x))
  refine ⟨f, hfp, ?_⟩
  simpa using (hf ⟨x, Submodule.mem_span_singleton_self x⟩).trans
    ((congrArg g (Subtype.ext (one_smul ℝ x).symm)).trans (hg 1 (by simp)))

/-- **Supporting functional** of a seminorm on `ℝ^ι` at a point, as a scalar product. -/
theorem exists_dotProduct_le_and_eq [Fintype ι] (p : Seminorm ℝ (ι → ℝ)) (x : ι → ℝ) :
    ∃ t : ι → ℝ, (∀ y, |t ⬝ᵥ y| ≤ p y) ∧ t ⬝ᵥ x = p x := by
  classical
  obtain ⟨f, hf, hx⟩ := p.exists_dual_le_and_apply_eq x
  have h : ∀ y, (fun i => f (Pi.single i 1)) ⬝ᵥ y = f y := fun y => by
    rw [f.pi_apply_eq_sum_univ y]
    simp only [dotProduct, smul_eq_mul, mul_comm]
    exact sum_congr rfl fun i _ => by congr! with j; simp [Pi.single_apply, eq_comm]
  exact ⟨fun i => f (Pi.single i 1), fun y => (h y).symm ▸ hf y, (h x).trans hx⟩

end Seminorm
