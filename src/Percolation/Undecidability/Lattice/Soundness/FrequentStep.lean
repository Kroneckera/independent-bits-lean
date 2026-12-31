/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Algebra.ProductEstimates
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mrdp.NumberTheory.Dioph.PolyMvPolynomial
public import Percolation.Lattice.Norms
public import Percolation.Tools.Interpolation.CoefficientBound
public import Percolation.Tools.Interpolation.IntegerMatrix

/-!
# Quotients of nearly polynomial functions and their frequent increments

Outline: `GUIDE.md` §10.13.

Let `N` and `D > 0` be two functions on `ℤ^d` that agree, up to an error `η`, with polynomials of
degree at most `m` on the box of radius `ρ` (`Lattice.NearQuotient`). The quotient `N / D` has a
strong rigidity.

* `NearQuotient.abs_step_sub_le`: if the increments of `N / D` for one step `u` are close to a
  number `a` at more than `2 m (2 ρ₀ + 1) ^ (d - 1)` sites of a box of radius `ρ₀ ≤ ρ`, then they
  are close to `a` at all sites of the box of radius `ρ`.
* `abs_walk_sub_le`: if the increments of a function `r` for the columns of an integer matrix `U`
  are close to `a_j`, then `r (U z)` is close to `r 0 + ∑ j, a_j z_j`.
* `abs_inv_mulVec_sub_le`: an approximate solution of a linear system `A v = b` is close to `A⁻¹ b`.
* `det_ne_zero_of_abs_walk_sub_le`: if this holds for `d` functions `r_i` with an invertible matrix
  of the slopes `A i j`, then `U` is invertible, too.
* `NearQuotient.abs_eval_sub_le`: in this case the affine approximation of `N / D` extends from the
  points `U z` of a grid to all points of `ℝ^d`, in the form `P ≈ (r 0 + a ⬝ U⁻¹ y) Q` for the two
  polynomials.
-/

@[expose] public section

open Finset MvPolynomial
open scoped Nat

namespace Percolation.Lattice

variable {d : ℕ}

/-- The functions `N` and `D > 0` on `ℤ^d` agree up to `η` with the polynomials `P` and `Q` of
degree at most `m` on the box of radius `ρ`, where `|N|`, `D` and `1 / D` are at most `W`. -/
structure NearQuotient (N D : Site d → ℝ) (P Q : MvPolynomial (Fin d) ℝ) (m ρ : ℕ) (W η : ℝ) :
    Prop where
  /-- The degree of the polynomial of the numerator. -/
  totalDegree_num_le : P.totalDegree ≤ m
  /-- The degree of the polynomial of the denominator. -/
  totalDegree_den_le : Q.totalDegree ≤ m
  /-- The denominator is positive. -/
  den_pos : ∀ y, supNorm y ≤ ρ → 0 < D y
  /-- The numerator is at most `W`. -/
  abs_num_le : ∀ y, supNorm y ≤ ρ → |N y| ≤ W
  /-- The denominator is at most `W`. -/
  den_le : ∀ y, supNorm y ≤ ρ → D y ≤ W
  /-- The denominator is at least `1 / W`. -/
  inv_den_le : ∀ y, supNorm y ≤ ρ → (D y)⁻¹ ≤ W
  /-- The polynomial of the numerator is close to it. -/
  abs_num_sub_le : ∀ y, supNorm y ≤ ρ → |N y - eval (fun i => (y i : ℝ)) P| ≤ η
  /-- The polynomial of the denominator is close to it. -/
  abs_den_sub_le : ∀ y, supNorm y ≤ ρ → |D y - eval (fun i => (y i : ℝ)) Q| ≤ η

/-! ### Cross-multiplication -/

private theorem abs_mul_sub_mul_le {x y x₁ y₁ W η : ℝ} (hW : 1 ≤ W) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hx : |x| ≤ W) (hy : |y| ≤ W) (hx₁ : |x - x₁| ≤ η) (hy₁ : |y - y₁| ≤ η) :
    |x * y - x₁ * y₁| ≤ 3 * W * η := by
  have h1 : |x₁| ≤ 2 * W := by
    have := abs_sub_abs_le_abs_sub x₁ x
    rw [abs_sub_comm] at this
    linarith
  calc |x * y - x₁ * y₁| ≤ |x - x₁| * |y| + |x₁| * |y - y₁| := abs_mul_sub_mul_le_add_mul x y x₁ y₁
    _ ≤ η * W + 2 * W * η := by gcongr
    _ = 3 * W * η := by ring

private theorem abs_cross_sub_cross_le {n n' q q' n₁ n₁' q₁ q₁' a α W η : ℝ} (hW : 1 ≤ W)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hn : |n| ≤ W) (hn' : |n'| ≤ W) (hq : |q| ≤ W) (hq' : |q'| ≤ W)
    (hn₁ : |n - n₁| ≤ η) (hn₁' : |n' - n₁'| ≤ η) (hq₁ : |q - q₁| ≤ η) (hq₁' : |q' - q₁'| ≤ η)
    (ha : |a| ≤ α) :
    |(n' * q - n * q' - a * (q' * q)) - (n₁' * q₁ - n₁ * q₁' - a * (q₁' * q₁))| ≤
      3 * (2 + α) * W * η := by
  have h1 := abs_mul_sub_mul_le hW hη hη1 hn' hq hn₁' hq₁
  have h2 := abs_mul_sub_mul_le hW hη hη1 hn hq' hn₁ hq₁'
  have h3 : |a * (q' * q - q₁' * q₁)| ≤ α * (3 * W * η) := by
    rw [abs_mul]
    exact mul_le_mul ha (abs_mul_sub_mul_le hW hη hη1 hq' hq hq₁' hq₁) (abs_nonneg _)
      ((abs_nonneg _).trans ha)
  calc _ = |(n' * q - n₁' * q₁) - (n * q' - n₁ * q₁') - a * (q' * q - q₁' * q₁)| := by ring_nf
    _ ≤ |n' * q - n₁' * q₁| + |n * q' - n₁ * q₁'| + |a * (q' * q - q₁' * q₁)| :=
        (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
    _ ≤ 3 * W * η + 3 * W * η + α * (3 * W * η) := by gcongr
    _ = _ := by ring

/-! ### One step -/

/-- The polynomial `P (y + u)` in `y`. -/
private noncomputable def translate (u : Site d) (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ :=
  aeval (fun i => X i + C (u i : ℝ)) P

private theorem eval_translate (u y : Site d) (P : MvPolynomial (Fin d) ℝ) :
    eval (fun i => (y i : ℝ)) (translate u P) = eval (fun i => ((y + u) i : ℝ)) P := by
  rw [translate, ← aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval, aeval_eq_eval]
  simp

private theorem totalDegree_translate_le (u : Site d) (P : MvPolynomial (Fin d) ℝ) :
    (translate u P).totalDegree ≤ P.totalDegree :=
  totalDegree_aeval_le_of_le_one _ (fun i => totalDegree_add_le_of_le (totalDegree_X i).le
    ((totalDegree_C _).trans_le zero_le_one)) P

/-- The polynomial that corresponds to `Lattice.crossStep`. -/
private noncomputable def crossPoly (u : Site d) (a : ℝ) (P Q : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ :=
  translate u P * Q - P * translate u Q - C a * (translate u Q * Q)

variable {N D : Site d → ℝ} {P Q : MvPolynomial (Fin d) ℝ} {m ρ : ℕ} {W η : ℝ}

private theorem totalDegree_crossPoly_le (hP : P.totalDegree ≤ m) (hQ : Q.totalDegree ≤ m)
    (u : Site d) (a : ℝ) : (crossPoly u a P Q).totalDegree ≤ 2 * m := by
  have hP' := (totalDegree_translate_le u P).trans hP
  have hQ' := (totalDegree_translate_le u Q).trans hQ
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
  · exact totalDegree_mul_le_of_le hP' hQ (two_mul m).ge
  · exact totalDegree_mul_le_of_le hP hQ' (two_mul m).ge
  · exact totalDegree_mul_le_of_le (totalDegree_C a).le
      (totalDegree_mul_le_of_le hQ' hQ (two_mul m).ge) (zero_add _).le

/-- The difference of `a` and the increment of `N / D` for the step `u`, multiplied by the two
denominators. -/
private noncomputable def crossStep (N D : Site d → ℝ) (u : Site d) (a : ℝ) (x : Site d) : ℝ :=
  N (x + u) * D x - N x * D (x + u) - a * (D (x + u) * D x)

private theorem crossStep_eq {u x : Site d} (hx : 0 < D x) (hxu : 0 < D (x + u)) (a : ℝ) :
    crossStep N D u a x = D (x + u) * D x * (N (x + u) / D (x + u) - N x / D x - a) := by
  rw [crossStep]
  field_simp

private theorem NearQuotient.abs_crossStep_sub_le (h : NearQuotient N D P Q m ρ W η) (hW : 1 ≤ W)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) {a α : ℝ} (ha : |a| ≤ α) {u x : Site d} (hx : supNorm x ≤ ρ)
    (hxu : supNorm (x + u) ≤ ρ) :
    |crossStep N D u a x - eval (fun i => (x i : ℝ)) (crossPoly u a P Q)| ≤
      3 * (2 + α) * W * η := by
  have hD : ∀ z, supNorm z ≤ ρ → |D z| ≤ W := fun z hz =>
    (abs_of_pos (h.den_pos z hz)).trans_le (h.den_le z hz)
  simp only [crossStep, crossPoly, map_sub, map_mul, eval_C, eval_translate]
  exact abs_cross_sub_cross_le hW hη hη1 (h.abs_num_le x hx) (h.abs_num_le _ hxu) (hD x hx)
    (hD _ hxu) (h.abs_num_sub_le x hx) (h.abs_num_sub_le _ hxu) (h.abs_den_sub_le x hx)
    (h.abs_den_sub_le _ hxu) ha

/-- The cross-multiplied increment is at most `W²` times the increment. -/
private theorem NearQuotient.abs_crossStep_le (h : NearQuotient N D P Q m ρ W η) (a : ℝ)
    {u x : Site d} (hx : supNorm x ≤ ρ) (hxu : supNorm (x + u) ≤ ρ) :
    |crossStep N D u a x| ≤ W ^ 2 * |N (x + u) / D (x + u) - N x / D x - a| := by
  have hD := h.den_pos x hx
  have hD' := h.den_pos _ hxu
  rw [crossStep_eq hD hD', abs_mul, abs_of_pos (mul_pos hD' hD), sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (h.den_le _ hxu) (h.den_le x hx) hD.le
    (hD'.le.trans (h.den_le _ hxu))) (abs_nonneg _)

/-- The increment is at most `W²` times the cross-multiplied increment. -/
private theorem NearQuotient.abs_le_crossStep (h : NearQuotient N D P Q m ρ W η) (a : ℝ)
    {u x : Site d} (hx : supNorm x ≤ ρ) (hxu : supNorm (x + u) ≤ ρ) :
    |N (x + u) / D (x + u) - N x / D x - a| ≤ W ^ 2 * |crossStep N D u a x| := by
  have hD := h.den_pos x hx
  have hD' := h.den_pos _ hxu
  calc |N (x + u) / D (x + u) - N x / D x - a|
      = (D (x + u))⁻¹ * (D x)⁻¹ * |crossStep N D u a x| := by
        rw [crossStep_eq hD hD', abs_mul, abs_of_pos (mul_pos hD' hD)]
        field_simp
    _ ≤ W ^ 2 * |crossStep N D u a x| := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (h.inv_den_le _ hxu) (h.inv_den_le x hx)
          (inv_pos.2 hD).le ((inv_pos.2 hD').le.trans (h.inv_den_le _ hxu))) (abs_nonneg _)

/-- **A frequent increment is an increment everywhere.** Let `N / D` be a quotient of nearly
polynomial functions. If its increments for the step `u` are within `ν` of `a` at more than
`2 m (2 ρ₀ + 1) ^ (d - 1)` sites of the box of radius `ρ₀ ≤ ρ`, then they are close to `a` at every
site of the box of radius `ρ`. -/
theorem NearQuotient.abs_step_sub_le (h : NearQuotient N D P Q m ρ W η) (hW : 1 ≤ W) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) {ρ₀ : ℕ} (hρ₀ : 1 ≤ ρ₀) (hρ : ρ₀ ≤ ρ) {u : Site d} {a α ν : ℝ} (ha : |a| ≤ α)
    {S : Finset (Site d)} (hcard : 2 * m * (2 * ρ₀ + 1) ^ (d - 1) < #S)
    (hS : ∀ y ∈ S, supNorm y ≤ ρ₀ ∧ supNorm (y + u) ≤ ρ ∧
      |N (y + u) / D (y + u) - N y / D y - a| ≤ ν) {y : Site d} (hy : supNorm y ≤ ρ)
    (hyu : supNorm (y + u) ≤ ρ) :
    |N (y + u) / D (y + u) - N y / D y - a| ≤
      W ^ 2 * (samplingConst d (2 * m) ρ₀ * ρ ^ (2 * m) * (W ^ 2 * ν + 3 * (2 + α) * W * η) +
        3 * (2 + α) * W * η) := by
  set F := crossPoly u a P Q
  have hFS : ∀ x ∈ S, |eval (fun i => (x i : ℝ)) F| ≤ W ^ 2 * ν + 3 * (2 + α) * W * η :=
    fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hS x hx
      have h4 := h.abs_crossStep_le a (h1.trans hρ) h2
      have h5 := h.abs_crossStep_sub_le hW hη hη1 ha (h1.trans hρ) h2
      have h6 := mul_le_mul_of_nonneg_left h3 (sq_nonneg W)
      rw [abs_sub_comm] at h5
      linarith [abs_sub_abs_le_abs_sub (eval (fun i => (x i : ℝ)) F) (crossStep N D u a x)]
  have hFy : |eval (fun i => (y i : ℝ)) F| ≤
      samplingConst d (2 * m) ρ₀ * ρ ^ (2 * m) * (W ^ 2 * ν + 3 * (2 + α) * W * η) := by
    refine abs_eval_le_samplingConst_mul
      (totalDegree_crossPoly_le h.totalDegree_num_le h.totalDegree_den_le u a) (S := S)
      (T := Icc (-(ρ₀ : ℤ)) ρ₀) (fun x hx i => ?_) hρ₀ (fun t ht => abs_le.2 (mem_Icc.1 ht)) ?_ hFS
      (by exact_mod_cast hρ₀.trans hρ) (fun i => ?_)
    · have := (natAbs_le_supNorm x i).trans (hS x hx).1
      rw [mem_Icc]
      lia
    · rwa [Int.card_Icc, show ((ρ₀ : ℤ) + 1 - -(ρ₀ : ℤ)).toNat = 2 * ρ₀ + 1 by lia]
    · have := (natAbs_le_supNorm y i).trans hy
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast this
  refine (h.abs_le_crossStep a hy hyu).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg W))
  linarith [h.abs_crossStep_sub_le hW hη hη1 ha hy hyu,
    abs_sub_abs_le_abs_sub (crossStep N D u a y) (eval (fun i => (y i : ℝ)) F)]

/-! ### Walks -/

/-- The image of a site under an integer matrix with entries at most `L`. -/
theorem supNorm_mulVec_le {U : Matrix (Fin d) (Fin d) ℤ} {L : ℕ} (hU : ∀ i j, |U i j| ≤ L)
    (z : Site d) : supNorm (U.mulVec z) ≤ L * oneNorm z := by
  refine supNorm_le_iff.2 fun i => ?_
  rw [oneNorm, mul_sum, Matrix.mulVec, dotProduct]
  refine (Int.natAbs_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul_right _ (Nat.cast_le.1 ((Int.abs_eq_natAbs _).symm.trans_le (hU i j)))

/-- **Telescoping along a walk.** If the increments of `r` for the columns of `U` are within `E` of
`a j` on the box of radius `ρ`, then `r (U z)` is within `‖z‖₁ E` of `r 0 + ∑ j, a j * z j`. -/
theorem abs_walk_sub_le {r : Site d → ℝ} {U : Matrix (Fin d) (Fin d) ℤ} {a : Fin d → ℝ} {E : ℝ}
    {L : ℕ} (hU : ∀ i j, |U i j| ≤ L)
    (hstep : ∀ j y, supNorm y ≤ ρ → supNorm (y + U.col j) ≤ ρ →
      |r (y + U.col j) - r y - a j| ≤ E) {z : Site d} (hz : L * oneNorm z ≤ ρ) :
    |r (U.mulVec z) - r 0 - ∑ j, a j * z j| ≤ oneNorm z * E := by
  induction hn : oneNorm z generalizing z with
  | zero => simp [oneNorm_eq_zero.1 hn]
  | succ n ih =>
    obtain ⟨y, i, hy, hzy⟩ := exists_oneNorm_add_one (x := z) (by rintro rfl; simp at hn)
    have hyn : oneNorm y = n := by lia
    have hyρ : L * oneNorm y ≤ ρ := (Nat.mul_le_mul_left L (by lia)).trans hz
    have h1 := ih hyρ hyn
    have h2 := (supNorm_mulVec_le hU y).trans hyρ
    have h3 := (supNorm_mulVec_le hU z).trans hz
    have hcol : ∀ x : Site d, U.mulVec (x + step i) = U.mulVec x + U.col i := fun x => by
      rw [Matrix.mulVec_add, step, Matrix.mulVec_single_one]
    have hsum : ∀ x : Site d, ∑ j, a j * ((x + step i) j : ℤ) = ∑ j, a j * x j + a i := fun x => by
      simp [mul_add, sum_add_distrib, step_apply]
    push_cast
    rcases hzy with rfl | rfl
    · rw [hcol] at h3 ⊢
      have h4 := hstep i _ h2 h3
      rw [hsum]
      rw [abs_le] at h1 h4 ⊢
      constructor <;> linarith
    · rw [hcol] at h2 h1
      have h4 := hstep i _ h3 h2
      rw [hsum] at h1
      rw [abs_le] at h1 h4 ⊢
      constructor <;> linarith

/-- An approximate solution `v` of the linear system `A v = b` is close to `A⁻¹ b`. -/
theorem abs_inv_mulVec_sub_le {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) {i : Fin d}
    {κ δ : ℝ} (hκ : ∀ j, |A⁻¹ i j| ≤ κ) {b v : Fin d → ℝ} (hv : ∀ j, |b j - A.mulVec v j| ≤ δ) :
    |A⁻¹.mulVec b i - v i| ≤ d * (κ * δ) := by
  have h : A⁻¹.mulVec b i - v i = ∑ j, A⁻¹ i j * (b j - A.mulVec v j) := by
    have hAv : A⁻¹.mulVec (b - A.mulVec v) = A⁻¹.mulVec b - v := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA.isUnit,
        Matrix.one_mulVec]
    exact (congrFun hAv i).symm
  calc |A⁻¹.mulVec b i - v i| ≤ ∑ j, |A⁻¹ i j * (b j - A.mulVec v j)| :=
        h ▸ abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, κ * δ := sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hκ j) (hv j) (abs_nonneg _) ((abs_nonneg _).trans (hκ j))
    _ = d * (κ * δ) := by simp

/-- **Frequent increments are linearly independent.** Suppose that `d` functions `r i` are within
`E` of `r i 0 + ∑ j, A i j * z j` at the points `U z` with `L ‖z‖₁ ≤ d! L ^ d`. If `A` is invertible
with an inverse of size at most `κ` and `d κ E < 1`, then the integer matrix `U` is invertible. -/
theorem det_ne_zero_of_abs_walk_sub_le {r : Fin d → Site d → ℝ} {U : Matrix (Fin d) (Fin d) ℤ}
    {A : Matrix (Fin d) (Fin d) ℝ} {E κ : ℝ} {L : ℕ} (hL : 1 ≤ L) (hU : ∀ i j, |U i j| ≤ L)
    (hA : A.det ≠ 0) (hκ : ∀ i j, |A⁻¹ i j| ≤ κ)
    (hwalk : ∀ z : Site d, L * oneNorm z ≤ d ! * L ^ d → ∀ i,
      |r i (U.mulVec z) - r i 0 - ∑ j, A i j * z j| ≤ E) (hE : d * κ * E < 1) : U.det ≠ 0 := by
  intro hU0
  obtain ⟨v, hv0, hv, hvL⟩ := Matrix.exists_mulVec_eq_zero_abs_le (by exact_mod_cast hL) hU
    (Matrix.exists_mulVec_eq_zero_iff.2 hU0)
  rw [Fintype.card_fin] at hvL
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => hv0 (by subst h; exact Subsingleton.elim _ _)
  have hnorm : L * oneNorm v ≤ d ! * L ^ d := by
    have h1 : oneNorm v ≤ d * ((d - 1)! * L ^ (d - 1)) := by
      refine (oneNorm_le_mul_supNorm v).trans (Nat.mul_le_mul_left d (supNorm_le_iff.2 fun j => ?_))
      have := hvL j
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    calc L * oneNorm v ≤ L * (d * ((d - 1)! * L ^ (d - 1))) := Nat.mul_le_mul_left L h1
      _ = d * (d - 1)! * (L ^ (d - 1) * L) := by ring
      _ = d ! * L ^ d := by rw [Nat.mul_factorial_pred hd.ne', ← pow_succ, Nat.sub_add_cancel hd]
  refine hv0 (funext fun j => Int.abs_lt_one_iff.1 ?_)
  have h1 : |A⁻¹.mulVec 0 j - v j| ≤ d * (κ * E) :=
    abs_inv_mulVec_sub_le hA (hκ j) (b := 0) (v := fun j => (v j : ℝ)) fun i => by
      have := hwalk v hnorm i
      rwa [hv, sub_self] at this
  rw [Matrix.mulVec_zero, Pi.zero_apply, zero_sub, abs_neg, ← mul_assoc] at h1
  exact_mod_cast h1.trans_lt hE

/-! ### Extrapolation -/

/-- The polynomial `P (A z)` in `z`. -/
private noncomputable def linSubst (A : Matrix (Fin d) (Fin d) ℝ) (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ :=
  aeval (fun i => ∑ j, C (A i j) * X j) P

private theorem eval_linSubst (A : Matrix (Fin d) (Fin d) ℝ) (P : MvPolynomial (Fin d) ℝ)
    (z : Fin d → ℝ) : eval z (linSubst A P) = eval (A.mulVec z) P := by
  rw [linSubst, ← aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval, aeval_eq_eval]
  congr 2
  ext i
  simp [Matrix.mulVec, dotProduct]

private theorem totalDegree_sum_C_mul_X_le (c : Fin d → ℝ) :
    (∑ j, C (c j) * X j : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ =>
    totalDegree_mul_le_of_le (totalDegree_C _).le (totalDegree_X j).le (zero_add 1).le)

private theorem totalDegree_linSubst_le (A : Matrix (Fin d) (Fin d) ℝ)
    (P : MvPolynomial (Fin d) ℝ) : (linSubst A P).totalDegree ≤ P.totalDegree :=
  totalDegree_aeval_le_of_le_one _ (fun i => totalDegree_sum_C_mul_X_le (A i)) P

/-- A numerator `n` and a denominator `D` with a quotient close to `c` are close to numbers `p`
and `q` with `p ≈ c q`. -/
private theorem abs_sub_mul_le_of_div {n D p q c W α E η : ℝ} (hD : 0 < D) (hW : D ≤ W)
    (hn : |n - p| ≤ η) (hq : |D - q| ≤ η) (hc : |c| ≤ α) (h : |n / D - c| ≤ E) :
    |p - c * q| ≤ W * E + (1 + α) * η := by
  have h1 : |D * (n / D - c)| ≤ W * E := by
    rw [abs_mul, abs_of_pos hD]
    exact mul_le_mul hW h (abs_nonneg _) (hD.le.trans hW)
  have h2 : |c * (D - q)| ≤ α * η := by
    rw [abs_mul]
    exact mul_le_mul hc hq (abs_nonneg _) ((abs_nonneg _).trans hc)
  calc |p - c * q| = |D * (n / D - c) + c * (D - q) - (n - p)| := by
        rw [mul_sub, mul_div_cancel₀ _ hD.ne']
        ring_nf
    _ ≤ |D * (n / D - c)| + |c * (D - q)| + |n - p| :=
        (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ W * E + (1 + α) * η := by linarith

/-- The grid `{0, …, m + 1}^d` is large enough to determine a polynomial of degree `m + 1`. -/
private theorem mul_card_pow_lt_card_grid (hd : 0 < d) (m : ℕ) :
    (m + 1) * #(Icc (0 : ℤ) (m + 1)) ^ (d - 1) <
      #(Fintype.piFinset fun _ : Fin d => Icc (0 : ℤ) (m + 1)) := by
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc,
    show ((m + 1 : ℤ) + 1 - 0).toNat = m + 2 by lia]
  calc (m + 1) * (m + 2) ^ (d - 1) < (m + 2) * (m + 2) ^ (d - 1) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
    _ = (m + 2) ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd]

/-- **Extrapolation of an affine quotient.** Let `N / D` be a quotient of nearly polynomial
functions and let `U` be an invertible integer matrix. If `N / D` is within `E` of
`b + ∑ j, a j * z j` at the points `U z` for `z ∈ {0, …, m + 1}^d`, and these points lie in the box
of radius `ρ`, then the two polynomials satisfy `P ≈ (b + a ⬝ U⁻¹ y) Q` at all points `y ∈ ℝ^d`. -/
theorem NearQuotient.abs_eval_sub_le (hd : 0 < d) (h : NearQuotient N D P Q m ρ W η)
    {U : Matrix (Fin d) (Fin d) ℤ} (hU : U.det ≠ 0) {a : Fin d → ℝ} {b α E : ℝ}
    (hgrid : ∀ z : Site d, (∀ j, z j ∈ Icc (0 : ℤ) (m + 1)) → supNorm (U.mulVec z) ≤ ρ ∧
      |b + ∑ j, a j * z j| ≤ α ∧
      |N (U.mulVec z) / D (U.mulVec z) - b - ∑ j, a j * z j| ≤ E)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) {y : Fin d → ℝ}
    (hy : ∀ i, |(U.map (Int.cast : ℤ → ℝ))⁻¹.mulVec y i| ≤ Λ) :
    |eval y P - (b + ∑ j, a j * (U.map (Int.cast : ℤ → ℝ))⁻¹.mulVec y j) * eval y Q| ≤
      samplingConst d (m + 1) (m + 1) * Λ ^ (m + 1) * (W * E + (1 + α) * η) := by
  set A := U.map (Int.cast : ℤ → ℝ) with hA
  -- the polynomial `P - (b + a ⬝ z) Q` after the substitution `y = U z`
  let F := linSubst A P - (C b + ∑ j, C (a j) * X j) * linSubst A Q
  have hF : ∀ z, eval z F = eval (A.mulVec z) P -
      (b + ∑ j, a j * z j) * eval (A.mulVec z) Q := fun z => by simp [F, eval_linSubst]
  have hdeg : F.totalDegree ≤ m + 1 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ (totalDegree_mul_le_of_le
      (totalDegree_add_le_of_le ((totalDegree_C b).trans_le zero_le_one)
        (totalDegree_sum_C_mul_X_le a))
      ((totalDegree_linSubst_le A Q).trans h.totalDegree_den_le) (add_comm 1 m).le))
    exact ((totalDegree_linSubst_le A P).trans h.totalDegree_num_le).trans m.le_succ
  have hFz : ∀ z : Site d, (∀ j, z j ∈ Icc (0 : ℤ) (m + 1)) →
      |eval (fun j => (z j : ℝ)) F| ≤ W * E + (1 + α) * η := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := hgrid z hz
    have hcast : A.mulVec (fun j => (z j : ℝ)) = fun i => ((U.mulVec z i : ℤ) : ℝ) := by
      ext i
      simp [hA, Matrix.mulVec, dotProduct]
    rw [hF, hcast]
    exact abs_sub_mul_le_of_div (h.den_pos _ h1) (h.den_le _ h1) (h.abs_num_sub_le _ h1)
      (h.abs_den_sub_le _ h1) h2 (by rwa [← sub_sub])
  have hy' : A.mulVec (A⁻¹.mulVec y) = y := by
    have hdet : A.det ≠ 0 := by
      rw [hA, ← Int.cast_det]
      exact_mod_cast hU
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.one_mulVec]
  have key := abs_eval_le_samplingConst_mul hdeg (T := Icc (0 : ℤ) (m + 1))
    (fun x hx => Fintype.mem_piFinset.1 hx) (Nat.le_add_left 1 m) (fun t ht => ?_)
    (mul_card_pow_lt_card_grid hd m) (fun z hz => hFz z (Fintype.mem_piFinset.1 hz)) hΛ hy
  · rwa [hF, hy'] at key
  · rw [abs_of_nonneg (mem_Icc.1 ht).1]
    exact_mod_cast (mem_Icc.1 ht).2

end Percolation.Lattice
