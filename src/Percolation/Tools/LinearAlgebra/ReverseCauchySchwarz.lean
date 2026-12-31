/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix

/-!
# The reverse Cauchy–Schwarz inequality for symmetric forms

Mathlib-only tool. Outline: `GUIDE.md` §1.6.

`ReverseCauchySchwarz H` says that the quadratic form of the real matrix `H` satisfies
`(z ⬝ᵥ H *ᵥ z) * (x ⬝ᵥ H *ᵥ x) ≤ (z ⬝ᵥ H *ᵥ x) ^ 2` whenever `x ⬝ᵥ H *ᵥ x` is positive. The
equivalent condition on a symmetric matrix, that at most one eigenvalue is positive, is not used and
not formalized.

* `ReverseCauchySchwarz.of_nonpos_of_orthogonal`: it is enough that the form is nonpositive on a
  hyperplane.
* `ReverseCauchySchwarz.iff_exists_nonpos_of_orthogonal`: for a symmetric matrix this condition is
  also necessary.
* `ReverseCauchySchwarz.fin_two_iff`: for a symmetric matrix of order two with a positive corner,
  the property says that the determinant is nonpositive.
* `ReverseCauchySchwarz.of_tendsto`: the property passes to limits.
* `ReverseCauchySchwarz.of_le_sum_sq`: a criterion for a symmetric matrix `H` with positive entries,
  in terms of a bound of the form of `H` by a weighted sum of squares of the entries of `H *ᵥ y`.
  The proof needs no Perron–Frobenius theorem: `dotProduct_mulVec_lt_of_orthogonal` replaces it.
* `ReverseCauchySchwarz.sum_smul`: if all slices of a symmetric positive tensor of order three have
  the property, then so does every combination of the slices with positive coefficients;
  `ReverseCauchySchwarz.sum_smul_of_nonneg` allows zero coefficients.
-/

@[expose] public section

open Filter Finset Matrix Topology

namespace Percolation

variable {n : Type*} [Fintype n]

/-- The quadratic form of `H` satisfies the reverse Cauchy–Schwarz inequality at every vector on
which it is positive. -/
def ReverseCauchySchwarz (H : Matrix n n ℝ) : Prop :=
  ∀ x z : n → ℝ, 0 < x ⬝ᵥ H *ᵥ x → (z ⬝ᵥ H *ᵥ z) * (x ⬝ᵥ H *ᵥ x) ≤ (z ⬝ᵥ H *ᵥ x) ^ 2

namespace ReverseCauchySchwarz

variable {H : Matrix n n ℝ}

/-- A symmetric form that is nonpositive on a hyperplane satisfies the reverse Cauchy–Schwarz
inequality. -/
theorem of_nonpos_of_orthogonal (hH : H.IsSymm) (l : n → ℝ)
    (h : ∀ y, l ⬝ᵥ y = 0 → y ⬝ᵥ H *ᵥ y ≤ 0) : ReverseCauchySchwarz H := by
  intro x z hx
  have hlx : l ⬝ᵥ x ≠ 0 := fun h0 => (h x h0).not_gt hx
  have hsymm : x ⬝ᵥ H *ᵥ z = z ⬝ᵥ H *ᵥ x := by
    rw [dotProduct_comm, ← vecMul_transpose, ← dotProduct_mulVec, hH.eq]
  set t := (l ⬝ᵥ z) / (l ⬝ᵥ x)
  have hy := h (z - t • x) (by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hlx, sub_self])
  have hexp : (z - t • x) ⬝ᵥ H *ᵥ (z - t • x) =
      z ⬝ᵥ H *ᵥ z - 2 * t * (z ⬝ᵥ H *ᵥ x) + t ^ 2 * (x ⬝ᵥ H *ᵥ x) := by
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hsymm]
    ring
  rw [hexp] at hy
  have hsq := sq_nonneg (z ⬝ᵥ H *ᵥ x - t * (x ⬝ᵥ H *ᵥ x))
  have hmul := mul_nonpos_of_nonpos_of_nonneg hy hx.le
  linear_combination hsq + hmul

/-- **Hyperplane criterion**: a symmetric form satisfies the reverse Cauchy–Schwarz inequality if
and only if it is nonpositive on some hyperplane. -/
theorem iff_exists_nonpos_of_orthogonal [Nonempty n] (hH : H.IsSymm) :
    ReverseCauchySchwarz H ↔ ∃ l : n → ℝ, l ≠ 0 ∧ ∀ y, l ⬝ᵥ y = 0 → y ⬝ᵥ H *ᵥ y ≤ 0 := by
  refine ⟨fun h => ?_, fun ⟨l, _, hl⟩ => of_nonpos_of_orthogonal hH l hl⟩
  by_cases hx : ∃ x, 0 < x ⬝ᵥ H *ᵥ x
  · obtain ⟨x, hx⟩ := hx
    refine ⟨H *ᵥ x, fun h0 => ?_, fun y hy => ?_⟩
    · rw [h0, dotProduct_zero] at hx
      exact hx.false
    · have hyx := h x y hx
      rw [dotProduct_comm y (H *ᵥ x), hy, zero_pow two_ne_zero] at hyx
      exact nonpos_of_mul_nonpos_left hyx hx
  · push Not at hx
    exact ⟨1, one_ne_zero, fun y _ => hx y⟩

/-- A symmetric matrix of order two with a positive corner satisfies the reverse Cauchy–Schwarz
inequality if and only if its determinant is nonpositive. -/
theorem fin_two_iff {a b c : ℝ} (ha : 0 < a) :
    ReverseCauchySchwarz !![a, b; b, c] ↔ a * c ≤ b ^ 2 := by
  have hform (x z : Fin 2 → ℝ) : z ⬝ᵥ !![a, b; b, c] *ᵥ x =
      z 0 * (a * x 0 + b * x 1) + z 1 * (b * x 0 + c * x 1) := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]
  constructor
  · intro h
    have := h ![1, 0] ![0, 1]
    simp only [hform, cons_val_zero, cons_val_one] at this
    linarith [this (by linarith)]
  · intro h
    refine of_nonpos_of_orthogonal (IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl)
      ![a, b] fun y hy => ?_
    have hy' : a * y 0 + b * y 1 = 0 := by
      simpa [dotProduct, Fin.sum_univ_two] using hy
    -- `a` times the form is `(a y₀ + b y₁)² - (b² - a c) y₁²`
    have h2 : 0 ≤ (b ^ 2 - a * c) * y 1 ^ 2 := mul_nonneg (sub_nonneg.2 h) (sq_nonneg _)
    refine nonpos_of_mul_nonpos_right ?_ ha
    rw [hform]
    linear_combination (a * y 0 + b * y 1) * hy' + h2

/-- The reverse Cauchy–Schwarz inequality is preserved by limits. -/
theorem of_tendsto {α : Type*} {F : Filter α} [F.NeBot] {T : α → Matrix n n ℝ}
    (hT : Tendsto T F (𝓝 H)) (h : ∀ᶠ a in F, ReverseCauchySchwarz (T a)) :
    ReverseCauchySchwarz H := by
  have key : ∀ x z : n → ℝ, Tendsto (fun a => z ⬝ᵥ T a *ᵥ x) F (𝓝 (z ⬝ᵥ H *ᵥ x)) := fun x z =>
    ((by fun_prop : Continuous fun A : Matrix n n ℝ => z ⬝ᵥ A *ᵥ x).tendsto H).comp hT
  intro x z hx
  refine le_of_tendsto_of_tendsto ((key z z).mul (key x x)) ((key x z).pow 2) ?_
  filter_upwards [h, (key x x).eventually_const_lt hx] with a ha hxa using ha x z hxa

end ReverseCauchySchwarz

/-- A symmetric matrix `S` with positive entries and a positive fixed vector `v` is a strict
contraction on the vectors orthogonal to `v`. This is the part of the Perron–Frobenius theorem that
is needed here; it follows from the formula for the Dirichlet form. -/
theorem dotProduct_mulVec_lt_of_orthogonal {S : Matrix n n ℝ} (hS : S.IsSymm)
    (hpos : ∀ i j, 0 < S i j) {v : n → ℝ} (hv : ∀ i, 0 < v i) (hfix : S *ᵥ v = v) {z : n → ℝ}
    (hz : z ≠ 0) (hvz : v ⬝ᵥ z = 0) : z ⬝ᵥ S *ᵥ z < z ⬝ᵥ z := by
  have hv0 : ∀ i, v i ≠ 0 := fun i => (hv i).ne'
  have hrow : ∀ i, ∑ j, S i j * v j = v i := congrFun hfix
  have hcol : ∀ j, ∑ i, S i j * v i = v j := fun j => by
    simpa only [hS.apply] using hrow j
  -- the Dirichlet form of `S` with respect to `v`
  have key : ∑ i, ∑ j, S i j * (v i * v j) * (z i / v i - z j / v j) ^ 2 =
      2 * (z ⬝ᵥ z - z ⬝ᵥ S *ᵥ z) := by
    have h1 : ∀ i j, S i j * (v i * v j) * (z i / v i - z j / v j) ^ 2 =
        S i j * v j * (z i ^ 2 / v i) + S i j * v i * (z j ^ 2 / v j) -
          2 * (z i * (S i j * z j)) := fun i j => by
      have := hv0 i
      have := hv0 j
      field_simp
      ring
    have h2 : ∀ i, v i * (z i ^ 2 / v i) = z i * z i := fun i => by
      rw [mul_div_cancel₀ _ (hv0 i), sq]
    simp only [h1, sum_sub_distrib, sum_add_distrib]
    rw [sum_comm (f := fun i j => S i j * v i * (z j ^ 2 / v j))]
    simp only [← sum_mul, hrow, hcol, ← mul_sum, h2, dotProduct, mulVec]
    ring
  have hnonneg : ∀ i j, 0 ≤ S i j * (v i * v j) * (z i / v i - z j / v j) ^ 2 := fun i j =>
    mul_nonneg (mul_pos (hpos i j) (mul_pos (hv i) (hv j))).le (sq_nonneg _)
  suffices 0 < ∑ i, ∑ j, S i j * (v i * v j) * (z i / v i - z j / v j) ^ 2 by linarith
  refine (sum_nonneg fun i _ => sum_nonneg fun j _ => hnonneg i j).lt_of_ne' fun h0 => hz ?_
  -- if the form vanishes then `z` is a multiple of `v`, so it is zero
  have hpar : ∀ i j, z i / v i = z j / v j := fun i j => by
    have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => hnonneg i j).1 h0 i
      (mem_univ i)
    have h2 := (sum_eq_zero_iff_of_nonneg fun j _ => hnonneg i j).1 h1 j (mem_univ j)
    have h3 := (mul_eq_zero.1 h2).resolve_left
      (mul_pos (hpos i j) (mul_pos (hv i) (hv j))).ne'
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  funext i
  have hvv : 0 < v ⬝ᵥ v := sum_pos (fun j _ => mul_pos (hv j) (hv j)) ⟨i, mem_univ i⟩
  have hzi : z i / v i * (v ⬝ᵥ v) = 0 := by
    rw [← hvz, dotProduct, dotProduct, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hpar i j, mul_left_comm, div_mul_cancel₀ _ (hv0 j)]
  simpa [hv0 i, hvv.ne'] using hzi

/-- Let `S` be a symmetric matrix with positive entries and a positive fixed vector `v`. If
`S ≤ S ^ 2` as quadratic forms, then the form of `S` is nonpositive on the vectors orthogonal to
`v`. -/
theorem dotProduct_mulVec_nonpos_of_orthogonal {S : Matrix n n ℝ} (hS : S.IsSymm)
    (hpos : ∀ i j, 0 < S i j) {v : n → ℝ} (hv : ∀ i, 0 < v i) (hfix : S *ᵥ v = v)
    (hsq : ∀ z, z ⬝ᵥ S *ᵥ z ≤ (S *ᵥ z) ⬝ᵥ (S *ᵥ z)) {z : n → ℝ} (hvz : v ⬝ᵥ z = 0) :
    z ⬝ᵥ S *ᵥ z ≤ 0 := by
  classical
  set B : Matrix n n ℝ := (v ⬝ᵥ v)⁻¹ • vecMulVec v v - S with hBdef
  have hBS : ∀ w, v ⬝ᵥ w = 0 → B *ᵥ w = -(S *ᵥ w) := fun w hw => by
    rw [hBdef, sub_mulVec, smul_mulVec, vecMulVec_mulVec, hw]
    simp
  have hBsymm : B.IsSymm := ((IsSymm.ext fun i j => mul_comm _ _).smul _).sub hS
  have hBv : B *ᵥ v = 0 := by
    rcases isEmpty_or_nonempty n with hn | ⟨⟨a⟩⟩
    · exact Subsingleton.elim _ _
    have hvv : 0 < v ⬝ᵥ v := sum_pos (fun j _ => mul_pos (hv j) (hv j)) ⟨a, mem_univ a⟩
    rw [hBdef, sub_mulVec, smul_mulVec, vecMulVec_mulVec, hfix]
    ext i
    simp [hvv.ne']
  have hB : B.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hBsymm.eq]
  -- an eigenvector of `B` with negative eigenvalue is orthogonal to `v`, so `S` contracts it
  have hBpos : B.PosSemidef := hB.posSemidef_iff_eigenvalues_nonneg.2 fun i => by
    by_contra! hneg
    set w : n → ℝ := ⇑(hB.eigenvectorBasis i)
    have hw : B *ᵥ w = hB.eigenvalues i • w := hB.mulVec_eigenvectorBasis i
    have hw0 : w ≠ 0 := fun h0 => hB.eigenvectorBasis.orthonormal.ne_zero i (PiLp.ext (congrFun h0))
    have hvw : v ⬝ᵥ w = 0 := by
      have h : hB.eigenvalues i * (v ⬝ᵥ w) = 0 := by
        rw [← smul_eq_mul, ← dotProduct_smul, ← hw, dotProduct_mulVec, ← mulVec_transpose,
          hBsymm.eq, hBv, zero_dotProduct]
      exact (mul_eq_zero.1 h).resolve_left hneg.ne
    have hSw : S *ᵥ w = -hB.eigenvalues i • w := by rw [neg_smul, ← hw, hBS w hvw, neg_neg]
    have hww : 0 < w ⬝ᵥ w :=
      (sum_nonneg fun j _ => mul_self_nonneg (w j)).lt_of_ne' (dotProduct_self_eq_zero.not.2 hw0)
    have h1 := dotProduct_mulVec_lt_of_orthogonal hS hpos hv hfix hw0 hvw
    have h2 := hsq w
    simp only [hSw, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h1 h2
    have h3 : -hB.eigenvalues i < 1 := lt_of_mul_lt_mul_right (by rwa [one_mul]) hww.le
    have h4 : 0 < -hB.eigenvalues i * (w ⬝ᵥ w) := mul_pos (neg_pos.2 hneg) hww
    exact (mul_lt_of_lt_one_left h4 h3).not_ge h2
  simpa [hBS z hvz] using hBpos.dotProduct_mulVec_nonneg z

/-- **A criterion for symmetric matrices with positive entries.** Let `H` be such a matrix and `u` a
positive vector. If the form of `H` is at most `∑ i, u i / (H *ᵥ u) i * (H *ᵥ y) i ^ 2` at every
vector `y`, then `H` satisfies the reverse Cauchy–Schwarz inequality. -/
theorem ReverseCauchySchwarz.of_le_sum_sq {H : Matrix n n ℝ} (hH : H.IsSymm)
    (hpos : ∀ i j, 0 < H i j) {u : n → ℝ} (hu : ∀ i, 0 < u i)
    (hsq : ∀ y, y ⬝ᵥ H *ᵥ y ≤ ∑ i, u i / (H *ᵥ u) i * (H *ᵥ y) i ^ 2) :
    ReverseCauchySchwarz H := by
  set a : n → ℝ := H *ᵥ u with hadef
  have ha : ∀ i, 0 < a i := fun i =>
    sum_pos (fun j _ => mul_pos (hpos i j) (hu j)) ⟨i, mem_univ i⟩
  -- after scaling with `d`, the vector `u / d` is fixed
  set d : n → ℝ := fun i => √(u i / a i)
  have hd : ∀ i, 0 < d i := fun i => Real.sqrt_pos.2 (div_pos (hu i) (ha i))
  have hdd : ∀ i, d i * d i = u i / a i := fun i => Real.mul_self_sqrt (div_pos (hu i) (ha i)).le
  have hdiv : ∀ y : n → ℝ, d * (y / d) = y := fun y => funext fun i => mul_div_cancel₀ _ (hd i).ne'
  set S : Matrix n n ℝ := .of fun i j => d i * H i j * d j
  have hSmul : ∀ z i, (S *ᵥ z) i = d i * (H *ᵥ (d * z)) i := fun z i => by
    simp only [S, mulVec, dotProduct, of_apply, Pi.mul_apply, mul_sum, mul_assoc]
  have hSform : ∀ z, z ⬝ᵥ S *ᵥ z = (d * z) ⬝ᵥ H *ᵥ (d * z) := fun z =>
    sum_congr rfl fun i _ => by rw [hSmul, Pi.mul_apply]; ring
  have hSsymm : S.IsSymm := IsSymm.ext fun i j => by
    simp only [S, of_apply, hH.apply i j]
    ring
  have hSfix : S *ᵥ (u / d) = u / d := funext fun i => by
    rw [hSmul, hdiv, Pi.div_apply, eq_div_iff (hd i).ne', mul_right_comm, hdd,
      div_mul_cancel₀ _ (ha i).ne']
  have hSsq : ∀ z, z ⬝ᵥ S *ᵥ z ≤ (S *ᵥ z) ⬝ᵥ (S *ᵥ z) := fun z => by
    rw [hSform]
    refine (hsq _).trans_eq (sum_congr rfl fun i _ => ?_)
    rw [hSmul, ← hdd]
    ring
  -- the hyperplane orthogonal to `a` corresponds to the hyperplane orthogonal to `u / d`
  refine of_nonpos_of_orthogonal hH a fun y hy => ?_
  rw [← hdiv y, ← hSform]
  refine dotProduct_mulVec_nonpos_of_orthogonal hSsymm
    (fun i j => mul_pos (mul_pos (hd i) (hpos i j)) (hd j)) (fun i => div_pos (hu i) (hd i))
    hSfix hSsq ?_
  rw [← hy]
  refine sum_congr rfl fun i _ => ?_
  change u i / d i * (y i / d i) = a i * y i
  rw [div_mul_div_comm, hdd, div_div_eq_mul_div, mul_right_comm,
    mul_assoc, mul_div_cancel_left₀ _ (hu i).ne']

/-- **Combinations of the slices of a symmetric tensor.** If `T` is a symmetric tensor of order
three with positive entries, all of whose slices satisfy the reverse Cauchy–Schwarz inequality, then
every combination of the slices with positive coefficients satisfies it. -/
theorem ReverseCauchySchwarz.sum_smul {T : n → Matrix n n ℝ}
    (hT : ∀ i, ReverseCauchySchwarz (T i)) (hpos : ∀ i j k, 0 < T i j k)
    (hleft : ∀ i j k, T i j k = T j i k) (hright : ∀ i j k, T i j k = T i k j) {u : n → ℝ}
    (hu : ∀ i, 0 < u i) : ReverseCauchySchwarz (∑ i, u i • T i) := by
  set H : Matrix n n ℝ := ∑ i, u i • T i with hHdef
  have happ : ∀ j k, H j k = ∑ i, u i * T i j k := fun j k => by
    simp only [hHdef, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hHpos : ∀ j k, 0 < H j k := fun j k => by
    rw [happ]
    exact sum_pos (fun i _ => mul_pos (hu i) (hpos i j k)) ⟨j, mem_univ j⟩
  -- the slice `T i` maps `u` to the row `i` of `H`
  have hTu : ∀ i, T i *ᵥ u = H i := fun i => funext fun j => by
    rw [happ]
    exact sum_congr rfl fun k _ => (mul_comm _ _).trans
      (congrArg (u k * ·) ((hright i j k).trans (hleft i k j)))
  have hpair : ∀ i y, y ⬝ᵥ T i *ᵥ u = (H *ᵥ y) i := fun i y => by
    rw [hTu, dotProduct_comm]
    rfl
  have ha : ∀ i, 0 < (H *ᵥ u) i := fun i =>
    sum_pos (fun j _ => mul_pos (hHpos i j) (hu j)) ⟨i, mem_univ i⟩
  -- the inequality for the slice `T i` at the vectors `u` and `y` is the `i`-th term of the bound
  refine .of_le_sum_sq (IsSymm.ext fun j k => by simp only [happ, hright _ j k]) hHpos hu
    fun y => ?_
  have hform : y ⬝ᵥ H *ᵥ y = ∑ i, u i * (y ⬝ᵥ T i *ᵥ y) := by
    simp only [hHdef, Matrix.sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul]
  rw [hform]
  refine sum_le_sum fun i _ => ?_
  have h := hT i u y (by rw [hpair]; exact ha i)
  rw [hpair, hpair] at h
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (ha i)).2 h) (hu i).le

/-- `ReverseCauchySchwarz.sum_smul` for coefficients that may be zero. -/
theorem ReverseCauchySchwarz.sum_smul_of_nonneg {T : n → Matrix n n ℝ}
    (hT : ∀ i, ReverseCauchySchwarz (T i)) (hpos : ∀ i j k, 0 < T i j k)
    (hleft : ∀ i j k, T i j k = T j i k) (hright : ∀ i j k, T i j k = T i k j) {u : n → ℝ}
    (hu : ∀ i, 0 ≤ u i) : ReverseCauchySchwarz (∑ i, u i • T i) := by
  have hlim : Tendsto (fun ε : ℝ => ∑ i, (u i + ε) • T i) (𝓝[>] 0) (𝓝 (∑ i, u i • T i)) := by
    have hc : Continuous fun ε : ℝ => ∑ i, (u i + ε) • T i := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε =>
    sum_smul hT hpos hleft hright fun i => add_pos_of_nonneg_of_pos (hu i) hε)

end Percolation
