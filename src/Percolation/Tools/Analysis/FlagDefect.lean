/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Percolation.Tools.Analysis.SeminormExtension

/-!
# The defect of an approximate flag in a normed space

Outline: `GUIDE.md` §1.13.

Let `E` be a real vector space of dimension `d ≥ 1` with a seminorm `N`. A *flag* consists of a
point `O` and of `d` pairs of points `X_i^±`, where the two points of a pair lie on opposite sides
of `O` and the pairs with a larger index are transversal to those with a smaller one. This is
expressed by distances only: the triangle defects
`S_i = N (X_i^+ - O) + N (X_i^- - O) - N (X_i^+ - X_i^-)` are small in comparison with the distances
`N (X_i^± - O)`, and the distance from `X_i^σ` to `X_j^τ`, `i < j`, is not larger than the distance
from `X_i^σ` to `O`. The distances are known up to an error `M` (`ApproxFlag`).

**The last triangle defect is then `O(M)`** (`flag_defect_le`), although the hypotheses bound it
only by a small multiple of the distances. The constant depends on `d` alone, and `N` need neither
be smooth nor strictly convex.

The proof compares the norming functionals `f_i^±` of `X_i^± - O`. By the conditions on the
distances, `f_i^+ + f_i^-` is at least `- O(M)` at all points `X_j^σ - O`, `j ≥ i`. The norming
functionals of the differences `X_i^+ - X_i^-` give a nearly triangular table of numbers
(`NearlyTriangular`), and a functional that is almost nonnegative on the columns of such a table is
almost zero on them (`NearlyTriangular.abs_apply_le`). By induction on `i`, the functionals `f_i^+`
and `-f_i^-` agree up to `O(M)` at the points `X_j^σ - O`, `j ≥ i`. For the last index this is the
claim.

* `flagEta d = 1 / 2 ^ (d + 3)`, `flagDefectConst d = 6 * 4 ^ ((d + 2) * d)`: the constants.
* `ApproxFlag d N M`: a flag of `d` pairs with distances measured up to `M`.
* `flag_defect_le`: the bound `flagDefectConst d * M` for the last measured triangle defect.
-/

@[expose] public section

open Finset Module

namespace Percolation

/-! ### The constants -/

/-- The tolerance `2 ^ (-(d + 3))` for the triangle defects of a flag of `d` pairs. -/
def flagEta (d : ℕ) : ℚ := 1 / 2 ^ (d + 3)

/-- The constant `6 * 4 ^ ((d + 2) * d)` in the bound for the last triangle defect of a flag. -/
def flagDefectConst (d : ℕ) : ℕ := 6 * 4 ^ ((d + 2) * d)

/-- Unfolding of `flagEta`. -/
theorem flagEta_def (d : ℕ) : flagEta d = 1 / 2 ^ (d + 3) :=
  rfl

/-- Unfolding of `flagDefectConst`. -/
theorem flagDefectConst_def (d : ℕ) : flagDefectConst d = 6 * 4 ^ ((d + 2) * d) :=
  rfl

/-- The tolerance for the triangle defects is positive. -/
theorem flagEta_pos (d : ℕ) : 0 < flagEta d := by
  rw [flagEta_def]
  positivity

/-- The constant of the defect bound is positive. -/
theorem flagDefectConst_pos (d : ℕ) : 0 < flagDefectConst d := by
  rw [flagDefectConst_def]
  positivity

/-- The tolerance for the triangle defects is at most `1`. -/
private theorem flagEta_le_one (d : ℕ) : flagEta d ≤ 1 := by
  rw [flagEta_def]
  exact div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)

/-- A numerical lower bound for the constant of the defect bound. -/
private theorem eighteen_le_flagDefectConst (d : ℕ) [NeZero d] : 18 ≤ flagDefectConst d := by
  have h : 4 ^ 1 ≤ 4 ^ ((d + 2) * d) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_pos (by omega) (NeZero.pos d))
  rw [flagDefectConst_def]
  omega

/-! ### Nearly triangular tables -/

section Triangular

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If every term of a finite sequence is at most `C` plus the sum of the later terms, then the sum
of the sequence is at most `(2 ^ d - 1) * C`. -/
theorem sum_le_of_le_add_sum_Ioi {b : Fin d → ℝ} {C : ℝ} (h : ∀ j, b j ≤ C + ∑ i ∈ Ioi j, b i) :
    ∑ i, b i ≤ (2 ^ d - 1) * C := by
  induction d with
  | zero => simp
  | succ n ih =>
    have hT := ih (b := fun i => b i.succ) fun j => (h j.succ).trans_eq (by rw [Fin.sum_Ioi_succ])
    have h0 := h 0
    rw [Fin.sum_Ioi_zero] at h0
    rw [Fin.sum_univ_succ, pow_succ]
    linarith

/-- A table `c i (j, σ)` with `d` rows and `2 d` columns, `σ = ± 1`, is *nearly triangular* if its
entries are at most `1` in absolute value, the entry `c i (i, σ)` is close to `σ`, and the entries
`c i (j, σ)` with `i < j` are close to `0`. -/
structure NearlyTriangular (c : Fin d → Fin d → ℤˣ → ℝ) : Prop where
  /-- All entries are at most `1` in absolute value. -/
  abs_le_one : ∀ i j σ, |c i j σ| ≤ 1
  /-- The diagonal entries are close to the signs of their columns. -/
  one_sub_le : ∀ i (σ : ℤˣ), 1 - 1 / 2 ^ (d + 1) ≤ ((σ : ℤ) : ℝ) * c i i σ
  /-- The entries above the diagonal are small. -/
  abs_le : ∀ i j, i < j → ∀ σ, |c i j σ| ≤ 1 / 2 ^ (d + 1)

namespace NearlyTriangular

/-- If a combination of the rows of a nearly triangular table is at least `-e` in all columns, then
the sum of the absolute values of its coefficients is at most `2 ^ (d + 1) * e`. -/
theorem sum_abs_le {c : Fin d → Fin d → ℤˣ → ℝ} (hc : NearlyTriangular c) {a : Fin d → ℝ} {e : ℝ}
    (he : 0 ≤ e) (ha : ∀ j σ, -e ≤ ∑ i, a i * c i j σ) : ∑ i, |a i| ≤ 2 ^ (d + 1) * e := by
  set S : ℝ := ∑ i, |a i| with hS
  set ε : ℝ := 1 / 2 ^ (d + 1) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hrow : ∀ j, |a j| ≤ e + ε * S + ∑ i ∈ Ioi j, |a i| := fun j => by
    obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, a j = -|a j| * ((σ : ℤ) : ℝ) := by
      rcases le_total 0 (a j) with h | h
      · exact ⟨-1, by simp [abs_of_nonneg h]⟩
      · exact ⟨1, by simp [abs_of_nonpos h]⟩
    have hterm : ∀ i, a i * c i j σ ≤
        ε * |a i| + (if j < i then |a i| else 0) - if i = j then |a i| else 0 := fun i => by
      have h1 : a i * c i j σ ≤ |a i| * |c i j σ| := (le_abs_self _).trans_eq (abs_mul _ _)
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [ite_eq_right hij.not_gt, ite_eq_right hij.ne, add_zero, sub_zero, mul_comm ε]
        exact h1.trans (mul_le_mul_of_nonneg_left (hc.abs_le i j hij σ) (abs_nonneg _))
      · rw [ite_eq_right (lt_irrefl i), ite_eq_left rfl]
        have h2 := mul_le_mul_of_nonneg_left (hc.one_sub_le i σ) (abs_nonneg (a i))
        have h3 : a i * c i i σ = -(|a i| * (((σ : ℤ) : ℝ) * c i i σ)) := by
          conv_lhs => rw [hσ]
          ring
        linarith
      · rw [ite_eq_left hji, ite_eq_right hji.ne', sub_zero]
        linarith [mul_le_of_le_one_right (abs_nonneg (a i)) (hc.abs_le_one i j σ),
          mul_nonneg hε0 (abs_nonneg (a i))]
    have h := (ha j σ).trans (sum_le_sum fun i _ => hterm i)
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq', ite_eq_left (mem_univ j),
      ← sum_filter, filter_lt_eq_Ioi] at h
    linarith
  have h1 := sum_le_of_le_add_sum_Ioi hrow
  have h2 : 0 ≤ e + ε * S := add_nonneg he (mul_nonneg hε0 (sum_nonneg fun i _ => abs_nonneg _))
  have h3 : 2 ^ d * (ε * S) = S / 2 := by
    rw [hε, pow_succ]
    field_simp
  rw [pow_succ]
  linarith

/-- Functionals on a space of dimension `d` whose values on `2 d` vectors form a nearly triangular
table span the dual space. -/
theorem exists_eq_sum_smul [NeZero d] (hdim : finrank ℝ E = d) {h : Fin d → Dual ℝ E}
    {u : Fin d → ℤˣ → E} (hc : NearlyTriangular fun i j σ => h i (u j σ)) (F : Dual ℝ E) :
    ∃ a : Fin d → ℝ, F = ∑ i, a i • h i := by
  have hfin : finrank ℝ (Dual ℝ E) = d := by rw [Subspace.dual_finrank_eq, hdim]
  have : FiniteDimensional ℝ (Dual ℝ E) := Module.finite_of_finrank_pos (hfin ▸ NeZero.pos d)
  -- the functionals `h i` are independent: a relation is zero on the columns, hence trivial
  have hli : LinearIndependent ℝ h := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hsum : ∑ i, |a i| ≤ 2 ^ (d + 1) * 0 := by
      refine hc.sum_abs_le le_rfl fun j σ => ?_
      have hj := congrArg (fun f : Dual ℝ E => f (u j σ)) ha
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply] at hj
      rw [neg_zero]
      exact hj.ge
    rw [mul_zero] at hsum
    exact fun i => abs_nonpos_iff.1
      ((single_le_sum (fun i _ => abs_nonneg (a i)) (mem_univ i)).trans hsum)
  have hF : F ∈ Submodule.span ℝ (Set.range h) := by
    rw [hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])]
    exact Submodule.mem_top
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hF
  exact ⟨a, ha.symm⟩

/-- **Almost nonnegative functionals are almost zero.** Suppose that the values of `d` functionals
on `2 d` vectors of a space of dimension `d` form a nearly triangular table. If a functional is at
least `-e` on these vectors, then it is at most `2 ^ (d + 1) * e` in absolute value on them. -/
theorem abs_apply_le [NeZero d] (hdim : finrank ℝ E = d) {h : Fin d → Dual ℝ E}
    {u : Fin d → ℤˣ → E} (hc : NearlyTriangular fun i j σ => h i (u j σ)) {F : Dual ℝ E} {e : ℝ}
    (he : 0 ≤ e) (hF : ∀ j σ, -e ≤ F (u j σ)) (j : Fin d) (σ : ℤˣ) :
    |F (u j σ)| ≤ 2 ^ (d + 1) * e := by
  obtain ⟨a, ha⟩ := hc.exists_eq_sum_smul hdim F
  have hF' : ∀ j σ, F (u j σ) = ∑ i, a i * h i (u j σ) := fun j σ => by
    rw [ha]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  calc |F (u j σ)| ≤ ∑ i, |a i| := by
        rw [hF']
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hc.abs_le_one i j σ)
    _ ≤ 2 ^ (d + 1) * e := hc.sum_abs_le he fun j σ => (hF j σ).trans_eq (hF' j σ)

/-- Replacement of the rows with index less than `k` of a nearly triangular table by rows that are
much smaller above the diagonal. After the columns with index less than `k` are multiplied by a
small number, and the new rows by its inverse, the table is still nearly triangular. -/
theorem rescale {c c' : Fin d → Fin d → ℤˣ → ℝ} (hc : NearlyTriangular c) (k : Fin d) {t : ℝ}
    (ht0 : 0 < t) (ht : 2 ^ (d + 1) * t ≤ 1) (h1 : ∀ i j σ, |c' i j σ| ≤ 1)
    (hdiag : ∀ i < k, ∀ σ : ℤˣ, 1 - t ≤ ((σ : ℤ) : ℝ) * c' i i σ)
    (hup : ∀ i < k, ∀ j, i < j → ∀ σ, |c' i j σ| ≤ t) :
    NearlyTriangular fun i j σ => (if j < k then 2 ^ (d + 1) * t else 1) *
      (if i < k then (2 ^ (d + 1) * t)⁻¹ * c' i j σ else c i j σ) := by
  have hP : (0 : ℝ) < 2 ^ (d + 1) := by positivity
  have hl0 : 0 < 2 ^ (d + 1) * t := mul_pos hP ht0
  have hinv : (2 ^ (d + 1) * t)⁻¹ * t = 1 / 2 ^ (d + 1) := by
    field_simp
  have htle : t ≤ 1 / 2 ^ (d + 1) := by
    rw [le_div_iff₀ hP, mul_comm]
    exact ht
  have hfac : 1 / (2 : ℝ) ^ (d + 1) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one_le_two) hP.le
  refine ⟨fun i j σ => ?_, fun i σ => ?_, fun i j hij σ => ?_⟩
  · by_cases hik : i < k <;> by_cases hjk : j < k <;> simp only [hik, hjk, ↓reduceIte]
    · rw [mul_inv_cancel_left₀ hl0.ne']
      exact h1 i j σ
    · rw [one_mul, abs_mul, abs_of_pos (inv_pos.2 hl0)]
      exact (mul_le_mul_of_nonneg_left (hup i hik j (lt_of_lt_of_le hik (not_lt.1 hjk)) σ)
        (inv_pos.2 hl0).le).trans (hinv.le.trans hfac)
    · rw [abs_mul, abs_of_pos hl0]
      refine (mul_le_mul_of_nonneg_left (hc.abs_le_one i j σ) hl0.le).trans ?_
      rw [mul_one]
      exact ht
    · rw [one_mul]
      exact hc.abs_le_one i j σ
  · by_cases hik : i < k
    · simp only [hik, ↓reduceIte]
      rw [mul_inv_cancel_left₀ hl0.ne']
      linarith [hdiag i hik σ]
    · simp only [hik, ↓reduceIte, one_mul]
      exact hc.one_sub_le i σ
  · by_cases hik : i < k <;> by_cases hjk : j < k <;> simp only [hik, hjk, ↓reduceIte, one_mul]
    · rw [mul_inv_cancel_left₀ hl0.ne']
      exact (hup i hik j hij σ).trans htle
    · rw [abs_mul, abs_of_pos (inv_pos.2 hl0)]
      exact (mul_le_mul_of_nonneg_left (hup i hik j hij σ) (inv_pos.2 hl0).le).trans hinv.le
    · exact absurd ((not_lt.1 hik).trans_lt (hij.trans hjk)) (lt_irrefl k)
    · exact hc.abs_le i j hij σ

end NearlyTriangular

end Triangular

/-! ### Norming functionals -/

section Norming

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The norming functionals of the differences `x i 1 - x i (-1)` form a nearly triangular table on
the normalized vectors `x j σ / N (x j σ)`, if the triangle defects and the error are small. -/
private theorem exists_nearlyTriangular (N : Seminorm ℝ E) {x : Fin d → ℤˣ → E} {R M : ℝ}
    (hR : 0 < R) (hMR : 18 * M ≤ flagEta d * R) (hr : ∀ i σ, R / 3 ≤ N (x i σ))
    (hdef : ∀ i, N (x i 1) + N (x i (-1)) - N (x i 1 - x i (-1)) ≤ flagEta d * R + 3 * M)
    (hcross : ∀ i j, i < j → ∀ σ τ, N (x i σ - x j τ) ≤ N (x i σ) + 3 * M) :
    ∃ g : Fin d → Dual ℝ E,
      NearlyTriangular fun i j σ => g i ((N (x j σ))⁻¹ • x j σ) := by
  choose g hg hgx using fun i => N.exists_dual_le_and_apply_eq (x i 1 - x i (-1))
  have hη : (0 : ℝ) < flagEta d := Rat.cast_pos.2 (flagEta_pos d)
  have hηR : 0 < flagEta d * R := mul_pos hη hR
  have hε : (1 : ℝ) / 2 ^ (d + 1) = 4 * flagEta d := by
    rw [flagEta_def, show d + 3 = d + 1 + 2 by rfl, pow_add _ (d + 1)]
    push_cast
    field_simp
    norm_num
  have hr0 : ∀ i σ, 0 < N (x i σ) := fun i σ => (by positivity : 0 < R / 3).trans_le (hr i σ)
  have hrη : ∀ i σ, 4 / 3 * (flagEta d * R) ≤ 4 * flagEta d * N (x i σ) := fun i σ => by
    linarith [mul_le_mul_of_nonneg_left (hr i σ) hη.le]
  -- the values of `g i` at `x i σ` are nearly `σ * N (x i σ)`
  have hdiag : ∀ i (σ : ℤˣ),
      N (x i σ) - (flagEta d * R + 3 * M) ≤ ((σ : ℤ) : ℝ) * g i (x i σ) := fun i σ => by
    have h := hgx i
    rw [map_sub] at h
    obtain rfl | rfl := Int.units_eq_one_or σ
    · simp only [Units.val_one, Int.cast_one, one_mul]
      linarith [hdef i, (abs_le.1 (hg i (x i (-1)))).1]
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      linarith [hdef i, (abs_le.1 (hg i (x i 1))).2]
  -- the values of `g i` at the later vectors are small
  have hoff : ∀ i j, i < j → ∀ σ, |g i (x j σ)| ≤ flagEta d * R + 6 * M := fun i j hij σ => by
    have h1 := (le_abs_self _).trans (hg i (x i 1 - x j σ))
    have h2 := (neg_le_abs _).trans (hg i (x i (-1) - x j σ))
    have h3 := hdiag i 1
    have h4 := hdiag i (-1)
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      one_mul] at h3 h4
    rw [map_sub] at h1 h2
    exact abs_le.2 ⟨by linarith [hcross i j hij 1 σ], by linarith [hcross i j hij (-1) σ]⟩
  have hdiv : ∀ i j σ, g i ((N (x j σ))⁻¹ • x j σ) = g i (x j σ) / N (x j σ) := fun i j σ => by
    rw [map_smul, smul_eq_mul, inv_mul_eq_div]
  refine ⟨g, ⟨fun i j σ => ?_, fun i σ => ?_, fun i j hij σ => ?_⟩⟩
  · rw [hdiv, abs_div, abs_of_pos (hr0 j σ), div_le_one (hr0 j σ)]
    exact hg i _
  · rw [hdiv, hε, ← mul_div_assoc, le_div_iff₀ (hr0 i σ)]
    linarith [hdiag i σ, hrη i σ]
  · rw [hdiv, hε, abs_div, abs_of_pos (hr0 j σ), div_le_iff₀ (hr0 j σ)]
    linarith [hoff i j hij σ, hrη j σ]

variable [NeZero d]

/-- The norming functionals `f i 1` and `f i (-1)` of two nearly opposite vectors `u i 1` and
`u i (-1)` are nearly opposite on the vectors `u j σ`, `i ≤ j`. -/
private theorem abs_add_apply_le (hdim : finrank ℝ E = d) {θ : ℝ} (hθ : 0 < θ)
    (hθd : 2 ^ (d + 1) * ((4 ^ (d + 2)) ^ d * θ) ≤ 1) {g : Fin d → Dual ℝ E}
    {f : Fin d → ℤˣ → Dual ℝ E} {u : Fin d → ℤˣ → E}
    (hg : NearlyTriangular fun i j σ => g i (u j σ)) (hf : ∀ i τ j σ, |f i τ (u j σ)| ≤ 1)
    (hdiag : ∀ i τ, f i τ (u i τ) = 1) (hup : ∀ i j, i < j → ∀ τ σ, -θ ≤ f i τ (u j σ))
    (i j : Fin d) (hij : i ≤ j) (σ : ℤˣ) :
    |(f i 1 + f i (-1)) (u j σ)| ≤ (4 ^ (d + 2)) ^ (i.val + 1) * θ / 2 := by
  induction i using WellFoundedLT.induction generalizing j σ with
  | ind i ih =>
  set L : ℝ := 4 ^ (d + 2) with hL
  have hL2 : 2 ≤ L := by
    calc (2 : ℝ) ≤ 4 ^ 1 := by norm_num
      _ ≤ 4 ^ (d + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hL1 : 1 ≤ L := one_le_two.trans hL2
  set t : ℝ := L ^ i.val * θ with ht
  have ht0 : 0 < t := by positivity
  have hθt : θ ≤ t := le_mul_of_one_le_left hθ.le (one_le_pow₀ hL1)
  have ht1 : 2 ^ (d + 1) * t ≤ 1 := by
    refine le_trans ?_ hθd
    rw [ht]
    gcongr
    exact i.isLt.le
  have htl : t ≤ 2 ^ (d + 1) * t := le_mul_of_one_le_left ht0.le (one_le_pow₀ one_le_two)
  have ih' : ∀ m < i, ∀ j, m ≤ j → ∀ σ, |f m 1 (u j σ) + f m (-1) (u j σ)| ≤ t / 2 :=
    fun m hm j hj σ => (ih m hm j hj σ).trans (by rw [ht]; gcongr; exact hm)
  have hθt2 : ∀ m < i, θ ≤ t / 2 := fun m hm => by
    have h : L ^ 1 ≤ L ^ i.val := pow_le_pow_right₀ hL1 (Nat.one_le_of_lt hm)
    rw [pow_one] at h
    linarith [mul_le_mul_of_nonneg_right (hL2.trans h) hθ.le]
  have hT := hg.rescale (c' := fun i j σ => f i 1 (u j σ)) i ht0 ht1 (fun m j σ => hf m 1 j σ)
    (fun m hm σ => ?_) fun m hm j hmj σ => ?_
  rotate_left
  · obtain rfl | rfl := Int.units_eq_one_or σ
    · simp [hdiag, ht0.le]
    · have h := (abs_le.1 (ih' m hm m le_rfl (-1))).2
      rw [hdiag] at h
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      linarith
  · have h := (abs_le.1 (ih' m hm j hmj.le σ)).2
    have h1 := hup m j hmj 1 σ
    have h2 := hup m j hmj (-1) σ
    exact abs_le.2 ⟨by linarith, by linarith [hθt2 m hm]⟩
  have hT' : NearlyTriangular fun m j σ =>
      (if m < i then (2 ^ (d + 1) * t)⁻¹ • f m 1 else g m)
        ((if j < i then 2 ^ (d + 1) * t else 1) • u j σ) := by
    convert hT using 4 with m j σ
    rw [map_smul, smul_eq_mul]
    split_ifs <;> rfl
  have hF : ∀ j, i ≤ j → ∀ σ, -(2 * θ) ≤ (f i 1 + f i (-1)) (u j σ) := fun j hj σ => by
    rw [LinearMap.add_apply]
    rcases hj.eq_or_lt with rfl | hj
    · have h1 := (abs_le.1 (hf i 1 i (-1))).1
      have h2 := (abs_le.1 (hf i (-1) i 1)).1
      obtain rfl | rfl := Int.units_eq_one_or σ <;> rw [hdiag] <;> linarith
    · linarith [hup i j hj 1 σ, hup i j hj (-1) σ]
  have h := hT'.abs_apply_le hdim (F := f i 1 + f i (-1)) (e := 2 * (2 ^ (d + 1) * t))
    (by positivity) (fun j σ => ?_) j σ
  · rw [ite_eq_right hij.not_gt, one_smul] at h
    have hL4 : L = 4 * (2 ^ (d + 1)) ^ 2 := by
      rw [hL, ← pow_mul, mul_comm (d + 1), pow_mul, pow_succ' _ (d + 1)]
      norm_num
    calc _ ≤ 4 * (2 ^ (d + 1)) ^ 2 * t / 2 := h.trans_eq (by ring)
      _ = L ^ (i.val + 1) * θ / 2 := by rw [← hL4, ht, pow_succ', mul_assoc]
  · split_ifs with hj
    · rw [map_smul, smul_eq_mul, LinearMap.add_apply]
      have h1 := (abs_le.1 (hf i 1 j σ)).1
      have h2 := (abs_le.1 (hf i (-1) j σ)).1
      linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (ht0.le.trans htl)]
    · rw [one_smul]
      linarith [hF j (not_lt.1 hj) σ]

/-- The bound for the last triangle defect of the vectors `x i σ`, in the range where the error is
small in comparison with the reference radius `R`. -/
private theorem add_sub_le_of_error_le (hdim : finrank ℝ E = d) (N : Seminorm ℝ E)
    {x : Fin d → ℤˣ → E} {R M : ℝ} (hM : 0 < M) (hMR : flagDefectConst d * M ≤ flagEta d * R)
    (hr : ∀ i σ, R / 3 ≤ N (x i σ))
    (hdef : ∀ i, N (x i 1) + N (x i (-1)) - N (x i 1 - x i (-1)) ≤ flagEta d * R + 3 * M)
    (hcross : ∀ i j, i < j → ∀ σ τ, N (x i σ - x j τ) ≤ N (x i σ) + 3 * M) :
    N (x ⊤ 1) + N (x ⊤ (-1)) - N (x ⊤ 1 - x ⊤ (-1)) ≤
      9 * (4 ^ (d + 2)) ^ d * M / (2 * R) * N (x ⊤ 1) := by
  have hη : (0 : ℝ) < flagEta d := Rat.cast_pos.2 (flagEta_pos d)
  have hC : (18 : ℝ) ≤ flagDefectConst d := by exact_mod_cast eighteen_le_flagDefectConst d
  have hMR' : 18 * M ≤ flagEta d * R := (mul_le_mul_of_nonneg_right hC hM.le).trans hMR
  have hR : 0 < R := pos_of_mul_pos_right ((by positivity : 0 < 18 * M).trans_le hMR') hη.le
  have hr0 : ∀ i σ, 0 < N (x i σ) := fun i σ => (by positivity : 0 < R / 3).trans_le (hr i σ)
  obtain ⟨g, hg⟩ := exists_nearlyTriangular N hR hMR' hr hdef hcross
  choose f hf hfx using fun i τ => N.exists_dual_le_and_apply_eq (x i τ)
  have hθd : 2 ^ (d + 1) * ((4 ^ (d + 2)) ^ d * (9 * M / R)) ≤ 1 := by
    rw [flagDefectConst_def, flagEta_def, pow_mul] at hMR
    push_cast at hMR
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), pow_add _ d 3] at hMR
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_one hR, pow_succ]
    linarith
  have h := abs_add_apply_le hdim (θ := 9 * M / R) (by positivity) hθd hg (f := f)
    (fun i τ j σ => ?_) (fun i τ => ?_) (fun i j hij τ σ => ?_) ⊤ ⊤ le_rfl 1
  · rw [LinearMap.add_apply, map_smul, map_smul, hfx, smul_eq_mul, smul_eq_mul,
      inv_mul_cancel₀ (hr0 _ _).ne', Fin.val_top, Nat.sub_add_cancel (NeZero.one_le)] at h
    have h1 := (le_abs_self _).trans h
    have h2 := (le_abs_self _).trans (hf ⊤ (-1) (x ⊤ (-1) - x ⊤ 1))
    rw [map_sub, hfx, map_sub_rev] at h2
    have h3 := mul_le_mul_of_nonneg_right h1 (hr0 ⊤ 1).le
    rw [add_mul, one_mul, mul_right_comm, inv_mul_cancel₀ (hr0 _ _).ne', one_mul] at h3
    calc _ ≤ (4 ^ (d + 2)) ^ d * (9 * M / R) / 2 * N (x ⊤ 1) := by linarith
      _ = _ := by field_simp
  · refine (hf i τ _).trans_eq ?_
    rw [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg (hr0 j σ).le,
      inv_mul_cancel₀ (hr0 j σ).ne']
  · rw [map_smul, hfx, smul_eq_mul, inv_mul_cancel₀ (hr0 i τ).ne']
  · have h1 := ((le_abs_self _).trans (hf i τ (x i τ - x j σ))).trans (hcross i j hij τ σ)
    rw [map_sub, hfx] at h1
    rw [map_smul, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ (hr0 j σ)]
    have h2 : 9 * M / R * (R / 3) = 3 * M := by field_simp; norm_num
    have h3 := mul_le_mul_of_nonneg_left (hr j σ) (by positivity : 0 ≤ 9 * M / R)
    linarith

end Norming

/-! ### Approximate flags -/

section Flag

variable {d : ℕ} [NeZero d] {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An *approximate flag* of `d` pairs of points `X_i^± = arm i (± 1)` around the point
`O = center`, for a seminorm `N`. The distances from `O` to `X_i^σ`, from `X_i^+` to `X_i^-`, and
from `X_i^σ` to `X_j^τ`, `i < j`, are known up to an error `M`. The conditions on the measured
distances compare them with the reference radius, the measured distance from `O` to the point `X^+`
of the last pair. -/
structure ApproxFlag (d : ℕ) [NeZero d] (N : Seminorm ℝ E) (M : ℝ) where
  /-- The center `O`. -/
  center : E
  /-- The points `X_i^+ = arm i 1` and `X_i^- = arm i (-1)`. -/
  arm : Fin d → ℤˣ → E
  /-- The measured distance from `O` to `X_i^σ`. -/
  radius : Fin d → ℤˣ → ℝ
  /-- The measured distance from `X_i^+` to `X_i^-`. -/
  oppDist : Fin d → ℝ
  /-- The measured distance from `X_i^σ` to `X_j^τ`; it is used only for `i < j`. -/
  crossDist : Fin d → Fin d → ℤˣ → ℤˣ → ℝ
  /-- The distances from the center are correct up to `M`. -/
  abs_radius_sub_le : ∀ i σ, |radius i σ - N (arm i σ - center)| ≤ M
  /-- The distances of opposite points are correct up to `M`. -/
  abs_oppDist_sub_le : ∀ i, |oppDist i - N (arm i 1 - arm i (-1))| ≤ M
  /-- The distances between different pairs are correct up to `M`. -/
  abs_crossDist_sub_le : ∀ i j, i < j → ∀ σ τ,
    |crossDist i j σ τ - N (arm i σ - arm j τ)| ≤ M
  /-- All points are at least at half the reference radius from the center. -/
  half_le_radius : ∀ i σ, radius ⊤ 1 / 2 ≤ radius i σ
  /-- The triangle defects are small in comparison with the reference radius. -/
  defect_le : ∀ i, radius i 1 + radius i (-1) - oppDist i ≤ flagEta d * radius ⊤ 1
  /-- A point of a later pair is not further from `X_i^σ` than the center is, up to `M`. -/
  crossDist_le : ∀ i j, i < j → ∀ σ τ, crossDist i j σ τ ≤ radius i σ + M

namespace ApproxFlag

variable {N : Seminorm ℝ E} {M : ℝ}

/-- The error of an approximate flag is nonnegative. -/
theorem error_nonneg (Φ : ApproxFlag d N M) : 0 ≤ M :=
  (abs_nonneg _).trans (Φ.abs_radius_sub_le ⊤ 1)

/-- An approximate flag is an approximate flag with a larger error. -/
def mono {M' : ℝ} (Φ : ApproxFlag d N M) (h : M ≤ M') : ApproxFlag d N M' where
  center := Φ.center
  arm := Φ.arm
  radius := Φ.radius
  oppDist := Φ.oppDist
  crossDist := Φ.crossDist
  abs_radius_sub_le i σ := (Φ.abs_radius_sub_le i σ).trans h
  abs_oppDist_sub_le i := (Φ.abs_oppDist_sub_le i).trans h
  abs_crossDist_sub_le i j hij σ τ := (Φ.abs_crossDist_sub_le i j hij σ τ).trans h
  half_le_radius := Φ.half_le_radius
  defect_le := Φ.defect_le
  crossDist_le i j hij σ τ := (Φ.crossDist_le i j hij σ τ).trans (by gcongr)

end ApproxFlag

/-- The bound of `flag_defect_le` for a positive error. -/
private theorem flag_defect_le_of_pos (hdim : finrank ℝ E = d) {N : Seminorm ℝ E} {M : ℝ}
    (hM : 0 < M) (Φ : ApproxFlag d N M) :
    Φ.radius ⊤ 1 + Φ.radius ⊤ (-1) - Φ.oppDist ⊤ ≤ flagDefectConst d * M := by
  set R := Φ.radius ⊤ 1 with hR
  rcases le_total (flagEta d * R) (flagDefectConst d * M) with h | h
  · exact (Φ.defect_le ⊤).trans h
  have hη : (0 : ℝ) < flagEta d := Rat.cast_pos.2 (flagEta_pos d)
  have hC : (18 : ℝ) ≤ flagDefectConst d := by exact_mod_cast eighteen_le_flagDefectConst d
  have hη1 : (flagEta d : ℝ) ≤ 1 := by exact_mod_cast flagEta_le_one d
  have h18 : 18 * M ≤ flagEta d * R := (mul_le_mul_of_nonneg_right hC hM.le).trans h
  have hR0 : 0 < R := pos_of_mul_pos_right ((by positivity : 0 < 18 * M).trans_le h18) hη.le
  have hMR : 18 * M ≤ R := h18.trans (mul_le_of_le_one_left hR0.le hη1)
  have hrad i σ := abs_le.1 (Φ.abs_radius_sub_le i σ)
  have hopp i := abs_le.1 (Φ.abs_oppDist_sub_le i)
  have key := add_sub_le_of_error_le hdim N (x := fun i σ => Φ.arm i σ - Φ.center) hM h
    (fun i σ => by linarith [(hrad i σ).2, Φ.half_le_radius i σ])
    (fun i => by
      rw [sub_sub_sub_cancel_right]
      linarith [(hrad i 1).1, (hrad i (-1)).1, (hopp i).2, Φ.defect_le i])
    (fun i j hij σ τ => by
      rw [sub_sub_sub_cancel_right]
      linarith [(hrad i σ).2, (abs_le.1 (Φ.abs_crossDist_sub_le i j hij σ τ)).1,
        Φ.crossDist_le i j hij σ τ])
  rw [sub_sub_sub_cancel_right] at key
  have hL : (3 : ℝ) ≤ (4 ^ (d + 2)) ^ d := by
    rw [← pow_mul]
    calc (3 : ℝ) ≤ 4 ^ 1 := by norm_num
      _ ≤ 4 ^ ((d + 2) * d) := pow_le_pow_right₀ (by norm_num)
          (Nat.mul_pos (by omega) (NeZero.pos d))
  have hr : N (Φ.arm ⊤ 1 - Φ.center) ≤ 10 / 9 * R := by linarith [(hrad ⊤ 1).1]
  have h5 : 9 * (4 ^ (d + 2)) ^ d * M / (2 * R) * N (Φ.arm ⊤ 1 - Φ.center) ≤
      5 * ((4 ^ (d + 2)) ^ d * M) :=
    (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (by field_simp; norm_num)
  have h6 : (flagDefectConst d : ℝ) * M = 6 * ((4 ^ (d + 2)) ^ d * M) := by
    rw [flagDefectConst_def, pow_mul]
    push_cast
    ring
  rw [h6]
  linarith [mul_le_mul_of_nonneg_right hL hM.le, (hrad ⊤ 1).2, (hrad ⊤ (-1)).2, (hopp ⊤).1]

/-- **The last triangle defect of an approximate flag** in a space of dimension `d` is at most a
multiple of the error, with a constant that depends only on `d`. -/
theorem flag_defect_le (hdim : finrank ℝ E = d) {N : Seminorm ℝ E} {M : ℝ}
    (Φ : ApproxFlag d N M) :
    Φ.radius ⊤ 1 + Φ.radius ⊤ (-1) - Φ.oppDist ⊤ ≤ flagDefectConst d * M := by
  have hC : (0 : ℝ) < flagDefectConst d := Nat.cast_pos.2 (flagDefectConst_pos d)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := flag_defect_le_of_pos hdim (add_pos_of_nonneg_of_pos Φ.error_nonneg (div_pos hε hC))
    (Φ.mono (le_add_of_nonneg_right (div_pos hε hC).le))
  rwa [mul_add, mul_div_cancel₀ _ hC.ne'] at h

end Flag

end Percolation
