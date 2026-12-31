/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.IntegerTest.Projections
public import PosetLaws.Tools.Probability.LipschitzCov

/-!
# Conditional factorization: the covariance of the summed projected chances

Conditional factorization, first step: the covariance of the summed projected chances
(GUIDE.md §6.7, (9)).

For a setup with small `t` and distinct types `i, j, k`, the sums `U = ∑ₐ Uᵢⱼᵃ` and
`V = ∑ₐ Uᵢₖᵃ` of the projected chances of `i` against its two opponents have
`Cov(U, V) = O(t² √t)` (`cov_sum_U_le`), and partial sums over sets of signs have covariance
between `0` and `Cov(U, V)` (`cov_sum_U_mem`).

Route: `Cov(U, V) = E[(U - Gⱼ) V] - (E U - pⱼ) E V + Cov(Gⱼ, V)`. On both opponent guards,
Cauchy–Schwarz with the square bound (7) gives `E[(U - Gⱼ) V GⱼGₖ] = O(t² √t)`; off them only
the leakage (6) remains. `E U - pⱼ = O(t²)` by the count tail, and `Cov(Gⱼ, V) = O(t⁹⁹)` by
(6). Also the partial-sum forms of the leakage and of the guard covariances, used by the
conditioning step.
-/

@[expose] public section

namespace PosetLaws.Undecidability.IntegerTest

open Finset BernoulliCube PosetLaws.Tools Filter

namespace Fact

/-! ### Partial sums of projected chances -/

/-- A sum over a set of signs of terms at most `c ≥ 0` is at most `3 c`. -/
theorem sum_le_three_mul {A : Finset (Fin 3)} {f : Fin 3 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a, f a ≤ c) : ∑ a ∈ A, f a ≤ 3 * c := by
  refine (sum_le_card_nsmul A f c fun a _ => h a).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (card_le_univ A).trans_eq (Fintype.card_fin 3)) hc

/-- Leakage of a partial sum off the opponent guard. -/
theorem E_sum_U_mul_one_sub_G_le (σ : Setup) (ht : σ.t ≤ 1) (i j : Fin 3) (A : Finset (Fin 3))
    {c : ℝ} (h : ∀ a, bernExp σ.p (fun x => σ.U i j a x * (1 - σ.G j x)) ≤ c) :
    bernExp σ.p (fun x => (∑ a ∈ A, σ.U i j a x) * (1 - σ.G j x)) ≤ 3 * c := by
  have hc : 0 ≤ c := (bernExp_nonneg σ.isBias fun x => mul_nonneg (σ.U_mem_Icc ht i j 0 x).1
    (sub_nonneg.2 (σ.G_mem_Icc j x).2)).trans (h 0)
  simp only [sum_mul]
  rw [bernExp_finset_sum]
  exact sum_le_three_mul hc h

/-- Covariance of a guard with a partial sum. -/
theorem cov_G_sum_U_mem (σ : Setup) (i j l : Fin 3) (A : Finset (Fin 3)) {c : ℝ}
    (h : ∀ a, bernCov σ.p (σ.G l) (σ.U i j a) ≤ c) :
    0 ≤ bernCov σ.p (σ.G l) (fun x => ∑ a ∈ A, σ.U i j a x) ∧
      bernCov σ.p (σ.G l) (fun x => ∑ a ∈ A, σ.U i j a x) ≤ 3 * c := by
  have hge : ∀ a, 0 ≤ bernCov σ.p (σ.G l) (σ.U i j a) := fun a =>
    bernCov_nonneg σ.isBias (σ.monotone_G l) (σ.monotone_U i j a)
  rw [bernCov_finset_sum_right]
  exact ⟨sum_nonneg fun a _ => hge a, sum_le_three_mul ((hge 0).trans (h 0)) h⟩

/-- Partial sums have covariance between zero and that of the full sums. -/
theorem cov_sum_U_mem (σ : Setup) (i j k : Fin 3) (A A' : Finset (Fin 3)) :
    0 ≤ bernCov σ.p (fun x => ∑ a ∈ A, σ.U i j a x) (fun x => ∑ a ∈ A', σ.U i k a x) ∧
      bernCov σ.p (fun x => ∑ a ∈ A, σ.U i j a x) (fun x => ∑ a ∈ A', σ.U i k a x) ≤
        bernCov σ.p (fun x => ∑ a, σ.U i j a x) (fun x => ∑ a, σ.U i k a x) := by
  have hsub : ∀ (l : Fin 3) (S : Finset (Fin 3)),
      Monotone fun x => (∑ a, σ.U i l a x) - ∑ a ∈ S, σ.U i l a x := fun l S x y h => by
    simp only [← sum_sdiff_eq_sub (subset_univ S)]
    exact sum_le_sum fun a _ => σ.monotone_U i l a h
  exact bernCov_mem_of_le σ.isBias (σ.monotone_sum_U i j A) (σ.monotone_sum_U i k A')
    (σ.monotone_sum_U i j univ) (hsub j A) (hsub k A')

/-! ### The unconditional covariance of the full sums on one setup -/

/-- `Cov(U, V) = E[(U - Gⱼ) V] - (E U - pⱼ) E V + Cov(Gⱼ, V)`. -/
theorem bernCov_eq_sub_G (σ : Setup) (j : Fin 3) (U V : (Fin σ.n → Bool) → ℝ) :
    bernCov σ.p U V = bernExp σ.p (fun x => (U x - σ.G j x) * V x) -
      (bernExp σ.p U - σ.pr j) * bernExp σ.p V + bernCov σ.p (σ.G j) V := by
  rw [bernExp_mul_eq_bernCov_add, bernCov_sub_left, bernExp_sub, Setup.pr]
  ring

/-- The mean of a full sum: `E U - pⱼ = O(t²)`, from
`pᵢ (E U - pⱼ) = E[∑ B - GᵢGⱼ] + Cov(Gᵢ, Gⱼ)`. -/
theorem abs_E_sum_U_sub_pr_le (σ : Setup) {i j : Fin 3} {c : ℝ} (hpr : σ.t / 2 ≤ σ.pr i)
    (hEU : ∀ a, σ.pr i * bernExp σ.p (σ.U i j a) = bernExp σ.p (σ.B i j a))
    (htail : bernExp σ.p (fun x => |∑ a, σ.B i j a x - σ.G i x * σ.G j x|) ≤ c * σ.t ^ 3)
    (hcov : |bernCov σ.p (σ.G i) (σ.G j)| ≤ c * σ.t ^ 3) :
    |bernExp σ.p (fun x => ∑ a, σ.U i j a x) - σ.pr j| ≤ 4 * c * σ.t ^ 2 := by
  have key : σ.pr i * (bernExp σ.p (fun x => ∑ a, σ.U i j a x) - σ.pr j) =
      bernExp σ.p (fun x => ∑ a, σ.B i j a x - σ.G i x * σ.G j x) +
        bernCov σ.p (σ.G i) (σ.G j) := by
    rw [bernExp_sub, σ.bernExp_G_mul, bernExp_finset_sum, bernExp_finset_sum, mul_sub, mul_sum]
    simp only [hEU]
    unfold Setup.pr
    ring
  have h2 : |σ.pr i * (bernExp σ.p (fun x => ∑ a, σ.U i j a x) - σ.pr j)| ≤ 2 * c * σ.t ^ 3 := by
    rw [key]
    linarith [abs_add_le (bernExp σ.p (fun x => ∑ a, σ.B i j a x - σ.G i x * σ.G j x))
      (bernCov σ.p (σ.G i) (σ.G j)), (abs_bernExp_le σ.isBias fun x => le_rfl).trans htail]
  rw [abs_mul, abs_of_pos ((half_pos σ.t_pos).trans_le hpr)] at h2
  refine le_of_mul_le_mul_left ?_ (half_pos σ.t_pos)
  linarith [mul_le_mul_of_nonneg_right hpr
    (abs_nonneg (bernExp σ.p (fun x => ∑ a, σ.U i j a x) - σ.pr j))]

/-- Cauchy–Schwarz with the square bound on both opponent guards. -/
theorem abs_E_sub_mul_GG_le (σ : Setup) (ht : σ.t ≤ 1) (i j k : Fin 3) {c : ℝ}
    (hsq : bernExp σ.p (fun x => σ.G k x * (∑ a, σ.U i j a x - σ.G j x) ^ 2) ≤ c * σ.t ^ 3)
    (hGG : bernExp σ.p (fun x => σ.G j x * σ.G k x) ≤ c * σ.t ^ 2) :
    |bernExp σ.p (fun x => (∑ a, σ.U i j a x - σ.G j x) * (∑ a, σ.U i k a x) *
      (σ.G j x * σ.G k x))| ≤ 3 * c * σ.t ^ 2 * √σ.t := by
  have hp := σ.isBias
  have hGG0 : ∀ x, 0 ≤ σ.G j x * σ.G k x := fun x =>
    mul_nonneg (σ.G_mem_Icc j x).1 (σ.G_mem_Icc k x).1
  have hc : 0 ≤ c :=
    nonneg_of_mul_nonneg_left ((bernExp_nonneg hp hGG0).trans hGG) (pow_pos σ.t_pos 2)
  have e1 : bernExp σ.p (fun x => (∑ a, σ.U i j a x - σ.G j x) * (∑ a, σ.U i k a x) *
      (σ.G j x * σ.G k x)) = bernExp σ.p (fun x => σ.G k x * (∑ a, σ.U i j a x - σ.G j x) *
      (σ.G j x * σ.G k x * ∑ a, σ.U i k a x)) :=
    bernExp_congr _ fun x => by
      linear_combination (-(∑ a, σ.U i j a x - σ.G j x) * (∑ a, σ.U i k a x) * σ.G j x) *
        σ.G_mul_self k x
  have hA : bernExp σ.p (fun x => (σ.G k x * (∑ a, σ.U i j a x - σ.G j x)) ^ 2) ≤
      c * σ.t ^ 3 :=
    (bernExp_congr _ fun x => by
      linear_combination (∑ a, σ.U i j a x - σ.G j x) ^ 2 * σ.G_mul_self k x).trans_le hsq
  have hB : bernExp σ.p (fun x => (σ.G j x * σ.G k x * ∑ a, σ.U i k a x) ^ 2) ≤
      9 * (c * σ.t ^ 2) := by
    refine (bernExp_mono hp (g := fun x => 9 * (σ.G j x * σ.G k x)) fun x => ?_).trans ?_
    · obtain ⟨hV0, hV3⟩ := σ.sum_U_mem_Icc ht i k univ x
      have hjk : (σ.G j x * σ.G k x) ^ 2 = σ.G j x * σ.G k x := by
        linear_combination σ.G k x ^ 2 * σ.G_mul_self j x + σ.G j x * σ.G_mul_self k x
      rw [mul_pow, hjk, mul_comm 9]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (hGG0 x)
    · rw [bernExp_const_mul]
      linarith
  have hCS := (bernExp_mul_sq_le hp (fun x => σ.G k x * (∑ a, σ.U i j a x - σ.G j x))
    (fun x => σ.G j x * σ.G k x * ∑ a, σ.U i k a x)).trans
    (mul_le_mul hA hB (bernExp_nonneg hp fun x => sq_nonneg _)
      (mul_nonneg hc (pow_pos σ.t_pos 3).le))
  rw [e1]
  refine abs_le_of_sq_le_sq (hCS.trans_eq ?_) (by positivity)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt σ.t_pos.le]
  ring

/-- Off both opponent guards only leakage remains. -/
theorem abs_E_sub_mul_sub_GG_le (σ : Setup) (ht : σ.t ≤ 1) (i j k : Fin 3) {c : ℝ}
    (hleak : ∀ a, bernExp σ.p (fun x => σ.U i j a x * (1 - σ.G j x)) ≤ c)
    (hleak' : ∀ a, bernExp σ.p (fun x => σ.U i k a x * (1 - σ.G k x)) ≤ c) :
    |bernExp σ.p (fun x => (∑ a, σ.U i j a x - σ.G j x) * (∑ a, σ.U i k a x)) -
      bernExp σ.p (fun x => (∑ a, σ.U i j a x - σ.G j x) * (∑ a, σ.U i k a x) *
        (σ.G j x * σ.G k x))| ≤ 18 * c := by
  rw [← bernExp_sub]
  refine (abs_bernExp_le σ.isBias (g := fun x => 3 * ((∑ a, σ.U i j a x) * (1 - σ.G j x)) +
    3 * ((∑ a, σ.U i k a x) * (1 - σ.G k x))) fun x => ?_).trans ?_
  · obtain ⟨hu0, hu3⟩ := σ.sum_U_mem_Icc ht i j univ x
    obtain ⟨hv0, hv3⟩ := σ.sum_U_mem_Icc ht i k univ x
    have h1 := mul_nonneg hu0 hv0
    have h2 := mul_nonneg (sub_nonneg.2 hu3) hv0
    have h3 := mul_nonneg hu0 (sub_nonneg.2 hv3)
    rcases σ.G_eq_zero_or_one j x with hj | hj <;> rcases σ.G_eq_zero_or_one k x with hk | hk <;>
      rw [hj, hk, abs_le] <;> constructor <;> linarith
  · rw [bernExp_add, bernExp_const_mul, bernExp_const_mul]
    linarith [E_sum_U_mul_one_sub_G_le σ ht i j univ hleak,
      E_sum_U_mul_one_sub_G_le σ ht i k univ hleak']

end Fact

/-- The unconditional covariance of the full sums: `Cov(U, V) = O(t² √t)`. -/
theorem cov_sum_U_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    bernCov σ.p (fun x => ∑ a, σ.U i j a x) (fun x => ∑ a, σ.U i k a x) ≤
      2 ^ 26 * σ.t ^ 2 * √σ.t := by
  -- one constant for all error terms: `C = 1658 + 198 + 6 + 4`
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1866 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; norm_num
  filter_upwards [cov_G_U_other_le, E_U_mul_one_sub_G_le, E_G_mul_sum_U_sub_sq_le, E_tail_le,
    pr_mul_E_U, eventually_t_le_one, eventually_pr_bounds] with
    σ h₁ h₂ h₃ h₅ hEU ht hpr i j k hij hik hjk
  have hK := cov_guard_bounds σ
  have ht0 := σ.t_pos.le
  -- `K tⁿ ≤ K t² √t` for `n ≥ 3`, and `K tⁿ ≤ C tᵐ` for `0 ≤ K ≤ C`, `m ≤ n`
  have hs : ∀ (K : ℝ) (n : ℕ), 0 ≤ K → 2 < n → K * σ.t ^ n ≤ K * (σ.t ^ 2 * √σ.t) :=
    fun K n hK hn => mul_le_mul_of_nonneg_left (pow_le_pow_mul_sqrt ht0 ht hn) hK
  have hup : ∀ {K : ℝ} {m n : ℕ}, K ≤ 1866 → m ≤ n → K * σ.t ^ n ≤ C * σ.t ^ m := fun hK hmn =>
    mul_le_mul (hK.trans_eq hC.symm) (pow_le_pow_of_le_one ht0 ht hmn) (by positivity) hC0
  -- the guard-pair mass and the means of the full sums
  have hGG : bernExp σ.p (fun x => σ.G j x * σ.G k x) ≤ C * σ.t ^ 2 := by
    have e : bernExp σ.p (fun x => σ.G j x * σ.G k x) =
        bernCov σ.p (σ.G j) (σ.G k) + σ.pr j * σ.pr k := σ.bernExp_G_mul j (σ.G k)
    have := mul_le_mul (hpr j).2 (hpr k).2 (σ.pr_nonneg k) (by positivity)
    linarith [(le_abs_self _).trans ((hK.1 j k hjk).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht0 ht (by norm_num : 2 ≤ 100)) (by norm_num))),
      mul_le_mul_of_nonneg_right (by linarith : 6 + 4 ≤ C) (sq_nonneg σ.t)]
  have hm : ∀ l, i ≠ l →
      |bernExp σ.p (fun x => ∑ a, σ.U i l a x) - σ.pr l| ≤ 4 * C * σ.t ^ 2 := fun l hil => by
    obtain ⟨m, hmi, hml⟩ := Fin.exists_ne_and_ne_of_two_lt i l (by norm_num)
    exact Fact.abs_E_sum_U_sub_pr_le σ (hpr i).1 (fun a => hEU i l a)
      ((h₅ i l m hil hmi.symm hml.symm).1.trans (hup (by norm_num) le_rfl))
      ((hK.1 i l hil).trans (hup (by norm_num) (by norm_num)))
  -- the four terms of `Cov(U, V) = E[(U - Gⱼ) V] - (E U - pⱼ) E V + Cov(Gⱼ, V)`
  have e3 := abs_le.1 (Fact.abs_E_sub_mul_GG_le σ ht i j k
    ((h₃ i j k hij hik hjk).trans (hup (by norm_num) le_rfl)) hGG)
  have e4 := abs_le.1 (Fact.abs_E_sub_mul_sub_GG_le σ ht i j k (fun a => h₂ i j a hij)
    fun a => h₂ i k a hik)
  have hV0 : 0 ≤ bernExp σ.p (fun x => ∑ a, σ.U i k a x) :=
    bernExp_nonneg σ.isBias fun x => (σ.sum_U_mem_Icc ht i k univ x).1
  have hVle : bernExp σ.p (fun x => ∑ a, σ.U i k a x) ≤ 2 * σ.t + 4 * C * σ.t ^ 2 := by
    linarith [(abs_le.1 (hm k hik)).2, (hpr k).2]
  have hprod : -((bernExp σ.p (fun x => ∑ a, σ.U i j a x) - σ.pr j) *
      bernExp σ.p (fun x => ∑ a, σ.U i k a x)) ≤
        4 * C * σ.t ^ 2 * (2 * σ.t + 4 * C * σ.t ^ 2) := by
    rw [← neg_mul]
    exact mul_le_mul ((neg_le_abs _).trans (hm j hij)) hVle hV0 (by positivity)
  have hGV := (Fact.cov_G_sum_U_mem σ i k j univ fun a => h₁ i k j a hik hij hjk.symm).2
  rw [Fact.bernCov_eq_sub_G σ j]
  refine le_trans (b := (3 * 12 + 18 * 12 + 11 * C + 16 * C ^ 2) * (σ.t ^ 2 * √σ.t)) ?_ ?_
  · linarith [hs 12 99 (by norm_num) (by norm_num), hs 12 69 (by norm_num) (by norm_num),
      mul_le_mul_of_nonneg_left (pow_le_pow_mul_sqrt ht0 ht (by norm_num : 2 < 3)) hC0,
      mul_le_mul_of_nonneg_left (pow_le_pow_mul_sqrt ht0 ht (by norm_num : 2 < 4)) (sq_nonneg C)]
  · rw [mul_assoc, hC]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end PosetLaws.Undecidability.IntegerTest
