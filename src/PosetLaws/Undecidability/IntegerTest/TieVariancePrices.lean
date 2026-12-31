/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.IntegerTest.TieVarianceBasic
public import PosetLaws.Undecidability.IntegerTest.Projections

/-!
# The projected redraw prices

Outline: GUIDE.md §6.7.

Statement in words: for a setup with small `t` and distinct types `i, j, k`, the ten projected
prices `E_H[D_a Uᵢⱼᵘ Uᵢₖᵛ]` of the price list (`D_a`: the opponents `j, k` present with the
unique sign `a`) sum to at most the reference redraw price `(1 - s)(1 + 3s)(1 - 2s)/6` plus
`O(t)`, uniformly in `s`.

Route: `D_a = D⁺ - D⁻` with `D⁺` the flag and `D⁻` the flag with another sign, both
increasing; for an increasing `0 ≤ J ≤ 1` the test `D_a J + D⁻` is increasing, so the lower
residual of the projection at `D_a J` loses at most `L Cov(Gᵢ, D⁻) = O(t⁷⁰)`. Applied with
`J = Bᵢₖᵛ` and then with `J = Uᵢⱼᵘ` it gives
`pᵢ² E[D_a Uᵢⱼᵘ Uᵢₖᵛ] ≤ E[D_a Bᵢⱼᵘ Bᵢₖᵛ] + O(t⁷⁰)`; conditioning on `H` costs `O(t²⁹)` by the
product covariance bound and association; the summed flags are the price function, whose mean
is at most `t⁴` times the reference price plus `O(t⁵)`, and `pᵢ E H = t⁴ + O(t⁵)`.
-/

@[expose] public section

namespace PosetLaws.Undecidability.IntegerTest.Tie

open Finset BernoulliCube PosetLaws.Tools Filter

/-- The projected price `E_H[D_a Uᵢⱼᵘ Uᵢₖᵛ]`, where `D_a` is the event that the opponents
`j, k` are present with the unique sign `a`. -/
noncomputable def price (σ : Setup) (i j k a u v : Fin 3) : ℝ :=
  σ.EH fun x => σ.rd (uniq j k a) x * σ.U i j u x * σ.U i k v x

/-- The ten priced triples, grouped by the strictly lowest and the strictly highest extreme. -/
theorem sum_map_doubleReports (g : Fin 3 × Fin 3 × Fin 3 → ℝ) :
    (doubleReports.map g).sum =
      (g (0, 0, 1) + g (0, 0, 2) + g (2, 1, 0) + g (2, 2, 0) + g (1, 0, 2)) +
        (g (2, 2, 1) + g (2, 2, 0) + g (0, 1, 2) + g (0, 0, 2) + g (1, 2, 0)) := by
  simp only [doubleReports, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-! ### The residual at `D_a J` -/

/-- The test `D_a J + D⁻` is increasing. -/
theorem monotone_uniq_mul_add (σ : Setup) (j k a : Fin 3) {J : (Fin σ.n → Bool) → ℝ}
    (hJ : Monotone J) (hJ01 : ∀ x, 0 ≤ J x ∧ J x ≤ 1) :
    Monotone fun x =>
      σ.rd (uniq j k a) x * J x + σ.rd (fun y => flag j k a y - uniq j k a y) x := by
  intro x x' h
  have hm := σ.monotone_rd (monotone_flag_sub_uniq j k a) h
  have hu' := uniq_mem_Icc j k a (σ.f x')
  have hf := monotone_flag j k a (σ.monotone h)
  simp only [Setup.rd] at hm ⊢
  rcases uniq_eq_zero_or_one j k a (σ.f x) with h0 | h1
  · rw [h0] at hm ⊢
    linarith [mul_nonneg hu'.1 (hJ01 x').1]
  · have hf₁ := uniq_le_flag j k a (σ.f x)
    rw [h1] at hm hf₁ ⊢
    linarith [mul_le_of_le_one_left (sub_nonneg.2 (hJ01 x').2) hu'.2, hJ h,
      (flag_mem_Icc j k a (σ.f x')).2]

/-- The lower residual of the projection tested at `D_a J` loses at most `L Cov(Gᵢ, D⁻)`. -/
theorem neg_le_E_sub_P_mul (σ : Setup) (i m u j k a : Fin 3) {J : (Fin σ.n → Bool) → ℝ}
    (hJ : Monotone J) (hJ01 : ∀ x, 0 ≤ J x ∧ J x ≤ 1) :
    -(σ.L * bernCov σ.p (σ.G i) (σ.rd fun y => flag j k a y - uniq j k a y)) ≤
      bernExp σ.p (fun x => (σ.B i m u x - σ.P i m u x) * (σ.rd (uniq j k a) x * J x)) := by
  have h₁ := Proj.residual_nonneg σ i m u (monotone_uniq_mul_add σ j k a hJ hJ01)
  have h₂ := Proj.residual_le σ i m u (σ.monotone_rd (monotone_flag_sub_uniq j k a))
  simp only [mul_add, bernExp_add] at h₁
  linarith

/-- Two residuals: `pᵢ² E[D_a Uᵢⱼᵘ Uᵢₖᵛ] ≤ E[D_a Bᵢⱼᵘ Bᵢₖᵛ] + (1 + pᵢ) L Cov(Gᵢ, D⁻)`. -/
theorem pr_sq_mul_E_le (σ : Setup) (ht : σ.t ≤ 1) {i : Fin 3} (hpr : 0 < σ.pr i)
    (j k a u v : Fin 3) :
    σ.pr i ^ 2 * bernExp σ.p (fun x => σ.rd (uniq j k a) x * σ.U i j u x * σ.U i k v x) ≤
      bernExp σ.p (σ.rd fun y => uniq j k a y * flag i j u y * flag i k v y) +
        (1 + σ.pr i) *
          (σ.L * bernCov σ.p (σ.G i) (σ.rd fun y => flag j k a y - uniq j k a y)) := by
  have h₁ := neg_le_E_sub_P_mul σ i j u j k a (σ.monotone_B i k v) (σ.B_mem_Icc i k v)
  have h₂ := mul_le_mul_of_nonneg_left
    (neg_le_E_sub_P_mul σ i k v j k a (σ.monotone_U i j u) (σ.U_mem_Icc ht i j u)) hpr.le
  have hP : ∀ m w x, σ.P i m w x = σ.pr i * σ.U i m w x := fun m w x =>
    (Proj.pr_mul_U σ i m w hpr x).symm
  have e : bernExp σ.p (σ.rd fun y => uniq j k a y * flag i j u y * flag i k v y) =
      bernExp σ.p (fun x => (σ.B i j u x - σ.P i j u x) * (σ.rd (uniq j k a) x * σ.B i k v x)) +
        σ.pr i * bernExp σ.p
          (fun x => (σ.B i k v x - σ.P i k v x) * (σ.rd (uniq j k a) x * σ.U i j u x)) +
        σ.pr i ^ 2 *
          bernExp σ.p (fun x => σ.rd (uniq j k a) x * σ.U i j u x * σ.U i k v x) := by
    rw [← bernExp_const_mul, ← bernExp_const_mul, ← bernExp_add, ← bernExp_add]
    refine bernExp_congr _ fun x => ?_
    simp only [hP, Setup.B, Setup.rd]
    ring
  linear_combination h₁ + h₂ - e

/-! ### Conditioning on all three types -/

/-- `E[H D_a U V] ≤ pᵢ E[D_a U V] + Cov(Gᵢ, D⁺) + Cov(Gᵢ, U) + Cov(Gᵢ, V)`. -/
theorem E_H_mul_le (σ : Setup) (ht : σ.t ≤ 1) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (a u v : Fin 3) :
    bernExp σ.p (fun x => σ.H x * (σ.rd (uniq j k a) x * σ.U i j u x * σ.U i k v x)) ≤
      σ.pr i * bernExp σ.p (fun x => σ.rd (uniq j k a) x * σ.U i j u x * σ.U i k v x) +
        (bernCov σ.p (σ.G i) (σ.B j k a) + bernCov σ.p (σ.G i) (σ.U i j u) +
          bernCov σ.p (σ.G i) (σ.U i k v)) := by
  have hp := σ.isBias
  have hU01 := σ.U_mem_Icc ht i j u
  have hV01 := σ.U_mem_Icc ht i k v
  have hUV : Monotone fun x => σ.U i j u x * σ.U i k v x :=
    (σ.monotone_U i j u).mul (σ.monotone_U i k v) (fun x => (hU01 x).1) fun x => (hV01 x).1
  -- on the unique-sign event `H = Gᵢ`
  have e₁ : bernExp σ.p (fun x => σ.H x * (σ.rd (uniq j k a) x * σ.U i j u x * σ.U i k v x)) =
      bernExp σ.p (fun x => σ.G i x * (σ.rd (uniq j k a) x * σ.U i j u x * σ.U i k v x)) :=
    bernExp_congr _ fun x => by
      linear_combination (σ.U i j u x * σ.U i k v x) * σ.H_mul_rd_uniq hij hik hjk a x
  -- `D_a = D⁺ - D⁻`
  have e₂ : bernCov σ.p (σ.G i) (fun x => σ.rd (uniq j k a) x * σ.U i j u x * σ.U i k v x) =
      bernCov σ.p (σ.G i) (fun x => σ.B j k a x * (σ.U i j u x * σ.U i k v x)) -
        bernCov σ.p (σ.G i) (fun x => σ.rd (fun y => flag j k a y - uniq j k a y) x *
          (σ.U i j u x * σ.U i k v x)) := by
    rw [← bernCov_sub_right]
    congr 1
    funext x
    simp only [Setup.B, Setup.rd]
    ring
  have c₁ := bernCov_mul_le_right hp (σ.monotone_B j k a) hUV (σ.monotone_G i)
    (σ.B_mem_Icc j k a) fun x => unitInterval.mul_mem (hU01 x) (hV01 x)
  have c₂ := bernCov_mul_le_right hp (σ.monotone_U i j u) (σ.monotone_U i k v) (σ.monotone_G i)
    hU01 hV01
  have c₃ : 0 ≤ bernCov σ.p (σ.G i) (fun x => σ.rd (fun y => flag j k a y - uniq j k a y) x *
      (σ.U i j u x * σ.U i k v x)) := bernCov_nonneg hp (σ.monotone_G i)
    ((σ.monotone_rd (monotone_flag_sub_uniq j k a)).mul hUV
      (fun x => (flag_sub_uniq_mem_Icc j k a (σ.f x)).1)
      fun x => mul_nonneg (hU01 x).1 (hV01 x).1)
  rw [e₁, bernExp_mul_eq_bernCov_add, e₂, show bernExp σ.p (σ.G i) = σ.pr i from rfl]
  linarith

/-- `Cov(Gᵢ, φ(Y_{jk})) ≤ 6 t¹⁰⁰` for a bounded function of the pair `{j, k}`. -/
theorem cov_G_rd_le (σ : Setup) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {φ : Cube 12 → ℝ} (hφ : PairDep j k φ) (h1 : ∀ y, |φ y| ≤ 1) :
    bernCov σ.p (σ.G i) (σ.rd φ) ≤ 6 * σ.t ^ 100 :=
  (le_abs_self _).trans (abs_cov_G_rd_le σ hjk hij.symm hik.symm hφ h1)

/-- One price against its flag expectation, up to `O(t⁵)`. -/
theorem price_mul_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∀ a u v : Fin 3, price σ i j k a u v * (σ.pr i * bernExp σ.p σ.H) ≤
      bernExp σ.p (σ.rd fun y => uniq j k a y * flag i j u y * flag i k v y) + 34 * σ.t ^ 5 := by
  filter_upwards [cov_G_U_self_le, eventually_pr_bounds, eventually_E_H_bounds,
    eventually_t_le_one] with σ hu hp hH ht i j k hij hik hjk a u v
  have ht0 := σ.t_pos
  have hpr0 : 0 < σ.pr i := lt_of_lt_of_le (by positivity) (hp i).1
  have hH0 : 0 < bernExp σ.p σ.H := lt_of_lt_of_le (by positivity) hH.1
  have h₁ := mul_le_mul_of_nonneg_left (E_H_mul_le σ ht hij hik hjk a u v) hpr0.le
  have h₂ := pr_sq_mul_E_le σ ht hpr0 j k a u v
  have e : price σ i j k a u v * (σ.pr i * bernExp σ.p σ.H) = σ.pr i *
      bernExp σ.p (fun x => σ.H x * (σ.rd (uniq j k a) x * σ.U i j u x * σ.U i k v x)) := by
    rw [price, Setup.EH, bernCondExp]
    field_simp
  -- the error terms
  have hDm := cov_G_rd_le σ hij hik hjk ((pairDep_flag j k a).sub (pairDep_uniq j k a)) fun y =>
    abs_le.2 ⟨by linarith [(flag_sub_uniq_mem_Icc j k a y).1], (flag_sub_uniq_mem_Icc j k a y).2⟩
  have hDp : bernCov σ.p (σ.G i) (σ.B j k a) ≤ 6 * σ.t ^ 100 :=
    cov_G_rd_le σ hij hik hjk (pairDep_flag j k a) (abs_flag_le j k a)
  have hU := hu i j u
  have hV := hu i k v
  have hL : σ.L * σ.t ^ 100 = σ.t ^ 70 := by
    rw [Setup.L]
    field_simp
  have hT₁ : (1 + σ.pr i) * (σ.L * bernCov σ.p (σ.G i)
      (σ.rd fun y => flag j k a y - uniq j k a y)) ≤ 3 * (6 * σ.t ^ 5) := by
    have h₀ := bernCov_nonneg σ.isBias (σ.monotone_G i)
      (σ.monotone_rd (monotone_flag_sub_uniq j k a))
    have h₃ : σ.L * bernCov σ.p (σ.G i) (σ.rd fun y => flag j k a y - uniq j k a y) ≤
        6 * σ.t ^ 70 := by
      rw [← hL, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hDm σ.L_pos.le
    calc _ ≤ 3 * (6 * σ.t ^ 70) :=
          mul_le_mul (show 1 + σ.pr i ≤ 3 by linarith [(hp i).2]) h₃
            (mul_nonneg σ.L_pos.le h₀) zero_le_three
      _ ≤ 3 * (6 * σ.t ^ 5) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one ht0.le ht (by norm_num : 5 ≤ 70)) (by norm_num)) zero_le_three
  have hT₂ : σ.pr i * (bernCov σ.p (σ.G i) (σ.B j k a) + bernCov σ.p (σ.G i) (σ.U i j u) +
      bernCov σ.p (σ.G i) (σ.U i k v)) ≤ 16 * σ.t ^ 5 := by
    have hB : bernCov σ.p (σ.G i) (σ.B j k a) + bernCov σ.p (σ.G i) (σ.U i j u) +
        bernCov σ.p (σ.G i) (σ.U i k v) ≤ 6 * σ.t ^ 100 + 2 * σ.t ^ 29 := by
      linarith
    have h101 : σ.t * σ.t ^ 100 ≤ σ.t ^ 5 := by
      rw [← pow_succ']
      exact pow_le_pow_of_le_one ht0.le ht (by norm_num)
    have h30 : σ.t * σ.t ^ 29 ≤ σ.t ^ 5 := by
      rw [← pow_succ']
      exact pow_le_pow_of_le_one ht0.le ht (by norm_num)
    calc _ ≤ σ.pr i * (6 * σ.t ^ 100 + 2 * σ.t ^ 29) := mul_le_mul_of_nonneg_left hB hpr0.le
      _ ≤ 2 * σ.t * (6 * σ.t ^ 100 + 2 * σ.t ^ 29) :=
          mul_le_mul_of_nonneg_right (hp i).2 (by positivity)
      _ ≤ _ := by linarith
  rw [e]
  linarith

/-! ### Summing the list -/

/-- Four factors within `K t²` of `t`, three of them of size at most `2t`: their product is
within `15 K t⁵` of `t⁴`. -/
theorem abs_prod_four_sub_le {a b c d t K : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (ha : |a - t| ≤ K * t ^ 2) (hb : |b - t| ≤ K * t ^ 2) (hc : |c - t| ≤ K * t ^ 2)
    (hd : |d - t| ≤ K * t ^ 2) (hb2 : |b| ≤ 2 * t) (hc2 : |c| ≤ 2 * t)
    (hd2 : |d| ≤ 2 * t) : |a * b * c * d - t ^ 4| ≤ 15 * (K * t ^ 5) := by
  have hcd : |c * d| ≤ 2 * t * (2 * t) := by
    rw [abs_mul]; exact mul_le_mul hc2 hd2 (abs_nonneg _) (by positivity)
  have hbcd : |b * (c * d)| ≤ 2 * t * (2 * t * (2 * t)) := by
    rw [abs_mul]; exact mul_le_mul hb2 hcd (abs_nonneg _) (by positivity)
  have h₁ : |(a - t) * (b * (c * d))| ≤ K * t ^ 2 * (2 * t * (2 * t * (2 * t))) := by
    rw [abs_mul]; exact mul_le_mul ha hbcd (abs_nonneg _) (by positivity)
  have h₂ : |t * ((b - t) * (c * d))| ≤ t * (K * t ^ 2 * (2 * t * (2 * t))) := by
    rw [abs_mul, abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hb hcd (abs_nonneg _) (by positivity)) ht
  have h₃ : |t ^ 2 * ((c - t) * d)| ≤ t ^ 2 * (K * t ^ 2 * (2 * t)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hc hd2 (abs_nonneg _) (by positivity))
      (by positivity)
  have h₄ : |t ^ 3 * (d - t)| ≤ t ^ 3 * (K * t ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  calc |a * b * c * d - t ^ 4|
      = |(a - t) * (b * (c * d)) + t * ((b - t) * (c * d)) + t ^ 2 * ((c - t) * d) +
          t ^ 3 * (d - t)| := by congr 1; ring
    _ ≤ |(a - t) * (b * (c * d))| + |t * ((b - t) * (c * d))| + |t ^ 2 * ((c - t) * d)| +
          |t ^ 3 * (d - t)| := (abs_add_le _ _).trans (add_le_add_left (abs_add_three _ _ _) _)
    _ ≤ 15 * (K * t ^ 5) := by linear_combination h₁ + h₂ + h₃ + h₄

/-- `pᵢ E H = t⁴ + O(t⁵)`. -/
theorem abs_pr_mul_E_H_sub_le : ∀ᶠ σ in smallT, ∀ i,
    |σ.pr i * bernExp σ.p σ.H - σ.t ^ 4| ≤ 91 * σ.t ^ 5 := by
  filter_upwards [abs_pr_sub_le, eventually_pr_bounds, eventually_t_le_one] with σ hd hp ht i
  have ht0 := σ.t_pos
  have hb : ∀ l, |σ.pr l| ≤ 2 * σ.t := fun l => abs_le.2 ⟨by linarith [(hp l).1], (hp l).2⟩
  have h₄ := abs_prod_four_sub_le ht0.le (by norm_num) (hd i) (hd 0) (hd 1) (hd 2)
    (hb 0) (hb 1) (hb 2)
  have hA : |σ.pr i * (bernExp σ.p σ.H - σ.pr 0 * σ.pr 1 * σ.pr 2)| ≤
      2 * σ.t * (8 * σ.t ^ 100) := by
    rw [abs_mul]
    exact mul_le_mul (hb i) (abs_E_H_sub_le σ) (abs_nonneg _) (by positivity)
  have h101 : σ.t * σ.t ^ 100 ≤ σ.t ^ 5 := by
    rw [← pow_succ']
    exact pow_le_pow_of_le_one ht0.le ht (by norm_num)
  calc |σ.pr i * bernExp σ.p σ.H - σ.t ^ 4|
      = |σ.pr i * (bernExp σ.p σ.H - σ.pr 0 * σ.pr 1 * σ.pr 2) +
          (σ.pr i * σ.pr 0 * σ.pr 1 * σ.pr 2 - σ.t ^ 4)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 91 * σ.t ^ 5 := by linarith

theorem E_rd_priceFn_eq (σ : Setup) (i j k : Fin 3) :
    bernExp σ.p (σ.rd (priceFn i j k)) = (doubleReports.map fun q =>
      bernExp σ.p (σ.rd fun y => uniq j k q.1 y * flag i j q.2.1 y * flag i k q.2.2 y)).sum := by
  rw [← bernExp_list_sum]
  rfl

/-- The arithmetic of the summed prices. -/
theorem price_sum_le_of_bounds (σ : Setup) {i j k : Fin 3} {KP C M : ℝ} (hC : 0 ≤ C)
    (hKP : 0 ≤ KP) (hM : 0 ≤ M) (hCt : C * σ.t ≤ 1 / 2)
    (hpEH : |σ.pr i * bernExp σ.p σ.H - σ.t ^ 4| ≤ C * σ.t ^ 5)
    (hprice : bernExp σ.p (σ.rd (priceFn i j k)) ≤ σ.t ^ 4 * doubleWeight σ.s + KP * σ.t ^ 5)
    (hq : ∀ a u v : Fin 3, price σ i j k a u v * (σ.pr i * bernExp σ.p σ.H) ≤
      bernExp σ.p (σ.rd fun y => uniq j k a y * flag i j u y * flag i k v y) + M * σ.t ^ 5) :
    (doubleReports.map fun q => price σ i j k q.1 q.2.1 q.2.2).sum ≤
      doubleWeight σ.s + 2 * (KP + 10 * M + C) * σ.t := by
  have ht := σ.t_pos
  have hs := σ.s_pos
  have hs' := σ.s_lt
  have h₁ : 0 ≤ 1 - σ.s := by linarith
  have h₂ : 0 ≤ 1 + 3 * σ.s := by linarith
  have h₃ : 0 ≤ 1 - 2 * σ.s := by linarith
  have hρ0 : 0 ≤ doubleWeight σ.s := div_nonneg (mul_nonneg (mul_nonneg h₁ h₂) h₃) (by norm_num)
  have hρ1 : doubleWeight σ.s ≤ 1 := by
    have := mul_le_mul (mul_le_mul (show 1 - σ.s ≤ 1 by linarith)
      (show 1 + 3 * σ.s ≤ 2 by linarith) h₂ zero_le_one) (show 1 - 2 * σ.s ≤ 1 by linarith) h₃
      (by norm_num)
    unfold doubleWeight
    linarith
  have hm : σ.t ^ 4 - C * σ.t ^ 5 ≤ σ.pr i * bernExp σ.p σ.H := by
    linarith [(abs_le.mp hpEH).1]
  have hm0 : 0 < σ.pr i * bernExp σ.p σ.H := by
    linarith [mul_le_mul_of_nonneg_right hCt (pow_nonneg ht.le 4), pow_pos ht 4]
  -- the summed prices times `pᵢ E H` are at most the mean of the price function plus `O(t⁵)`
  have h10 : (doubleReports.map fun _ => M * σ.t ^ 5).sum = 10 * (M * σ.t ^ 5) := by
    simp only [sum_map_doubleReports]
    ring
  have hS : (doubleReports.map fun q => price σ i j k q.1 q.2.1 q.2.2).sum *
      (σ.pr i * bernExp σ.p σ.H) ≤ σ.t ^ 4 * doubleWeight σ.s + (KP + 10 * M) * σ.t ^ 5 := by
    rw [← List.sum_map_mul_right]
    refine (List.sum_le_sum fun q _ => hq q.1 q.2.1 q.2.2).trans ?_
    rw [List.sum_map_add, ← E_rd_priceFn_eq, h10]
    linarith
  refine le_of_mul_le_mul_right (hS.trans ?_) hm0
  have hK : 0 ≤ doubleWeight σ.s + 2 * (KP + 10 * M + C) * σ.t := by positivity
  have e₁ : 0 ≤ σ.t ^ 5 * (2 * (KP + 10 * M + C) * (1 / 2 - C * σ.t)) := by
    have : 0 ≤ 1 / 2 - C * σ.t := by linarith
    positivity
  have e₄ : 0 ≤ σ.t ^ 5 * (C * (1 - doubleWeight σ.s)) :=
    mul_nonneg (by positivity) (mul_nonneg hC (by linarith))
  linear_combination mul_le_mul_of_nonneg_left hm hK + e₁ + e₄

/-- **The projected prices**: their sum over the price list is at most the reference redraw
price plus `O(t)`. -/
theorem price_sum_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    (doubleReports.map fun q => price σ i j k q.1 q.2.1 q.2.2).sum ≤
      doubleWeight σ.s + 2144 * σ.t := by
  filter_upwards [E_rd_priceFn_le, abs_pr_mul_E_H_sub_le, price_mul_le,
    eventually_t_le (show tMax ≤ 1 / 182 by norm_num [tMax])] with
    σ hKP hpEH hM hCt i j k hij hik hjk
  exact (price_sum_le_of_bounds σ (by norm_num) (by norm_num) (by norm_num) (by linarith)
    (hpEH i) (hKP i j k hij hik hjk) (hM i j k hij hik hjk)).trans_eq (by norm_num)

end PosetLaws.Undecidability.IntegerTest.Tie
