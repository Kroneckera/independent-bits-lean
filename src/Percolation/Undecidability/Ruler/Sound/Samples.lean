/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Sound.WordGraph
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Finite samples of independent words

See `GUIDE.md` §10. A finite Chernoff estimate controls the empirical frequency at a single
port. The joint averages use the same weighted fibre mean as the original graph.
-/

@[expose] public section

open Finset Real

namespace Percolation.SiteRuler

/-! ### Elementary Chernoff bound for finite i.i.d. `[0, 1]`-valued samples -/

section Chernoff

/-- For `x ≥ 0` and any `m : ℕ` with `0 < m`, `exp (-x) ≤ (m / x) ^ m` when `0 < x`. -/
theorem exp_neg_le_div_pow {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 0 < m) :
    Real.exp (-x) ≤ ((m : ℝ) / x) ^ m := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : x / (m : ℝ) ≤ Real.exp (x / (m : ℝ)) := by
    linarith [Real.add_one_le_exp (x / (m : ℝ))]
  have h2 : (x / (m : ℝ)) ^ m ≤ Real.exp x := by
    calc (x / (m : ℝ)) ^ m ≤ (Real.exp (x / (m : ℝ))) ^ m :=
          pow_le_pow_left₀ (by positivity) h1 m
      _ = Real.exp ((m : ℝ) * (x / (m : ℝ))) := (Real.exp_natCast_mul m (x / (m : ℝ))).symm
      _ = Real.exp x := by congr 1; field_simp [hm0.ne']
  rw [Real.exp_neg, div_pow, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (by positivity)]
  rw [div_pow] at h2
  have h3 := (div_le_iff₀ (by positivity)).1 h2
  linarith

open scoped Classical in
/-- One-sided finite discrete Chernoff bound for i.i.d. `[0, 1]`-valued random variables:
for `0 < w ≤ 1`, `Pr((1/n) ∑ b(X_i) - μ ≥ w) ≤ exp (- n * w ^ 2 / 4)`. -/
theorem finite_iid_chernoff_upper {α : Type*} [Fintype α] {q : α → ℝ}
    (hq_nn : ∀ x, 0 ≤ q x) (hq_sum : ∑ x, q x = 1)
    {b : α → ℝ} (hb : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n) {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    let μ := ∑ x, q x * b x
    ∑ X : Fin n → α, (∏ i, q (X i)) *
        (if w ≤ (∑ i, b (X i)) / (n : ℝ) - μ then (1 : ℝ) else 0) ≤
      Real.exp (-(n : ℝ) * w ^ 2 / 4) := by
  intro μ
  have hμ_mem : μ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨sum_nonneg fun x _ => mul_nonneg (hq_nn x) (hb x).1, ?_⟩
    calc ∑ x, q x * b x ≤ ∑ x, q x * 1 :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb x).2 (hq_nn x)
      _ = 1 := by simp [hq_sum]
  set lam : ℝ := w / 2
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  -- Single-draw MGF bound: `∑ q x * exp (lam * (b x - μ)) ≤ exp (lam ^ 2)`
  have hmgf1 : ∑ x, q x * Real.exp (lam * (b x - μ)) ≤ Real.exp (lam ^ 2) := by
    have hpt : ∀ x, Real.exp (lam * (b x - μ)) ≤
        1 + lam * (b x - μ) + lam ^ 2 := fun x => by
      have habs : |b x - μ| ≤ 1 := abs_le.2 ⟨by linarith [(hb x).1, hμ_mem.2],
        by linarith [(hb x).2, hμ_mem.1]⟩
      have harg : |lam * (b x - μ)| ≤ 1 := by
        rw [abs_mul, abs_of_pos hlam0]; nlinarith
      have he := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le harg)).2
      have hsq : (lam * (b x - μ)) ^ 2 ≤ lam ^ 2 := by
        have h1 : (b x - μ) ^ 2 ≤ 1 := by
          have := abs_le.1 habs; nlinarith
        nlinarith [sq_nonneg lam]
      linarith
    calc ∑ x, q x * Real.exp (lam * (b x - μ))
        ≤ ∑ x, q x * (1 + lam * (b x - μ) + lam ^ 2) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hq_nn x)
      _ = (∑ x, q x) * (1 + lam ^ 2 - lam * μ) + lam * (∑ x, q x * b x) := by
          have hlin : ∀ x, q x * (1 + lam * (b x - μ) + lam ^ 2) =
              q x * (1 + lam ^ 2 - lam * μ) + lam * (q x * b x) := fun x => by ring
          simp_rw [hlin, sum_add_distrib, ← sum_mul, ← mul_sum]
      _ = 1 + lam ^ 2 := by rw [hq_sum]; dsimp only [μ]; ring
      _ ≤ Real.exp (lam ^ 2) := by linarith [Real.add_one_le_exp (lam ^ 2)]
  -- Product MGF bound on `Fin n → α`
  have hmgfn : ∑ X : Fin n → α, (∏ i, q (X i)) *
        Real.exp (lam * ∑ i : Fin n, (b (X i) - μ)) ≤ Real.exp ((n : ℝ) * lam ^ 2) := by
    have hfac : ∑ X : Fin n → α, (∏ i, q (X i)) *
          Real.exp (lam * ∑ i : Fin n, (b (X i) - μ)) =
        (∑ x : α, q x * Real.exp (lam * (b x - μ))) ^ n := by
      have h1 : ∀ X : Fin n → α,
          (∏ i, q (X i)) * Real.exp (lam * ∑ i : Fin n, (b (X i) - μ)) =
            ∏ i : Fin n, (q (X i) * Real.exp (lam * (b (X i) - μ))) := fun X => by
        rw [mul_sum, Real.exp_sum, prod_mul_distrib]
      simp_rw [h1]
      rw [← Fintype.prod_sum (fun (_ : Fin n) (x : α) => q x * Real.exp (lam * (b x - μ))),
        prod_const, card_univ, Fintype.card_fin]
    rw [hfac]
    have hnn : 0 ≤ ∑ x : α, q x * Real.exp (lam * (b x - μ)) :=
      sum_nonneg fun x _ => mul_nonneg (hq_nn x) (Real.exp_pos _).le
    calc (∑ x : α, q x * Real.exp (lam * (b x - μ))) ^ n
        ≤ (Real.exp (lam ^ 2)) ^ n := pow_le_pow_left₀ hnn hmgf1 n
      _ = Real.exp ((n : ℝ) * lam ^ 2) := (Real.exp_natCast_mul n (lam ^ 2)).symm
  -- Exponential Markov inequality
  have hmarkov : Real.exp (lam * (n : ℝ) * w) *
      (∑ X : Fin n → α, (∏ i, q (X i)) *
        (if w ≤ (∑ i, b (X i)) / (n : ℝ) - μ then (1 : ℝ) else 0)) ≤
      ∑ X : Fin n → α, (∏ i, q (X i)) *
        Real.exp (lam * ∑ i : Fin n, (b (X i) - μ)) := by
    rw [mul_sum]
    refine sum_le_sum fun X _ => ?_
    have hprod_nn : 0 ≤ ∏ i, q (X i) := prod_nonneg fun i _ => hq_nn _
    by_cases h : w ≤ (∑ i, b (X i)) / (n : ℝ) - μ
    · rw [ite_eq_left h, mul_one, mul_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hprod_nn
      have hsum_eq : ∑ i : Fin n, (b (X i) - μ) = (∑ i, b (X i)) - (n : ℝ) * μ := by
        simp [sum_sub_distrib]
      rw [hsum_eq]
      have hge : (n : ℝ) * w ≤ (∑ i, b (X i)) - (n : ℝ) * μ := by
        have h1 := mul_le_mul_of_nonneg_left h hn0.le
        have h2 : (n : ℝ) * ((∑ i, b (X i)) / (n : ℝ) - μ) = (∑ i, b (X i)) - (n : ℝ) * μ := by
          field_simp [hn0.ne']
        linarith
      nlinarith
    · rw [ite_eq_right h, mul_zero, mul_zero]
      exact mul_nonneg hprod_nn (Real.exp_pos _).le
  have hcomb : Real.exp (lam * (n : ℝ) * w) *
      (∑ X : Fin n → α, (∏ i, q (X i)) *
        (if w ≤ (∑ i, b (X i)) / (n : ℝ) - μ then (1 : ℝ) else 0)) ≤
      Real.exp ((n : ℝ) * lam ^ 2) := hmarkov.trans hmgfn
  have hpos := Real.exp_pos (lam * (n : ℝ) * w)
  calc ∑ X : Fin n → α, (∏ i, q (X i)) *
          (if w ≤ (∑ i, b (X i)) / (n : ℝ) - μ then (1 : ℝ) else 0)
      ≤ Real.exp ((n : ℝ) * lam ^ 2) / Real.exp (lam * (n : ℝ) * w) :=
        (le_div_iff₀' hpos).2 hcomb
    _ = Real.exp ((n : ℝ) * lam ^ 2 - lam * (n : ℝ) * w) := (Real.exp_sub ..).symm
    _ = Real.exp (-(n : ℝ) * w ^ 2 / 4) := by congr 1; dsimp [lam]; ring

open scoped Classical in
/-- Two-sided finite discrete Chernoff bound: for `0 < w ≤ 1`,
`Pr(|(1/n) ∑ b(X_i) - μ| ≥ w) ≤ 2 * exp (- n * w ^ 2 / 4)`. -/
theorem finite_iid_chernoff_abs {α : Type*} [Fintype α] {q : α → ℝ}
    (hq_nn : ∀ x, 0 ≤ q x) (hq_sum : ∑ x, q x = 1)
    {b : α → ℝ} (hb : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n) {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    let μ := ∑ x, q x * b x
    ∑ X : Fin n → α, (∏ i, q (X i)) *
        (if w ≤ |(∑ i, b (X i)) / (n : ℝ) - μ| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(n : ℝ) * w ^ 2 / 4) := by
  intro μ
  have hup := finite_iid_chernoff_upper hq_nn hq_sum hb hn hw0 hw1
  have hb' : ∀ x, 1 - b x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨by linarith [(hb x).2], by linarith [(hb x).1]⟩
  have hlo := finite_iid_chernoff_upper hq_nn hq_sum hb' hn hw0 hw1
  have hμ' : ∑ x, q x * (1 - b x) = 1 - μ := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hq_sum]; rfl
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpt : ∀ X : Fin n → α,
      (if w ≤ |(∑ i, b (X i)) / (n : ℝ) - μ| then (1 : ℝ) else 0) ≤
      (if w ≤ (∑ i, b (X i)) / (n : ℝ) - μ then (1 : ℝ) else 0) +
      (if w ≤ (∑ i, (1 - b (X i))) / (n : ℝ) - (1 - μ) then (1 : ℝ) else 0) := fun X => by
    have hflip : (∑ i, (1 - b (X i))) / (n : ℝ) - (1 - μ) =
        -((∑ i, b (X i)) / (n : ℝ) - μ) := by
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp [hn0.ne']; ring
    rw [hflip]
    by_cases h1 : w ≤ (∑ i, b (X i)) / (n : ℝ) - μ <;>
      by_cases h2 : w ≤ -((∑ i, b (X i)) / (n : ℝ) - μ)
    · rw [ite_eq_left h1, ite_eq_left h2]; split_ifs <;> norm_num
    · rw [ite_eq_left h1, ite_eq_right h2]; split_ifs <;> norm_num
    · rw [ite_eq_right h1, ite_eq_left h2]; split_ifs <;> norm_num
    · rw [ite_eq_right h1, ite_eq_right h2]
      have hna : ¬(w ≤ |(∑ i, b (X i)) / (n : ℝ) - μ|) := by
        rw [le_abs]; push Not; exact ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩
      rw [ite_eq_right hna]; norm_num
  have hsum_le : ∑ X : Fin n → α, (∏ i, q (X i)) *
        (if w ≤ |(∑ i, b (X i)) / (n : ℝ) - μ| then (1 : ℝ) else 0) ≤
      (∑ X : Fin n → α, (∏ i, q (X i)) *
        (if w ≤ (∑ i, b (X i)) / (n : ℝ) - μ then (1 : ℝ) else 0)) +
      (∑ X : Fin n → α, (∏ i, q (X i)) *
        (if w ≤ (∑ i, (1 - b (X i))) / (n : ℝ) - (1 - μ) then (1 : ℝ) else 0)) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun X _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hpt X) (prod_nonneg fun i _ => hq_nn _)
  dsimp only at hup hlo
  rw [hμ'] at hlo
  linarith

end Chernoff

/-! #### Symbolic parameter bounds -/

/-- A power of the scale absorbs a dyadic coefficient under the exponent constraint. -/
lemma a_rpow_mul_two_pow_le_one {a s : ℝ} (hp : RulerParams a s)
    {k : ℕ} {r : ℝ} (hr : 0 < r) (hk : (k : ℝ) ≤ r * (2 : ℝ) ^ 20) :
    (2 : ℝ) ^ k * a ^ r ≤ 1 := by
  have h1 : (a * (2 : ℝ) ^ rulerScaleExp) ^ r ≤ 1 := by
    calc (a * (2 : ℝ) ^ rulerScaleExp) ^ r ≤ (1 : ℝ) ^ r :=
          Real.rpow_le_rpow (by positivity [hp.a_pos]) hp.a_le hr.le
      _ = 1 := Real.one_rpow r
  rw [Real.mul_rpow hp.a_pos.le (by positivity)] at h1
  have h2 : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ rulerScaleExp) ^ r := by
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast (2 : ℝ) rulerScaleExp,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hcast : (rulerScaleExp : ℝ) = (2 : ℝ) ^ 20 := by
      unfold rulerScaleExp; rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast, mul_comm]; exact hk
  calc (2 : ℝ) ^ k * a ^ r
      ≤ ((2 : ℝ) ^ rulerScaleExp) ^ r * a ^ r :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hp.a_pos.le r)
    _ = a ^ r * ((2 : ℝ) ^ rulerScaleExp) ^ r := mul_comm _ _
    _ ≤ 1 := h1

private lemma a_rpow_le_s_pow {a s : ℝ} (hp : RulerParams a s)
    {m : ℕ} {r : ℝ} (hr0 : 0 < r) (hr : (m : ℝ) ≤ r * (2 : ℝ) ^ 20) :
    a ^ r ≤ s ^ m := by
  have h1 : a ^ r ≤ (s ^ rulerScaleExp) ^ r :=
    Real.rpow_le_rpow hp.a_pos.le hp.a_le_s_pow hr0.le
  rw [← Real.rpow_natCast s rulerScaleExp, ← Real.rpow_mul hp.s_pos.le] at h1
  have hcast : (rulerScaleExp : ℝ) = (2 : ℝ) ^ 20 := by
    unfold rulerScaleExp; rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast, mul_comm] at h1
  calc a ^ r ≤ s ^ (r * (2 : ℝ) ^ 20) := h1
    _ ≤ s ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_ge hp.s_pos hp.s_le_one hr
    _ = s ^ m := Real.rpow_natCast s m

/-- Express the scale exponent as a numeral for exponent comparisons. -/
lemma two_pow_20_eq : (2 : ℝ) ^ 20 = 4096 * 256 := by
  have h1 : (2 : ℝ) ^ 20 = (2 : ℝ) ^ 12 * (2 : ℝ) ^ 8 := by rw [← pow_add]
  rw [h1]; norm_num

/-- The ruler parameter bounds four times the sampling tolerance. -/
lemma four_mul_w_le_s {a s : ℝ} (hp : RulerParams a s) :
    4 * a ^ ((1 : ℝ) / 512) ≤ s := by
  have hs : a ^ ((1 : ℝ) / 4096) ≤ s := by
    simpa using a_rpow_le_s_pow hp (m := 1) (r := 1 / 4096) (by norm_num)
      (by rw [two_pow_20_eq]; norm_num)
  have h2 : (2 : ℝ) ^ 2 * a ^ ((7 : ℝ) / 4096) ≤ 1 :=
    a_rpow_mul_two_pow_le_one hp (k := 2) (r := 7 / 4096) (by norm_num)
      (by rw [two_pow_20_eq]; norm_num)
  have hsplit : a ^ ((1 : ℝ) / 512) = a ^ ((7 : ℝ) / 4096) * a ^ ((1 : ℝ) / 4096) := by
    rw [← Real.rpow_add hp.a_pos]; norm_num
  rw [hsplit]
  have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  calc 4 * (a ^ ((7 : ℝ) / 4096) * a ^ ((1 : ℝ) / 4096))
      = ((2 : ℝ) ^ 2 * a ^ ((7 : ℝ) / 4096)) * a ^ ((1 : ℝ) / 4096) := by rw [h4]; ring
    _ ≤ 1 * s := mul_le_mul h2 hs (Real.rpow_nonneg hp.a_pos.le _) zero_le_one
    _ = s := one_mul s

/-- The accumulated sampling error remains within the final rounding tolerance. -/
lemma err_div_s19_le {a s : ℝ} (hp : RulerParams a s) :
    (2 : ℝ) ^ 10 * √(a ^ ((1 : ℝ) / 512)) / s ^ 19 ≤ a ^ ((1 : ℝ) / 2048) := by
  have hs19 : a ^ ((1 : ℝ) / 4096) ≤ s ^ 19 :=
    a_rpow_le_s_pow hp (m := 19) (r := 1 / 4096) (by norm_num) (by rw [two_pow_20_eq]; norm_num)
  have hsqrt : √(a ^ ((1 : ℝ) / 512)) = a ^ ((1 : ℝ) / 1024) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.a_pos.le]; norm_num
  have hsplit : a ^ ((1 : ℝ) / 1024) =
      a ^ ((1 : ℝ) / 4096) * a ^ ((1 : ℝ) / 2048) * a ^ ((1 : ℝ) / 4096) := by
    rw [← Real.rpow_add hp.a_pos, ← Real.rpow_add hp.a_pos]; norm_num
  have h2 : (2 : ℝ) ^ 10 * a ^ ((1 : ℝ) / 4096) ≤ 1 :=
    a_rpow_mul_two_pow_le_one hp (k := 10) (r := 1 / 4096) (by norm_num)
      (by rw [two_pow_20_eq]; norm_num)
  rw [hsqrt, div_le_iff₀ (pow_pos hp.s_pos 19), hsplit]
  have hnn1 : 0 ≤ a ^ ((1 : ℝ) / 2048) := Real.rpow_nonneg hp.a_pos.le _
  have hnn2 : 0 ≤ a ^ ((1 : ℝ) / 4096) := Real.rpow_nonneg hp.a_pos.le _
  calc (2 : ℝ) ^ 10 * (a ^ ((1 : ℝ) / 4096) * a ^ ((1 : ℝ) / 2048) * a ^ ((1 : ℝ) / 4096))
      = ((2 : ℝ) ^ 10 * a ^ ((1 : ℝ) / 4096)) * (a ^ ((1 : ℝ) / 2048) * a ^ ((1 : ℝ) / 4096)) := by
        ring
    _ ≤ 1 * (a ^ ((1 : ℝ) / 2048) * s ^ 19) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_left hs19 hnn1) (mul_nonneg hnn1 hnn2) zero_le_one
    _ = a ^ ((1 : ℝ) / 2048) * s ^ 19 := one_mul _

/-- The sampling tolerance is at most its square root. -/
lemma w_le_sqrt_w {a s : ℝ} (hp : RulerParams a s) :
    a ^ ((1 : ℝ) / 512) ≤ √(a ^ ((1 : ℝ) / 512)) := by
  have hw0 : 0 ≤ a ^ ((1 : ℝ) / 512) := Real.rpow_nonneg hp.a_pos.le _
  have hw1 : a ^ ((1 : ℝ) / 512) ≤ 1 := Real.rpow_le_one hp.a_pos.le hp.a_lt_one.le (by norm_num)
  have hsq1 : √(a ^ ((1 : ℝ) / 512)) ≤ 1 := Real.sqrt_le_one.2 hw1
  calc a ^ ((1 : ℝ) / 512) = √(a ^ ((1 : ℝ) / 512)) * √(a ^ ((1 : ℝ) / 512)) :=
        (Real.mul_self_sqrt hw0).symm
    _ ≤ √(a ^ ((1 : ℝ) / 512)) * 1 := mul_le_mul_of_nonneg_left hsq1 (Real.sqrt_nonneg _)
    _ = √(a ^ ((1 : ℝ) / 512)) := mul_one _

/-- The final rounding tolerance is strictly less than one half. -/
lemma a_rpow_2048_lt_half {a s : ℝ} (hp : RulerParams a s) :
    a ^ ((1 : ℝ) / 2048) < 1 / 2 := by
  have h4 : (2 : ℝ) ^ 2 * a ^ ((1 : ℝ) / 2048) ≤ 1 :=
    a_rpow_mul_two_pow_le_one hp (k := 2) (r := 1 / 2048) (by norm_num)
      (by rw [two_pow_20_eq]; norm_num)
  norm_num at h4; linarith

/-! #### Finite i.i.d. sample space and single-port Chernoff -/

/-- A table of independent active words for every port in a fixed environment. -/
abbrev SampleTuple {L : Type*} {t : Fin 18 → ℝ} (ce : ContactExperiment 18 L t)
    (n : ℕ) (z : ce.Env) : Type :=
  (i : Fin 18) → Fin n → Finset (Fin (ce.numSites z i))

/-- Conditional product weight of a sample table. -/
noncomputable def sampleProb {L : Type*} {t : Fin 18 → ℝ} (ce : ContactExperiment 18 L t)
    (n : ℕ) (z : ce.Env) (S : SampleTuple ce n z) : ℝ :=
  ∏ i : Fin 18, ∏ k : Fin n, ce.activeWordProb z i (S i k)

/-- The joint mean over the environment and the sampled word table. -/
noncomputable def sampExp {L : Type*} {t : Fin 18 → ℝ} (ce : ContactExperiment 18 L t)
    (n : ℕ) (F : (z : ce.Env) → SampleTuple ce n z → ℝ) : ℝ :=
  fibreMean ce (sampleProb ce n) F

/-- Choose the word at the specified index for each port. -/
def pickTuple {L : Type*} {t : Fin 18 → ℝ} {ce : ContactExperiment 18 L t}
    {n : ℕ} {z : ce.Env} (S : SampleTuple ce n z) (idx : Port18 → Fin n) : ActiveTuple ce z :=
  fun i => S i (idx (port18Equiv.symm i))

section SampAPI

variable {L : Type*} {t : Fin 18 → ℝ} (ce : ContactExperiment 18 L t)

private lemma sampleProb_nonneg (ht : ∀ i, 0 ≤ t i) {n : ℕ} (z : ce.Env)
    (S : SampleTuple ce n z) : 0 ≤ sampleProb ce n z S :=
  prod_nonneg fun i _ => prod_nonneg fun k _ => ce.activeWordProb_nonneg z i (ht i) (S i k)

private lemma sum_sampleProb (ht : ∀ i, 0 < t i) (n : ℕ) (z : ce.Env) :
    ∑ S : SampleTuple ce n z, sampleProb ce n z S = 1 := by
  unfold sampleProb
  rw [← Fintype.prod_sum
    (fun (i : Fin 18) (g : Fin n → Finset (Fin (ce.numSites z i))) =>
      ∏ k : Fin n, ce.activeWordProb z i (g k))]
  refine prod_eq_one fun i _ => ?_
  rw [← Fintype.prod_sum (fun (_ : Fin n) (u : Finset (Fin (ce.numSites z i))) =>
    ce.activeWordProb z i u)]
  exact prod_eq_one fun _ _ => ce.sum_activeWordProb z i (ht i)

/-- Normalization of the sample mean. -/
lemma sampExp_const (ht : ∀ i, 0 < t i) (n : ℕ) (c : ℝ) :
    sampExp ce n (fun _ _ => c) = c :=
  (fibreMean_env ce (sampleProb ce n) (sum_sampleProb ce ht n) (fun _ => c)).trans
    (ce.envExp_const c)

/-- The sample mean preserves addition. -/
lemma sampExp_add (n : ℕ) (F G : (z : ce.Env) → SampleTuple ce n z → ℝ) :
    sampExp ce n (fun z S => F z S + G z S) = sampExp ce n F + sampExp ce n G :=
  map_add (fibreMean ce (sampleProb ce n)) F G

/-- The sample mean preserves subtraction. -/
lemma sampExp_sub (n : ℕ) (F G : (z : ce.Env) → SampleTuple ce n z → ℝ) :
    sampExp ce n (fun z S => F z S - G z S) = sampExp ce n F - sampExp ce n G :=
  map_sub (fibreMean ce (sampleProb ce n)) F G

/-- A constant factor passes through the sample mean. -/
lemma sampExp_const_mul (n : ℕ) (c : ℝ) (F : (z : ce.Env) → SampleTuple ce n z → ℝ) :
    sampExp ce n (fun z S => c * F z S) = c * sampExp ce n F :=
  map_smul (fibreMean ce (sampleProb ce n)) c F

/-- The sample mean preserves pointwise bounds. -/
lemma sampExp_mono (ht : ∀ i, 0 ≤ t i) (n : ℕ)
    {F G : (z : ce.Env) → SampleTuple ce n z → ℝ} (hFG : ∀ z S, F z S ≤ G z S) :
    sampExp ce n F ≤ sampExp ce n G :=
  fibreMean_mono ce (sampleProb ce n) (sampleProb_nonneg ce ht) hFG

/-- Bound the absolute sample mean by the mean absolute value. -/
lemma abs_sampExp_le (ht : ∀ i, 0 ≤ t i) (n : ℕ)
    (F : (z : ce.Env) → SampleTuple ce n z → ℝ) :
    |sampExp ce n F| ≤ sampExp ce n (fun z S => |F z S|) :=
  abs_fibreMean_le ce (sampleProb ce n) (sampleProb_nonneg ce ht) F

/-- Exchange a finite sum and the sample mean. -/
lemma sampExp_finset_sum {β : Type*} (n : ℕ) (s : Finset β)
    (F : β → (z : ce.Env) → SampleTuple ce n z → ℝ) :
    sampExp ce n (fun z S => ∑ b ∈ s, F b z S) = ∑ b ∈ s, sampExp ce n (F b) :=
  fibreMean_sum ce (sampleProb ce n) s F

/-- The marginal sample mean on environments is the environment mean. -/
lemma sampExp_env_only (ht : ∀ i, 0 < t i) (n : ℕ) (f : ce.Env → ℝ) :
    sampExp ce n (fun z _ => f z) = ce.envExp f :=
  fibreMean_env ce (sampleProb ce n) (sum_sampleProb ce ht n) f

/-- Probabilistic method: if `E[F] ≤ B`, there exists `(z, S)` with `F z S ≤ B`. -/
lemma exists_le_sampExp (ht : ∀ i, 0 < t i) (n : ℕ)
    {F : (z : ce.Env) → SampleTuple ce n z → ℝ} {B : ℝ} (hF : sampExp ce n F ≤ B) :
    ∃ (z : ce.Env) (S : SampleTuple ce n z), F z S ≤ B := by
  by_contra hall; push Not at hall
  have hz_ex : ∃ z : ce.Env, 0 < ce.envW z := by
    by_contra h0; push Not at h0
    have hsum : ∑ z : ce.Env, ce.envW z ≤ 0 :=
      sum_nonpos fun z _ => h0 z
    linarith [ce.sum_envW]
  obtain ⟨z₀, hz₀⟩ := hz_ex
  have hS_ex : ∃ S : SampleTuple ce n z₀, 0 < sampleProb ce n z₀ S := by
    by_contra h0; push Not at h0
    have hsum : ∑ S : SampleTuple ce n z₀, sampleProb ce n z₀ S ≤ 0 :=
      sum_nonpos fun S _ => h0 S
    linarith [sum_sampleProb ce ht n z₀]
  obtain ⟨S₀, hS₀⟩ := hS_ex
  have hlt_inner : B < ∑ S : SampleTuple ce n z₀, sampleProb ce n z₀ S * F z₀ S := by
    have h1 : B = ∑ S : SampleTuple ce n z₀, sampleProb ce n z₀ S * B := by
      rw [← sum_mul, sum_sampleProb ce ht n z₀, one_mul]
    rw [h1]
    exact Finset.sum_lt_sum (fun S _ => mul_le_mul_of_nonneg_left (hall z₀ S).le
      (sampleProb_nonneg ce (fun i => (ht i).le) z₀ S))
      ⟨S₀, mem_univ _, mul_lt_mul_of_pos_left (hall z₀ S₀) hS₀⟩
  have hlt_all : B < sampExp ce n F := by
    have h1 : B = ce.envExp (fun _ => B) := (ce.envExp_const B).symm
    rw [h1]; simp only [sampExp, fibreMean, LinearMap.coe_mk, AddHom.coe_mk,
      ContactExperiment.envExp_apply, lawExp_apply]
    exact Finset.sum_lt_sum (fun z _ => mul_le_mul_of_nonneg_left (by
      calc B = ∑ S : SampleTuple ce n z, sampleProb ce n z S * B := by
            rw [← sum_mul, sum_sampleProb ce ht n z, one_mul]
        _ ≤ _ := sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hall z S).le
            (sampleProb_nonneg ce (fun i => (ht i).le) z S)) (ce.envW_nonneg z))
      ⟨z₀, mem_univ _, mul_lt_mul_of_pos_left hlt_inner hz₀⟩
  linarith

/-- Marginal law of `pickTuple S idx` for any fixed `idx : Port18 → Fin n`. -/
lemma sampExp_pickTuple (ht : ∀ i, 0 < t i) {n : ℕ} (idx : Port18 → Fin n)
    (F : (z : ce.Env) → ActiveTuple ce z → ℝ) :
    sampExp ce n (fun z S => F z (pickTuple S idx)) = rulerExp ce F := by
  classical
  unfold sampExp rulerExp
  simp only [fibreMean, LinearMap.coe_mk, AddHom.coe_mk, lawExp_apply]
  refine congrArg ce.envExp (funext fun z => ?_)
  let k0 : Fin 18 → Fin n := fun i => idx (port18Equiv.symm i)
  let Rest : Type := (i : Fin 18) → {k : Fin n // k ≠ k0 i} → Finset (Fin (ce.numSites z i))
  let e : SampleTuple ce n z ≃ ActiveTuple ce z × Rest :=
    { toFun := fun S => (fun i => S i (k0 i), fun i k => S i k.val)
      invFun := fun ⟨W, R⟩ i k => if hk : k = k0 i then W i else R i ⟨k, hk⟩
      left_inv := fun S => funext fun i => funext fun k => by
        dsimp only; by_cases hk : k = k0 i
        · subst hk; simp
        · simp [hk]
      right_inv := fun ⟨W, R⟩ => Prod.ext (funext fun i => by simp)
        (funext fun i => funext fun k => by dsimp only; exact dite_eq_right k.property) }
  have hprob : ∀ W (R : Rest), sampleProb ce n z (e.symm (W, R)) =
      tupleProb ce z W *
        ∏ i : Fin 18, ∏ k : {k : Fin n // k ≠ k0 i}, ce.activeWordProb z i (R i k) := fun W R => by
    unfold sampleProb tupleProb
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← mul_prod_erase univ _ (mem_univ (k0 i))]
    congr 1
    · simp [e]
    · refine prod_bij (fun k hk => ⟨k, (mem_erase.1 hk).1⟩) (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun k _ => ⟨k.val, mem_erase.2 ⟨k.property, mem_univ _⟩, rfl⟩)
        (fun k hk => by simp [e, (mem_erase.1 hk).1])
  have hpick : ∀ W (R : Rest), pickTuple (e.symm (W, R)) idx = W := fun W R => by
    funext i; unfold pickTuple; simp [e, k0]
  have hsumR : ∑ R : Rest,
      ∏ i : Fin 18, ∏ k : {k : Fin n // k ≠ k0 i}, ce.activeWordProb z i (R i k) = 1 := by
    rw [← Fintype.prod_sum
      (fun (i : Fin 18) (g : {k : Fin n // k ≠ k0 i} → Finset (Fin (ce.numSites z i))) =>
        ∏ k : {k : Fin n // k ≠ k0 i}, ce.activeWordProb z i (g k))]
    refine prod_eq_one fun i _ => ?_
    rw [← Fintype.prod_sum (fun (_ : {k : Fin n // k ≠ k0 i})
      (u : Finset (Fin (ce.numSites z i))) => ce.activeWordProb z i u)]
    exact prod_eq_one fun _ _ => ce.sum_activeWordProb z i (ht i)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun W _ => ?_
  have hterm : ∀ R : Rest, sampleProb ce n z (e.symm (W, R)) * F z (pickTuple (e.symm (W, R)) idx) =
      (tupleProb ce z W * F z W) *
        (∏ i : Fin 18, ∏ k : {k : Fin n // k ≠ k0 i}, ce.activeWordProb z i (R i k)) := fun R => by
    rw [hprob, hpick]; ring
  simp_rw [hterm, ← mul_sum, hsumR, mul_one]

open scoped Classical in
/-- Single-port Chernoff bound: if `b z S w ∈ [0, 1]` does not depend on port `i₀`'s `n` draws,
then the empirical mean over port `i₀`'s `n` draws deviates from its conditional expectation by
`≥ w` with probability at most `2 * exp (- n * w^2 / 4)`. -/
lemma sampExp_single_port_chernoff (ht : ∀ i, 0 < t i) {n : ℕ} (hn : 0 < n)
    {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) (i₀ : Fin 18)
    (b : (z : ce.Env) → SampleTuple ce n z → Finset (Fin (ce.numSites z i₀)) → ℝ)
    (hb_Icc : ∀ z S u, b z S u ∈ Set.Icc (0 : ℝ) 1)
    (hb_indep : ∀ z (S S' : SampleTuple ce n z), (∀ i ≠ i₀, S i = S' i) → ∀ u, b z S u = b z S' u) :
    sampExp ce n (fun z S =>
      let μ := ∑ u, ce.activeWordProb z i₀ u * b z S u
      if w ≤ |(∑ k : Fin n, b z S (S i₀ k)) / (n : ℝ) - μ| then 1 else 0) ≤
      2 * Real.exp (-(n : ℝ) * w ^ 2 / 4) := by
  unfold sampExp
  simp only [fibreMean, LinearMap.coe_mk, AddHom.coe_mk, lawExp_apply]
  have hconst : 2 * Real.exp (-(n : ℝ) * w ^ 2 / 4) =
      ce.envExp (fun _ => 2 * Real.exp (-(n : ℝ) * w ^ 2 / 4)) := (ce.envExp_const _).symm
  rw [hconst]
  refine ce.envExp_mono fun z => ?_
  let Rest : Type := (i : {i : Fin 18 // i ≠ i₀}) → Fin n → Finset (Fin (ce.numSites z i.val))
  let e : SampleTuple ce n z ≃ (Fin n → Finset (Fin (ce.numSites z i₀))) × Rest :=
    { toFun := fun S => (S i₀, fun i => S i.val)
      invFun := fun ⟨X, R⟩ i => if hi : i = i₀ then hi ▸ X else R ⟨i, hi⟩
      left_inv := fun S => funext fun i => by
        dsimp only; by_cases hi : i = i₀
        · subst hi; simp
        · simp [hi]
      right_inv := fun ⟨X, R⟩ => Prod.ext (by simp)
        (funext fun i => by dsimp only; exact dite_eq_right i.property) }
  let padR (R : Rest) : SampleTuple ce n z := e.symm (fun _ => ∅, R)
  have hprob : ∀ X (R : Rest), sampleProb ce n z (e.symm (X, R)) =
      (∏ k : Fin n, ce.activeWordProb z i₀ (X k)) *
        (∏ i : {i : Fin 18 // i ≠ i₀}, ∏ k : Fin n, ce.activeWordProb z i.val (R i k)) :=
    fun X R => by
      unfold sampleProb
      rw [← mul_prod_erase univ _ (mem_univ i₀)]
      congr 1
      · simp [e]
      · refine prod_bij (fun i hi => ⟨i, (mem_erase.1 hi).1⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun i _ => ⟨i.val, mem_erase.2 ⟨i.property, mem_univ _⟩, rfl⟩)
          (fun i hi => by simp [e, (mem_erase.1 hi).1])
  have hb_eq : ∀ X (R : Rest) u, b z (e.symm (X, R)) u = b z (padR R) u := fun X R u =>
    hb_indep z _ _ (fun i hi => by simp [e, padR, hi]) u
  have hsumR : ∑ R : Rest,
      ∏ i : {i : Fin 18 // i ≠ i₀}, ∏ k : Fin n, ce.activeWordProb z i.val (R i k) = 1 := by
    rw [← Fintype.prod_sum
      (fun (i : {i : Fin 18 // i ≠ i₀}) (g : Fin n → Finset (Fin (ce.numSites z i.val))) =>
        ∏ k : Fin n, ce.activeWordProb z i.val (g k))]
    refine prod_eq_one fun i _ => ?_
    rw [← Fintype.prod_sum (fun (_ : Fin n) (u : Finset (Fin (ce.numSites z i.val))) =>
      ce.activeWordProb z i.val u)]
    exact prod_eq_one fun _ _ => ce.sum_activeWordProb z i.val (ht i.val)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, sum_comm]
  calc ∑ R : Rest, ∑ X : Fin n → Finset (Fin (ce.numSites z i₀)),
        sampleProb ce n z (e.symm (X, R)) *
          (let μ := ∑ u, ce.activeWordProb z i₀ u * b z (e.symm (X, R)) u
           if w ≤ |(∑ k : Fin n, b z (e.symm (X, R)) (e.symm (X, R) i₀ k)) / (n : ℝ) - μ|
           then (1 : ℝ) else 0)
      = ∑ R : Rest,
          (∏ i : {i : Fin 18 // i ≠ i₀}, ∏ k : Fin n, ce.activeWordProb z i.val (R i k)) *
          (∑ X : Fin n → Finset (Fin (ce.numSites z i₀)),
            (∏ k : Fin n, ce.activeWordProb z i₀ (X k)) *
            (if w ≤ |(∑ k : Fin n, b z (padR R) (X k)) / (n : ℝ) -
                (∑ u, ce.activeWordProb z i₀ u * b z (padR R) u)| then (1 : ℝ) else 0)) := by
        refine sum_congr rfl fun R _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun X _ => ?_
        rw [hprob X R]
        have hx0 : e.symm (X, R) i₀ = X := by simp [e]
        simp_rw [hb_eq X R, hx0]; ring
    _ ≤ ∑ R : Rest,
          (∏ i : {i : Fin 18 // i ≠ i₀}, ∏ k : Fin n, ce.activeWordProb z i.val (R i k)) *
          (2 * Real.exp (-(n : ℝ) * w ^ 2 / 4)) := by
        refine sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_
          (prod_nonneg fun i _ => prod_nonneg fun k _ =>
            ce.activeWordProb_nonneg z i.val (ht _).le _)
        exact finite_iid_chernoff_abs (ce.activeWordProb_nonneg z i₀ (ht i₀).le)
          (ce.sum_activeWordProb z i₀ (ht i₀)) (fun u => hb_Icc z (padR R) u) hn hw0 hw1
    _ = 2 * Real.exp (-(n : ℝ) * w ^ 2 / 4) := by rw [← sum_mul, hsumR, one_mul]

end SampAPI

end Percolation.SiteRuler
