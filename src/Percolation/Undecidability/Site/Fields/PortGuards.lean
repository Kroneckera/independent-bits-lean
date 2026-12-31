/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Fields.Setup

/-!
# The guards of a setup are almost independent

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

The conditions on a setup `σ` fix the probabilities of the guards and of the pairs of guards up to
`2 t ^ precision`. So for `t ≤ 1 / 1000` the guards are a family of guards in the sense of
`IsGuardFamily`, with covariances at most `covBound` (`isGuardFamily`). The indicators of the events
that a guard is on or off have increments bounded by the guard; hence an exact pattern with `k`
ports has the probability `t ^ k (1 - t) ^ (156 - k)` up to `t ^ 998`
(`abs_bernExp_activePattern_sub_le`).

Numerical constants up to `10 ^ 6` are absorbed by two powers of `t` (`mul_pow_le_pow`).
-/

@[expose] public section

open BernoulliCube Finset
open PosetLaws.Tools

namespace Percolation.SiteRegister.Setup

variable {σ : Setup}

/-- A numeral is absorbed by two powers of `t`. -/
theorem mul_pow_le_pow (ht : σ.t ≤ 1 / 1000) {C : ℝ} (hC : C ≤ 1000000) {m n : ℕ}
    (h : m + 2 ≤ n) : C * σ.t ^ n ≤ σ.t ^ m := by
  have h0 := σ.t_pos.le
  have h2 : 1000000 * σ.t ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 ht 2) (by norm_num)).trans_eq (by norm_num)
  calc C * σ.t ^ n ≤ 1000000 * σ.t ^ (m + 2) := mul_le_mul hC
        (pow_le_pow_of_le_one h0 (ht.trans (by norm_num)) h) (pow_nonneg h0 _) (by norm_num)
    _ = 1000000 * σ.t ^ 2 * σ.t ^ m := by ring
    _ ≤ σ.t ^ m := mul_le_of_le_one_left (pow_nonneg h0 _) h2

/-- Higher powers of `t` are smaller. -/
theorem t_pow_anti (ht : σ.t ≤ 1 / 1000) {m n : ℕ} (h : m ≤ n) : σ.t ^ n ≤ σ.t ^ m :=
  pow_le_pow_of_le_one σ.t_pos.le (ht.trans (by norm_num)) h

/-! ### The guards as a family -/

/-- The bound for the covariances of the guards: the power `-(2 · 156 + 2)` of the base
`t ^ (-1804)` of the penalties in the localization. -/
noncomputable def covBound (σ : Setup) : ℝ :=
  (σ.t ^ 1804) ^ (2 * 156 + 2)

/-- The bound for the covariances is a high power of `t`. -/
theorem covBound_le_pow (ht : σ.t ≤ 1 / 1000) {m : ℕ} (hm : m ≤ 1804) : σ.covBound ≤ σ.t ^ m := by
  rw [covBound, ← pow_mul]
  exact t_pow_anti ht (hm.trans (by norm_num))

/-- The error of the precise conditions, times a numeral, is below the bound for the
covariances. -/
theorem mul_pow_precision_le_covBound (ht : σ.t ≤ 1 / 1000) {C : ℝ} (hC : C ≤ 1000000) :
    C * σ.t ^ precision ≤ σ.covBound := by
  rw [covBound, ← pow_mul]
  exact mul_pow_le_pow ht hC (by norm_num [precision])

/-- The covariance of two guards, at the precision of the conditions. -/
private theorem bernCov_ev_guard_le_precision (ht : σ.t ≤ 1) {x y : Port} (hxy : x ≠ y) :
    bernCov σ.p (σ.ev (guard x)) (σ.ev (guard y)) ≤ 6 * σ.t ^ precision := by
  have hx := abs_le.1 (σ.near.guard_one x)
  have hy := abs_le.1 (σ.near.guard_one y)
  have hxy := abs_le.1 (σ.near.guard_two x y hxy)
  rw [← σ.bernExp_ev] at hx hy hxy
  obtain ⟨h0, h1⟩ := σ.bernExp_ev_mem_Icc (guard y)
  have h₁ := mul_le_mul_of_nonneg_right hx.1 h0
  have h₂ := mul_le_mul_of_nonneg_left hy.1 σ.t_pos.le
  have hP := pow_nonneg σ.t_pos.le precision
  rw [bernCov, ← bernExp_congr σ.p (σ.ev_inter _ _)]
  linarith [mul_le_of_le_one_left hP ht, mul_le_of_le_one_right hP h1]

/-- The guards have probability `t`, up to a high power of `t`. -/
theorem abs_bernExp_ev_guard_sub_le (ht : σ.t ≤ 1 / 1000) (x : Port) :
    |bernExp σ.p (σ.ev (guard x)) - σ.t| ≤ σ.t ^ 1000 := by
  rw [σ.bernExp_ev]
  exact (σ.near.guard_one x).trans (mul_pow_le_pow ht (by norm_num) (by norm_num [precision]))

private theorem pow_1000_le_half (ht : σ.t ≤ 1 / 1000) : σ.t ^ 1000 ≤ σ.t / 2 := by
  linarith [mul_pow_le_pow ht (C := 2) (m := 1) (n := 1000) (by norm_num) (by norm_num),
    pow_one σ.t]

/-- A guard has a mean of at most `2 t`. -/
theorem bernExp_ev_guard_le (ht : σ.t ≤ 1 / 1000) (x : Port) :
    bernExp σ.p (σ.ev (guard x)) ≤ 2 * σ.t := by
  linarith [(abs_le.1 (abs_bernExp_ev_guard_sub_le ht x)).2, pow_1000_le_half ht, σ.t_pos]

/-- A guard has a mean of at least `t / 2`. -/
theorem le_bernExp_ev_guard (ht : σ.t ≤ 1 / 1000) (x : Port) :
    σ.t / 2 ≤ bernExp σ.p (σ.ev (guard x)) := by
  linarith [(abs_le.1 (abs_bernExp_ev_guard_sub_le ht x)).1, pow_1000_le_half ht]

/-- A guard has a positive mean. -/
theorem bernExp_ev_guard_pos (ht : σ.t ≤ 1 / 1000) (x : Port) :
    0 < bernExp σ.p (σ.ev (guard x)) :=
  (half_pos σ.t_pos).trans_le (le_bernExp_ev_guard ht x)

/-- **The guards of the ports are a family of guards.** -/
theorem isGuardFamily (ht : σ.t ≤ 1 / 1000) :
    IsGuardFamily σ.p (fun y => σ.ev (guard y)) σ.covBound where
  monotone := σ.monotone_ev_guard
  eq_zero_or_one y := σ.ev_eq_zero_or_one (guard y)
  mean_le y := by linarith [bernExp_ev_guard_le ht y]
  sum_cov_le y := by
    refine (sum_le_card_nsmul _ _ (6 * σ.t ^ precision) fun x hx =>
      bernCov_ev_guard_le_precision (ht.trans (by norm_num)) (ne_of_mem_erase hx)).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (cast_card_le_port _)
      (mul_nonneg (by norm_num) (pow_nonneg σ.t_pos.le _))).trans ?_
    rw [← mul_assoc]
    exact mul_pow_precision_le_covBound ht (by norm_num)

/-- A guard hardly feels the product of the guards of other ports. -/
theorem bernCov_guards_le (ht : σ.t ≤ 1 / 1000) {A : Finset Port} {y : Port} (hy : y ∉ A) :
    bernCov σ.p (σ.guards A) (σ.ev (guard y)) ≤ σ.t ^ 1000 :=
  ((isGuardFamily ht).bernCov_allOn_le σ.fullSupport hy).trans (covBound_le_pow ht (by norm_num))

/-! ### Exact patterns -/

private theorem prod_ite_mem {A : Finset Port} (f g : Port → ℝ) :
    ∏ x, (if x ∈ A then f x else g x) = (∏ x ∈ A, f x) * ∏ x ∈ Aᶜ, g x := by
  rw [← prod_mul_prod_compl A]
  exact congrArg₂ _ (prod_congr rfl fun x hx => ite_eq_left hx)
    (prod_congr rfl fun x hx => ite_eq_right (mem_compl.1 hx))

/-- **The probability of an exact pattern** is that of independent guards. -/
theorem abs_bernExp_activePattern_sub_le (ht : σ.t ≤ 1 / 1000) (A : Finset Port) :
    |bernExp σ.p (σ.ev (activePattern A)) - σ.t ^ A.card * (1 - σ.t) ^ (156 - A.card)| ≤
      σ.t ^ 998 := by
  have h0 := σ.t_pos
  have h := abs_bernExp_finset_prod_sub_le σ.isBias (s := univ) (κ := σ.t ^ 1000)
    (f := fun x ω => if x ∈ A then σ.ev (guard x) ω else 1 - σ.ev (guard x) ω)
    (a := fun x => σ.ev (guard x)) (q := fun x => if x ∈ A then σ.t else 1 - σ.t)
    (fun x _ => ?_) (fun x _ ω => ?_) (fun x _ y _ hxy => ?_) (fun x _ => ?_) fun x _ => ?_
  · rw [bernExp_congr _ fun ω => prod_ite_mem _ _, prod_ite_mem, prod_const, prod_const,
      card_compl, card_univ, card_port] at h
    refine (le_of_eq ?_).trans (h.trans (mul_pow_le_pow ht (by norm_num) (by norm_num)))
    rw [bernExp_congr _ fun ω => σ.ev_activePattern ω A]
    rfl
  · by_cases hx : x ∈ A <;> simp only [hx, ite_true, ite_false]
    exacts [(σ.monotone_ev_guard x).incrementLE, (σ.monotone_ev_guard x).incrementLE.const_sub 1]
  · have := σ.ev_mem_Icc (guard x) ω
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [this.1, this.2]
  · exact ((isGuardFamily ht).bernCov_le σ.fullSupport hxy).trans (covBound_le_pow ht (by norm_num))
  · split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · have := abs_bernExp_ev_guard_sub_le ht x
    by_cases hx : x ∈ A <;> simp only [hx, ite_true, ite_false]
    · exact this
    · rwa [bernExp_sub, bernExp_const, sub_sub_sub_cancel_left, abs_sub_comm]

/-- To first order an exact pattern with `k` ports has probability `t ^ k`. -/
theorem abs_bernExp_activePattern_sub_pow_le (ht : σ.t ≤ 1 / 1000) (A : Finset Port) :
    |bernExp σ.p (σ.ev (activePattern A)) - σ.t ^ A.card| ≤ 157 * σ.t ^ (A.card + 1) := by
  have h0 := σ.t_pos.le
  have hk := pow_nonneg h0 A.card
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_bernExp_activePattern_sub_le ht A)
  have hq1 : (1 - σ.t) ^ (156 - A.card) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  -- Bernoulli's inequality
  have hq0 : 1 - 156 * σ.t ≤ (1 - σ.t) ^ (156 - A.card) := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -σ.t by linarith) (156 - A.card)
    have hm : ((156 - A.card : ℕ) : ℝ) ≤ 156 := by exact_mod_cast Nat.sub_le 156 A.card
    rw [← sub_eq_add_neg] at h
    linarith [mul_le_mul_of_nonneg_right hm h0]
  have h3 : σ.t ^ 998 ≤ σ.t ^ (A.card + 1) := t_pow_anti ht (by have := card_le_port A; lia)
  rw [pow_succ σ.t A.card] at h3 ⊢
  have h4 := mul_le_mul_of_nonneg_left hq0 hk
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hq1 hk, mul_nonneg hk h0]

/-- An exact pattern with `k` ports has probability at least `t ^ k / 2`. -/
theorem le_bernExp_activePattern (ht : σ.t ≤ 1 / 1000) (A : Finset Port) :
    σ.t ^ A.card / 2 ≤ bernExp σ.p (σ.ev (activePattern A)) := by
  have h := (abs_le.1 (abs_bernExp_activePattern_sub_pow_le ht A)).1
  rw [pow_succ] at h
  linarith [mul_le_mul_of_nonneg_left ht (pow_nonneg σ.t_pos.le A.card),
    pow_nonneg σ.t_pos.le A.card]

/-- Every exact pattern has probability at least `t ^ 156 / 2`. -/
theorem pow_div_two_le_bernExp_activePattern (ht : σ.t ≤ 1 / 1000) (A : Finset Port) :
    σ.t ^ 156 / 2 ≤ bernExp σ.p (σ.ev (activePattern A)) :=
  (div_le_div_of_nonneg_right (t_pow_anti ht (card_le_port A)) zero_le_two).trans
    (le_bernExp_activePattern ht A)

/-- Every exact pattern has positive probability. -/
theorem bernExp_activePattern_pos (ht : σ.t ≤ 1 / 1000) (A : Finset Port) :
    0 < bernExp σ.p (σ.ev (activePattern A)) :=
  (half_pos (pow_pos σ.t_pos _)).trans_le (le_bernExp_activePattern ht A)

/-- All guards are on with probability at least `t ^ 156 / 2`. -/
theorem le_bernExp_guards_univ (ht : σ.t ≤ 1 / 1000) :
    σ.t ^ 156 / 2 ≤ bernExp σ.p (σ.guards univ) :=
  σ.ev_activePattern_univ ▸ pow_div_two_le_bernExp_activePattern ht univ

/-- All guards are on with positive probability. -/
theorem bernExp_guards_univ_pos (ht : σ.t ≤ 1 / 1000) : 0 < bernExp σ.p (σ.guards univ) :=
  (half_pos (pow_pos σ.t_pos 156)).trans_le (le_bernExp_guards_univ ht)

end Percolation.SiteRegister.Setup
