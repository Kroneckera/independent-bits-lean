/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Fields.Basic

/-!
# Averages of a localized test over one port

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

Let `U` be an average of `B` over the port `x` (`IsAverage`). This file reads the average under the
expectation conditional on all guards:

* `IsAverage.EH_mul_le`: against a test, the average lies below the raw function, also when the test
  contains averages over the same port;
* `IsAverage.le_EH_mul`: against a test that does not feel the guard of `x`, it replaces the raw
  function;
* `IsAverage.EH_sum_sub_sq_le`: if raw functions add up to a multiple of such a test, so do their
  averages, in mean square;
* `IsAverage.abs_EH_sub_mul_le`: then each average replaces its raw function against every test;
* `IsAverage.mul_EH_mul_mul_le`: two averages over the same port are multiplied. The guard of `x`
  enters the product of the raw functions only once, so the mean of `m U U'` is at most that of
  `m B B'` divided by the probability of the guard, for a difference `m` of tests.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.SiteRegister.Setup

variable {σ : Setup} {x : Port}

/-! ### The guard of one port -/

/-- The guard of `x` splits off from the product of all guards. -/
theorem ev_guard_mul_guards_erase (x : Port) (ω : Fin σ.n → Bool) :
    σ.ev (guard x) ω * σ.guards (univ.erase x) ω = σ.guards univ ω :=
  mul_prod_erase univ (fun y => σ.ev (guard y) ω) (mem_univ x)

/-- The mean on all guards splits into the guard of `x` and the other guards, up to a
covariance. -/
theorem bernExp_guards_univ_mul (x : Port) (φ : (Fin σ.n → Bool) → ℝ) :
    bernExp σ.p (fun ω => σ.guards univ ω * φ ω) =
      bernCov σ.p (fun ω => φ ω * σ.guards (univ.erase x) ω) (σ.ev (guard x)) +
        bernExp σ.p (fun ω => φ ω * σ.guards (univ.erase x) ω) * bernExp σ.p (σ.ev (guard x)) := by
  rw [← bernExp_mul_eq_bernCov_add]
  refine bernExp_congr _ fun ω => ?_
  rw [← ev_guard_mul_guards_erase x]
  ring

/-- An inequality between means on the event that all guards are on, relative to the probability of
this event. -/
theorem EH_le_EH_add (ht : σ.t ≤ 1 / 1000) {φ ψ : (Fin σ.n → Bool) → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : bernExp σ.p (fun ω => σ.guards univ ω * φ ω) ≤
      bernExp σ.p (fun ω => σ.guards univ ω * ψ ω) + δ * (σ.t ^ 156 / 2)) :
    σ.EH φ ≤ σ.EH ψ + δ := by
  have hN := bernExp_guards_univ_pos ht
  rw [EH, EH, bernCondExp, bernCondExp, div_add' _ _ _ hN.ne', div_le_div_iff_of_pos_right hN]
  exact h.trans (by gcongr; exact le_bernExp_guards_univ ht)

namespace IsAverage

variable {B U B' U' V M Φ J : (Fin σ.n → Bool) → ℝ}

/-! ### One average against a test -/

/-- An average is a test for every set of ports that contains all ports but `x`. -/
theorem isTest (ht : σ.t ≤ 1 / 1000) (h : σ.IsAverage x B U) :
    σ.IsTest (univ.erase x) (σ.t ^ 380) U :=
  ⟨h.monotone, h.mem_Icc, fun y hy => by
    obtain rfl : y = x := by simpa using hy
    exact h.cov_le.trans (t_pow_anti ht (by norm_num))⟩

/-- On the guard of `x` the raw function sees all guards. -/
theorem bernExp_guards_mul (h : σ.IsAverage x B U) (V : (Fin σ.n → Bool) → ℝ) :
    bernExp σ.p (fun ω => σ.guards univ ω * (B ω * V ω)) =
      bernExp σ.p fun ω => B ω * (V ω * σ.guards (univ.erase x) ω) := by
  refine bernExp_congr _ fun ω => ?_
  have hB : σ.ev (guard x) ω * B ω = B ω := by
    rcases σ.ev_eq_zero_or_one (guard x) ω with h0 | h1
    · rw [h0, zero_mul, le_antisymm ((h.left_le ω).trans_eq h0) (h.left_mem_Icc ω).1]
    · rw [h1, one_mul]
  rw [← ev_guard_mul_guards_erase x]
  linear_combination (V ω * σ.guards (univ.erase x) ω) * hB

/-- The lower product inequality with all other guards on. No covariance is lost. -/
theorem mul_bernExp_le (h : σ.IsAverage x B U) (hV : Monotone V) (hV0 : ∀ ω, 0 ≤ V ω) :
    bernExp σ.p (σ.ev (guard x)) *
        bernExp σ.p (fun ω => U ω * (V ω * σ.guards (univ.erase x) ω)) ≤
      bernExp σ.p fun ω => σ.guards univ ω * (B ω * V ω) := by
  rw [h.bernExp_guards_mul]
  exact h.mul_le _ (hV.mul (σ.monotone_guards _) hV0 fun ω => σ.guards_nonneg ω _)

/-- The upper product inequality with all other guards on, for tests that do not feel the guard of
`x`. -/
theorem bernExp_le_mul (ht : σ.t ≤ 1 / 1000) (h : σ.IsAverage x B U)
    (hV : σ.IsTest (univ.erase x) (σ.t ^ 890) V) :
    bernExp σ.p (fun ω => σ.guards univ ω * (B ω * V ω)) ≤
      bernExp σ.p (σ.ev (guard x)) *
        bernExp σ.p (fun ω => U ω * (V ω * σ.guards (univ.erase x) ω)) + σ.t ^ 480 := by
  have hVG := hV.mul (isTest_guards ht (univ.erase x))
  rw [h.bernExp_guards_mul]
  refine (h.le_mul _ hVG.monotone).trans (add_le_add le_rfl ?_)
  rw [inv_mul_le_iff₀ (pow_pos σ.t_pos 400), ← pow_add]
  have h₁ : σ.t ^ 1000 ≤ σ.t ^ 890 := t_pow_anti ht (by norm_num)
  have h₂ : 2 * σ.t ^ 890 ≤ σ.t ^ (400 + 480) := mul_pow_le_pow ht (by norm_num) (by norm_num)
  linarith [hVG.cov_le x (notMem_erase x univ)]

/-- **Averaging loses nothing**: against a test that hardly feels the guard of `x`, the average lies
below the raw function. -/
theorem EH_mul_le (ht : σ.t ≤ 1 / 1000) (h : σ.IsAverage x B U)
    (hV : σ.IsTest (univ.erase x) (σ.t ^ 380) V) :
    σ.EH (fun ω => U ω * V ω) ≤ σ.EH (fun ω => B ω * V ω) + σ.t ^ 200 := by
  have hc := (((h.isTest ht).mul hV).mul (isTest_guards ht (univ.erase x))).cov_le x
    (notMem_erase x univ)
  have h₁ := h.mul_bernExp_le hV.monotone hV.nonneg
  have h₂ : 6 * σ.t ^ 380 ≤ σ.t ^ 356 := mul_pow_le_pow ht (by norm_num) (by norm_num)
  have h₃ : σ.t ^ 1000 ≤ σ.t ^ 380 := t_pow_anti ht (by norm_num)
  refine EH_le_EH_add ht (pow_nonneg σ.t_pos.le _) ?_
  rw [bernExp_guards_univ_mul x, show σ.t ^ 200 * (σ.t ^ 156 / 2) = σ.t ^ 356 / 2 by ring]
  simp only [mul_assoc] at hc h₁ ⊢
  linarith

/-- Against a test that does not feel the guard of `x`, the average replaces the raw function. -/
theorem le_EH_mul (ht : σ.t ≤ 1 / 1000) (h : σ.IsAverage x B U)
    (hV : σ.IsTest (univ.erase x) (σ.t ^ 890) V) :
    σ.EH (fun ω => B ω * V ω) ≤ σ.EH (fun ω => U ω * V ω) + σ.t ^ 200 := by
  have hc := bernCov_nonneg σ.isBias (((h.isTest ht).mul hV).mul
    (isTest_guards ht (univ.erase x))).monotone (σ.monotone_ev_guard x)
  have h₁ := h.bernExp_le_mul ht hV
  have h₂ : 2 * σ.t ^ 480 ≤ σ.t ^ 356 := mul_pow_le_pow ht (by norm_num) (by norm_num)
  refine EH_le_EH_add ht (pow_nonneg σ.t_pos.le _) ?_
  rw [bernExp_guards_univ_mul x fun ω => U ω * V ω,
    show σ.t ^ 200 * (σ.t ^ 156 / 2) = σ.t ^ 356 / 2 by ring]
  simp only [mul_assoc] at hc h₁ ⊢
  linarith

/-! ### Families of averages with a known sum -/

section Family

variable {I : Type*} [Fintype I] {B U : I → (Fin σ.n → Bool) → ℝ} {T V : (Fin σ.n → Bool) → ℝ}
  {c e : ℝ}

/-- If the raw functions add up to a multiple of a test that does not feel the guard of `x`, then so
do the averages, in mean square. -/
theorem EH_sum_sub_sq_le (ht : σ.t ≤ 1 / 1000) (h : ∀ i, σ.IsAverage x (B i) (U i))
    (hT : σ.IsTest (univ.erase x) (σ.t ^ 890) T) (hc : 0 ≤ c)
    (hB : σ.EH (fun ω => |∑ i, B i ω - c * T ω|) ≤ e) :
    σ.EH (fun ω => (∑ i, U i ω - c * T ω) ^ 2) ≤
      (c + Fintype.card I) * (e + Fintype.card I * σ.t ^ 200) := by
  have key : ∀ {W : (Fin σ.n → Bool) → ℝ}, (∀ ω, W ω ∈ Set.Icc (0 : ℝ) 1) →
      |σ.EH (fun ω => (∑ i, B i ω - c * T ω) * W ω)| ≤ e := fun hW =>
    (abs_EH_le _).trans ((σ.EH_mono fun ω => by
      rw [abs_mul, abs_of_nonneg (hW ω).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hW ω).2).trans hB)
  have hsum : ∀ X : I → (Fin σ.n → Bool) → ℝ, ∀ W : (Fin σ.n → Bool) → ℝ,
      σ.EH (fun ω => (∑ i, X i ω - c * T ω) * W ω) =
        ∑ i, σ.EH (fun ω => X i ω * W ω) - σ.EH (fun ω => c * T ω * W ω) := fun X W => by
    simp only [sub_mul, sum_mul, EH_sub, EH_finset_sum]
  -- the defect of the averages against each average, and against the test
  have h₁ : ∀ j, σ.EH (fun ω => (∑ i, U i ω - c * T ω) * U j ω) ≤
      e + Fintype.card I * σ.t ^ 200 := fun j => by
    have h₂ := sum_le_sum fun i (_ : i ∈ univ) => (h i).EH_mul_le ht ((h j).isTest ht)
    have h₃ := (abs_le.1 (key (h j).mem_Icc)).2
    rw [hsum] at h₃ ⊢
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h₂
    linarith
  have h₂ : -(e + Fintype.card I * σ.t ^ 200) ≤
      σ.EH (fun ω => (∑ i, U i ω - c * T ω) * T ω) := by
    have h₃ := sum_le_sum fun i (_ : i ∈ univ) => (h i).le_EH_mul ht hT
    have h₄ := (abs_le.1 (key hT.mem_Icc)).1
    rw [hsum] at h₄ ⊢
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h₃
    linarith
  have h₃ := sum_le_card_nsmul univ _ _ fun j _ => h₁ j
  rw [← EH_finset_sum, card_univ, nsmul_eq_mul] at h₃
  have h₄ : σ.EH (fun ω => (∑ i, U i ω - c * T ω) ^ 2) =
      σ.EH (fun ω => ∑ j, (∑ i, U i ω - c * T ω) * U j ω) -
        c * σ.EH (fun ω => (∑ i, U i ω - c * T ω) * T ω) := by
    simp only [← EH_const_mul, ← EH_sub, ← mul_sum]
    exact σ.EH_congr fun ω => by ring
  linarith [mul_le_mul_of_nonneg_left h₂ hc]

/-- If the raw functions and the averages have almost the same sum, then every average replaces its
raw function against every test that hardly feels the guard of `x`: all differences are almost
nonnegative, and their sum is small. The test may contain averages over the port `x`. -/
theorem abs_EH_sub_mul_le (ht : σ.t ≤ 1 / 1000) (h : ∀ i, σ.IsAverage x (B i) (U i))
    (hV : σ.IsTest (univ.erase x) (σ.t ^ 380) V) {R : (Fin σ.n → Bool) → ℝ} {r : ℝ}
    (hB : σ.EH (fun ω => |∑ i, B i ω - R ω|) ≤ e) (hU : σ.EH (fun ω => |∑ i, U i ω - R ω|) ≤ r)
    (i : I) :
    |σ.EH fun ω => (B i ω - U i ω) * V ω| ≤ e + r + Fintype.card I * σ.t ^ 200 := by
  have h₁ : ∀ j, 0 ≤ σ.EH (fun ω => (B j ω - U j ω) * V ω) + σ.t ^ 200 := fun j => by
    simp only [sub_mul, EH_sub]
    linarith [(h j).EH_mul_le ht hV]
  have h₂ : ∑ j, σ.EH (fun ω => (B j ω - U j ω) * V ω) ≤ e + r := by
    rw [← EH_finset_sum]
    refine (σ.EH_mono (ψ := fun ω => |∑ i, B i ω - R ω| + |∑ i, U i ω - R ω|) fun ω => ?_).trans
      ((EH_add ..).trans_le (add_le_add hB hU))
    rw [← sum_mul, sum_sub_distrib, ← sub_sub_sub_cancel_right _ _ (R ω)]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hV.nonneg ω)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (hV.le_one ω)).trans (abs_sub _ _))
  have h₃ := single_le_sum (fun j _ => h₁ j) (mem_univ i)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h₃
  have he : 0 ≤ e := (σ.EH_nonneg fun ω => abs_nonneg _).trans hB
  have hr : 0 ≤ r := (σ.EH_nonneg fun ω => abs_nonneg _).trans hU
  have hk : σ.t ^ 200 ≤ Fintype.card I * σ.t ^ 200 := le_mul_of_one_le_left
    (pow_nonneg σ.t_pos.le _) (by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩)
  exact abs_le.2 ⟨by linarith [h₁ i], by linarith [pow_pos σ.t_pos 200]⟩

end Family

/-! ### Two averages over the same port -/

/-- For increasing `Φ ≤ M` and an increasing `J` with values in `[0, 1]` the function
`(M - Φ) J + Φ` is increasing: it is the mean of `M` and `Φ` with the weights `J` and `1 - J`. -/
private theorem monotone_sub_mul_add {α : Type*} [Preorder α] {M Φ J : α → ℝ} (hM : Monotone M)
    (hΦ : Monotone Φ) (h : ∀ ω, Φ ω ≤ M ω) (hJ : Monotone J)
    (hJ01 : ∀ ω, J ω ∈ Set.Icc (0 : ℝ) 1) : Monotone fun ω => (M ω - Φ ω) * J ω + Φ ω := by
  intro ω ω' hω
  have h₁ := mul_le_mul_of_nonneg_left (hJ hω) (sub_nonneg.2 (h ω'))
  have h₂ := mul_nonneg (sub_nonneg.2 (hM hω)) (hJ01 ω).1
  have h₃ := mul_nonneg (sub_nonneg.2 (hΦ hω)) (sub_nonneg.2 (hJ01 ω).2)
  dsimp only
  linarith

/-- The average against a difference of tests times any increasing function `J`: the covariance of
`J` with the guard of `x` does not enter. -/
theorem mul_bernExp_sub_mul_le (ht : σ.t ≤ 1 / 1000) (h : σ.IsAverage x B U)
    (hM : σ.IsTest (univ.erase x) (σ.t ^ 890) M) (hΦ : σ.IsTest (univ.erase x) (σ.t ^ 890) Φ)
    (hΦM : ∀ ω, Φ ω ≤ M ω) (hJ : Monotone J) (hJ01 : ∀ ω, J ω ∈ Set.Icc (0 : ℝ) 1) :
    bernExp σ.p (σ.ev (guard x)) *
        bernExp σ.p (fun ω => U ω * ((M ω - Φ ω) * J ω * σ.guards (univ.erase x) ω)) ≤
      bernExp σ.p (fun ω => σ.guards univ ω * (B ω * ((M ω - Φ ω) * J ω))) + σ.t ^ 480 := by
  have h₁ := h.mul_bernExp_le (monotone_sub_mul_add hM.monotone hΦ.monotone hΦM hJ hJ01) fun ω =>
    add_nonneg (mul_nonneg (sub_nonneg.2 (hΦM ω)) (hJ01 ω).1) (hΦ.nonneg ω)
  have h₂ := h.bernExp_le_mul ht hΦ
  simp only [add_mul, mul_add, bernExp_add] at h₁
  linarith

/-- **Two averages over the same port** against a difference of tests: the probability of the guard
of `x` enters the product of the averages twice, that of the raw functions once. -/
theorem mul_EH_mul_mul_le (ht : σ.t ≤ 1 / 1000) (h : σ.IsAverage x B U) (h' : σ.IsAverage x B' U')
    (hM : σ.IsTest (univ.erase x) (σ.t ^ 890) M) (hΦ : σ.IsTest (univ.erase x) (σ.t ^ 890) Φ)
    (hΦM : ∀ ω, Φ ω ≤ M ω) :
    bernExp σ.p (σ.ev (guard x)) * σ.EH (fun ω => (M ω - Φ ω) * U ω * U' ω) ≤
      σ.EH (fun ω => (M ω - Φ ω) * B ω * B' ω) + σ.t ^ 220 := by
  have hp0 : 0 ≤ bernExp σ.p (σ.ev (guard x)) :=
    bernExp_nonneg σ.isBias fun ω => σ.ev_nonneg _ ω
  have hp1 : bernExp σ.p (σ.ev (guard x)) ≤ 1 := by
    linarith [bernExp_ev_guard_le ht x]
  have h₁ := h.mul_bernExp_sub_mul_le ht hM hΦ hΦM h'.monotone_left h'.left_mem_Icc
  have h₂ := h'.mul_bernExp_sub_mul_le ht hM hΦ hΦM h.monotone h.mem_Icc
  rw [h'.bernExp_guards_mul] at h₂
  -- the covariance with the guard of `x`
  have hcov := (abs_le.1 (((((hM.sub hΦ).mono Subset.rfl (t_pow_anti ht (by norm_num)) le_rfl).mul
    (h.isTest ht).isLipTest).mul (h'.isTest ht).isLipTest).mul ((isTest_guards ht
      (univ.erase x)).mono Subset.rfl (t_pow_anti ht (by norm_num))).isLipTest
        |>.abs_bernCov_le (notMem_erase x univ))).2
  -- comparison of the three products
  have e₁ : bernExp σ.p (fun ω => U ω * ((M ω - Φ ω) * B' ω * σ.guards (univ.erase x) ω)) =
      bernExp σ.p fun ω => B' ω * ((M ω - Φ ω) * U ω * σ.guards (univ.erase x) ω) :=
    bernExp_congr _ fun ω => by ring
  have e₂ : bernExp σ.p (fun ω => U' ω * ((M ω - Φ ω) * U ω * σ.guards (univ.erase x) ω)) =
      bernExp σ.p fun ω => (M ω - Φ ω) * U ω * U' ω * σ.guards (univ.erase x) ω :=
    bernExp_congr _ fun ω => by ring
  have e₃ : bernExp σ.p (fun ω => σ.guards univ ω * (B ω * ((M ω - Φ ω) * B' ω))) =
      bernExp σ.p fun ω => σ.guards univ ω * ((M ω - Φ ω) * B ω * B' ω) :=
    bernExp_congr _ fun ω => by ring
  rw [e₁, e₃] at h₁
  rw [e₂] at h₂
  rw [← EH_const_mul]
  refine EH_le_EH_add ht (pow_nonneg σ.t_pos.le _) ?_
  simp only [mul_left_comm _ (bernExp σ.p (σ.ev (guard x))), bernExp_const_mul]
  rw [bernExp_guards_univ_mul x fun ω => (M ω - Φ ω) * U ω * U' ω,
    show σ.t ^ 220 * (σ.t ^ 156 / 2) = σ.t ^ 376 / 2 by ring]
  have k₁ : 14 * σ.t ^ 380 ≤ σ.t ^ 376 := mul_pow_le_pow ht (by norm_num) (by norm_num)
  have k₂ := mul_le_mul_of_nonneg_left (add_le_add hcov h₂) hp0
  have k₃ := mul_le_mul_of_nonneg_right hp1 (pow_nonneg σ.t_pos.le 380)
  have k₄ := mul_le_mul_of_nonneg_right hp1 (pow_nonneg σ.t_pos.le 480)
  linarith [t_pow_anti ht (show 380 ≤ 480 by norm_num)]

end IsAverage

end Percolation.SiteRegister.Setup
