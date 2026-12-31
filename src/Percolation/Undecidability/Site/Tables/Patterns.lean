/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Fields.Persistence

/-!
# The expectation conditional on an exact pattern

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

`Setup.EP A φ` is the expectation of `φ` conditional on the event that exactly the ports of `A` are
active; `EP univ` is `EH`. The tables of the register speak of `EP`, the fields of `EH`.

* `IsLipTest.abs_EP_sub_EH_le`: on a Lipschitz test on `A` the two expectations agree up to a high
  power of `t`; `IsLipTest.EH_abs_sub_le` is the form for the distance of two Lipschitz tests.
* `Fields.EP_loc_mul_one_sub_ev_le` (persistence): on every pattern a localized test lies below its
  event; `Fields.EP_abs_loc_sub_ev_le`: on its own pattern it agrees with its event.
* `Fields.EP_abs_loc_sub_ev_le_of_le`: a function below another one with the same mean is close to
  it (`EP_abs_sub_le`); so a localized test agrees with its event on every pattern on which the
  event is not more frequent than on its own pattern.

An error is *tiny* if it is a multiple of `t ^ 500`; this is small even against `t * √t`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.SiteRegister.Setup

variable {σ : Setup} {A : Finset Port} {E : Set (Setoid RegTerminal)}
  {φ ψ f : (Fin σ.n → Bool) → ℝ} {M M' : ℝ}

/-! ### Small powers -/

/-- A guard is rare even against the errors `√t` of the tables. -/
theorem le_sqrt_div (ht : σ.t ≤ 1 / 1000000) : σ.t ≤ √σ.t / 1000 := by
  have h : √σ.t ≤ 1 / 1000 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  linarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg σ.t), Real.mul_self_sqrt σ.t_pos.le]

/-- Tiny errors are small against `t * √t`. -/
theorem pow_500_le (ht : σ.t ≤ 1 / 1000000) : σ.t ^ 500 ≤ σ.t * √σ.t / 1000000 := by
  have h₁ := mul_pow_le_pow (ht.trans (by norm_num)) le_rfl (m := 2) (n := 500) (by norm_num)
  have h₂ : σ.t ≤ √σ.t := by linarith [le_sqrt_div ht, Real.sqrt_nonneg σ.t]
  linarith [mul_le_mul_of_nonneg_left h₂ σ.t_pos.le]

/-- Tiny errors are small against `√t`. -/
theorem pow_500_le_sqrt (ht : σ.t ≤ 1 / 1000000) : σ.t ^ 500 ≤ √σ.t / 1000000 := by
  linarith [pow_500_le ht, mul_le_of_le_one_left (Real.sqrt_nonneg σ.t) (by linarith : σ.t ≤ 1)]

/-! ### The expectation conditional on an exact pattern -/

variable (σ A) in
/-- The expectation conditional on the exact pattern `A`: the ports of `A` are active and the others
are not. For all ports it is `Setup.EH`. -/
noncomputable def EP (φ : (Fin σ.n → Bool) → ℝ) : ℝ :=
  bernCondExp σ.p (σ.ev (activePattern A)) φ

/-- On the pattern of all ports the conditional expectation is `EH`. -/
theorem EP_univ (φ : (Fin σ.n → Bool) → ℝ) : σ.EP univ φ = σ.EH φ := by
  rw [EP, EH, ev_activePattern_univ]

/-- `EP A` is additive. -/
theorem EP_add (φ ψ : (Fin σ.n → Bool) → ℝ) :
    σ.EP A (fun ω => φ ω + ψ ω) = σ.EP A φ + σ.EP A ψ :=
  bernCondExp_add _ _ φ ψ

/-- `EP A` of a difference. -/
theorem EP_sub (φ ψ : (Fin σ.n → Bool) → ℝ) :
    σ.EP A (fun ω => φ ω - ψ ω) = σ.EP A φ - σ.EP A ψ :=
  bernCondExp_sub _ _ φ ψ

/-- `EP A` is homogeneous. -/
theorem EP_const_mul (c : ℝ) (φ : (Fin σ.n → Bool) → ℝ) :
    σ.EP A (fun ω => c * φ ω) = c * σ.EP A φ :=
  bernCondExp_const_mul _ _ φ c

/-- `EP A` of a finite sum. -/
theorem EP_finset_sum {I : Type*} (S : Finset I) (φ : I → (Fin σ.n → Bool) → ℝ) :
    σ.EP A (fun ω => ∑ i ∈ S, φ i ω) = ∑ i ∈ S, σ.EP A (φ i) :=
  bernCondExp_finset_sum _ _ S φ

/-- `EP A` is monotone. -/
theorem EP_mono (h : ∀ ω, φ ω ≤ ψ ω) : σ.EP A φ ≤ σ.EP A ψ :=
  bernCondExp_mono σ.isBias (σ.ev_nonneg _) h

/-- `EP A` of a nonnegative function is nonnegative. -/
theorem EP_nonneg (h : ∀ ω, 0 ≤ φ ω) : 0 ≤ σ.EP A φ :=
  bernCondExp_nonneg σ.isBias (σ.ev_nonneg _) h

/-- `EP A` of the complement `1 - φ`. -/
theorem EP_one_sub (ht : σ.t ≤ 1 / 1000) (φ : (Fin σ.n → Bool) → ℝ) :
    σ.EP A (fun ω => 1 - φ ω) = 1 - σ.EP A φ :=
  bernCondExp_one_sub (bernExp_activePattern_pos ht A) φ

/-- The conditional probability of the complement of an event. -/
theorem EP_ev_compl (ht : σ.t ≤ 1 / 1000) (E : Set (Setoid RegTerminal)) :
    σ.EP A (σ.ev Eᶜ) = 1 - σ.EP A (σ.ev E) :=
  (congrArg _ (funext fun ω => σ.ev_compl E ω)).trans (EP_one_sub ht _)

/-- Means differ by at most the mean distance. -/
theorem abs_EP_sub_le (φ ψ : (Fin σ.n → Bool) → ℝ) :
    |σ.EP A φ - σ.EP A ψ| ≤ σ.EP A fun ω => |φ ω - ψ ω| :=
  abs_bernCondExp_sub_le σ.isBias (σ.ev_nonneg _) φ ψ

/-- **Equal means**: if `φ` lies below `ψ` up to a small error, the distance of the two functions is
the difference of the means. -/
theorem EP_abs_sub_le (hφ : ∀ ω, φ ω ∈ Set.Icc (0 : ℝ) 1) (hψ : ∀ ω, ψ ω ∈ Set.Icc (0 : ℝ) 1) :
    σ.EP A (fun ω => |φ ω - ψ ω|) ≤
      σ.EP A ψ - σ.EP A φ + 2 * σ.EP A fun ω => φ ω * (1 - ψ ω) := by
  rw [← EP_sub, ← EP_const_mul, ← EP_add]
  refine EP_mono fun ω => abs_le.2 ?_
  constructor <;> linarith [mul_le_of_le_one_left (hψ ω).1 (hφ ω).2,
    mul_le_of_le_one_right (hφ ω).1 (hψ ω).2]

/-! ### Transfer to the condition that all guards are on -/

/-- The probability of an exact pattern absorbs a high power of `t`. -/
private theorem pow_742_le_mul (ht : σ.t ≤ 1 / 1000) (A : Finset Port) :
    σ.t ^ 742 ≤ σ.t ^ 500 * bernExp σ.p (σ.ev (activePattern A)) := by
  have h₁ := mul_le_mul_of_nonneg_left (pow_div_two_le_bernExp_activePattern ht A)
    (pow_nonneg σ.t_pos.le 500)
  have h₂ := mul_pow_le_pow ht (C := 2) (m := 500 + 156) (n := 742) (by norm_num) (by norm_num)
  rw [pow_add] at h₂
  linarith

/-- A function of small mean on the exact pattern `A` has a tiny conditional mean. -/
theorem EP_le_pow (ht : σ.t ≤ 1 / 1000)
    (h : bernExp σ.p (fun ω => σ.ev (activePattern A) ω * φ ω) ≤ σ.t ^ 742) :
    σ.EP A φ ≤ σ.t ^ 500 :=
  (div_le_iff₀ (bernExp_activePattern_pos ht A)).2 (h.trans (pow_742_le_mul ht A))

/-- **Transfer**: the means of a Lipschitz test on `A` under the exact pattern `A` and under the
condition that all guards are on differ by a tiny amount. -/
theorem IsLipTest.abs_EP_sub_EH_le (ht : σ.t ≤ 1 / 1000) (hf : σ.IsLipTest A (σ.t ^ 900) M f) :
    |σ.EP A f - σ.EH f| ≤ (1 + M) * σ.t ^ 500 := by
  have hπ := bernExp_activePattern_pos ht A
  have hM : 0 ≤ M := hf.nonneg
  have h := hf.abs_pattern_sub_EH_le ht (t_pow_anti ht (by norm_num))
  rw [show σ.t ^ 900 / σ.t ^ 158 = σ.t ^ 742 by
    rw [div_eq_iff (pow_pos σ.t_pos 158).ne', ← pow_add]] at h
  rw [EP, bernCondExp, div_sub' hπ.ne', abs_div, abs_of_pos hπ, div_le_iff₀ hπ, mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (pow_742_le_mul ht A) (by linarith))

/-- Transfer for the distance of two Lipschitz tests. -/
theorem IsLipTest.EH_abs_sub_le (ht : σ.t ≤ 1 / 1000) (hf : σ.IsLipTest A (σ.t ^ 900) M φ)
    (hg : σ.IsLipTest A (σ.t ^ 900) M' ψ) :
    σ.EH (fun ω => |φ ω - ψ ω|) ≤
      σ.EP A (fun ω => |φ ω - ψ ω|) + (2 + M + M') * σ.t ^ 500 := by
  have h := (abs_le.1 ((hf.abs_sub_div_two hg).abs_EP_sub_EH_le ht)).1
  simp only [div_eq_inv_mul, EP_const_mul, EH_const_mul] at h
  linarith

/-! ### The localized tests on exact patterns -/

namespace Fields

variable (F : σ.Fields) {J : LocalTest}

/-- The mean of a localized test is the same on every pattern that contains its ports, up to a tiny
error. -/
theorem abs_EP_loc_sub_EH_le (ht : σ.t ≤ 1 / 1000) (hJ : J.Admissible) (hA : J.active ⊆ A) :
    |σ.EP A (F.loc J) - σ.EH (F.loc J)| ≤ 2 * σ.t ^ 500 :=
  ((F.isTest_loc hJ hA).isLipTest.abs_EP_sub_EH_le ht).trans_eq (by ring)

/-- **Persistence** on an exact pattern. -/
theorem EP_loc_mul_one_sub_ev_le (ht : σ.t ≤ 1 / 1000) (hJ : J.Admissible) (A : Finset Port) :
    σ.EP A (fun ω => F.loc J ω * (1 - σ.ev J.event ω)) ≤ σ.t ^ 500 :=
  EP_le_pow ht <| ((bernExp_mono σ.isBias fun ω => mul_le_of_le_one_left
    (mul_nonneg (F.loc_mem_Icc hJ ω).1 (sub_nonneg.2 (σ.ev_le_one _ ω)))
      (σ.ev_le_one _ ω)).trans (F.bernExp_loc_mul_one_sub_ev_le ht hJ)).trans
        (t_pow_anti ht (by norm_num))

/-- Persistence on an event that excludes the local test. -/
theorem EP_ev_mul_loc_le (ht : σ.t ≤ 1 / 1000) (hJ : J.Admissible) (A : Finset Port)
    (hE : Disjoint E J.event) : σ.EP A (fun ω => σ.ev E ω * F.loc J ω) ≤ σ.t ^ 500 := by
  refine (EP_mono fun ω => ?_).trans (F.EP_loc_mul_one_sub_ev_le ht hJ A)
  rw [mul_comm, ← ev_compl]
  exact mul_le_mul_of_nonneg_left (σ.ev_mono ω hE.subset_compl_right) (F.loc_mem_Icc hJ ω).1

/-- On its own pattern a localized test agrees with its event. -/
theorem EP_abs_loc_sub_ev_le (ht : σ.t ≤ 1 / 1000) (hJ : J.Admissible) :
    σ.EP J.active (fun ω => |F.loc J ω - σ.ev J.event ω|) ≤ σ.t ^ 500 :=
  EP_le_pow ht ((F.loc_close J hJ).trans (t_pow_anti ht (by norm_num)))

/-- The probability of a local test on its own pattern is the mean of the localized test. -/
theorem abs_EP_ev_sub_EH_loc_le (ht : σ.t ≤ 1 / 1000) (hJ : J.Admissible) :
    |σ.EP J.active (σ.ev J.event) - σ.EH (F.loc J)| ≤ 3 * σ.t ^ 500 := by
  have h₁ := (abs_EP_sub_le (F.loc J) (σ.ev J.event)).trans (F.EP_abs_loc_sub_ev_le ht hJ)
  have h₂ := F.abs_EP_loc_sub_EH_le ht hJ subset_rfl
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- **Agreement on larger patterns**: a localized test agrees with its event on every pattern on
which the event is not more frequent than on its own pattern. -/
theorem EP_abs_loc_sub_ev_le_of_le (ht : σ.t ≤ 1 / 1000) (hJ : J.Admissible) (hA : J.active ⊆ A)
    {κ : ℝ} (h : σ.EP A (σ.ev J.event) ≤ σ.EP J.active (σ.ev J.event) + κ) :
    σ.EP A (fun ω => |F.loc J ω - σ.ev J.event ω|) ≤ κ + 7 * σ.t ^ 500 := by
  linarith [EP_abs_sub_le (A := A) (F.loc_mem_Icc hJ) (σ.ev_mem_Icc J.event),
    F.EP_loc_mul_one_sub_ev_le ht hJ A, (abs_le.1 (F.abs_EP_loc_sub_EH_le ht hJ hA)).1,
    (abs_le.1 (F.abs_EP_ev_sub_EH_loc_le ht hJ)).2]

end Fields

end Percolation.SiteRegister.Setup
