/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Fields.Basic
public import Percolation.Undecidability.Site.Fields.Calculus

/-!
# Persistence of the localized tests

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

A localized test `loc J` is close to its event on the exact pattern of its own active ports. It lies
below its event everywhere, up to a high power of `t` (`Fields.bernExp_loc_mul_one_sub_ev_le`), in
particular on every larger exact pattern. The proof uses Harris' inequality for the guards of the
other ports, one by one (`IsTest.bernExp_mul_one_sub_le`): if `q` is the test and `h` the event,
then a guard `G_x` is almost independent of `q` and positively correlated with `q h`, so activating
`x` does not increase the mean of `q (1 - h)`.

Localized tests are also almost indicators under the condition that all guards are on
(`Fields.EH_loc_mul_one_sub_loc_le`).
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.SiteRegister.Setup

variable {σ : Setup} {A : Finset Port} {δ : ℝ} {φ : (Fin σ.n → Bool) → ℝ}

/-- Either all guards outside `A` are off, or one of them is on. -/
private theorem le_activePattern_mul_add_sum {u : (Fin σ.n → Bool) → ℝ} (hu : ∀ ω, 0 ≤ u ω)
    (hA : ∀ ω, σ.guards A ω = 0 → u ω = 0) (ω : Fin σ.n → Bool) :
    u ω ≤ σ.ev (activePattern A) ω * u ω + ∑ x ∈ Aᶜ, σ.ev (guard x) ω * u ω := by
  have hnn : ∀ x ∈ Aᶜ, 0 ≤ σ.ev (guard x) ω * u ω := fun x _ => mul_nonneg (σ.ev_nonneg _ ω) (hu ω)
  by_cases hoff : ∃ x ∈ Aᶜ, σ.ev (guard x) ω = 1
  · obtain ⟨x, hx, hx1⟩ := hoff
    have h1 := single_le_sum hnn hx
    rw [hx1, one_mul] at h1
    exact h1.trans (le_add_of_nonneg_left (mul_nonneg (σ.ev_nonneg _ ω) (hu ω)))
  · have h1 : σ.ev (activePattern A) ω = σ.guards A ω := by
      rw [σ.ev_activePattern, PosetLaws.Tools.onOff, prod_eq_one, mul_one, guards]
      intro x hx
      rw [(σ.ev_eq_zero_or_one (guard x) ω).resolve_right fun h => hoff ⟨x, hx, h⟩, sub_zero]
    refine le_add_of_le_of_nonneg ?_ (sum_nonneg hnn)
    rw [h1]
    by_cases h0 : σ.guards A ω = 0
    · rw [hA ω h0, mul_zero]
    · rw [(mul_eq_left₀ h0).1 (σ.guards_mul_self ω A), one_mul]

/-- **Persistence**, general form: a test below the guards of `A` that is small against
`1 - h` on the exact pattern `A` is small against `1 - h` everywhere. -/
theorem IsTest.bernExp_mul_one_sub_le (ht : σ.t ≤ 1 / 1000) (hδ : 0 ≤ δ) (hφ : σ.IsTest A δ φ)
    (hA : ∀ ω, φ ω ≤ σ.guards A ω) {h : (Fin σ.n → Bool) → ℝ} (hh : Monotone h)
    (h01 : ∀ ω, h ω ∈ Set.Icc (0 : ℝ) 1) {δ₀ : ℝ}
    (hδ₀ : bernExp σ.p (fun ω => σ.ev (activePattern A) ω * (φ ω * (1 - h ω))) ≤ δ₀) :
    bernExp σ.p (fun ω => φ ω * (1 - h ω)) ≤ 2 * δ₀ + 312 * δ := by
  have hu : ∀ ω, 0 ≤ φ ω * (1 - h ω) := fun ω =>
    mul_nonneg (hφ.nonneg ω) (sub_nonneg.2 (h01 ω).2)
  have hS := bernExp_nonneg σ.isBias hu
  -- Harris' inequality for one guard and the increasing function `φ h`
  have hx : ∀ x ∈ Aᶜ, bernExp σ.p (fun ω => σ.ev (guard x) ω * (φ ω * (1 - h ω))) ≤
      2 * σ.t * bernExp σ.p (fun ω => φ ω * (1 - h ω)) + δ := fun x hx => by
    have h1 : 0 ≤ bernCov σ.p (σ.ev (guard x)) fun ω => φ ω * h ω :=
      bernCov_nonneg σ.isBias (σ.monotone_ev_guard x)
        (hφ.monotone.mul hh hφ.nonneg fun ω => (h01 ω).1)
    have h2 := hφ.cov_le x (mem_compl.1 hx)
    rw [bernCov] at h1
    rw [bernCov_comm, bernCov] at h2
    have h3 := mul_le_mul_of_nonneg_right (bernExp_ev_guard_le ht x) hS
    simp only [mul_sub, mul_one, bernExp_sub] at h3 ⊢
    linarith
  have h1 := bernExp_mono σ.isBias (le_activePattern_mul_add_sum hu fun ω h0 => by
    rw [le_antisymm ((hA ω).trans_eq h0) (hφ.nonneg ω), zero_mul])
  have h2 := sum_le_card_nsmul _ _ _ hx
  rw [bernExp_add, bernExp_finset_sum] at h1
  rw [nsmul_eq_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right (cast_card_le_port Aᶜ)
    (add_nonneg (mul_nonneg (mul_nonneg zero_le_two σ.t_pos.le) hS) hδ)
  linarith [mul_le_mul_of_nonneg_right ht hS]

namespace Fields

variable (F : σ.Fields) {J : LocalTest}

/-- A localized test lies below its event, up to a high power of `t`. -/
theorem bernExp_loc_mul_one_sub_ev_le (ht : σ.t ≤ 1 / 1000) (hJ : J.Admissible) :
    bernExp σ.p (fun ω => F.loc J ω * (1 - σ.ev J.event ω)) ≤ σ.t ^ 898 := by
  have h := (F.loc_isTest J hJ).bernExp_mul_one_sub_le ht (pow_nonneg σ.t_pos.le _)
    (F.loc_le J hJ) (σ.monotone_ev J.isUpperSet_event) (σ.ev_mem_Icc _)
    ((bernExp_mono σ.isBias fun ω => ?_).trans (F.loc_close J hJ))
  · linarith [mul_pow_le_pow ht (C := 314) (m := 898) (n := 900) (by norm_num) le_rfl]
  · refine mul_le_mul_of_nonneg_left ?_ (σ.ev_nonneg _ ω)
    rcases σ.ev_eq_zero_or_one J.event ω with h | h
    · simpa only [h, sub_zero, mul_one] using le_abs_self (F.loc J ω)
    · simp only [h, sub_self, mul_zero, abs_nonneg]

/-- `x (1 - x) ≤ |x - j|` for `j = 0, 1` and `0 ≤ x ≤ 1`. -/
private theorem mul_one_sub_le_abs_sub {x j : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hj : j = 0 ∨ j = 1) : x * (1 - x) ≤ |x - j| := by
  rcases hj with rfl | rfl
  · exact (mul_le_of_le_one_right hx.1 (sub_le_self _ hx.1)).trans (by simpa using le_abs_self x)
  · exact (mul_le_of_le_one_left (sub_nonneg.2 hx.2) hx.2).trans
      (abs_sub_comm x 1 ▸ le_abs_self _)

/-- **Localized tests are almost indicators** under the condition that all guards are on. -/
theorem EH_loc_mul_one_sub_loc_le (ht : σ.t ≤ 1 / 1000) (hJ : J.Admissible) :
    σ.EH (fun ω => F.loc J ω * (1 - F.loc J ω)) ≤ σ.t ^ 500 := by
  have hT := F.loc_isTest J hJ
  have h1 := (abs_le.1 ((hT.isLipTest.mul hT.one_sub).abs_pattern_sub_EH_le ht
    (t_pow_anti ht (by norm_num)))).1
  have h2 : bernExp σ.p (fun ω => σ.ev (activePattern J.active) ω *
      (F.loc J ω * (1 - F.loc J ω))) ≤ σ.t ^ 900 :=
    (bernExp_mono σ.isBias fun ω => mul_le_mul_of_nonneg_left (mul_one_sub_le_abs_sub
      (hT.mem_Icc ω) (σ.ev_eq_zero_or_one _ ω)) (σ.ev_nonneg _ ω)).trans (F.loc_close J hJ)
  rw [show σ.t ^ 900 / σ.t ^ 158 = σ.t ^ 742 by
    rw [div_eq_iff (pow_pos σ.t_pos 158).ne', ← pow_add]] at h1
  have h3 := mul_le_mul_of_nonneg_right (pow_div_two_le_bernExp_activePattern ht J.active)
    (σ.EH_nonneg fun ω => mul_nonneg (hT.nonneg ω) (sub_nonneg.2 (hT.le_one ω)))
  have h4 : 8 * σ.t ^ 742 ≤ σ.t ^ 156 * σ.t ^ 500 := by
    rw [← pow_add]
    exact mul_pow_le_pow ht (by norm_num) (by norm_num)
  refine le_of_mul_le_mul_left ?_ (pow_pos σ.t_pos 156)
  linarith [t_pow_anti ht (by norm_num : 742 ≤ 900)]

end Fields

end Percolation.SiteRegister.Setup
