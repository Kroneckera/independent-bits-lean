/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Probability.Localization
public import Percolation.Undecidability.Site.Fields.Basic

/-!
# Construction of the localized tests and their averages

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

For small `t` every setup `σ` has fields (`Setup.exists_fields`).

* A local test `J` is read on its active ports, `localInput J = 1_J · ∏ guards of J.active`. By the
  condition `insensitive` it does not feel one further guard (`abs_defect_localInput_le`), so it
  can be localized at the other ports (`localField`), with the penalties `t ^ (-1804 k)`; the
  covariances of the guards are smaller than all these penalties (`covBound`).
* The localized tests `signed x g a` and `centered x g` are averaged over the port `x` with the
  penalty `t ^ (-400)` (`averageField`).
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Tools

namespace Percolation.SiteRegister.Setup

variable {σ : Setup}

/-! ### The local tests read on their active ports -/

/-- A local test, read on the event that its active ports have their guards on. -/
noncomputable def localInput (σ : Setup) (J : LocalTest) (ω : Fin σ.n → Bool) : ℝ :=
  σ.ev J.event ω * σ.guards J.active ω

/-- The input is increasing and lies below the guards of the active ports. -/
theorem isLocalOn_localInput (J : LocalTest) :
    IsLocalOn (fun y => σ.ev (guard y)) J.active (σ.localInput J) where
  monotone := (σ.monotone_ev J.isUpperSet_event).mul (σ.monotone_guards _) (σ.ev_nonneg _)
    fun ω => σ.guards_nonneg ω _
  nonneg ω := mul_nonneg (σ.ev_nonneg _ ω) (σ.guards_nonneg ω _)
  le ω := mul_le_of_le_one_left (σ.guards_nonneg ω _) (σ.ev_le_one _ ω)

/-- On an exact pattern that contains the active ports the input is the test itself. -/
theorem onOff_mul_localInput (ht : σ.t ≤ 1 / 1000) {J : LocalTest} {A : Finset Port}
    (hA : J.active ⊆ A) (ω : Fin σ.n → Bool) :
    onOff (fun y => σ.ev (guard y)) A Aᶜ ω * σ.localInput J ω =
      σ.ev (activePattern A ∩ J.event) ω := by
  rw [σ.ev_inter, σ.ev_activePattern, ← (isGuardFamily ht).allOn_mul_onOff hA, localInput, guards]
  linear_combination σ.ev J.event ω * onOff (fun y => σ.ev (guard y)) A Aᶜ ω *
    (isGuardFamily ht).allOn_mul_allOn (subset_refl J.active) ω

/-- **The local tests do not feel one further guard.** -/
theorem abs_defect_localInput_le (ht : σ.t ≤ 1 / 1000) {J : LocalTest} (hJ : J.Admissible)
    {y : Port} (hy : y ∉ J.active) :
    |bernExp σ.p (σ.ev (guard y)) * bernExp σ.p (fun ω =>
        onOff (fun y => σ.ev (guard y)) J.active J.activeᶜ ω * σ.localInput J ω) -
      (1 - bernExp σ.p (σ.ev (guard y))) * bernExp σ.p (fun ω =>
        onOff (fun y => σ.ev (guard y)) (insert y J.active) (insert y J.active)ᶜ ω *
          σ.localInput J ω)| ≤ σ.covBound := by
  rw [bernExp_congr σ.p (onOff_mul_localInput ht (subset_refl _)),
    bernExp_congr σ.p (onOff_mul_localInput ht (subset_insert y _))]
  have h := σ.near.insensitive J hJ y hy
  have hg := σ.near.guard_one y
  rw [← σ.bernExp_ev, ← σ.bernExp_ev] at h
  rw [← σ.bernExp_ev] at hg
  have ha := σ.bernExp_ev_mem_Icc (activePattern J.active ∩ J.event)
  have hb := σ.bernExp_ev_mem_Icc (activePattern (insert y J.active) ∩ J.event)
  refine le_trans ?_ (mul_pow_precision_le_covBound ht (C := 6) (by norm_num))
  generalize bernExp σ.p (σ.ev (activePattern J.active ∩ J.event)) = a at *
  generalize bernExp σ.p (σ.ev (activePattern (insert y J.active) ∩ J.event)) = b at *
  have h₁ := mul_le_mul hg (abs_le.2 ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩ :
    |a + b| ≤ 2) (abs_nonneg _) ((abs_nonneg _).trans hg)
  rw [← abs_mul, abs_le] at h₁
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2, h₁.1, h₁.2]

/-! ### Localized tests -/

/-- **The localized test**: the input of the test, localized at all ports that are not active. -/
noncomputable def localField (σ : Setup) (J : LocalTest) : (Fin σ.n → Bool) → ℝ :=
  localize σ.p (fun y => σ.ev (guard y)) J.active (σ.t ^ 1804)⁻¹ J.activeᶜ.toList (σ.localInput J)

private theorem four_le_inv_pow (ht : σ.t ≤ 1 / 1000) {m : ℕ} (hm : 1 ≤ m) : 4 ≤ (σ.t ^ m)⁻¹ := by
  rw [le_inv_comm₀ four_pos (pow_pos σ.t_pos m)]
  linarith [t_pow_anti ht hm, pow_one σ.t]

/-- A localized test is increasing and lies below the guards of its active ports. -/
theorem isLocalOn_localField (ht : σ.t ≤ 1 / 1000) (J : LocalTest) :
    IsLocalOn (fun y => σ.ev (guard y)) J.active (σ.localField J) :=
  isLocalOn_localize (isGuardFamily ht) σ.fullSupport
    (by linarith [four_le_inv_pow ht (m := 1804) (by norm_num)]) _ (isLocalOn_localInput J)

private theorem length_compl_active_le (J : LocalTest) : J.activeᶜ.toList.length ≤ 156 := by
  rw [length_toList]
  exact card_le_port _

/-- A localized test hardly feels the ports that are not active. -/
theorem bernCov_localField_le (ht : σ.t ≤ 1 / 1000) (ht' : 2 ^ 156 * σ.t ≤ 1) (J : LocalTest)
    {y : Port} (hy : y ∉ J.active) :
    bernCov σ.p (σ.localField J) (σ.ev (guard y)) ≤ σ.t ^ 900 := by
  have h0 := σ.t_pos.le
  have hT : (σ.t ^ 1804)⁻¹ * σ.covBound ≤ 1 := by
    rw [inv_mul_le_one₀ (pow_pos σ.t_pos _)]
    exact covBound_le_pow ht le_rfl
  refine (bernCov_localize_le (isGuardFamily ht) σ.fullSupport
    (by linarith [four_le_inv_pow ht (m := 1804) (by norm_num)]) hT (isLocalOn_localInput J)
    (nodup_toList _) (fun z hz => mem_compl.1 (mem_toList.1 hz))
    (mem_toList.2 (mem_compl.2 hy))).trans ?_
  calc 2 ^ J.activeᶜ.toList.length * (5 / (σ.t ^ 1804)⁻¹)
      ≤ 2 ^ 156 * (5 / (σ.t ^ 1804)⁻¹) := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ one_le_two (length_compl_active_le J)) (by positivity)
    _ = 2 ^ 156 * σ.t * (5 * σ.t ^ 1803) := by rw [div_inv_eq_mul, pow_succ σ.t 1803]; ring
    _ ≤ 5 * σ.t ^ 1803 := mul_le_of_le_one_left (by positivity) ht'
    _ ≤ σ.t ^ 900 := mul_pow_le_pow ht (by norm_num) (by norm_num)

/-- A localized test is close to the test on the pattern of its active ports. -/
theorem bernExp_ev_mul_abs_localField_sub_le (ht : σ.t ≤ 1 / 1000) {J : LocalTest}
    (hJ : J.Admissible) : bernExp σ.p (fun ω =>
      σ.ev (activePattern J.active) ω * |σ.localField J ω - σ.ev J.event ω|) ≤ σ.t ^ 900 := by
  have h0 := σ.t_pos
  have hr : 0 < σ.t ^ 1804 := pow_pos h0 _
  have hk := length_compl_active_le J
  have h := bernExp_onOff_mul_abs_localize_sub_le (isGuardFamily ht) σ.fullSupport
    (s := σ.t ^ 902) (L := (σ.t ^ 1804)⁻¹) (N := 156) (by positivity)
    (four_le_inv_pow ht (by norm_num)) (by rw [← pow_mul, inv_mul_cancel₀ hr.ne'])
    (by
      rw [covBound, pow_succ _ (2 * 156 + 1), ← mul_assoc (_ ^ _), ← mul_pow,
        inv_mul_cancel₀ hr.ne', one_pow, one_mul]
      exact (mul_pow_le_pow ht (m := 0) (by norm_num) (by norm_num)).trans_eq (pow_zero _))
    (isLocalOn_localInput J) (nodup_toList _) (fun z hz => mem_compl.1 (mem_toList.1 hz)) hk
    fun z hz => (abs_defect_localInput_le ht hJ (mem_compl.1 (mem_toList.1 hz))).trans (by
      rw [inv_pow, div_inv_eq_mul, covBound]
      have := pow_le_pow_of_le_one hr.le ((t_pow_anti ht (Nat.zero_le _)).trans_eq (pow_zero _))
        (by lia : J.activeᶜ.toList.length + 1 ≤ 2 * 156 + 2)
      linarith [pow_pos hr (J.activeᶜ.toList.length + 1)])
  refine le_trans (le_of_eq (bernExp_congr σ.p fun ω => ?_)) (h.trans ?_)
  · have h₁ := onOff_mul_localInput ht (subset_refl J.active) ω
    rw [σ.ev_inter, ← σ.ev_activePattern] at h₁
    rw [← σ.ev_activePattern]
    rcases σ.ev_eq_zero_or_one (activePattern J.active) ω with h' | h'
    · rw [h', zero_mul, zero_mul]
    · rw [h', one_mul, one_mul] at h₁
      rw [h₁]
      rfl
  · calc (J.activeᶜ.toList.length : ℝ) * (5 * σ.t ^ 902) ≤ 156 * (5 * σ.t ^ 902) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
      _ = 780 * σ.t ^ 902 := by ring
      _ ≤ σ.t ^ 900 := mul_pow_le_pow ht (by norm_num) (by norm_num)

/-! ### Averages over a port -/

/-- **The average** of a function `B` over the port `x`. -/
noncomputable def averageField (σ : Setup) (x : Port) (B : (Fin σ.n → Bool) → ℝ) :
    (Fin σ.n → Bool) → ℝ :=
  guardAverage σ.p (σ.ev (guard x)) (σ.t ^ 400)⁻¹ B

section Average

variable {x : Port} {A : Finset Port} {B : (Fin σ.n → Bool) → ℝ}

/-- **The average of a function** that is local on ports with `x` among them. -/
theorem isAverage_averageField (ht : σ.t ≤ 1 / 1000)
    (hB : IsLocalOn (fun y => σ.ev (guard y)) (insert x A) B) :
    σ.IsAverage x B (σ.averageField x B) := by
  have hg := bernExp_ev_guard_pos ht x
  have hΛ := four_le_inv_pow ht (m := 400) (by norm_num)
  have hle : ∀ ω, B ω ≤ σ.ev (guard x) ω := fun ω =>
    (hB.le ω).trans (σ.guards_le_ev ω (mem_insert_self x _))
  have hmul := fun V (hV : Monotone V) => bernExp_guardAverage_mul_mem σ.fullSupport
    (σ.monotone_ev_guard x) hg (by linarith) hB.monotone hV
  refine ⟨hB.monotone, (isGuardFamily ht).mem_Icc_of_isLocalOn hB, hle,
    monotone_guardAverage σ.fullSupport hg _ B, guardAverage_mem_Icc σ.fullSupport
      (σ.monotone_ev_guard x) hg (by linarith) hB.nonneg hle, ?_, fun V hV => ?_, fun V hV => ?_⟩
  · refine (bernCov_guardAverage_self_le σ.fullSupport hg (by linarith) (σ.ev_le_one _) hB.nonneg
      hle).trans ?_
    rw [one_div, mul_inv, inv_inv]
    exact mul_pow_le_pow ht (by norm_num) (by norm_num)
  · exact sub_nonneg.1 (hmul V hV).1
  · rw [bernCov_comm, ← sub_le_iff_le_add']
    exact (hmul V hV).2

/-- The average over `x` is a test on the other ports. -/
theorem isTest_averageField (ht : σ.t ≤ 1 / 1000)
    (hB : IsLocalOn (fun y => σ.ev (guard y)) (insert x A) B)
    (hBy : ∀ y ∉ insert x A, bernCov σ.p B (σ.ev (guard y)) ≤ σ.t ^ 900) :
    σ.IsTest A (σ.t ^ 390) (σ.averageField x B) := by
  have h := isAverage_averageField ht hB
  refine ⟨h.monotone, h.mem_Icc, fun y hy => ?_⟩
  rcases eq_or_ne y x with rfl | hyx
  · exact h.cov_le
  · have hg := bernExp_ev_guard_pos ht x
    refine (bernCov_guardAverage_le σ.fullSupport (σ.monotone_ev_guard x) hg
      (inv_nonneg.2 (pow_nonneg σ.t_pos.le 400)) hB.monotone (σ.monotone_ev_guard y)).trans ?_
    rw [div_le_iff₀ hg]
    have h₁ := mul_le_mul_of_nonneg_left (le_bernExp_ev_guard ht x) (pow_nonneg σ.t_pos.le 390)
    have h₂ := mul_pow_le_pow ht (C := 2) (m := 391) (n := 900) (by norm_num) (by norm_num)
    rw [pow_succ σ.t 390] at h₂
    linarith [hBy y (by simp [hyx, hy])]

end Average

/-! ### The fields -/

/-- **Localized tests and averages exist** for small `t`; the threshold does not depend on `s`, on
the number of inputs or on the reading. -/
theorem exists_fields (ht' : 2 ^ 156 * σ.t ≤ 1) : Nonempty σ.Fields := by
  have ht : σ.t ≤ 1 / 1000 := by linarith [σ.t_pos]
  have hloc := σ.isLocalOn_localField ht
  have hcov := fun J y hy => bernCov_localField_le ht ht' J (y := y) hy
  have hmono {J J' : LocalTest} (hA : J.active = J'.active) (hE : J.event ⊆ J'.event)
      (ω : Fin σ.n → Bool) : σ.localField J ω ≤ σ.localField J' ω := by
    rw [localField, localField, hA]
    refine localize_mono (isGuardFamily ht) σ.fullSupport _ (fun ω => ?_) ω
    rw [localInput, localInput, hA]
    exact mul_le_mul_of_nonneg_right (σ.ev_mono ω hE) (σ.guards_nonneg ω _)
  exact ⟨{
    loc := σ.localField
    avg := fun x g a => σ.averageField x (σ.localField (.signed x g a))
    avg₀ := fun x g => σ.averageField x (σ.localField (.centered x g))
    loc_isTest := fun J _ =>
      ⟨(hloc J).monotone, (isGuardFamily ht).mem_Icc_of_isLocalOn (hloc J), hcov J⟩
    loc_le := fun J _ => (hloc J).le
    loc_close := fun J hJ => bernExp_ev_mul_abs_localField_sub_le ht hJ
    loc_mono := fun J J' => hmono
    avg_isTest := fun x g a _ => isTest_averageField ht (hloc (.signed x g a))
      (hcov (.signed x g a))
    avg₀_isTest := fun x g _ => isTest_averageField ht (hloc (.centered x g))
      (hcov (.centered x g))
    avg₀_le_avg := fun x g a _ => guardAverage_mono σ.fullSupport (bernExp_ev_guard_pos ht x)
      (hmono rfl Set.subset_union_left)
    avg_isAverage := fun x g a _ => isAverage_averageField ht (hloc (.signed x g a))
    avg₀_isAverage := fun x g _ => isAverage_averageField ht (hloc (.centered x g)) }⟩

end Percolation.SiteRegister.Setup
