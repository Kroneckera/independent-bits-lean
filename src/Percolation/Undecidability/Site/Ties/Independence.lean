/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Ties.AverageFacts

/-!
# Independence of the fields of disjoint sets of groups

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

A test `V` on the ports of the groups in `S` is *tame* (`Fields.IsTame`) if its covariances with the
tests on other ports are controlled by those of the collapses of the groups in `S`. The averages of
the sign bits and the localized matching tests are tame: by association the tests of the three signs
have almost nonnegative covariances, and they add up to a function of the collapses
(`AverageFacts.covH_le_of_sum`). Two collapses are almost uncorrelated by the tables, hence so are
two tame tests on disjoint sets of groups (`AverageFacts.covH_le_of_isTame`).

Tame tests form a convex set. By Newman's inequality all functions whose increments are bounded by
those of tame tests (`LipschitzOver`) on disjoint sets of groups are almost uncorrelated
(`AverageFacts.abs_covH_le`). This applies to the averaged sign bits, the matching bits, and to
products and Lipschitz functions of them.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.SiteRegister

namespace Setup.Fields

variable {σ : Setup} {F : σ.Fields} {S S' : Finset (Fin 4)} {e M M' : ℝ}
  {f f' V V' Y : (Fin σ.n → Bool) → ℝ} {x : Port} {g g' : Fin 4}

/-- A test on the ports of the groups in `S` is *tame* if its covariances with the tests on other
ports are controlled by those of the collapses of the groups in `S`. -/
structure IsTame (F : σ.Fields) (S : Finset (Fin 4)) (e : ℝ) (V : (Fin σ.n → Bool) → ℝ) :
    Prop where
  isTest : σ.IsTest (groupPorts S) (σ.t ^ 380) V
  covH_le : ∀ (A : Finset Port) (Y : (Fin σ.n → Bool) → ℝ) (c : ℝ), Disjoint (groupPorts S) A →
    σ.IsTest A (σ.t ^ 380) Y → 0 ≤ c → (∀ g ∈ S, σ.covH (F.loc (.collapse₁ g)) Y ≤ c) →
      σ.covH V Y ≤ 4 * c + 10 * e

/-- A tame test for the groups in `S` is tame for a larger set of groups. -/
theorem IsTame.mono (h : F.IsTame S e V) (hS : S ⊆ S') : F.IsTame S' e V where
  isTest := h.isTest.mono (groupPorts_subset hS) le_rfl
  covH_le A Y c hA hY hc hc' :=
    h.covH_le A Y c (hA.mono_left (groupPorts_subset hS)) hY hc fun g hg => hc' g (hS hg)

/-- Convex combinations of tame tests are tame. -/
theorem convex_setOf_isTame (F : σ.Fields) (S : Finset (Fin 4)) (e : ℝ) :
    Convex ℝ {V | F.IsTame S e V} := by
  intro V hV W hW a b ha hb hab
  refine ⟨σ.convex_setOf_isTest _ _ hV.isTest hW.isTest ha hb hab, fun A Y c hA hY hc hc' => ?_⟩
  have h₁ : σ.covH (a • V + b • W) Y = a * σ.covH V Y + b * σ.covH W Y := by
    rw [← covH_const_mul_left, ← covH_const_mul_left, ← covH_add_left]
    rfl
  rw [h₁, ← one_mul (4 * c + 10 * e), ← hab, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hV.covH_le A Y c hA hY hc hc') ha)
    (mul_le_mul_of_nonneg_left (hW.covH_le A Y c hA hY hc hc') hb)

/-- `f` has values in `[-1, 1]` and increments at most `M` times those of a tame test for the groups
in `S`. -/
abbrev IsTameLip (F : σ.Fields) (S : Finset (Fin 4)) (e M : ℝ) (f : (Fin σ.n → Bool) → ℝ) : Prop :=
  LipschitzOver {V | F.IsTame S e V} M f

/-- A function with tame increments is a Lipschitz test on the ports of its groups. -/
theorem IsTameLip.isLipTest (hf : F.IsTameLip S e M f) :
    σ.IsLipTest (groupPorts S) (σ.t ^ 380) M f :=
  hf.mono_set fun _ hV => hV.isTest

/-- The class for a larger set of groups and a larger constant. -/
theorem IsTameLip.mono (hf : F.IsTameLip S e M f) (hS : S ⊆ S') (hM : M ≤ M') :
    F.IsTameLip S' e M' f :=
  (hf.mono_set fun _ hV => IsTame.mono hV hS).mono (fun _ hV => hV.isTest.monotone) hM

/-- Products: the constants add. -/
protected theorem IsTameLip.mul (hf : F.IsTameLip S e M f) (hf' : F.IsTameLip S e M' f') :
    F.IsTameLip S e (M + M') fun ω => f ω * f' ω :=
  LipschitzOver.mul (F.convex_setOf_isTame S e) hf hf'

namespace AverageFacts

variable (h : F.AverageFacts e)
include h

/-! ### Tame tests -/

/-- Tests on disjoint sets of ports are almost positively correlated. -/
theorem neg_le_covH {A A' : Finset Port} (hA : Disjoint A A') (hV : σ.IsTest A (σ.t ^ 380) V)
    (hY : σ.IsTest A' (σ.t ^ 380) Y) : -e ≤ σ.covH V Y := by
  refine le_trans (neg_le_neg ?_) (hV.neg_le_covH h.t_le (t_pow_anti h.t_le (by norm_num)) hA hY)
  rw [show 380 = 222 + 158 from rfl, pow_add, mul_div_cancel_right₀ _ (pow_pos σ.t_pos 158).ne']
  exact (t_pow_anti h.t_le (by norm_num)).trans h.t_pow_le

/-- There are tame tests. -/
theorem nonempty_setOf_isTame : {V | F.IsTame S e V}.Nonempty := by
  refine ⟨fun _ => 0, .const ⟨le_rfl, zero_le_one⟩ (pow_nonneg σ.t_pos.le _),
    fun A Y c _ _ hc _ => ?_⟩
  have h₁ := covH_const_mul_left 0 (fun _ => 0) Y
  simp only [mul_zero, zero_mul] at h₁
  linarith [h.nonneg]

/-- Three tests that add up to `1 + 2 Φ`: the covariances of each of them are at most twice those
of `Φ`, since the others have almost nonnegative covariances. -/
theorem covH_le_of_sum {A A' : Finset Port} (hA : Disjoint A A') {V : Fin 3 → (Fin σ.n → Bool) → ℝ}
    {Φ : (Fin σ.n → Bool) → ℝ} (hV : ∀ a, σ.IsTest A (σ.t ^ 380) (V a))
    (hsum : σ.EH (fun ω => |∑ a, V a ω - (1 + 2 * Φ ω)|) ≤ e) (hY : σ.IsTest A' (σ.t ^ 380) Y)
    (a : Fin 3) : σ.covH (V a) Y ≤ 2 * σ.covH Φ Y + 4 * e := by
  have h₁ := (abs_le.1 (abs_covH_sub_le (fun ω => hY.abs_le_one ω) hsum)).2
  rw [covH_finset_sum_left, covH_const_add_left h.t_le, covH_const_mul_left] at h₁
  have h₂ := single_le_sum (fun b _ => neg_le_iff_add_nonneg.1 (h.neg_le_covH hA (hV b) hY))
    (mem_univ a)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h₂
  push_cast at h₂
  linarith

/-- Averages are tame. -/
theorem isTame_avg (hx : Opponent x g) (a : Fin 3) : F.IsTame {g} e (F.avg x g a) := by
  have hT : ∀ a, σ.IsTest (groupPorts {g}) (σ.t ^ 380) (F.avg x g a) := fun a =>
    (F.avg_isTest x g a hx).mono Subset.rfl (t_pow_anti h.t_le (by norm_num))
  refine ⟨hT a, fun A Y c hA hY hc hc' => ?_⟩
  linarith [h.covH_le_of_sum hA hT (h.sum_avg x g hx) hY a, hc' g (mem_singleton_self g), h.nonneg]

/-- The averages of the centered tests are tame. -/
theorem isTame_avg₀ (hx : Opponent x g) : F.IsTame {g} e (F.avg₀ x g) := by
  refine ⟨(F.avg₀_isTest x g hx).mono Subset.rfl (t_pow_anti h.t_le (by norm_num)),
    fun A Y c hA hY hc hc' => ?_⟩
  linarith [(abs_le.1 (abs_covH_sub_le (fun ω => hY.abs_le_one ω) (h.avg₀_sub x g hx))).2,
    hc' g (mem_singleton_self g), h.nonneg]

/-- The covariances of the collapse of a pair. -/
private theorem covH_collapse₂_le (hg : g ≠ g') {A : Finset Port}
    (hA : Disjoint (groupPorts {g, g'}) A) (hY : σ.IsTest A (σ.t ^ 380) Y) :
    σ.covH (F.loc (.collapse₂ g g')) Y ≤ σ.covH (F.loc (.collapse₁ g)) Y +
      σ.covH (F.loc (.collapse₁ g')) Y + 3 * e := by
  have hT := (F.loc_isTest (.collapse₁ g) trivial).mono (groupPorts_subset (S' := {g, g'})
    (by simp)) le_rfl
  have hT' := (F.loc_isTest (.collapse₁ g') trivial).mono (groupPorts_subset (S' := {g, g'})
    (by simp)) le_rfl
  have h₁ := h.neg_le_covH hA ((hT.mul hT').mono Subset.rfl (by
    linarith [mul_pow_le_pow h.t_le (C := 2) (m := 380) (n := 900) (by norm_num) (by norm_num)]))
    hY
  have h₂ := (abs_le.1 (abs_covH_sub_le (fun ω => hY.abs_le_one ω) (h.collapse_pair g g' hg))).2
  have e₁ : (fun ω => 1 - (1 - F.loc (.collapse₁ g) ω) * (1 - F.loc (.collapse₁ g') ω)) =
      fun ω => F.loc (.collapse₁ g) ω + F.loc (.collapse₁ g') ω +
        (-1) * (F.loc (.collapse₁ g) ω * F.loc (.collapse₁ g') ω) := funext fun ω => by ring
  rw [e₁, covH_add_left, covH_add_left, covH_const_mul_left] at h₂
  linarith

/-- Collapses of pairs are tame. -/
theorem isTame_collapse₂ (hg : g ≠ g') : F.IsTame {g, g'} e (F.loc (.collapse₂ g g')) := by
  refine ⟨(F.loc_isTest (.collapse₂ g g') hg).mono Subset.rfl (t_pow_anti h.t_le (by norm_num)),
    fun A Y c hA hY hc hc' => ?_⟩
  linarith [h.covH_collapse₂_le hg hA hY, hc' g (by simp), hc' g' (by simp), h.nonneg]

/-- Matching tests are tame. -/
theorem isTame_matched (hg : g ≠ g') (a : Fin 3) :
    F.IsTame {g, g'} e (F.loc (.matched g g' a)) := by
  have hT : ∀ a, σ.IsTest (groupPorts {g, g'}) (σ.t ^ 380) (F.loc (.matched g g' a)) := fun a =>
    (F.loc_isTest (.matched g g' a) hg).mono Subset.rfl (t_pow_anti h.t_le (by norm_num))
  have hsum : σ.EH (fun ω => |∑ a, F.loc (.matched g g' a) ω -
      (1 + 2 * F.loc (.collapse₂ g g') ω)|) ≤ e := by
    refine le_trans (le_of_eq (congrArg σ.EH (funext fun ω => congrArg _ ?_))) (h.sum_m g g' hg)
    simp only [Fin.sum_univ_three, Fields.m]
    ring
  refine ⟨hT a, fun A Y c hA hY hc hc' => ?_⟩
  linarith [h.covH_le_of_sum hA hT hsum hY a, h.covH_collapse₂_le hg hA hY, hc' g (by simp),
    hc' g' (by simp), h.nonneg]

/-! ### Independence -/

/-- **Tame tests on disjoint sets of groups are almost uncorrelated.** -/
theorem covH_le_of_isTame (hS : Disjoint S S') (hV : F.IsTame S e V) (hV' : F.IsTame S' e V') :
    σ.covH V V' ≤ 66 * e := by
  have hA := disjoint_groupPorts hS
  have he := h.nonneg
  have hφ : ∀ g ∈ S, σ.covH (F.loc (.collapse₁ g)) V' ≤ 14 * e := fun g hg => by
    rw [covH_comm]
    refine (hV'.covH_le (groupPorts S) _ e hA.symm ((F.loc_isTest (.collapse₁ g) trivial).mono
      (groupPorts_subset (singleton_subset_iff.2 hg)) (t_pow_anti h.t_le (by norm_num))) he
      fun g' hg' => ?_).trans (by linarith)
    exact (le_abs_self _).trans
      (h.cov_collapse g' g fun e => disjoint_left.1 hS hg (e ▸ hg'))
  linarith [hV.covH_le (groupPorts S') V' (14 * e) hA hV'.isTest (by linarith) hφ]

/-- **Independence** of functions of the fields of disjoint sets of groups. -/
theorem abs_covH_le (hS : Disjoint S S') (hf : F.IsTameLip S e M f)
    (hf' : F.IsTameLip S' e M' f') : |σ.covH f f'| ≤ 67 * ((1 + M) * (1 + M') * e) := by
  obtain ⟨V, hV, hfV⟩ := hf.exists_mem
  obtain ⟨V', hV', hfV'⟩ := hf'.exists_mem
  have hM := hf.nonneg
  have hM' := hf'.nonneg
  have h₁ := Setup.abs_covH_le h.t_le (t_pow_anti h.t_le (by norm_num)) (disjoint_groupPorts hS)
    hV.isTest hV'.isTest hM hM' hf.abs_le_one hf'.abs_le_one hfV hfV'
  have h₂ : σ.t ^ 380 / σ.t ^ 158 ≤ e := by
    rw [show 380 = 222 + 158 from rfl, pow_add, mul_div_cancel_right₀ _ (pow_pos σ.t_pos 158).ne']
    exact (t_pow_anti h.t_le (by norm_num)).trans h.t_pow_le
  have he := h.nonneg
  have h₃ := mul_le_mul_of_nonneg_left (h.covH_le_of_isTame hS hV hV') (mul_nonneg hM hM')
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (1 + M) * (1 + M'))
  have h₅ : 0 ≤ (1 + M + M') * e := by positivity
  linarith

/-- The averaged sign bits are differences of tame tests. -/
theorem isTameLip_w (hx : Opponent x g) (a : Fin 3) : F.IsTameLip {g} e 2 (F.w x g a) :=
  .sub_of_mem (F.convex_setOf_isTame _ e) (h.isTame_avg hx a) (h.isTame_avg₀ hx)
    (F.avg_isTest x g a hx).monotone (F.avg₀_isTest x g hx).monotone (F.avg_isTest x g a hx).mem_Icc
    (F.avg₀_isTest x g hx).mem_Icc

/-- The matching bits are differences of tame tests. -/
theorem isTameLip_m (hg : g ≠ g') (a : Fin 3) : F.IsTameLip {g, g'} e 2 (F.m g g' a) :=
  .sub_of_mem (F.convex_setOf_isTame _ e) (h.isTame_matched hg a) (h.isTame_collapse₂ hg)
    (F.loc_isTest (.matched g g' a) hg).monotone (F.loc_isTest (.collapse₂ g g') hg).monotone
    (F.loc_isTest (.matched g g' a) hg).mem_Icc (F.loc_isTest (.collapse₂ g g') hg).mem_Icc

end AverageFacts

end Setup.Fields

end Percolation.SiteRegister
