/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Algebra.ProductEstimates
public import Percolation.Undecidability.Site.Tables.Basic

/-!
# The localized collapses of one, two and three groups

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

The entries of `Setup.Fields.Facts` on the collapses of groups, with explicit multiples of `√t`.

* `abs_EH_display_sub_le`, `abs_EH_display_pair_sub_le`: one group is displayed with the mean
  `s ^ 38`, two groups with the mean `s ^ 76`.
* `EH_abs_collapse₂_sub_le`: on the pattern of two groups a localized collapse agrees with its
  event, since the event is as frequent as on one group. So the localized collapse of two groups is
  determined by those of the single groups, and these are uncorrelated (`abs_covH_collapse₁_le`).
* `EH_display_pair_mul_le`: three groups are displayed with a mean of at most `s ^ 114`, by Newman's
  inequality.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.SiteRegister.Setup.Fields

variable {σ : Setup} (F : σ.Fields) {g g' g'' : Fin 4}

/-- The mean of the complement of a localized test, from the row of its own pattern. -/
private theorem abs_EH_one_sub_loc_sub_le (ht : σ.t ≤ 1 / 1000000) {J : LocalTest}
    (hJ : J.Admissible) {c : ℝ} (h : |σ.EP J.active (σ.ev J.eventᶜ) - c| ≤ 5 * √σ.t) :
    |σ.EH (fun ω => 1 - F.loc J ω) - c| ≤ 6 * √σ.t := by
  have ht' : σ.t ≤ 1 / 1000 := ht.trans (by norm_num)
  have h₁ := F.abs_EP_ev_sub_EH_loc_le ht' hJ
  have h₂ := pow_500_le_sqrt ht
  rw [EP_ev_compl ht'] at h
  rw [σ.EH_one_sub ht']
  rw [abs_le] at h h₁ ⊢
  constructor <;> linarith [h.1, h.2, h₁.1, h₁.2, Real.sqrt_nonneg σ.t]

/-- One group is displayed with the mean `s ^ 38`. -/
theorem abs_EH_display_sub_le (ht : σ.t ≤ 1 / 1000000) (g : Fin 4) :
    |σ.EH (fun ω => 1 - F.loc (.collapse₁ g) ω) - σ.s ^ 38| ≤ 6 * √σ.t :=
  F.abs_EH_one_sub_loc_sub_le ht (J := .collapse₁ g) trivial (abs_EP_display_sub_le ht g)

/-- Two groups are displayed with the mean `s ^ 76`. -/
theorem abs_EH_display_pair_sub_le (ht : σ.t ≤ 1 / 1000000) (h : g ≠ g') :
    |σ.EH (fun ω => 1 - F.loc (.collapse₂ g g') ω) - σ.s ^ 76| ≤ 6 * √σ.t :=
  F.abs_EH_one_sub_loc_sub_le ht (J := .collapse₂ g g') h (abs_EP_pair_display_sub_le ht h)

/-- On the pattern of two groups the localized collapse of one of them agrees with the collapse. -/
private theorem EP_abs_collapse₁_pair_le (ht : σ.t ≤ 1 / 1000000) (h : g ≠ g') :
    σ.EP (groupPorts {g, g'}) (fun ω => |F.loc (.collapse₁ g) ω - σ.ev (collapse g) ω|) ≤
      11 * √σ.t := by
  have ht' : σ.t ≤ 1 / 1000 := ht.trans (by norm_num)
  have h₁ := (abs_le.1 (abs_EP_display_sub_le ht g)).2
  have h₂ := (abs_le.1 (abs_EP_pair_display_one_sub_le ht h)).1
  rw [EP_ev_compl ht'] at h₁ h₂
  refine (F.EP_abs_loc_sub_ev_le_of_le ht' (J := .collapse₁ g) trivial
    (groupPorts_subset (by simp)) (κ := 10 * √σ.t) ?_).trans ?_
  · change σ.EP _ (σ.ev (collapse g)) ≤ σ.EP (groupPorts {g}) (σ.ev (collapse g)) + _
    linarith
  · linarith [pow_500_le_sqrt ht, Real.sqrt_nonneg σ.t]

/-- The complement of a product of complements moves by at most the sum of the moves. -/
private theorem abs_sub_one_sub_mul_le {Φ x y a b : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) : |Φ - (1 - (1 - x) * (1 - y))| ≤
      |Φ - (1 - (1 - a) * (1 - b))| + (|x - a| + |y - b|) := by
  have h := abs_mul_sub_mul_le_of_abs_le_one (a := 1 - x) (b := 1 - y) (c := 1 - a) (d := 1 - b)
    (abs_le.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    (abs_le.2 ⟨by linarith [ha.2], by linarith [ha.1]⟩)
  rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, abs_sub_comm a, abs_sub_comm b] at h
  refine (abs_sub_le _ (1 - (1 - a) * (1 - b)) _).trans (add_le_add_right ?_ _)
  rwa [sub_sub_sub_cancel_left]

/-- **The collapse of one of two groups** is determined by the two collapses. -/
theorem EH_abs_collapse₂_sub_le (ht : σ.t ≤ 1 / 1000000) (h : g ≠ g') :
    σ.EH (fun ω => |F.loc (.collapse₂ g g') ω -
      (1 - (1 - F.loc (.collapse₁ g) ω) * (1 - F.loc (.collapse₁ g') ω))|) ≤ 23 * √σ.t := by
  have ht' : σ.t ≤ 1 / 1000 := ht.trans (by norm_num)
  have hφ := F.isTest_loc (J := .collapse₁ g) trivial (groupPorts_subset (by simp) :
    _ ⊆ groupPorts {g, g'})
  have hφ' := F.isTest_loc (J := .collapse₁ g') trivial (groupPorts_subset (by simp) :
    _ ⊆ groupPorts {g, g'})
  have h₁ := (F.isTest_loc (J := .collapse₂ g g') h subset_rfl).isLipTest.EH_abs_sub_le ht'
    (LipschitzOver.one_sub (hφ.one_sub.mul hφ'.one_sub) fun ω =>
      mul_nonneg (sub_nonneg.2 (hφ.le_one ω)) (sub_nonneg.2 (hφ'.le_one ω)))
  have h₂ := F.EP_abs_loc_sub_ev_le ht' (J := .collapse₂ g g') h
  have h₃ := F.EP_abs_collapse₁_pair_le ht h
  have h₄ := F.EP_abs_collapse₁_pair_le ht h.symm
  have h₅ := EP_mono (A := groupPorts {g, g'}) fun ω => abs_sub_one_sub_mul_le
    (Φ := F.loc (.collapse₂ g g') ω) (x := F.loc (.collapse₁ g) ω) (b := σ.ev (collapse g') ω)
    (hφ'.mem_Icc ω) (σ.ev_mem_Icc (collapse g) ω)
  simp only [← ev_union, EP_add] at h₅
  rw [pair_comm] at h₄
  refine h₁.trans ((add_le_add_left (h₅.trans (add_le_add h₂ (add_le_add h₃ h₄))) _).trans ?_)
  linarith [pow_500_le_sqrt ht, Real.sqrt_nonneg σ.t]

/-- The mean that two groups are displayed, by their single collapses. -/
private theorem abs_EH_mul_sub_le (ht : σ.t ≤ 1 / 1000000) (h : g ≠ g') :
    |σ.EH (fun ω => (1 - F.loc (.collapse₁ g) ω) * (1 - F.loc (.collapse₁ g') ω)) - σ.s ^ 76| ≤
      29 * √σ.t := by
  have h₁ := (abs_EH_le _).trans (F.EH_abs_collapse₂_sub_le ht h)
  have h₂ := F.abs_EH_display_pair_sub_le ht h
  have ht' : σ.t ≤ 1 / 1000 := ht.trans (by norm_num)
  rw [EH_sub, σ.EH_one_sub ht'] at h₁
  rw [σ.EH_one_sub ht'] at h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- **The collapses of two groups are uncorrelated.** -/
theorem abs_covH_collapse₁_le (ht : σ.t ≤ 1 / 1000000) (h : g ≠ g') :
    |σ.covH (F.loc (.collapse₁ g)) (F.loc (.collapse₁ g'))| ≤ 41 * √σ.t := by
  have ht' : σ.t ≤ 1 / 1000 := ht.trans (by norm_num)
  have hu := F.abs_EH_display_sub_le ht g
  have hu' := F.abs_EH_display_sub_le ht g'
  have h₁ := F.abs_EH_mul_sub_le ht h
  have h₂ := EH_mem_Icc ht' fun ω => (F.isTest_loc (J := .collapse₁ g') trivial
    subset_rfl).mem_Icc ω
  have h₃ := abs_mul_sub_mul_le_of_abs_le_one
    (a := σ.EH fun ω => 1 - F.loc (.collapse₁ g) ω) (c := σ.s ^ 38) (d := σ.s ^ 38)
    (b := σ.EH fun ω => 1 - F.loc (.collapse₁ g') ω)
    (by rw [σ.EH_one_sub ht']; exact abs_le.2 ⟨by linarith [h₂.2], by linarith [h₂.1]⟩)
    ((abs_of_nonneg (σ.s_pow_mem_Icc _).1).trans_le (σ.s_pow_mem_Icc _).2)
  have e : σ.covH (F.loc (.collapse₁ g)) (F.loc (.collapse₁ g')) =
      σ.EH (fun ω => (1 - F.loc (.collapse₁ g) ω) * (1 - F.loc (.collapse₁ g') ω)) -
        σ.EH (fun ω => 1 - F.loc (.collapse₁ g) ω) * σ.EH fun ω => 1 - F.loc (.collapse₁ g') ω := by
    simp only [covH, sub_mul, mul_sub, one_mul, mul_one, EH_sub, σ.EH_const ht']
    ring
  rw [e]
  rw [show σ.s ^ 38 * σ.s ^ 38 = σ.s ^ 76 by ring] at h₃
  rw [abs_le] at h₁ h₃ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₃.1, h₃.2]

/-- Three groups are displayed with a mean of at most `s ^ 114`, by Newman's inequality for the
collapse of the third group and those of the two others. -/
private theorem EH_mul_mul_le (ht : σ.t ≤ 1 / 1000000) (h : g ≠ g') (h' : g' ≠ g'')
    (h'' : g ≠ g'') :
    σ.EH (fun ω => (1 - F.loc (.collapse₁ g) ω) * (1 - F.loc (.collapse₁ g') ω) *
      (1 - F.loc (.collapse₁ g'') ω)) ≤ σ.s ^ 114 + 120 * √σ.t := by
  have ht' : σ.t ≤ 1 / 1000 := ht.trans (by norm_num)
  have hA : Disjoint (groupPorts {g, g'}) (groupPorts {g''}) :=
    disjoint_groupPorts (by simp [h'.symm, h''.symm])
  have hφ := F.isTest_loc (J := .collapse₁ g) trivial (groupPorts_subset (by simp) :
    _ ⊆ groupPorts {g, g'})
  have hφ' := F.isTest_loc (J := .collapse₁ g') trivial (groupPorts_subset (by simp) :
    _ ⊆ groupPorts {g, g'})
  have hφ'' := F.isTest_loc (J := .collapse₁ g'') trivial (subset_rfl : _ ⊆ groupPorts {g''})
  -- the mean of the two first tests bounds the increments of the first factor
  have hV : σ.IsTest (groupPorts {g, g'}) (σ.t ^ 900) fun ω =>
      1 / 2 * F.loc (.collapse₁ g) ω + 1 / 2 * F.loc (.collapse₁ g') ω :=
    σ.convex_setOf_isTest _ _ hφ hφ' (by norm_num) (by norm_num) (by norm_num)
  have hf := (hφ.monotone.incrementLE.const_sub 1).mul (hφ'.monotone.incrementLE.const_sub 1)
    hφ.one_sub.abs_le_one hφ'.one_sub.abs_le_one
  have h₁ := (abs_le.1 (abs_covH_le ht' (t_pow_anti ht' (by norm_num)) hA hV hφ'' zero_le_two
    zero_le_one (hφ.one_sub.mul hφ'.one_sub).abs_le_one hφ''.one_sub.abs_le_one
    (by convert hf using 2; ring) (by simpa using hφ''.monotone.incrementLE.const_sub 1))).2
  rw [covH_add_left, covH_const_mul_left, covH_const_mul_left, covH,
    show σ.t ^ 900 / σ.t ^ 158 = σ.t ^ 742 by
      rw [div_eq_iff (pow_pos σ.t_pos 158).ne', ← pow_add]] at h₁
  have h₂ := (abs_le.1 (F.abs_covH_collapse₁_le ht h'')).2
  have h₃ := (abs_le.1 (F.abs_covH_collapse₁_le ht h')).2
  have h₄ := abs_mul_sub_mul_le_of_abs_le_one
    (a := σ.EH fun ω => (1 - F.loc (.collapse₁ g) ω) * (1 - F.loc (.collapse₁ g') ω))
    (abs_EH_le_of_abs_le zero_le_one hφ''.one_sub.abs_le_one) (d := σ.s ^ 38)
    ((abs_of_nonneg (σ.s_pow_mem_Icc 76).1).trans_le (σ.s_pow_mem_Icc 76).2)
  rw [show σ.s ^ 76 * σ.s ^ 38 = σ.s ^ 114 by ring] at h₄
  linarith [(le_abs_self _).trans h₄, F.abs_EH_mul_sub_le ht h, F.abs_EH_display_sub_le ht g'',
    pow_500_le_sqrt ht, t_pow_anti ht' (by norm_num : 500 ≤ 742), Real.sqrt_nonneg σ.t]

/-- The displays `p`, `q` of two pairs among three groups against the product of the three single
displays. -/
private theorem mul_le_mul_mul_add {p q a b c e₁ e₂ : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hp : p ≤ a * b + e₁) (hq' : q ≤ b * c + e₂) :
    p * q ≤ a * b * c + e₁ + e₂ := by
  have hab := mul_nonneg ha.1 hb.1
  linarith [mul_le_mul_of_nonneg_right hp hq.1, mul_le_of_le_one_right he₁ hq.2,
    mul_le_mul_of_nonneg_left hq' hab, mul_le_of_le_one_right (mul_nonneg hab hc) hb.2,
    mul_le_of_le_one_left he₂ ((mul_le_of_le_one_left hb.1 ha.2).trans hb.2)]

/-- **Three groups** are displayed with a mean of at most `s ^ 114`, for the displays of two pairs
among them. -/
theorem EH_display_pair_mul_le (ht : σ.t ≤ 1 / 1000000) (h : g ≠ g') (h' : g' ≠ g'')
    (h'' : g ≠ g'') :
    σ.EH (fun ω => (1 - F.loc (.collapse₂ g g') ω) * (1 - F.loc (.collapse₂ g' g'') ω)) ≤
      σ.s ^ 114 + 170 * √σ.t := by
  have hφ := fun g ω => F.loc_mem_Icc (J := .collapse₁ g) trivial ω
  have hφ' : ∀ g ω, 1 - F.loc (.collapse₁ g) ω ∈ Set.Icc (0 : ℝ) 1 := fun g ω =>
    ⟨sub_nonneg.2 (hφ g ω).2, sub_le_self _ (hφ g ω).1⟩
  have hΦ := F.loc_mem_Icc (J := .collapse₂ g' g'') h'
  have hE := σ.EH_mono fun ω => mul_le_mul_mul_add (hφ' g ω) (hφ' g' ω) (hφ' g'' ω).1
    (abs_nonneg (F.loc (.collapse₂ g g') ω - (1 - (1 - F.loc (.collapse₁ g) ω) *
      (1 - F.loc (.collapse₁ g') ω)))) (abs_nonneg (F.loc (.collapse₂ g' g'') ω -
        (1 - (1 - F.loc (.collapse₁ g') ω) * (1 - F.loc (.collapse₁ g'') ω))))
    ⟨sub_nonneg.2 (hΦ ω).2, sub_le_self _ (hΦ ω).1⟩
    (by linarith [neg_le_abs (F.loc (.collapse₂ g g') ω - (1 - (1 - F.loc (.collapse₁ g) ω) *
      (1 - F.loc (.collapse₁ g') ω)))] : 1 - F.loc (.collapse₂ g g') ω ≤ _)
    (by linarith [neg_le_abs (F.loc (.collapse₂ g' g'') ω - (1 -
      (1 - F.loc (.collapse₁ g') ω) * (1 - F.loc (.collapse₁ g'') ω)))])
  rw [EH_add, EH_add] at hE
  linarith [F.EH_mul_mul_le ht h h' h'', F.EH_abs_collapse₂_sub_le ht h,
    F.EH_abs_collapse₂_sub_le ht h', Real.sqrt_nonneg σ.t]

end Percolation.SiteRegister.Setup.Fields
