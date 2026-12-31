/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Algebra.ProductEstimates
public import Percolation.Undecidability.Site.Ties.Independence
public import Percolation.Undecidability.Site.Ties.Inequalities

/-!
# Averaged chances at tied opponents

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

Let `g` and `g'` be the two opponents of a port `x`. **The tie variance**
(`AverageFacts.EH_tie_mul_w_sub_s_sq_le`): where `g` and `g'` are tied, the averaged chance that `x`
ties one of them is `s`, in mean square. The averages against both opponents agree there
(`AverageFacts.EH_tie_mul_w_sub_sq_le`), and where `g` is lower than `g'`, the averaged ranks of `x`
are ordered (`AverageFacts.EH_lt_mul_max_sq_le`). `Fields.TieFacts` collects these estimates as
first moments, together with those on the tables and on the averages, with one error.

Averages against different groups are uncorrelated, so the chance that `x` is strictly lower than
both opponents, or strictly higher than both, is a variance. Split by the reports, it is the sum of
the ten double reports of `x` and of the reports in which `x` ties one of two tied opponents and
does not tie the other. The double reports are bounded by those of two independent draws of a name.
So the last reports are at least `s ^ 78 (1 - s)`, up to an error, and this forces the averaged
chance of a tie to be constant. No step divides by `s`.
-/

@[expose] public section

open PosetLaws.Tools (rankSign revSign pairWeight IsRanking doubleReports doubleWeight)
open BernoulliCube Finset

namespace Percolation.SiteRegister

namespace Setup

variable {σ : Setup} {F : σ.Fields} {x : Port} {g g' : Fin 4} {e : ℝ}

namespace Fields

namespace AverageFacts

variable (h : F.AverageFacts e) (hg : g ≠ g')
include h hg

/-! ### Reports where a sign of two groups is present -/

/-- The matching bits of two groups vanish where the first of them collapses. -/
theorem EH_m_mul_collapse_le (a : Fin 3) :
    σ.EH (fun ω => F.m g g' a ω * F.loc (.collapse₁ g) ω) ≤ 3 * e := by
  refine (σ.EH_mono fun ω => matching_mul_collapse_le (Φ := F.loc (.collapse₂ g g') ω)
    (single_le_sum (fun b _ => (F.m_mem_Icc hg b ω).1) (mem_univ a))
    (F.loc_mem_Icc (J := .collapse₁ g) trivial ω)
    (F.loc_mem_Icc (J := .collapse₁ g') trivial ω)).trans ?_
  rw [EH_add, EH_add]
  linarith [h.sum_m g g' hg, h.collapse_pair g g' hg, h.collapse_idem g]

/-- Where a sign of two groups is present, functions that add up to the display of the first group
add up to one. -/
private theorem EH_m_mul_abs_sum_sub_one_le (a : Fin 3) {W : (Fin σ.n → Bool) → ℝ} {c : ℝ}
    (hW : σ.EH (fun ω => |W ω - (1 - F.loc (.collapse₁ g) ω)|) ≤ c) :
    σ.EH (fun ω => F.m g g' a ω * |W ω - 1|) ≤ 3 * e + c := by
  refine (σ.EH_mono fun ω => ?_).trans ((EH_add ..).trans_le
    (add_le_add (h.EH_m_mul_collapse_le hg a) hW))
  have hm := F.m_mem_Icc hg a ω
  have hφ := (F.loc_mem_Icc (J := .collapse₁ g) trivial ω).1
  have h₁ : |W ω - 1| ≤ F.loc (.collapse₁ g) ω + |W ω - (1 - F.loc (.collapse₁ g) ω)| := by
    have := abs_sub_le (W ω) (1 - F.loc (.collapse₁ g) ω) 1
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hφ] at this
    linarith
  linarith [mul_le_mul_of_nonneg_left h₁ hm.1, mul_le_of_le_one_left
    (abs_nonneg (W ω - (1 - F.loc (.collapse₁ g) ω))) hm.2]

/-- Where a sign of two groups is present, the averages against the first of them add up to one. -/
theorem EH_m_mul_abs_sum_w_sub_one_le (hx : Opponent x g) (a : Fin 3) :
    σ.EH (fun ω => F.m g g' a ω * |∑ c, F.w x g c ω - 1|) ≤ 7 * e :=
  (h.EH_m_mul_abs_sum_sub_one_le hg a (h.sum_w hx)).trans_eq (by ring)

/-- Where a sign of two groups is present, the reports against the second of them add up to one. -/
private theorem EH_m_mul_abs_sum_b_sub_one_le (hx' : Opponent x g') (a : Fin 3) :
    σ.EH (fun ω => F.m g g' a ω * |∑ c, F.b x g' c ω - 1|) ≤ 4 * e := by
  rw [F.m_comm hg]
  exact (h.EH_m_mul_abs_sum_sub_one_le hg.symm _ (h.sum_b x g' hx')).trans_eq (by ring)

variable (hx : Opponent x g) (hx' : Opponent x g')
include hx hx'

/-- If the reports `a`, `u` exclude all reports but `c` against the second group, then the report
`c` is present. -/
private theorem EH_m_mul_b_mul_one_sub_le {a u c : Fin 3}
    (ho : ∀ v, v ≠ c → ∀ o, IsRanking o → ¬(rankSign (o 1) (o 2) = a ∧
      rankSign (o 0) (o 1) = u ∧ rankSign (o 0) (o 2) = v)) :
    σ.EH (fun ω => F.m g g' a ω * F.b x g u ω * (1 - F.b x g' c ω)) ≤ 6 * e := by
  have h₁ : ∀ ω, F.m g g' a ω * F.b x g u ω * (1 - F.b x g' c ω) ≤
      ∑ v ∈ univ.erase c, F.m g g' a ω * F.b x g u ω * F.b x g' v ω +
        F.m g g' a ω * |∑ v, F.b x g' v ω - 1| := fun ω => by
    have hm := F.m_mem_Icc hg a ω
    have hb := F.b_mem_Icc hx u ω
    rw [← mul_sum, ← add_sum_erase _ _ (mem_univ c), mul_assoc, mul_assoc, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hm.1
    have h₂ := mul_le_mul_of_nonneg_left
      (neg_abs_le (F.b x g' c ω + ∑ v ∈ univ.erase c, F.b x g' v ω - 1)) hb.1
    linarith [mul_le_of_le_one_left
      (abs_nonneg (F.b x g' c ω + ∑ v ∈ univ.erase c, F.b x g' v ω - 1)) hb.2]
  have h₂ := sum_le_card_nsmul (univ.erase c) _ _ fun v hv =>
    h.inconsistent x g g' a u v hg hx hx' (ho v (ne_of_mem_erase hv))
  rw [card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin, nsmul_eq_mul] at h₂
  push_cast at h₂
  refine (σ.EH_mono h₁).trans ?_
  rw [EH_add, EH_finset_sum]
  linarith [h.EH_m_mul_abs_sum_b_sub_one_le hg hx' a]

/-! ### Tied opponents: the averages agree -/

/-- At tied opponents the raw reports of a port agree. -/
private theorem EH_tie_mul_abs_b_sub_le (a : Fin 3) :
    σ.EH (fun ω => F.m g g' 1 ω * |F.b x g a ω - F.b x g' a ω|) ≤ 12 * e := by
  have ho : ∀ a c : Fin 3, c ≠ a → ∀ o, IsRanking o →
      ¬(rankSign (o 1) (o 2) = 1 ∧ rankSign (o 0) (o 1) = a ∧ rankSign (o 0) (o 2) = c) := by
    decide
  have h₁ := h.EH_m_mul_b_mul_one_sub_le hg hx hx' (ho a)
  have h₂ := h.EH_m_mul_b_mul_one_sub_le hg.symm hx' hx (ho a)
  rw [F.m_comm hg.symm] at h₂
  refine (σ.EH_mono fun ω => ?_).trans ((EH_add ..).trans_le ((add_le_add h₁ h₂).trans_eq
    (by ring)))
  have hm := (F.m_mem_Icc hg 1 ω).1
  have hb := F.b_mem_Icc hx a ω
  have hb' := F.b_mem_Icc hx' a ω
  change _ ≤ _ + F.m g g' 1 ω * F.b x g' a ω * (1 - F.b x g a ω)
  rw [mul_assoc, mul_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left (abs_sub_le_iff.2 ⟨?_, ?_⟩) hm
  · linarith [mul_nonneg hb'.1 (sub_nonneg.2 hb.2)]
  · linarith [mul_nonneg hb.1 (sub_nonneg.2 hb'.2)]

omit hx' in
/-- The matching bits are Lipschitz tests that do not feel the guard of `x`. -/
private theorem isLipTest_m_erase (hx' : Opponent x g') (a : Fin 3) :
    σ.IsLipTest (univ.erase x) (σ.t ^ 380) 2 (F.m g g' a) :=
  (F.isLipTest_m hg (subset_erase.2 ⟨subset_univ _, hx.notMem_groupPorts_pair hx'⟩) a).mono
    Subset.rfl (t_pow_anti h.t_le (by norm_num)) le_rfl

omit h hg hx hx' in
/-- The averages against an opponent of `x` are Lipschitz tests that hardly feel the guard of
`x`. -/
private theorem isLipTest_w_erase (h : F.AverageFacts e) (hx : Opponent x g) (a : Fin 3) :
    σ.IsLipTest (univ.erase x) (σ.t ^ 380) 2 (F.w x g a) :=
  F.isLipTest_w h.t_le hx a (subset_erase.2 ⟨subset_univ _, hx.notMem_groupPorts⟩)

/-- **Tied opponents**: the averages of a port against tied opponents agree in mean square. -/
theorem EH_tie_mul_w_sub_sq_le (a : Fin 3) :
    σ.EH (fun ω => F.m g g' 1 ω * (F.w x g a ω - F.w x g' a ω) ^ 2) ≤ 32 * e := by
  have hm := h.isLipTest_m_erase hg hx hx' 1
  have hu := hm.mul (h.isLipTest_w_erase hx a)
  have hv := hm.mul (h.isLipTest_w_erase hx' a)
  have h₀ : σ.EH (fun ω => F.m g g' 1 ω * (F.w x g a ω - F.w x g' a ω) *
      (F.b x g a ω - F.b x g' a ω)) ≤ 12 * e := by
    refine (σ.EH_mono fun ω => ?_).trans (h.EH_tie_mul_abs_b_sub_le hg hx hx' a)
    have hw := F.w_mem_Icc hx a ω
    have hw' := F.w_mem_Icc hx' a ω
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (F.m_mem_Icc hg 1 ω).1
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (abs_le.2 ⟨by linarith [hw.1, hw'.2], by linarith [hw.2, hw'.1]⟩)
  have e₁ : σ.EH (fun ω => F.m g g' 1 ω * (F.w x g a ω - F.w x g' a ω) ^ 2) =
      σ.EH (fun ω => F.m g g' 1 ω * (F.w x g a ω - F.w x g' a ω) *
          (F.b x g a ω - F.b x g' a ω)) -
        σ.EH (fun ω => (F.b x g a ω - F.w x g a ω) * (F.m g g' 1 ω * F.w x g a ω)) +
        σ.EH (fun ω => (F.b x g a ω - F.w x g a ω) * (F.m g g' 1 ω * F.w x g' a ω)) +
        σ.EH (fun ω => (F.b x g' a ω - F.w x g' a ω) * (F.m g g' 1 ω * F.w x g a ω)) -
        σ.EH (fun ω => (F.b x g' a ω - F.w x g' a ω) * (F.m g g' 1 ω * F.w x g' a ω)) := by
    simp only [← EH_sub, ← EH_add]
    exact σ.EH_congr fun ω => by ring
  rw [e₁]
  linarith [(abs_le.1 (h.b_sub_w x g a hx _ _ hu)).1, (abs_le.1 (h.b_sub_w x g a hx _ _ hv)).2,
    (abs_le.1 (h.b_sub_w x g' a hx' _ _ hu)).2, (abs_le.1 (h.b_sub_w x g' a hx' _ _ hv)).1]

/-! ### Means of the averages -/

/-- The averages against the first of two groups with a given sign. -/
theorem abs_EH_m_mul_w_sub_le (a u : Fin 3) :
    |σ.EH (fun ω => F.m g g' a ω * F.w x g u ω) - σ.s ^ 76 * reportWeight σ.s a u| ≤ 4 * e := by
  have h₁ := h.b_sub_w x g u hx _ _ (h.isLipTest_m_erase hg hx hx' a)
  have h₂ := h.m_b_left x g g' a u hg hx hx'
  have e₁ : σ.EH (fun ω => (F.b x g u ω - F.w x g u ω) * F.m g g' a ω) =
      σ.EH (fun ω => F.m g g' a ω * F.b x g u ω) - σ.EH (fun ω => F.m g g' a ω * F.w x g u ω) := by
    rw [← EH_sub]
    exact σ.EH_congr fun ω => by ring
  rw [e₁] at h₁
  rw [← reportWeight] at h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

/-- The mean of the product of the averages of one strict sign against both opponents. -/
private theorem EH_w_mul_w_strict_le {ε : Fin 3} (hε : ε ≠ 1) :
    σ.EH (fun ω => F.w x g ε ω * F.w x g' ε ω) ≤ σ.s ^ 76 * ((1 - σ.s) / 2) ^ 2 + 607 * e := by
  have key : ∀ {g : Fin 4}, Opponent x g →
      |σ.EH (F.w x g ε) - σ.s ^ 38 * ((1 - σ.s) / 2)| ≤ 2 * e := fun {g} hx => by
    have h₁ := abs_le.1 (h.b_sub_w x g ε hx 0 (fun _ => 1)
      (LipschitzOver.const (σ.nonempty_setOf_isTest _ (pow_nonneg σ.t_pos.le _)) (by norm_num)))
    have h₂ := abs_le.1 (h.b_mean x g ε hx)
    have hπ : pairWeight σ.s ε = (1 - σ.s) / 2 := by
      obtain rfl | rfl := eq_zero_or_eq_two hε
      all_goals rfl
    rw [hπ] at h₂
    simp only [mul_one, EH_sub, zero_add, one_mul] at h₁
    exact abs_le.2 ⟨by linarith [h₁.2, h₂.1], by linarith [h₁.1, h₂.2]⟩
  have hc := unitInterval.mul_mem (σ.s_pow_mem_Icc 38)
    (show (1 - σ.s) / 2 ∈ Set.Icc (0 : ℝ) 1 from
      ⟨by linarith [σ.s_le], by linarith [σ.s_pos]⟩)
  have hw := EH_mem_Icc h.t_le (F.w_mem_Icc hx' ε)
  have h₁ := (abs_le.1 (abs_mul_sub_mul_le_of_abs_le_one (a := σ.EH (F.w x g ε))
    (d := σ.s ^ 38 * ((1 - σ.s) / 2))
    ((abs_of_nonneg hw.1).trans_le hw.2) ((abs_of_nonneg hc.1).trans_le hc.2))).2
  have h₂ := (abs_le.1 (h.abs_covH_le (disjoint_singleton.2 hg) (h.isTameLip_w hx ε)
    (h.isTameLip_w hx' ε))).2
  rw [covH] at h₂
  linarith [key hx, key hx', show σ.s ^ 38 * ((1 - σ.s) / 2) * (σ.s ^ 38 * ((1 - σ.s) / 2)) =
    σ.s ^ 76 * ((1 - σ.s) / 2) ^ 2 by ring]

/-! ### The tie variance -/

/-- One strict extreme: the five double reports that it needs, and the reports of a port that ties
one of two tied opponents. -/
private theorem le_extreme {ε f : Fin 3} (hεf : ε = 0 ∧ f = 2 ∨ ε = 2 ∧ f = 0) :
    σ.s ^ 76 * ((1 - σ.s) * (1 - 2 * σ.s) / 3 + σ.s * (1 - σ.s) / 2 - ((1 - σ.s) / 2) ^ 2) -
        641 * e ≤
      σ.EH (fun ω => F.m g g' ε ω * F.w x g ε ω * F.w x g' 1 ω) +
      σ.EH (fun ω => F.m g g' ε ω * F.w x g ε ω * F.w x g' f ω) +
      σ.EH (fun ω => F.m g g' f ω * F.w x g 1 ω * F.w x g' ε ω) +
      σ.EH (fun ω => F.m g g' f ω * F.w x g f ω * F.w x g' ε ω) +
      σ.EH (fun ω => F.m g g' 1 ω * F.w x g ε ω * F.w x g' f ω) +
      σ.EH (fun ω => F.m g g' 1 ω * F.w x g ε ω * F.w x g' 1 ω) := by
  have hsum : ∀ k : Fin 3 → ℝ, ∑ a, k a = k ε + k 1 + k f := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hεf
    all_goals exact fun k => (Fin.sum_univ_three k).trans (by ring)
  have hε : ε ≠ 1 ∧ revSign f = ε ∧ revSign ε = f := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hεf <;> decide
  have key := σ.EH_mono fun ω => extreme_le_reports (Φ := F.loc (.collapse₂ g g') ω)
    (U := fun a => F.w x g a ω) (V := fun a => F.w x g' a ω) (D := fun a => F.m g g' a ω) hsum
    (fun a => F.w_mem_Icc hx a ω) (fun a => F.w_mem_Icc hx' a ω)
    (fun a => (F.m_mem_Icc hg a ω).1) (F.loc_mem_Icc (J := .collapse₂ g g') hg ω).1
  simp only [EH_add, EH_sub] at key
  have h₁ := (abs_le.1 (h.abs_EH_m_mul_w_sub_le hg hx hx' ε ε)).1
  have h₂ := (abs_le.1 (h.abs_EH_m_mul_w_sub_le hg hx hx' 1 ε)).1
  have h₃ := (abs_le.1 (h.abs_EH_m_mul_w_sub_le hg.symm hx' hx ε ε)).1
  have h₄ := h.EH_m_mul_abs_sum_w_sub_one_le hg.symm hx' f
  have h₅ := h.EH_m_mul_abs_sum_w_sub_one_le hg.symm hx' 1
  have h₆ := h.EH_m_mul_abs_sum_w_sub_one_le hg hx f
  rw [F.m_comm hg.symm, hε.2.2] at h₃
  rw [F.m_comm hg.symm, hε.2.1] at h₄
  rw [F.m_comm hg.symm, show revSign 1 = 1 from rfl] at h₅
  rw [reportWeight_strict _ hε.1] at h₁ h₃
  rw [reportWeight_tie_strict _ hε.1] at h₂
  linarith [h.sum_m g g' hg, h.EH_w_mul_w_strict_le hg hx hx' hε.1]

/-- **The tie variance**: at tied opponents the averaged chance of a tie is `s`, in mean square. No
division by `s` occurs. -/
theorem EH_tie_mul_w_sub_s_sq_le :
    σ.EH (fun ω => F.m g g' 1 ω * (F.w x g 1 ω - σ.s) ^ 2) ≤ 1321 * e + √(32 * e) := by
  have hs0 := σ.s_pos.le
  have hs1 := σ.s_le
  have he := h.nonneg
  have hm := fun ω => F.m_mem_Icc hg 1 ω
  have hu := fun ω => F.w_mem_Icc hx 1 ω
  have hv := fun ω => F.w_mem_Icc hx' 1 ω
  have hZ := h.EH_m_mul_abs_sum_w_sub_one_le hg hx 1
  -- the means of the averages where the opponents are tied
  have h₁ := (abs_le.1 (h.abs_EH_m_mul_w_sub_le hg hx hx' 1 1)).1
  have h₂ := abs_le.1 (h.abs_EH_m_mul_w_sub_le hg.symm hx' hx 1 1)
  rw [F.m_comm hg.symm, show revSign 1 = 1 from rfl] at h₂
  rw [reportWeight_tie] at h₁ h₂
  have h₃ : σ.EH (F.m g g' 1) ≤ σ.s ^ 77 + 19 * e := by
    have k₁ : σ.EH (F.m g g' 1) ≤ σ.EH fun ω => ∑ u, F.m g g' 1 ω * F.w x g u ω +
        F.m g g' 1 ω * |∑ u, F.w x g u ω - 1| := σ.EH_mono fun ω => by
      rw [← mul_sum, ← mul_add]
      exact le_mul_of_one_le_right (hm ω).1 (by linarith [neg_abs_le (∑ u, F.w x g u ω - 1)])
    rw [EH_add, EH_finset_sum, Fin.sum_univ_three] at k₁
    have k₂ := fun u => (abs_le.1 (h.abs_EH_m_mul_w_sub_le hg hx hx' 1 u)).2
    have k₃ := k₂ 0
    have k₄ := k₂ 1
    have k₅ := k₂ 2
    rw [reportWeight_tie_strict _ (by decide)] at k₃ k₅
    rw [reportWeight_tie] at k₄
    linarith
  -- the product of the two averaged ties
  have h₄ : σ.EH (fun ω => F.m g g' 1 ω * F.w x g 1 ω * F.w x g' 1 ω) ≤
      σ.s ^ 79 + 1294 * e := by
    have k₁ : σ.EH (fun ω => F.m g g' 1 ω * F.w x g 0 ω * F.w x g' 1 ω) +
        σ.EH (fun ω => F.m g g' 1 ω * F.w x g 1 ω * F.w x g' 1 ω) +
        σ.EH (fun ω => F.m g g' 1 ω * F.w x g 2 ω * F.w x g' 1 ω) ≤
          σ.EH (fun ω => F.m g g' 1 ω * F.w x g' 1 ω) + 7 * e := by
      refine le_trans ?_ (add_le_add_right hZ _)
      simp only [← EH_add]
      refine σ.EH_mono fun ω => ?_
      have k₂ := mul_le_mul_of_nonneg_left (le_abs_self (∑ u, F.w x g u ω - 1)) (hv ω).1
      have k₃ := mul_le_mul_of_nonneg_left (k₂.trans (mul_le_of_le_one_left (abs_nonneg _)
        (hv ω).2)) (hm ω).1
      rw [Fin.sum_univ_three] at k₃ ⊢
      linarith
    have k₂ := h.le_extreme hg hx hx' (.inl ⟨rfl, rfl⟩)
    have k₃ := h.le_extreme hg hx hx' (.inr ⟨rfl, rfl⟩)
    have k₄ := h.double_w x g g' hg hx hx'
    simp only [doubleReports, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      doubleWeight] at k₄
    linarith
  have h₅ : σ.EH (fun ω => F.m g g' 1 ω * (F.w x g 1 ω - σ.s) * (F.w x g' 1 ω - σ.s)) ≤
      1321 * e := by
    have e₁ : σ.EH (fun ω => F.m g g' 1 ω * (F.w x g 1 ω - σ.s) * (F.w x g' 1 ω - σ.s)) =
        σ.EH (fun ω => F.m g g' 1 ω * F.w x g 1 ω * F.w x g' 1 ω) -
          σ.s * σ.EH (fun ω => F.m g g' 1 ω * F.w x g 1 ω) -
          σ.s * σ.EH (fun ω => F.m g g' 1 ω * F.w x g' 1 ω) + σ.s ^ 2 * σ.EH (F.m g g' 1) := by
      simp only [← EH_const_mul, ← EH_sub, ← EH_add]
      exact σ.EH_congr fun ω => by ring
    rw [e₁]
    linarith [mul_le_mul_of_nonneg_left h₁ hs0, mul_le_mul_of_nonneg_left h₂.1 hs0,
      mul_le_mul_of_nonneg_left h₃ (sq_nonneg σ.s), mul_le_mul_of_nonneg_right hs1 he,
      mul_le_mul_of_nonneg_right (pow_le_one₀ hs0 hs1 (n := 2)) he]
  -- the two averaged ties agree
  have h₆ := (EH_mul_abs_le_sqrt hm).trans
    (Real.sqrt_le_sqrt (h.EH_tie_mul_w_sub_sq_le hg hx hx' 1))
  refine (σ.EH_mono fun ω => ?_).trans ((EH_add ..).trans_le (add_le_add h₅ h₆))
  have k₁ : (F.w x g 1 ω - σ.s) * (F.w x g 1 ω - F.w x g' 1 ω) ≤
      |F.w x g 1 ω - F.w x g' 1 ω| := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (abs_le.2 ⟨by linarith [(hu ω).1], by linarith [(hu ω).2]⟩))
  linarith [mul_le_mul_of_nonneg_left k₁ (hm ω).1]

/-! ### The order of the ranks -/

/-- **Untied opponents**: a port is at most as often below or tied with the lower opponent as it is
below the higher one, in mean square. -/
theorem EH_lt_mul_max_sq_le :
    σ.EH (fun ω => F.m g g' 0 ω * max (F.w x g 0 ω + F.w x g 1 ω - F.w x g' 0 ω) 0 ^ 2) ≤
      68 * e := by
  -- half the positive part is a Lipschitz test
  have hw : ∀ i : Fin 3, σ.IsLipTest (univ.erase x) (σ.t ^ 380) 2
      (![F.w x g 0, F.w x g 1, F.w x g' 0] i) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨h.isLipTest_w_erase hx 0, h.isLipTest_w_erase hx 1, h.isLipTest_w_erase hx' 0,
      fun i => i.elim0⟩
  have hD : ∀ i ω, ![F.w x g 0, F.w x g 1, F.w x g' 0] i ω ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [Fin.forall_fin_succ]
    exact ⟨F.w_mem_Icc hx 0, F.w_mem_Icc hx 1, F.w_mem_Icc hx' 0, fun i => i.elim0⟩
  have hP := LipschitzOver.comp (σ.convex_setOf_isTest _ _)
    (σ.nonempty_setOf_isTest _ (pow_nonneg σ.t_pos.le _)) hw hD (c := fun _ => 1 / 2)
    (fun _ => by norm_num) (Φ := fun u => max (u 0 + u 1 - u 2) 0 / 2) (fun u v _ _ => by
      have k₁ := abs_max_sub_max_le_abs (u 0 + u 1 - u 2) (v 0 + v 1 - v 2) 0
      have k₂ : |u 0 + u 1 - u 2 - (v 0 + v 1 - v 2)| ≤
          |u 0 - v 0| + |u 1 - v 1| + |u 2 - v 2| := abs_le.2
        ⟨by linarith [neg_abs_le (u 0 - v 0), neg_abs_le (u 1 - v 1), le_abs_self (u 2 - v 2)],
          by linarith [le_abs_self (u 0 - v 0), le_abs_self (u 1 - v 1), neg_abs_le (u 2 - v 2)]⟩
      rw [← sub_div, abs_div, abs_two, Fin.sum_univ_three]
      linarith) fun u hu => by
        have k₁ : max (u 0 + u 1 - u 2) 0 ≤ 2 :=
          max_le (by linarith [(hu 0).2, (hu 1).2, (hu 2).1]) zero_le_two
        exact abs_le.2 ⟨by linarith [le_max_right (u 0 + u 1 - u 2) 0], by linarith⟩
  have hf := (h.isLipTest_m_erase hg hx hx' 0).mul hP
  have h₁ := (abs_le.1 (h.b_sub_w x g 0 hx _ _ hf)).1
  have h₂ := (abs_le.1 (h.b_sub_w x g 1 hx _ _ hf)).1
  have h₃ := (abs_le.1 (h.b_sub_w x g' 0 hx' _ _ hf)).2
  have h₄ := h.EH_m_mul_b_mul_one_sub_le hg hx hx' (a := 0) (u := 0) (c := 0) (by decide)
  have h₅ := h.EH_m_mul_b_mul_one_sub_le hg hx hx' (a := 0) (u := 1) (c := 0) (by decide)
  have h₆ := h.EH_m_mul_abs_sum_sub_one_le hg 0 (h.sum_b x g hx)
  have key := σ.EH_mono fun ω => mul_max_sq_le (β := fun a => F.b x g a ω) (F.m_mem_Icc hg 0 ω).1
    (F.w_mem_Icc hx 0 ω).2 (F.w_mem_Icc hx 1 ω).2 (F.w_mem_Icc hx' 0 ω).1
    (fun a => F.b_mem_Icc hx a ω) (F.b_mem_Icc hx' 0 ω)
  simp only [EH_add, EH_sub, EH_const_mul] at key
  norm_num [Fin.sum_univ_three] at h₁ h₂ h₃
  linarith

end AverageFacts

/-! ### The collected estimates -/

/-- **The tables, the averages, and the averaged chances at tied opponents**, with one error `e`:
at tied opponents the averaged chance of a tie is `s`, the averages against both opponents agree,
and at untied opponents the averaged ranks are ordered. -/
structure TieFacts (F : σ.Fields) (e : ℝ) : Prop extends F.AverageFacts e where
  tie_chance : ∀ x g g', g ≠ g' → Opponent x g → Opponent x g' →
    σ.EH (fun ω => F.m g g' 1 ω * |F.w x g 1 ω - σ.s|) ≤ e
  tie_sub : ∀ x g g' a, g ≠ g' → Opponent x g → Opponent x g' →
    σ.EH (fun ω => F.m g g' 1 ω * |F.w x g a ω - F.w x g' a ω|) ≤ e
  order : ∀ x g g', g ≠ g' → Opponent x g → Opponent x g' →
    σ.EH (fun ω => F.m g g' 0 ω * max (F.w x g 0 ω + F.w x g 1 ω - F.w x g' 0 ω) 0) ≤ e

/-- **Averaged chances at tied opponents.** If the tables and the averages have the error `r ^ 4`,
then the first moments at tied opponents have an error of the order `r`. -/
theorem AverageFacts.tieFacts {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (h : F.AverageFacts (r ^ 4)) :
    F.TieFacts (37 * r) := by
  have h₀ := sq_nonneg r
  have h₂ : r ^ 2 ≤ r := pow_le_of_le_one hr hr1 two_ne_zero
  have h₄ : r ^ 4 ≤ r ^ 2 := pow_le_pow_of_le_one hr hr1 (by norm_num)
  have hs : √(32 * r ^ 4) ≤ 6 * r ^ 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by linarith [pow_nonneg hr 4]⟩
  exact
    { h.mono (by linarith) with
      tie_chance := fun x g g' hg hx hx' => (EH_mul_abs_le_sqrt (F.m_mem_Icc hg 1)).trans
        (Real.sqrt_le_iff.2 ⟨by positivity,
          (h.EH_tie_mul_w_sub_s_sq_le hg hx hx').trans (by linarith)⟩)
      tie_sub := fun x g g' a hg hx hx' => (EH_mul_abs_le_sqrt (F.m_mem_Icc hg 1)).trans
        (((Real.sqrt_le_sqrt (h.EH_tie_mul_w_sub_sq_le hg hx hx' a)).trans hs).trans
          (by linarith))
      order := fun x g g' hg hx hx' => by
        have key := EH_mul_abs_le_sqrt (F.m_mem_Icc hg 0)
          (f := fun ω => max (F.w x g 0 ω + F.w x g 1 ω - F.w x g' 0 ω) 0)
        simp only [abs_of_nonneg (le_max_right _ (0 : ℝ))] at key
        exact key.trans (Real.sqrt_le_iff.2 ⟨by positivity,
          (h.EH_lt_mul_max_sq_le hg hx hx').trans (by linarith)⟩) }

end Fields

end Setup

end Percolation.SiteRegister
