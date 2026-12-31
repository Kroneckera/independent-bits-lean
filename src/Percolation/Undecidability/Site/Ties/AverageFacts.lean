/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Tables.Facts
public import Percolation.Undecidability.Site.Ties.PortAverage

/-!
# The averages of the sign bits on the tables of the register

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

`Fields.AverageFacts F e` collects the tables of the localized fields (`Fields.Facts`) and the
estimates on the averages of the sign bits over their port, with one error `e`:

* the averages against an opponent add up to `1 + 2 φ` for the collapse `φ` of the opponent, and the
  average of the centered test is `φ`;
* against every Lipschitz test that hardly feels the guard of the port, the averaged sign bit
  replaces the raw one;
* the ten double reports of the averages have at most the probability of two independent draws of
  the name of the port. The double reports of the raw bits have the smaller order `t ^ (k + 1)`, and
  the guard of the port enters their product only once (`IsAverage.mul_EH_mul_mul_le`).

`Fields.Facts.averageFacts` derives them from the tables: an error `r ^ 2` of the tables gives the
error `60 r`.
-/

@[expose] public section

open PosetLaws.Tools (doubleReports doubleWeight)
open BernoulliCube Finset

namespace Percolation.SiteRegister.Setup

variable {σ : Setup} {F : σ.Fields} {x : Port} {g g' : Fin 4} {e : ℝ}

namespace Fields

/-- **The tables on the localized fields and on their averages**, with one error `e`. -/
structure AverageFacts (F : σ.Fields) (e : ℝ) : Prop extends F.Facts e where
  t_le : σ.t ≤ 1 / 1000
  t_pow_le : σ.t ^ 200 ≤ e
  sum_avg : ∀ x g, Opponent x g →
    σ.EH (fun ω => |∑ a, F.avg x g a ω - (1 + 2 * F.loc (.collapse₁ g) ω)|) ≤ e
  avg₀_sub : ∀ x g, Opponent x g →
    σ.EH (fun ω => |F.avg₀ x g ω - F.loc (.collapse₁ g) ω|) ≤ e
  b_sub_w : ∀ x g a, Opponent x g → ∀ (M : ℝ) (f : (Fin σ.n → Bool) → ℝ),
    σ.IsLipTest (univ.erase x) (σ.t ^ 380) M f →
      |σ.EH fun ω => (F.b x g a ω - F.w x g a ω) * f ω| ≤ (M + 1) * e
  double_w : ∀ x g g', g ≠ g' → Opponent x g → Opponent x g' →
    (doubleReports.map fun q => σ.EH fun ω =>
      F.m g g' q.1 ω * F.w x g q.2.1 ω * F.w x g' q.2.2 ω).sum ≤ σ.s ^ 76 * doubleWeight σ.s + e

/-- The averaged sign bits have values in `[0, 1]`. -/
theorem w_mem_Icc (F : σ.Fields) (hx : Opponent x g) (a : Fin 3) (ω : Fin σ.n → Bool) :
    F.w x g a ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (F.avg₀_le_avg x g a hx ω),
    (sub_le_self _ ((F.avg₀_isTest x g hx).nonneg ω)).trans ((F.avg_isTest x g a hx).le_one ω)⟩

/-- The averaged sign bits hardly feel the guards of the ports of other groups. -/
theorem isLipTest_w (ht : σ.t ≤ 1 / 1000) (F : σ.Fields) (hx : Opponent x g) (a : Fin 3)
    {A : Finset Port} (hA : groupPorts {g} ⊆ A) : σ.IsLipTest A (σ.t ^ 380) 2 (F.w x g a) :=
  ((F.avg_isTest x g a hx).sub (F.avg₀_isTest x g hx)).mono hA
    (t_pow_anti ht (by norm_num)) le_rfl

namespace Facts

/-- The error of the tables is nonnegative. -/
theorem nonneg (h : F.Facts e) : 0 ≤ e :=
  (abs_nonneg _).trans (h.cov_collapse 0 1 (by decide))

/-- The tables hold with every larger error. -/
theorem mono (h : F.Facts e) {e' : ℝ} (he : e ≤ e') : F.Facts e' where
  cov_collapse g g' hg := (h.cov_collapse g g' hg).trans he
  collapse_pair g g' hg := (h.collapse_pair g g' hg).trans he
  sum_m g g' hg := (h.sum_m g g' hg).trans he
  centered_eq x g hx := (h.centered_eq x g hx).trans he
  sum_b x g hx := (h.sum_b x g hx).trans he
  b_mean x g a hx := (h.b_mean x g a hx).trans he
  m_b_left x g g' a u hg hx hx' := (h.m_b_left x g g' a u hg hx hx').trans he
  inconsistent x g g' a u v hg hx hx' ho := (h.inconsistent x g g' a u v hg hx hx' ho).trans he
  double x g g' hg hx hx' := (h.double x g g' hg hx hx').trans
    (mul_le_mul_of_nonneg_left (add_le_add_right he _) σ.t_pos.le)
  tie_trans g g' g'' h₁ h₂ h₃ := (h.tie_trans g g' g'' h₁ h₂ h₃).trans he
  tie_three g g' g'' h₁ h₂ h₃ := (h.tie_three g g' g'' h₁ h₂ h₃).trans he
  clique_le := (sub_le_sub_left he _).trans h.clique_le
  tie_port x g g' hg hx hx' := (h.tie_port x g g' hg hx hx').trans he

/-! ### The sum of the averages -/

/-- The collapse of an opponent does not feel the guard of the port. -/
private theorem isTest_collapse₁ (ht : σ.t ≤ 1 / 1000) (F : σ.Fields) (hx : Opponent x g) :
    σ.IsTest (univ.erase x) (σ.t ^ 890) (F.loc (.collapse₁ g)) :=
  (F.loc_isTest (.collapse₁ g) trivial).mono
    (subset_erase.2 ⟨subset_univ _, hx.notMem_groupPorts⟩)
    (t_pow_anti ht (by norm_num))

/-- The raw sign bits, not centered, add up to `1 + 2 φ` for the collapse `φ`. -/
private theorem EH_abs_sum_signed_sub_le (h : F.Facts e) (hx : Opponent x g) :
    σ.EH (fun ω => |∑ a, F.loc (.signed x g a) ω - (1 + 2 * F.loc (.collapse₁ g) ω)|) ≤ 4 * e := by
  refine (σ.EH_mono (ψ := fun ω => |∑ a, F.b x g a ω - (1 - F.loc (.collapse₁ g) ω)| +
    3 * |F.loc (.centered x g) ω - F.loc (.collapse₁ g) ω|) fun ω => ?_).trans ?_
  · rw [← abs_of_pos (zero_lt_three (α := ℝ)), ← abs_mul]
    refine le_trans (le_of_eq (congrArg _ ?_)) (abs_add_le _ _)
    simp only [Fields.b, Fin.sum_univ_three]
    ring
  · rw [EH_add, EH_const_mul]
    linarith [h.sum_b x g hx, h.centered_eq x g hx]

variable (h : F.Facts e) (ht : σ.t ≤ 1 / 1000) (he : 18 * σ.t ^ 200 ≤ e)
include h ht he

/-- The averages add up to `1 + 2 φ` for the collapse `φ`. -/
private theorem EH_abs_sum_avg_sub_le (hx : Opponent x g) :
    σ.EH (fun ω => |∑ a, F.avg x g a ω - (1 + 2 * F.loc (.collapse₁ g) ω)|) ≤ √(25 * e) := by
  have hT : σ.IsTest (univ.erase x) (σ.t ^ 890)
      fun ω => 2 / 3 * F.loc (.collapse₁ g) ω + 1 / 3 * 1 :=
    σ.convex_setOf_isTest _ _ (isTest_collapse₁ ht F hx)
      (.const ⟨zero_le_one, le_rfl⟩ (pow_nonneg σ.t_pos.le _)) (by norm_num) (by norm_num)
      (by norm_num)
  have e₁ : ∀ ω, 3 * (2 / 3 * F.loc (.collapse₁ g) ω + 1 / 3 * 1) =
      1 + 2 * F.loc (.collapse₁ g) ω := fun ω => by ring
  have := IsAverage.EH_sum_sub_sq_le ht (fun a => F.avg_isAverage x g a hx) hT zero_le_three
    (by simpa only [e₁] using h.EH_abs_sum_signed_sub_le hx)
  simp only [e₁, Fintype.card_fin, Nat.cast_ofNat] at this
  exact (EH_abs_le_sqrt _).trans (Real.sqrt_le_sqrt (by linarith))

/-- The average of the centered test is the collapse of the group. -/
private theorem EH_abs_avg₀_sub_le (hx : Opponent x g) :
    σ.EH (fun ω => |F.avg₀ x g ω - F.loc (.collapse₁ g) ω|) ≤ √(25 * e) := by
  have := IsAverage.EH_sum_sub_sq_le (I := Unit) ht (fun _ => F.avg₀_isAverage x g hx)
    (isTest_collapse₁ ht F hx) zero_le_one (by simpa using h.centered_eq x g hx)
  simp only [univ_unique, sum_const, card_singleton, one_smul, one_mul, Fintype.card_unit,
    Nat.cast_one] at this
  exact (EH_abs_le_sqrt _).trans (Real.sqrt_le_sqrt (by linarith [h.nonneg]))

/-! ### Averaged and raw sign bits -/

/-- Against a Lipschitz test that hardly feels the guard of `x`, the averaged sign bit replaces the
raw one. -/
private theorem abs_EH_b_sub_w_mul_le (hx : Opponent x g) (a : Fin 3) {M : ℝ}
    {f : (Fin σ.n → Bool) → ℝ} (hf : σ.IsLipTest (univ.erase x) (σ.t ^ 380) M f) :
    |σ.EH fun ω => (F.b x g a ω - F.w x g a ω) * f ω| ≤
      (M + 1) * (4 * (6 * e + 2 * √(25 * e))) := by
  have key : ∀ V, σ.IsTest (univ.erase x) (σ.t ^ 380) V →
      |σ.EH fun ω => (F.b x g a ω - F.w x g a ω) * V ω| ≤ 6 * e + 2 * √(25 * e) := fun V hV => by
    have h₁ := IsAverage.abs_EH_sub_mul_le ht (fun a => F.avg_isAverage x g a hx) hV
      (h.EH_abs_sum_signed_sub_le hx) (h.EH_abs_sum_avg_sub_le ht he hx) a
    have h₂ := IsAverage.abs_EH_sub_mul_le (I := Unit) (e := e) (r := √(25 * e)) ht
      (fun _ => F.avg₀_isAverage x g hx) hV (R := F.loc (.collapse₁ g))
      (by simpa using h.centered_eq x g hx) (by simpa using h.EH_abs_avg₀_sub_le ht he hx) ()
    simp only [Fintype.card_fin, Nat.cast_ofNat, Fintype.card_unit, Nat.cast_one] at h₁ h₂
    have e₁ : σ.EH (fun ω => (F.b x g a ω - F.w x g a ω) * V ω) =
        σ.EH (fun ω => (F.loc (.signed x g a) ω - F.avg x g a ω) * V ω) -
          σ.EH (fun ω => (F.loc (.centered x g) ω - F.avg₀ x g ω) * V ω) := by
      rw [← EH_sub]
      exact σ.EH_congr fun ω => by simp only [Fields.b, Fields.w]; ring
    have h₃ := pow_pos σ.t_pos 200
    rw [e₁]
    linarith [abs_sub (σ.EH fun ω => (F.loc (.signed x g a) ω - F.avg x g a ω) * V ω)
      (σ.EH fun ω => (F.loc (.centered x g) ω - F.avg₀ x g ω) * V ω)]
  obtain ⟨V, W, hV, hW, hVW⟩ := hf.exists_eq_mul_sub (pow_nonneg σ.t_pos.le _)
  have e₁ : σ.EH (fun ω => (F.b x g a ω - F.w x g a ω) * f ω) = 2 * (M + 1) *
      (σ.EH (fun ω => (F.b x g a ω - F.w x g a ω) * V ω) -
        σ.EH fun ω => (F.b x g a ω - F.w x g a ω) * W ω) := by
    rw [← EH_sub, ← EH_const_mul]
    exact σ.EH_congr fun ω => by rw [hVW]; ring
  have hM : 0 ≤ 2 * (M + 1) := by linarith [hf.nonneg]
  rw [e₁, abs_mul, abs_of_nonneg hM]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (key V hV) (key W hW)))
    hM).trans_eq ?_
  ring

/-! ### Double reports -/

omit he in
/-- **Double reports of averages.** The averages of a port against its two opponents give the ten
double reports with at most the probability for two independent draws of the name of the port. -/
private theorem sum_doubleReports_w_le (hg : g ≠ g') (hx : Opponent x g) (hx' : Opponent x g') :
    (doubleReports.map fun q => σ.EH fun ω =>
      F.m g g' q.1 ω * F.w x g q.2.1 ω * F.w x g' q.2.2 ω).sum ≤
        σ.s ^ 76 * doubleWeight σ.s + (e + σ.t ^ 200) := by
  have hA : groupPorts {g, g'} ⊆ univ.erase x :=
    subset_erase.2 ⟨subset_univ _, hx.notMem_groupPorts_pair hx'⟩
  have key : ∀ a u v, σ.t * σ.EH (fun ω => F.m g g' a ω * F.w x g u ω * F.w x g' v ω) ≤
      σ.EH (fun ω => F.m g g' a ω * F.loc (.signed x g u) ω * F.loc (.signed x g' v) ω) +
        2 * σ.t ^ 220 := fun a u v => by
    have h₁ := (F.avg_isAverage x g u hx).mul_EH_mul_mul_le ht (F.avg_isAverage x g' v hx')
      ((F.loc_isTest (.matched g g' a) hg).mono hA (t_pow_anti ht (by norm_num)))
      ((F.loc_isTest (.collapse₂ g g') hg).mono hA (t_pow_anti ht (by norm_num)))
      (F.loc_matched g g' a)
    have hU : ∀ ω, F.m g g' a ω * F.avg x g u ω * F.avg x g' v ω ∈ Set.Icc (0 : ℝ) 1 := fun ω =>
      unitInterval.mul_mem (unitInterval.mul_mem (F.m_mem_Icc hg a ω)
        ((F.avg_isTest x g u hx).mem_Icc ω)) ((F.avg_isTest x g' v hx').mem_Icc ω)
    have h₂ : σ.EH (fun ω => F.m g g' a ω * F.w x g u ω * F.w x g' v ω) ≤
        σ.EH (fun ω => F.m g g' a ω * F.avg x g u ω * F.avg x g' v ω) := σ.EH_mono fun ω => by
      have hm := (F.m_mem_Icc hg a ω).1
      exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ ((F.avg₀_isTest x g hx).nonneg ω))
        hm) (sub_le_self _ ((F.avg₀_isTest x g' hx').nonneg ω)) (F.w_mem_Icc hx' v ω).1
        (mul_nonneg hm ((F.avg_isTest x g u hx).nonneg ω))
    have h₃ := EH_mem_Icc ht hU
    have h₄ := mul_le_mul_of_nonneg_left h₂ σ.t_pos.le
    have h₅ := mul_le_mul_of_nonneg_right (abs_le.1 (abs_bernExp_ev_guard_sub_le ht x)).1 h₃.1
    have h₆ := mul_le_mul_of_nonneg_left h₃.2 (pow_nonneg σ.t_pos.le 1000)
    simp only [Fields.m] at h₁ h₄ h₅ h₆ ⊢
    linarith [t_pow_anti ht (show 220 ≤ 1000 by norm_num)]
  have hd := h.double x g g' hg hx hx'
  have h₁ : 20 * σ.t ^ 220 ≤ σ.t ^ 201 := mul_pow_le_pow ht (by norm_num) (by norm_num)
  refine le_of_mul_le_mul_left ?_ σ.t_pos
  simp only [doubleReports, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hd ⊢
  linarith [key 0 0 1, key 0 0 2, key 0 1 2, key 2 1 0, key 2 2 0, key 2 2 1, key 1 0 2,
    key 1 2 0, show σ.t ^ 201 = σ.t * σ.t ^ 200 by ring]

omit h he in
/-- **The averages on the tables.** If the tables hold with the error `r ^ 2`, then the averages
satisfy them with an error of the order `r`. -/
theorem averageFacts {r : ℝ} (hr : 0 ≤ r) (hr1 : 5 * r ≤ 1) (h : F.Facts (r ^ 2))
    (he : 18 * σ.t ^ 200 ≤ r ^ 2) : F.AverageFacts (60 * r) := by
  have h₁ : √(25 * r ^ 2) = 5 * r := by
    rw [show 25 * r ^ 2 = (5 * r) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h₂ : r ^ 2 ≤ r / 5 := by linarith [mul_le_mul_of_nonneg_left hr1 hr]
  have h₃ := pow_nonneg σ.t_pos.le 200
  exact
    { h.mono (h₂.trans (by linarith)) with
      t_le := ht
      t_pow_le := by linarith
      sum_avg := fun x g hx => (h.EH_abs_sum_avg_sub_le ht he hx).trans (by linarith)
      avg₀_sub := fun x g hx => (h.EH_abs_avg₀_sub_le ht he hx).trans (by linarith)
      b_sub_w := fun x g a hx M f hf => (h.abs_EH_b_sub_w_mul_le ht he hx a hf).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith [hf.nonneg]))
      double_w := fun x g g' hg hx hx' => (h.sum_doubleReports_w_le ht hg hx hx').trans
        (by linarith) }

end Facts

namespace AverageFacts

variable (h : F.AverageFacts e)
include h

/-- The estimates hold with every larger error. -/
theorem mono {e' : ℝ} (he : e ≤ e') : F.AverageFacts e' where
  toFacts := h.toFacts.mono he
  t_le := h.t_le
  t_pow_le := h.t_pow_le.trans he
  sum_avg x g hx := (h.sum_avg x g hx).trans he
  avg₀_sub x g hx := (h.avg₀_sub x g hx).trans he
  b_sub_w x g a hx M f hf := (h.b_sub_w x g a hx M f hf).trans
    (mul_le_mul_of_nonneg_left he (by linarith [hf.nonneg]))
  double_w x g g' hg hx hx' := (h.double_w x g g' hg hx hx').trans (add_le_add_right he _)

/-- The averaged sign bits add up to the display. -/
theorem sum_w (hx : Opponent x g) :
    σ.EH (fun ω => |∑ a, F.w x g a ω - (1 - F.loc (.collapse₁ g) ω)|) ≤ 4 * e := by
  refine (σ.EH_mono (ψ := fun ω => |∑ a, F.avg x g a ω - (1 + 2 * F.loc (.collapse₁ g) ω)| +
    3 * |F.avg₀ x g ω - F.loc (.collapse₁ g) ω|) fun ω => ?_).trans ?_
  · rw [← abs_of_pos (zero_lt_three (α := ℝ)), ← abs_mul]
    refine le_trans (le_of_eq (congrArg _ ?_)) (abs_sub _ _)
    simp only [Fields.w, Fin.sum_univ_three]
    ring
  · rw [EH_add, EH_const_mul]
    linarith [h.sum_avg x g hx, h.avg₀_sub x g hx]

/-- The collapse of a group is almost an indicator. -/
theorem collapse_idem (g : Fin 4) :
    σ.EH (fun ω => F.loc (.collapse₁ g) ω * (1 - F.loc (.collapse₁ g) ω)) ≤ e :=
  (F.EH_loc_mul_one_sub_loc_le h.t_le (J := .collapse₁ g) trivial).trans
    ((t_pow_anti h.t_le (by norm_num)).trans h.t_pow_le)

end AverageFacts

end Fields

end Percolation.SiteRegister.Setup
