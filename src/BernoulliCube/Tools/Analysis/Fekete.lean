/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Fekete's lemma without a lower bound

Mathlib-only tool.

Mathlib proves that `u n / n` converges for a subadditive sequence `u` for which these quotients are
bounded below (`Subadditive.tendsto_lim`). Without a lower bound the limit is still the infimum of
the quotients `u m / m`, `m ≥ 1`, in the extended real numbers (`tendsto_div_iInf_of_subadditive`);
both may be `-∞`. The value `u 0` plays no role: subadditivity is assumed for positive indices only.
-/

@[expose] public section

open Filter Topology

namespace BernoulliCube

/-- **Fekete's lemma**: if `u (m + n) ≤ u m + u n` for all `m, n ≥ 1`, then `u n / n` tends to the
infimum of the quotients `u m / m`, `m ≥ 1`. Both sides may be `-∞`. -/
theorem tendsto_div_iInf_of_subadditive {u : ℕ → ℝ}
    (h : ∀ m n, 1 ≤ m → 1 ≤ n → u (m + n) ≤ u m + u n) :
    Tendsto (fun n => ((u n / n : ℝ) : EReal)) atTop
      (𝓝 (⨅ m : ℕ, ⨅ _ : 1 ≤ m, ((u m / m : ℝ) : EReal))) := by
  -- replace `u 0` by `0`
  set v : ℕ → ℝ := fun n => if n = 0 then 0 else u n
  have hv : Subadditive v := fun m n => by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [v]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [v]
    simpa [v, hm, hn] using h m n (Nat.one_le_iff_ne_zero.2 hm) (Nat.one_le_iff_ne_zero.2 hn)
  have hvu {n : ℕ} (hn : n ≠ 0) : Real.exp (v n) ^ (n : ℝ)⁻¹ = Real.exp (u n / n) := by
    rw [← Real.exp_mul, div_eq_mul_inv]
    simp [v, hn]
  refine tendsto_order.2 ⟨fun l hl => ?_, fun L hL => ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact hl.trans_le (iInf₂_le n hn)
  · obtain ⟨m, hm⟩ := iInf_lt_iff.1 hL
    obtain ⟨hm₁, hm⟩ := iInf_lt_iff.1 hm
    obtain ⟨x, hx, hxL⟩ := EReal.lt_iff_exists_real_btwn.1 hm
    have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.1 hm₁
    -- the statement for the submultiplicative sequence `exp (v n)`
    have hev := hv.submultiplicative_exp.eventually_rpow_lt_of_rpow_lt
      (fun k => (Real.exp_pos _).le) hm0 (L := Real.exp x)
      (by rw [hvu hm0]; exact Real.exp_lt_exp.2 (EReal.coe_lt_coe_iff.1 hx))
    filter_upwards [hev, eventually_ne_atTop 0] with n hn hn0
    rw [hvu hn0, Real.exp_lt_exp] at hn
    exact (EReal.coe_lt_coe_iff.2 hn).trans hxL

end BernoulliCube
