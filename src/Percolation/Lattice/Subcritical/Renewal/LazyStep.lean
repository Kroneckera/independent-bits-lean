/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Renewal.Mass
public import Percolation.Tools.Convolution.RenewalDifference

/-!
# Two steps of the lazy renewal walk

Outline: `GUIDE.md` §12.13.

The lazy walk of the renewal step kernel `f = renewalStep p t true` stays with probability `1 / 2`
and makes a step of `f` otherwise. For every direction `j` there is a site `u` such that two steps
of this walk lead to `u` and to `u + eⱼ` with a probability bounded from below by a power of `p` and
`1 - p`. This is the input of the smoothing estimate `Percolation.abs_fwdDiff_iter_le_of_renewal`.

If a signed step `± eⱼ` has height one, it is a step of `f`, and one of the pairs `{0, eⱼ}`,
`{-eⱼ, 0}` works. Otherwise let `s` be a signed coordinate step of height one and `s' = ± eⱼ` with
height in `[0, 1)`. Then `2 s` is reached by two steps `s`, and `2 s + s'` by one step and a stay.

* `Lattice.exists_le_lazyKernel_conv`.
-/

@[expose] public section

open DiscreteConvolution

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval} {t : Fin d → ℝ}

/-- **In every direction two steps of the lazy walk can differ by `eⱼ`.** -/
theorem exists_le_lazyKernel_conv {β : ℕ} (hβ : 0 < β) (hp : (β : ℝ)⁻¹ ≤ p)
    (hq : (β : ℝ)⁻¹ ≤ 1 - p) (ht : t ≠ 0) (hf : Summable (renewalStep p t true)) (j : Fin d) :
    ∃ u, ((β : ℝ) ^ (12 * d + 6))⁻¹ / 4 ≤
        (lazyKernel (renewalStep p t true) ⋆ᵣ₊ lazyKernel (renewalStep p t true)) u ∧
      ((β : ℝ) ^ (12 * d + 6))⁻¹ / 4 ≤
        (lazyKernel (renewalStep p t true) ⋆ᵣ₊ lazyKernel (renewalStep p t true)) (u + step j) := by
  have hb0 : 0 < (β : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hβ)
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  have hp1 : p < 1 := show (p : ℝ) < 1 from sub_pos.1 (hb0.trans_le hq)
  have hf0 := renewalStep_nonneg p t true
  have hC : ∀ {n}, n ≤ 12 * d + 6 → ((β : ℝ) ^ (12 * d + 6))⁻¹ ≤ (β : ℝ)⁻¹ ^ n := fun hn => by
    rw [← inv_pow]
    exact pow_le_pow_of_le_one hb0.le (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hβ)) hn
  have hzero : ((β : ℝ) ^ (12 * d + 6))⁻¹ / 4 ≤ _ :=
    (div_le_div_of_nonneg_right ((hC (Nat.zero_le _)).trans_eq (pow_zero _)) zero_le_four).trans
      (one_div_four_le_lazyKernel_conv_zero hf0 hf)
  have hone : ∀ {v}, ((β : ℝ) ^ (12 * d + 6))⁻¹ ≤ renewalStep p t true v → _ := fun {v} h =>
    (div_le_div_of_nonneg_right h zero_le_four).trans (div_four_le_lazyKernel_conv hf0 hf v)
  have hstep : ∀ {k : Fin d} {σ : ℤˣ}, (tiltHeight t).HasAxis k σ →
      (β : ℝ)⁻¹ ^ (2 * d + 1) ≤ renewalStep p t true ((σ : ℤ) • step k) := fun hk => by
    refine le_trans ?_ (le_renewalStep_step hp1 hk true)
    rw [pow_succ']
    gcongr
  obtain ⟨i, σ, hi⟩ := exists_hasAxis_tiltHeight ht
  have htwo : ((β : ℝ) ^ (12 * d + 6))⁻¹ / 4 ≤
      (lazyKernel (renewalStep p t true) ⋆ᵣ₊ lazyKernel (renewalStep p t true))
        ((2 * σ : ℤ) • step i) := by
    rw [mul_smul, two_smul]
    refine (div_le_div_of_nonneg_right ?_ zero_le_four).trans
      (mul_div_four_le_lazyKernel_conv hf0 hf _ _)
    refine (hC (n := 2 * d + 1 + (2 * d + 1)) (by omega)).trans ?_
    rw [pow_add]
    exact mul_le_mul (hstep hi) (hstep hi) (by positivity) (hf0 _)
  have hdetour : ∀ {σ' : ℤˣ}, 0 ≤ tiltHeight t ((σ' : ℤ) • step j) →
      tiltHeight t ((σ' : ℤ) • step j) < 1 → ((β : ℝ) ^ (12 * d + 6))⁻¹ / 4 ≤
        (lazyKernel (renewalStep p t true) ⋆ᵣ₊ lazyKernel (renewalStep p t true))
          ((2 * σ : ℤ) • step i + (σ' : ℤ) • step j) := fun h0 h1 => by
    refine hone (le_trans ?_ (le_renewalStep_detour hp1 hi h0 h1 true))
    refine (hC (n := 3 + 6 * d) (by omega)).trans ?_
    rw [pow_add]
    gcongr
  have hneg : tiltHeight t (((-1 : ℤˣ) : ℤ) • step j) = -tiltHeight t (step j) := by simp
  have hpos : tiltHeight t (((1 : ℤˣ) : ℤ) • step j) = tiltHeight t (step j) := by simp
  obtain ⟨hlo, hhi⟩ := abs_le.1 ((tiltHeight t).abs_step_le j)
  rcases hhi.eq_or_lt with h | hhi
  · refine ⟨0, hzero, ?_⟩
    have h' := hone ((hC (by omega)).trans (hstep (k := j) (hpos.trans h)))
    rwa [Units.val_one, one_smul, ← zero_add (step j)] at h'
  rcases hlo.eq_or_lt with h | hlo
  · refine ⟨-step j, ?_, by rwa [neg_add_cancel]⟩
    have h' := hone ((hC (by omega)).trans
      (hstep (k := j) (hneg.trans (by rw [← h, neg_neg]))))
    rwa [Units.val_neg, Units.val_one, neg_one_smul] at h'
  rcases le_total 0 (tiltHeight t (step j)) with h | h
  · refine ⟨(2 * σ : ℤ) • step i, htwo, ?_⟩
    have h' := hdetour (h.trans_eq hpos.symm) (hpos.trans_lt hhi)
    rwa [Units.val_one, one_smul] at h'
  · refine ⟨(2 * σ : ℤ) • step i - step j, ?_, by rwa [sub_add_cancel]⟩
    have h' := hdetour (hneg ▸ neg_nonneg.2 h) (hneg ▸ neg_lt.1 hlo)
    rwa [Units.val_neg, Units.val_one, neg_one_smul, ← sub_eq_add_neg] at h'

end Percolation.Lattice
