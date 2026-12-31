/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Renewal.Transform

/-!
# Generating functions of renewal equations

Outline: `GUIDE.md` §1.15.

* `Percolation.Renewal.IsRenewalKernel`: a probability kernel `f` on `ℕ × (ι → ℤ)` that vanishes at
  height `0`, has an exponential moment in the height and a fourth moment in the displacement, is
  even with isotropic covariance `κ` in the displacement, and whose support generates the group
  `ℤ × (ι → ℤ)`.
* `Percolation.Renewal.layer`: the Fourier transform of a kernel at a given height.
* `Percolation.Renewal.IsRenewalKernel.hasSum_layer`: if `F = w + f ⋆ᵣ₊ F`, the generating function
  of the layers of `F` in the unit disc is `ŵ / (1 - f̂)`.
* `Percolation.Renewal.IsRenewalKernel.eq_one_of_pair_eq_one`: `f̂ (z, θ) = 1` with `‖z‖ ≤ 1` and
  `θ ∈ [-π, π] ^ ι` only at `z = 1`, `θ = 0`.
-/

@[expose] public section

open DiscreteConvolution Finset

namespace Percolation.Renewal

variable {ι : Type*} [Fintype ι]

/-- The hypotheses on the kernel of a renewal equation in `ℕ × (ι → ℤ)`: a probability distribution
of (height, displacement) with positive height, an exponential moment in the height together with a
fourth moment in the displacement, an even displacement of covariance `κ` times the identity, and a
support that generates `ℤ × (ι → ℤ)`. -/
structure IsRenewalKernel (f : ℕ × (ι → ℤ) → ℝ) (r κ : ℝ) : Prop where
  /-- The kernel is nonnegative. -/
  nonneg : ∀ v, 0 ≤ f v
  /-- All heights are positive. -/
  height_zero : ∀ y, f (0, y) = 0
  /-- The total mass is one. -/
  hasSum_one : HasSum f 1
  /-- The base of the exponential moment is larger than one. -/
  one_lt : 1 < r
  /-- The moments are finite. -/
  summable_moment : Summable fun v => momentWeight r v * ‖f v‖
  /-- The displacement is even at each height. -/
  even : ∀ n y, f (n, -y) = f (n, y)
  /-- The covariance of the displacement is `κ` times the identity. -/
  hasSum_sq_phase : ∀ θ : ι → ℝ, HasSum (fun v => f v * phase θ v.2 ^ 2) (κ * ∑ i, θ i ^ 2)
  /-- The support is not contained in a proper subgroup. -/
  closure_support : AddSubgroup.closure
    ((fun v : ℕ × (ι → ℤ) => ((v.1 : ℤ), v.2)) '' Function.support f) = ⊤

/-- The Fourier transform of a kernel in the displacement at height `n`. -/
noncomputable def layer (F : ℕ × (ι → ℤ) → ℝ) (n : ℕ) (θ : ι → ℝ) : ℂ :=
  ∑' y, (F (n, y) : ℂ) * Complex.exp (phase θ y * Complex.I)

section Pair

variable {g h F : ℕ × (ι → ℤ) → ℝ} {z : ℂ}

theorem norm_mul_pow_mul_exp (g : ℕ × (ι → ℤ) → ℝ) (z : ℂ) (θ : ι → ℝ) (v : ℕ × (ι → ℤ)) :
    ‖(g v : ℂ) * (z ^ v.1 * Complex.exp (phase θ v.2 * Complex.I))‖ = ‖z‖ ^ v.1 * ‖g v‖ := by
  rw [norm_mul, norm_mul_exp_phase, norm_pow, Complex.norm_real, mul_comm]

/-- The generating function of the layers of a kernel. -/
theorem hasSum_layer_mul_pow (hF : Summable fun v => ‖z‖ ^ v.1 * ‖F v‖) (θ : ι → ℝ) :
    HasSum (fun n => layer F n θ * z ^ n) (pair F (fun n => z ^ n) θ) := by
  have hs : Summable fun v : ℕ × (ι → ℤ) =>
      (F v : ℂ) * (z ^ v.1 * Complex.exp (phase θ v.2 * Complex.I)) :=
    .of_norm (hF.congr fun v => (norm_mul_pow_mul_exp F z θ v).symm)
  refine hs.hasSum.prod_fiberwise fun n => ?_
  convert (hs.prod_factor n).hasSum using 1
  rw [layer, ← tsum_mul_right]
  exact tsum_congr fun y => by ring

/-- Generating functions turn convolutions into products. -/
theorem pair_pow_addRingConvolution (hg : Summable fun v => ‖z‖ ^ v.1 * ‖g v‖)
    (hh : Summable fun v => ‖z‖ ^ v.1 * ‖h v‖) (θ : ι → ℝ) :
    pair (g ⋆ᵣ₊ h) (fun n => z ^ n) θ = pair g (fun n => z ^ n) θ * pair h (fun n => z ^ n) θ := by
  let φ : ℕ × (ι → ℤ) → ℂ := fun v => z ^ v.1 * Complex.exp (phase θ v.2 * Complex.I)
  have hφ : ∀ a b, φ (a + b) = φ a * φ b := fun a b => by
    simp only [φ, Prod.fst_add, Prod.snd_add, phase_add_right, Complex.ofReal_add, add_mul,
      Complex.exp_add, pow_add]
    ring
  have hn : ∀ k : ℕ × (ι → ℤ) → ℝ, (Summable fun v => ‖z‖ ^ v.1 * ‖k v‖) →
      Summable fun v => ‖(φ * fun v => (k v : ℂ)) v‖ := fun k hk => by
    refine hk.congr fun v => ?_
    rw [Pi.mul_apply, mul_comm (φ v)]
    exact (norm_mul_pow_mul_exp k z θ v).symm
  have hcast : (fun v => ((g ⋆ᵣ₊ h) v : ℂ)) =
      (fun v => (g v : ℂ)) ⋆ᵣ₊ fun v => (h v : ℂ) := by
    ext v
    simp only [addRingConvolution_apply]
    push_cast
    rfl
  have hsum := (hasSum_addRingConvolution (hn g hg) (hn h hh)).tsum_eq
  rw [← mul_addRingConvolution hφ, ← hcast] at hsum
  have hpair : ∀ k : ℕ × (ι → ℤ) → ℝ, pair k (fun n => z ^ n) θ =
      ∑' v, (φ * fun v => (k v : ℂ)) v := fun k => tsum_congr fun v => mul_comm _ _
  rw [hpair, hpair, hpair, hsum]

end Pair

namespace IsRenewalKernel

variable {f w F : ℕ × (ι → ℤ) → ℝ} {r κ : ℝ}

theorem r_nonneg (hf : IsRenewalKernel f r κ) : 0 ≤ r := zero_le_one.trans hf.one_lt.le

/-- The generating function of `f` is smaller than one inside the unit disc. -/
theorem tsum_pow_mul_lt_one (hf : IsRenewalKernel f r κ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (Summable fun v => x ^ v.1 * f v) ∧ ∑' v, x ^ v.1 * f v < 1 := by
  have hle : ∀ v, x ^ v.1 * f v ≤ x * f v := fun ⟨n, y⟩ => by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [hf.height_zero y]
    · exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hx0 hx1.le hn.ne') (hf.nonneg _)
  have hs := hf.hasSum_one.summable.mul_left x
  have hs' : Summable fun v => x ^ v.1 * f v :=
    hs.of_nonneg_of_le (fun v => mul_nonneg (pow_nonneg hx0 _) (hf.nonneg v)) hle
  refine ⟨hs', (hs'.tsum_le_tsum hle hs).trans_lt ?_⟩
  rwa [tsum_mul_left, hf.hasSum_one.tsum_eq, mul_one]

/-- `|f̂ (z, θ)| < 1` inside the unit disc. -/
theorem norm_pair_pow_lt_one (hf : IsRenewalKernel f r κ) {z : ℂ} (hz : ‖z‖ < 1) (θ : ι → ℝ) :
    ‖pair f (fun n => z ^ n) θ‖ < 1 := by
  obtain ⟨hs, hlt⟩ := hf.tsum_pow_mul_lt_one (norm_nonneg z) hz
  have hnorm : ∀ v, ‖(f v : ℂ) * (z ^ v.1 * Complex.exp (phase θ v.2 * Complex.I))‖ =
      ‖z‖ ^ v.1 * f v := fun v => by
    rw [norm_mul_pow_mul_exp, Real.norm_of_nonneg (hf.nonneg v)]
  refine (norm_tsum_le_tsum_norm (hs.congr fun v => (hnorm v).symm)).trans_lt ?_
  simpa only [hnorm] using hlt

/-- A solution of the renewal equation is summable against `‖z‖ ^ n` in the unit disc. -/
theorem summable_pow_mul_norm (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hF : F = w + f ⋆ᵣ₊ F) {z : ℂ}
    (hz : ‖z‖ < 1) : Summable fun v => ‖z‖ ^ v.1 * ‖F v‖ := by
  obtain ⟨hs, hlt⟩ := hf.tsum_pow_mul_lt_one (norm_nonneg z) hz
  exact summable_pow_mul_norm_of_eq_add_conv (norm_nonneg z) hf.nonneg hf.height_zero hs hlt
    (summable_pow_mul_norm_of_moment (norm_nonneg z) (hz.le.trans hf.one_lt.le) hw) hF

/-- **The generating function of the layers** of a solution of the renewal equation. -/
theorem hasSum_layer (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hF : F = w + f ⋆ᵣ₊ F) (θ : ι → ℝ) {z : ℂ}
    (hz : ‖z‖ < 1) : HasSum (fun n => layer F n θ * z ^ n)
      (pair w (fun n => z ^ n) θ / (1 - pair f (fun n => z ^ n) θ)) := by
  have hFs := hf.summable_pow_mul_norm hw hF hz
  have hzr : ‖z‖ ≤ r := hz.le.trans hf.one_lt.le
  have hws := summable_pow_mul_norm_of_moment (norm_nonneg z) hzr hw
  have hfs := summable_pow_mul_norm_of_moment (norm_nonneg z) hzr hf.summable_moment
  have hcs : Summable fun v => ‖z‖ ^ v.1 * ‖(f ⋆ᵣ₊ F) v‖ := by
    refine (hFs.add hws).of_nonneg_of_le (fun v => by positivity) fun v => ?_
    have hv : (f ⋆ᵣ₊ F) v = F v - w v := by
      conv_rhs => rw [hF]
      rw [Pi.add_apply, add_sub_cancel_left]
    rw [hv, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
  have hof : ∀ {k : ℕ × (ι → ℤ) → ℝ}, (Summable fun v => ‖z‖ ^ v.1 * ‖k v‖) → Summable fun v =>
      (k v : ℂ) * (z ^ v.1 * Complex.exp (phase θ v.2 * Complex.I)) := fun {k} hk =>
    .of_norm (hk.congr fun v => (norm_mul_pow_mul_exp k z θ v).symm)
  have heq : pair F (fun n => z ^ n) θ = pair w (fun n => z ^ n) θ +
      pair f (fun n => z ^ n) θ * pair F (fun n => z ^ n) θ := by
    rw [← pair_pow_addRingConvolution hfs hFs, pair, pair, pair,
      ← (hof hws).tsum_add (hof hcs)]
    refine tsum_congr fun v => ?_
    conv_lhs => rw [hF]
    rw [Pi.add_apply]
    push_cast
    ring
  have hne : 1 - pair f (fun n => z ^ n) θ ≠ 0 := fun h => by
    have := hf.norm_pair_pow_lt_one hz θ
    rw [← sub_eq_zero.1 h, norm_one] at this
    exact lt_irrefl _ this
  have hval : pair F (fun n => z ^ n) θ =
      pair w (fun n => z ^ n) θ / (1 - pair f (fun n => z ^ n) θ) := by
    rw [eq_div_iff hne]
    linear_combination heq
  rw [← hval]
  exact hasSum_layer_mul_pow hFs θ

/-- If `f̂ (z, θ) = 1` with `‖z‖ ≤ 1`, then the character `z ^ n e ^ (i θ · y)` equals one on the
support of `f`. -/
private theorem pow_mul_exp_phase_eq_one (hf : IsRenewalKernel f r κ) {z : ℂ} (hz : ‖z‖ ≤ 1)
    {θ : ι → ℝ} (h : pair f (fun n => z ^ n) θ = 1) {v : ℕ × (ι → ℤ)} (hv : f v ≠ 0) :
    z ^ v.1 * Complex.exp (phase θ v.2 * Complex.I) = 1 := by
  let φ : ℕ × (ι → ℤ) → ℂ := fun v => z ^ v.1 * Complex.exp (phase θ v.2 * Complex.I)
  have hφ1 : ∀ v, ‖φ v‖ ≤ 1 := fun v => by
    rw [norm_mul_exp_phase, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hz
  have hs : Summable fun v => (f v : ℂ) * φ v :=
    .of_norm (hf.hasSum_one.summable.of_nonneg_of_le (fun v => norm_nonneg _) fun v => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf.nonneg v)]
      exact mul_le_of_le_one_right (hf.nonneg v) (hφ1 v))
  -- `∑ f (1 - re φ) = 0` has nonnegative terms
  have hre : HasSum (fun v => f v * (1 - (φ v).re)) 0 := by
    have h1 := Complex.hasSum_re hs.hasSum
    rw [show ∑' v, (f v : ℂ) * φ v = 1 from h, Complex.one_re] at h1
    simpa [mul_sub] using hf.hasSum_one.sub h1
  have hzero := congrFun ((hasSum_zero_iff_of_nonneg fun v => mul_nonneg (hf.nonneg v)
    (sub_nonneg.2 ((Complex.re_le_norm _).trans (hφ1 v)))).1 hre) v
  have hre1 : (φ v).re = 1 := (sub_eq_zero.1 ((mul_eq_zero.1 hzero).resolve_left hv)).symm
  refine Complex.ext hre1 (Complex.abs_re_eq_norm.1 ?_)
  rw [hre1, abs_one]
  exact le_antisymm (hre1.symm.trans_le (Complex.re_le_norm _)) (hφ1 v)

/-- A character `z ^ n e ^ (i θ · y)` that equals one on the support of `f` is trivial on
`ℤ × (ι → ℤ)`. -/
private theorem zpow_mul_exp_phase_eq_one (hf : IsRenewalKernel f r κ) {z : ℂ} {θ : ι → ℝ}
    (hsupp : ∀ v, f v ≠ 0 → z ^ v.1 * Complex.exp (phase θ v.2 * Complex.I) = 1)
    (u : ℤ × (ι → ℤ)) : z ^ u.1 * Complex.exp (phase θ u.2 * Complex.I) = 1 := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    obtain ⟨⟨n, y⟩, hv⟩ : ∃ v, f v ≠ 0 := by
      by_contra! hzero
      exact one_ne_zero (hf.hasSum_one.unique (funext hzero ▸ hasSum_zero))
    have hn : n ≠ 0 := by
      rintro rfl
      exact hv (hf.height_zero y)
    simpa [hn] using hsupp _ hv
  have hu : u ∈ AddSubgroup.closure
      ((fun v : ℕ × (ι → ℤ) => ((v.1 : ℤ), v.2)) '' Function.support f) :=
    hf.closure_support ▸ AddSubgroup.mem_top u
  induction hu using AddSubgroup.closure_induction with
  | mem u hu =>
    obtain ⟨v, hv, rfl⟩ := hu
    simpa using hsupp v hv
  | zero => simp
  | add a b _ _ ha hb =>
    rw [Prod.fst_add, Prod.snd_add, phase_add_right, zpow_add₀ hz0, Complex.ofReal_add, add_mul,
      Complex.exp_add]
    linear_combination (z ^ b.1 * Complex.exp (phase θ b.2 * Complex.I)) * ha + hb
  | neg a _ ha =>
    rw [Prod.fst_neg, Prod.snd_neg, phase_neg_right, zpow_neg, Complex.ofReal_neg, neg_mul,
      Complex.exp_neg, ← mul_inv, ha, inv_one]

/-- **Aperiodicity**: in the closed unit disc times the period cube, the transform of `f` takes the
value one only at the point `(1, 0)`. -/
theorem eq_one_of_pair_eq_one (hf : IsRenewalKernel f r κ) {z : ℂ} (hz : ‖z‖ ≤ 1) {θ : ι → ℝ}
    (hθ : ∀ i, |θ i| ≤ Real.pi) (h : pair f (fun n => z ^ n) θ = 1) : z = 1 ∧ θ = 0 := by
  classical
  have hall := hf.zpow_mul_exp_phase_eq_one fun v => hf.pow_mul_exp_phase_eq_one hz h
  refine ⟨by simpa using hall (1, 0), funext fun i => ?_⟩
  have hi := hall (0, Pi.single i 1)
  rw [show phase θ (Pi.single i 1) = θ i by simp [phase, Pi.single_apply], zpow_zero,
    one_mul] at hi
  have hcos : Real.cos (θ i) = 1 := by rw [← Complex.exp_ofReal_mul_I_re, hi, Complex.one_re]
  obtain ⟨h1, h2⟩ := abs_le.1 (hθ i)
  exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])).1 hcos

end IsRenewalKernel

end Percolation.Renewal
