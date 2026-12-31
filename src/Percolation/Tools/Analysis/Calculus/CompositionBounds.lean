/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.IntervalCases

/-!
# Local estimates for derivatives of compositions and products

Outline: `GUIDE.md` §12.14a. The pointwise estimates use the chain and product rules on
open neighbourhoods. Explicit bounds for logarithms and reciprocals track the cost of small
positive function values. `HasJetBound` combines these estimates through order two.
-/

@[expose] public section

open Filter Set Topology

namespace Percolation.Expansion

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The pointwise chain rule bound on an open domain, without global smoothness. -/
theorem norm_iteratedFDeriv_comp_le_at {f : E → F} {g : F → G} {x : E} {n : ℕ}
    (hg : ContDiffAt ℝ n g (f x)) (hf : ContDiffAt ℝ n f x) {C D : ℝ}
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D ^ n := by
  obtain ⟨u, hu, hgu⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨v, hv, hfv⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨t, htu, ht, hft⟩ := mem_nhds_iff.mp hu
  obtain ⟨s, hsub, hs, hx⟩ := mem_nhds_iff.mp
    (inter_mem hv (hf.continuousAt.preimage_mem_nhds (ht.mem_nhds hft)))
  have hst : MapsTo f s t := fun _ h => (hsub h).2
  rw [← iteratedFDerivWithin_of_isOpen n hs hx]
  refine norm_iteratedFDerivWithin_comp_le (hgu.mono htu)
    (hfv.mono (hsub.trans inter_subset_left)) le_rfl ht.uniqueDiffOn hs.uniqueDiffOn hst hx ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen _ ht hft]
    exact hC i hi
  · intro i hi hin
    rw [iteratedFDerivWithin_of_isOpen _ hs hx]
    exact hD i hi hin

/-- Pointwise Leibniz estimate for scalar multiplication, to arbitrary finite order. -/
theorem norm_iteratedFDeriv_smul_le_at {f : E → ℝ} {g : E → F} {x : E} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ‖iteratedFDeriv ℝ n (fun y => f y • g y) x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨v, hv, hgv⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨s, hsub, hs, hx⟩ := mem_nhds_iff.mp (inter_mem hu hv)
  have h := norm_iteratedFDerivWithin_smul_le (hfu.mono (hsub.trans inter_subset_left))
    (hgv.mono (hsub.trans inter_subset_right)) hs.uniqueDiffOn hx (n := n) le_rfl
  simpa only [iteratedFDerivWithin_of_isOpen _ hs hx] using h

/-- First two derivative bounds for a logarithm at a positive value. -/
theorem norm_iteratedFDeriv_log_comp_le {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hfx : 0 < f x) :
    ‖fderiv ℝ (fun y => Real.log (f y)) x‖ ≤ (f x)⁻¹ * ‖fderiv ℝ f x‖ ∧
    ‖iteratedFDeriv ℝ 2 (fun y => Real.log (f y)) x‖ ≤
      (f x)⁻¹ * ‖iteratedFDeriv ℝ 2 f x‖ + ((f x)⁻¹) ^ 2 * ‖fderiv ℝ f x‖ ^ 2 := by
  have hopen : {y : E | 0 < f y} ∈ nhds x :=
    hf.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hfx)
  have hfd_eq : fderiv ℝ (fun z => Real.log (f z)) =ᶠ[nhds x] fun y => (f y)⁻¹ • fderiv ℝ f y := by
    filter_upwards [hopen, hf.eventually (by simp)] with y hy hfy
    have hfy_diff : DifferentiableAt ℝ f y := hfy.differentiableAt (by simp)
    have hlog := (Real.hasDerivAt_log hy.ne').comp_hasFDerivAt y hfy_diff.hasFDerivAt
    exact hlog.fderiv
  have h1 : ‖fderiv ℝ (fun y => Real.log (f y)) x‖ ≤ (f x)⁻¹ * ‖fderiv ℝ f x‖ := by
    rw [hfd_eq.self_of_nhds, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hfx.le)]
  have h2 : ‖iteratedFDeriv ℝ 2 (fun y => Real.log (f y)) x‖ ≤
      (f x)⁻¹ * ‖iteratedFDeriv ℝ 2 f x‖ + ((f x)⁻¹) ^ 2 * ‖fderiv ℝ f x‖ ^ 2 := by
    have hinv_fd : HasFDerivAt (fun y => (f y)⁻¹) ((-(f x ^ 2)⁻¹) • fderiv ℝ f x) x :=
      (hasDerivAt_inv hfx.ne').comp_hasFDerivAt x (hf.differentiableAt (by simp)).hasFDerivAt
    have hff_fd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hsmul := hinv_fd.smul hff_fd
    have h2_eq : fderiv ℝ (fderiv ℝ (fun y => Real.log (f y))) x =
        (f x)⁻¹ • fderiv ℝ (fderiv ℝ f) x +
          ((-(f x ^ 2)⁻¹) • fderiv ℝ f x).smulRight (fderiv ℝ f x) := by
      rw [hfd_eq.fderiv_eq]
      exact hsmul.fderiv
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    rw [iteratedFDeriv_two_apply, h2_eq]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul, Fin.prod_univ_two]
    have ht1 : ‖(f x)⁻¹ * fderiv ℝ (fderiv ℝ f) x (v 0) (v 1)‖ ≤
        (f x)⁻¹ * ‖iteratedFDeriv ℝ 2 f x‖ * (‖v 0‖ * ‖v 1‖) := by
      rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hfx.le), ← iteratedFDeriv_two_apply]
      have hle := (iteratedFDeriv ℝ 2 f x).le_opNorm v
      rw [Fin.prod_univ_two] at hle
      calc (f x)⁻¹ * ‖iteratedFDeriv ℝ 2 f x v‖
          ≤ (f x)⁻¹ * (‖iteratedFDeriv ℝ 2 f x‖ * (‖v 0‖ * ‖v 1‖)) := by gcongr
        _ = (f x)⁻¹ * ‖iteratedFDeriv ℝ 2 f x‖ * (‖v 0‖ * ‖v 1‖) := by ring
    have ht2 : ‖(-(f x ^ 2)⁻¹ * fderiv ℝ f x (v 0)) * fderiv ℝ f x (v 1)‖ ≤
        ((f x)⁻¹) ^ 2 * ‖fderiv ℝ f x‖ ^ 2 * (‖v 0‖ * ‖v 1‖) := by
      rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg _)),
        ← inv_pow]
      have ha := (fderiv ℝ f x).le_opNorm (v 0)
      have hb := (fderiv ℝ f x).le_opNorm (v 1)
      calc (f x)⁻¹ ^ 2 * ‖fderiv ℝ f x (v 0)‖ * ‖fderiv ℝ f x (v 1)‖
          ≤ (f x)⁻¹ ^ 2 * (‖fderiv ℝ f x‖ * ‖v 0‖) * (‖fderiv ℝ f x‖ * ‖v 1‖) := by gcongr
        _ = ((f x)⁻¹) ^ 2 * ‖fderiv ℝ f x‖ ^ 2 * (‖v 0‖ * ‖v 1‖) := by ring
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
  exact ⟨h1, h2⟩

/-- First two derivative bounds for a reciprocal at a positive value. -/
theorem norm_iteratedFDeriv_inv_comp_le {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hfx : 0 < f x) :
    ‖fderiv ℝ (fun y => (f y)⁻¹) x‖ ≤ ((f x)⁻¹) ^ 2 * ‖fderiv ℝ f x‖ ∧
    ‖iteratedFDeriv ℝ 2 (fun y => (f y)⁻¹) x‖ ≤
      ((f x)⁻¹) ^ 2 * ‖iteratedFDeriv ℝ 2 f x‖ + 2 * ((f x)⁻¹) ^ 3 * ‖fderiv ℝ f x‖ ^ 2 := by
  have hopen : {y : E | 0 < f y} ∈ nhds x :=
    hf.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hfx)
  have hfd_eq : fderiv ℝ (fun z => (f z)⁻¹) =ᶠ[nhds x] fun y => (-(f y ^ 2)⁻¹) • fderiv ℝ f y := by
    filter_upwards [hopen, hf.eventually (by simp)] with y hy hfy
    have hfy_diff : DifferentiableAt ℝ f y := hfy.differentiableAt (by simp)
    exact ((hasDerivAt_inv hy.ne').comp_hasFDerivAt y hfy_diff.hasFDerivAt).fderiv
  have h1 : ‖fderiv ℝ (fun y => (f y)⁻¹) x‖ ≤ ((f x)⁻¹) ^ 2 * ‖fderiv ℝ f x‖ := by
    rw [hfd_eq.self_of_nhds, norm_smul, norm_neg,
      Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg _)), ← inv_pow]
  have h2 : ‖iteratedFDeriv ℝ 2 (fun y => (f y)⁻¹) x‖ ≤
      ((f x)⁻¹) ^ 2 * ‖iteratedFDeriv ℝ 2 f x‖ + 2 * ((f x)⁻¹) ^ 3 * ‖fderiv ℝ f x‖ ^ 2 := by
    have hsq_deriv : HasDerivAt (fun t : ℝ => -(t ^ 2)⁻¹) (2 * (f x)⁻¹ ^ 3) (f x) := by
      have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * f x) (f x) := by
        simpa using hasDerivAt_pow 2 (f x)
      have hinv := hpow.inv (pow_ne_zero 2 hfx.ne')
      convert hinv.neg using 1
      field_simp
    have hcoef_fd : HasFDerivAt (fun y => -(f y ^ 2)⁻¹)
        ((2 * (f x)⁻¹ ^ 3) • fderiv ℝ f x) x :=
      hsq_deriv.comp_hasFDerivAt x (hf.differentiableAt (by simp)).hasFDerivAt
    have hff_fd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have h2_eq : fderiv ℝ (fderiv ℝ (fun y => (f y)⁻¹)) x =
        (-(f x ^ 2)⁻¹) • fderiv ℝ (fderiv ℝ f) x +
          ((2 * (f x)⁻¹ ^ 3) • fderiv ℝ f x).smulRight (fderiv ℝ f x) := by
      rw [hfd_eq.fderiv_eq]
      exact (hcoef_fd.smul hff_fd).fderiv
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    rw [iteratedFDeriv_two_apply, h2_eq]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul, Fin.prod_univ_two]
    have ht1 : ‖-(f x ^ 2)⁻¹ * fderiv ℝ (fderiv ℝ f) x (v 0) (v 1)‖ ≤
        ((f x)⁻¹) ^ 2 * ‖iteratedFDeriv ℝ 2 f x‖ * (‖v 0‖ * ‖v 1‖) := by
      rw [norm_mul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg _)), ← inv_pow,
        ← iteratedFDeriv_two_apply]
      have hle := (iteratedFDeriv ℝ 2 f x).le_opNorm v
      rw [Fin.prod_univ_two] at hle
      calc (f x)⁻¹ ^ 2 * ‖iteratedFDeriv ℝ 2 f x v‖
          ≤ (f x)⁻¹ ^ 2 * (‖iteratedFDeriv ℝ 2 f x‖ * (‖v 0‖ * ‖v 1‖)) := by gcongr
        _ = ((f x)⁻¹) ^ 2 * ‖iteratedFDeriv ℝ 2 f x‖ * (‖v 0‖ * ‖v 1‖) := by ring
    have ht2 : ‖(2 * (f x)⁻¹ ^ 3 * fderiv ℝ f x (v 0)) * fderiv ℝ f x (v 1)‖ ≤
        2 * ((f x)⁻¹) ^ 3 * ‖fderiv ℝ f x‖ ^ 2 * (‖v 0‖ * ‖v 1‖) := by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity)]
      have ha := (fderiv ℝ f x).le_opNorm (v 0)
      have hb := (fderiv ℝ f x).le_opNorm (v 1)
      calc 2 * (f x)⁻¹ ^ 3 * ‖fderiv ℝ f x (v 0)‖ * ‖fderiv ℝ f x (v 1)‖
          ≤ 2 * (f x)⁻¹ ^ 3 * (‖fderiv ℝ f x‖ * ‖v 0‖) * (‖fderiv ℝ f x‖ * ‖v 1‖) := by gcongr
        _ = 2 * ((f x)⁻¹) ^ 3 * ‖fderiv ℝ f x‖ ^ 2 * (‖v 0‖ * ‖v 1‖) := by ring
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
  exact ⟨h1, h2⟩

/-- Local Leibniz bounds through order two for a real product. -/
theorem norm_iteratedFDeriv_mul_le_at {g h : E → ℝ} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    ‖fderiv ℝ (fun y => g y * h y) x‖ ≤
      ‖fderiv ℝ g x‖ * ‖h x‖ + ‖g x‖ * ‖fderiv ℝ h x‖ ∧
    ‖iteratedFDeriv ℝ 2 (fun y => g y * h y) x‖ ≤
      ‖iteratedFDeriv ℝ 2 g x‖ * ‖h x‖ + 2 * ‖fderiv ℝ g x‖ * ‖fderiv ℝ h x‖ +
        ‖g x‖ * ‖iteratedFDeriv ℝ 2 h x‖ := by
  have h1 := norm_iteratedFDeriv_smul_le_at (n := 1) (hg.of_le (by norm_num))
    (hh.of_le (by norm_num))
  have h2 := norm_iteratedFDeriv_smul_le_at (n := 2) hg hh
  simp only [smul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, Nat.cast_one, Nat.cast_ofNat,
    Nat.sub_zero, Nat.reduceSub, one_mul,
    norm_iteratedFDeriv_one, norm_iteratedFDeriv_zero] at h1 h2
  exact ⟨h1.trans_eq (by ring), h2.trans_eq (by ring)⟩

end Percolation.Expansion

namespace Percolation.Expansion

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A common upper bound for the value and first two Fréchet derivatives at a point. -/
structure HasJetBound (f : E → F) (x : E) (B : ℝ) : Prop where
  /-- Twice continuously differentiable at the point. -/
  smooth : ContDiffAt ℝ 2 f x
  /-- The bound includes the zeroth derivative. -/
  bound : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k f x‖ ≤ B

namespace HasJetBound

variable {x : E} {f g : E → F} {B C : ℝ}

/-- The bound controls the function value. -/
theorem norm_le (h : HasJetBound f x B) : ‖f x‖ ≤ B := by
  simpa only [norm_iteratedFDeriv_zero] using h.bound 0 (by decide)

/-- The bound controls the differential. -/
theorem norm_fderiv_le (h : HasJetBound f x B) : ‖fderiv ℝ f x‖ ≤ B := by
  simpa only [norm_iteratedFDeriv_one] using h.bound 1 (by decide)

/-- Jet bounds are nonnegative. -/
theorem nonneg (h : HasJetBound f x B) : 0 ≤ B := (norm_nonneg _).trans h.norm_le

/-- Enlarging the bound does not change the regularity hypothesis. -/
theorem mono (h : HasJetBound f x B) (hBC : B ≤ C) : HasJetBound f x C :=
  ⟨h.smooth, fun k hk => (h.bound k hk).trans hBC⟩

/-- Jet bounds are local. -/
theorem congr (h : HasJetBound f x B) (he : g =ᶠ[nhds x] f) : HasJetBound g x B :=
  ⟨h.smooth.congr_of_eventuallyEq he, fun k hk => by
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]; exact h.bound k hk⟩

/-- Jet bounds add under addition. -/
theorem add (hf : HasJetBound f x B) (hg : HasJetBound g x C) :
    HasJetBound (fun y => f y + g y) x (B + C) := by
  refine ⟨hf.smooth.add hg.smooth, fun k hk => ?_⟩
  have hk' : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  have hsum : iteratedFDeriv ℝ k (f + g) x =
      iteratedFDeriv ℝ k f x + iteratedFDeriv ℝ k g x :=
    iteratedFDeriv_add_apply (hf.smooth.of_le hk') (hg.smooth.of_le hk')
  change ‖iteratedFDeriv ℝ k (f + g) x‖ ≤ B + C
  rw [hsum]
  exact (norm_add_le _ _).trans (add_le_add (hf.bound k hk) (hg.bound k hk))

/-- Pointwise scalar multiplication of jets. -/
theorem smul {a : E → ℝ} (ha : HasJetBound a x B) (hf : HasJetBound f x C) :
    HasJetBound (fun y => a y • f y) x (4 * B * C) := by
  refine ⟨ha.smooth.smul hf.smooth, fun k hk => ?_⟩
  have hk' : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  refine (norm_iteratedFDeriv_smul_le_at (ha.smooth.of_le hk') (hf.smooth.of_le hk')).trans ?_
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i a x‖ * ‖iteratedFDeriv ℝ (k - i) f x‖ ≤
        (k.choose i : ℝ) * (B * C) := by
    intro i hi
    have hi2 : i ≤ 2 := by have := Finset.mem_range.1 hi; omega
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (ha.bound i hi2) (Nat.cast_nonneg _))
      (hf.bound (k - i) (by omega)) (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) ha.nonneg)).trans_eq (by ring)
  have hchoose : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  have hpow : (2 : ℝ) ^ k ≤ 4 :=
    (pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num)
  calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i a x‖ *
        ‖iteratedFDeriv ℝ (k - i) f x‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (B * C) := Finset.sum_le_sum hterm
    _ = 2 ^ k * (B * C) := by rw [← Finset.sum_mul, hchoose]
    _ ≤ 4 * (B * C) := mul_le_mul_of_nonneg_right hpow (mul_nonneg ha.nonneg hf.nonneg)
    _ = 4 * B * C := by ring

/-- A linear contraction has a unit jet bound on the closed unit ball. -/
theorem of_opNorm_le_one (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    HasJetBound L x 1 := by
  refine ⟨L.contDiff.contDiffAt, fun k hk => ?_⟩
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm x).trans ((mul_le_mul hL hx (norm_nonneg _) zero_le_one).trans (by norm_num))
  · rw [norm_iteratedFDeriv_one, L.fderiv]
    exact hL
  · have hfd : (fun y : E => fderiv ℝ (⇑L) y) = fun _ : E => L := funext fun y => L.fderiv
    have hzero : iteratedFDeriv ℝ 2 (⇑L) x = 0 := by
      rw [iteratedFDeriv_succ_eq_comp_right (n := 1), hfd]
      have hc := iteratedFDeriv_succ_const (𝕜 := ℝ) (E := E) 0 L
      rw [hc]
      simp only [Function.comp_apply, Pi.zero_apply, LinearIsometryEquiv.map_zero]
    rw [hzero, norm_zero]
    exact zero_le_one

/-- A constant function has a jet bound equal to the norm of its value. -/
theorem const (c : F) (x : E) : HasJetBound (fun _ => c) x ‖c‖ := by
  refine ⟨contDiffAt_const, fun k _ => ?_⟩
  rcases eq_or_ne k 0 with rfl | hk
  · exact (norm_iteratedFDeriv_zero ..).le
  · rw [iteratedFDeriv_const_of_ne hk, Pi.zero_apply, norm_zero]; exact norm_nonneg _

/-- A second-order composition estimate with a single bound for each jet. -/
theorem comp {g : F → G} (hg : HasJetBound g (f x) B) (hf : HasJetBound f x C)
    (hC : 1 ≤ C) : HasJetBound (g ∘ f) x (2 * B * C ^ 2) := by
  refine ⟨hg.smooth.comp x hf.smooth, fun k hk => ?_⟩
  have hk' : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  have hfac : (k.factorial : ℝ) ≤ 2 := by
    exact_mod_cast (Nat.factorial_le hk : k.factorial ≤ 2)
  refine (norm_iteratedFDeriv_comp_le_at (hg.smooth.of_le hk') (hf.smooth.of_le hk')
    (fun j hj => hg.bound j (hj.trans hk))
    (fun j hj hjk => (hf.bound j (hjk.trans hk)).trans (le_self_pow₀ hC (by omega)))).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right hfac hg.nonneg) (pow_le_pow_right₀ hC hk)
    (pow_nonneg hf.nonneg _) (mul_nonneg two_pos.le hg.nonneg)

end HasJetBound

end Percolation.Expansion

namespace Percolation.Expansion.HasJetBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {x : E} {B : ℝ}

/-- An inverse at a point where the function takes the value one. -/
theorem inv_of_eq_one (hf : HasJetBound f x 1) (hv : f x = 1) :
    HasJetBound (fun y => (f y)⁻¹) x 3 := by
  have hpos : 0 < f x := hv.symm ▸ one_pos
  obtain ⟨h₁, h₂⟩ := norm_iteratedFDeriv_inv_comp_le hf.smooth hpos
  refine ⟨hf.smooth.inv hpos.ne', fun k hk => ?_⟩
  interval_cases k
  · rw [norm_iteratedFDeriv_zero, hv, inv_one, norm_one]; norm_num
  · rw [norm_iteratedFDeriv_one]
    simp only [hv, inv_one, one_pow, one_mul] at h₁
    exact h₁.trans (hf.norm_fderiv_le.trans (by norm_num))
  · simp only [hv, inv_one, one_pow, one_mul, mul_one] at h₂
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hf.norm_fderiv_le 2
    exact h₂.trans (by linarith only [hsq, hf.bound 2 le_rfl])

/-- Logarithms of positive functions with a lower bound on their value. -/
theorem log (hf : HasJetBound f x B) (hB : 1 ≤ B) (hv : 0 < f x) (hl : (f x)⁻¹ ≤ B) :
    HasJetBound (fun y => Real.log (f y)) x (2 * B ^ 4) := by
  have hpos := hf.nonneg
  have h₄ := le_self_pow₀ hB (by decide : 4 ≠ 0)
  have h₂ : B * B ≤ B ^ 4 := by rw [← sq]; exact pow_le_pow_right₀ hB (by decide)
  obtain ⟨hd, hh⟩ := norm_iteratedFDeriv_log_comp_le hf.smooth hv
  refine ⟨hf.smooth.log hv.ne', fun k hk => ?_⟩
  interval_cases k
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have hupper : f x ≤ B := by simpa only [Real.norm_of_nonneg hv.le] using hf.norm_le
    have hlow := Real.log_le_sub_one_of_pos (inv_pos.mpr hv)
    rw [Real.log_inv] at hlow
    exact abs_le'.mpr ⟨by linarith only [h₄, hupper, hpos, Real.log_le_sub_one_of_pos hv],
      by linarith only [h₄, hlow, hl, hpos]⟩
  · rw [norm_iteratedFDeriv_one]
    refine hd.trans ((mul_le_mul hl hf.norm_fderiv_le (norm_nonneg _) hpos).trans ?_)
    linarith only [h₂, sq_nonneg B]
  · refine hh.trans ?_
    rw [two_mul]
    refine add_le_add ((mul_le_mul hl (hf.bound 2 le_rfl) (norm_nonneg _) hpos).trans h₂) ?_
    rw [show B ^ 4 = B ^ 2 * B ^ 2 by ring]
    exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hv.le) hl 2)
      (pow_le_pow_left₀ (norm_nonneg _) hf.norm_fderiv_le 2) (sq_nonneg _) (sq_nonneg _)

/-- Negation preserves the bound on the jet. -/
theorem neg (hf : HasJetBound f x B) : HasJetBound (fun y => -f y) x B := by
  refine ⟨hf.smooth.neg, fun k hk => ?_⟩
  change ‖iteratedFDeriv ℝ k (-f) x‖ ≤ B
  rw [iteratedFDeriv_neg_apply, norm_neg]
  exact hf.bound k hk

/-- At a nonzero value the absolute value locally agrees with one of the two signs. -/
theorem abs (hf : HasJetBound f x B) (hv : f x ≠ 0) : HasJetBound (fun y => |f y|) x B := by
  rcases hv.lt_or_gt with h | h
  · exact hf.neg.congr ((hf.smooth.continuousAt.eventually (gt_mem_nhds h)).mono
      fun _ h' => abs_of_neg h')
  · exact hf.congr ((hf.smooth.continuousAt.eventually (lt_mem_nhds h)).mono
      fun _ h' => abs_of_pos h')

end Percolation.Expansion.HasJetBound
