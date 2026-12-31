/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.StepProfile.Basic

/-!
# Controlling a profile by its primitive

Upper and lower moving averages control the integral distance between two ordered
primitives’ derivatives, including the two boundary strips.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped Topology

namespace Percolation

/-- Private: an integrable `f` on `[0, 1]` is integrable on every subinterval `[c, d] ⊆ [0, 1]`. -/
private theorem intervalIntegrable_of_sub_Icc {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) : IntervalIntegrable f volume c d :=
  hf.mono_set (by
    rw [Set.uIcc_of_le hcd, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc hc hd)

/-- Private: for `f` with values in `[0, 1]` on `[0, 1]`, the shifted integral difference
`∫₀^{1-b} (f (t + b) - f t) dt` is at most `b`. -/
private theorem integral_shift_sub_le_of_Icc {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (h01 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t ∧ f t ≤ 1) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    (∫ t in (0 : ℝ)..(1 - b), f (t + b)) - ∫ t in (0 : ℝ)..(1 - b), f t ≤ b := by
  have hI0b : IntervalIntegrable f volume 0 b :=
    intervalIntegrable_of_sub_Icc hf le_rfl hb0.le hb1.le
  have hIb1 : IntervalIntegrable f volume b 1 :=
    intervalIntegrable_of_sub_Icc hf hb0.le hb1.le le_rfl
  have hI0 : IntervalIntegrable f volume 0 (1 - b) :=
    intervalIntegrable_of_sub_Icc hf le_rfl (by linarith) (by linarith)
  have hI1b : IntervalIntegrable f volume (1 - b) 1 :=
    intervalIntegrable_of_sub_Icc hf (by linarith) (by linarith) le_rfl
  have e1 : (∫ t in (0 : ℝ)..(1 - b), f (t + b)) = ∫ t in b..1, f t := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel]
  have e2 := intervalIntegral.integral_add_adjacent_intervals hI0b hIb1
  have e3 := intervalIntegral.integral_add_adjacent_intervals hI0 hI1b
  have h4 : ∫ t in (1 - b)..1, f t ≤ ∫ t in (1 - b)..1, (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by linarith) hI1b intervalIntegrable_const
      (fun t ht => (h01 t ⟨by linarith [ht.1], ht.2⟩).2)
  have h5 : 0 ≤ ∫ t in (0 : ℝ)..b, f t :=
    intervalIntegral.integral_nonneg hb0.le (fun t ht => (h01 t ⟨ht.1, by linarith [ht.2]⟩).1)
  have h6 : ∫ t in (1 - b)..1, (1 : ℝ) = b := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_sub_cancel]
  rw [e1]
  linarith

/-- Private: for a nonnegative integrable `f` on `[0, 1]`, the two shifted integrals over
`[0, 1 - b]` sum to at most twice the integral over `[0, 1]`. -/
private theorem integral_shift_add_le_of_nonneg {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    (∫ t in (0 : ℝ)..(1 - b), f (t + b)) + (∫ t in (0 : ℝ)..(1 - b), f t) ≤
      2 * ∫ t in (0 : ℝ)..1, f t := by
  have hI0b : IntervalIntegrable f volume 0 b :=
    intervalIntegrable_of_sub_Icc hf le_rfl hb0.le hb1.le
  have hIb1 : IntervalIntegrable f volume b 1 :=
    intervalIntegrable_of_sub_Icc hf hb0.le hb1.le le_rfl
  have hI0 : IntervalIntegrable f volume 0 (1 - b) :=
    intervalIntegrable_of_sub_Icc hf le_rfl (by linarith) (by linarith)
  have hI1b : IntervalIntegrable f volume (1 - b) 1 :=
    intervalIntegrable_of_sub_Icc hf (by linarith) (by linarith) le_rfl
  have e1 : (∫ t in (0 : ℝ)..(1 - b), f (t + b)) = ∫ t in b..1, f t := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel]
  have e2 := intervalIntegral.integral_add_adjacent_intervals hI0b hIb1
  have e3 := intervalIntegral.integral_add_adjacent_intervals hI0 hI1b
  have h4 : 0 ≤ ∫ t in (0 : ℝ)..b, f t :=
    intervalIntegral.integral_nonneg hb0.le (fun t ht => h0 t ⟨ht.1, by linarith [ht.2]⟩)
  have h5 : 0 ≤ ∫ t in (1 - b)..1, f t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t ht => h0 t ⟨by linarith [ht.1], ht.2⟩)
  rw [e1]
  linarith

/-- Private: the forward average `(G (t + b) - G t) / b` of a monotone integrable `f` on `[0, 1]`
with primitive `G` lies between `f t` and `f (t + b)`. -/
private theorem le_avg_of_monotoneOn {f G : ℝ → ℝ} (hG : ∀ s, G s = ∫ u in (0 : ℝ)..s, f u)
    (hf : MonotoneOn f (Icc 0 1)) (hfI : IntervalIntegrable f volume 0 1)
    {t b : ℝ} (hb0 : 0 < b) (ht : 0 ≤ t) (htb : t + b ≤ 1) :
    f t ≤ (G (t + b) - G t) / b ∧ (G (t + b) - G t) / b ≤ f (t + b) := by
  have hI0tb : IntervalIntegrable f volume 0 (t + b) :=
    intervalIntegrable_of_sub_Icc hfI le_rfl (by linarith) htb
  have hI0t : IntervalIntegrable f volume 0 t :=
    intervalIntegrable_of_sub_Icc hfI le_rfl ht (by linarith)
  have hItb : IntervalIntegrable f volume t (t + b) :=
    intervalIntegrable_of_sub_Icc hfI ht (by linarith) htb
  have hsplit : G (t + b) - G t = ∫ u in t..(t + b), f u := by
    rw [hG, hG]
    exact intervalIntegral.integral_interval_sub_left hI0tb hI0t
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht, by linarith⟩
  have htb1 : t + b ∈ Icc (0 : ℝ) 1 := ⟨by linarith, htb⟩
  have hlo : ∫ u in t..(t + b), f t ≤ ∫ u in t..(t + b), f u :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hItb
      (fun u hu => hf ht1 ⟨by linarith [hu.1], by linarith [hu.2]⟩ hu.1)
  have hhi : ∫ u in t..(t + b), f u ≤ ∫ u in t..(t + b), f (t + b) :=
    intervalIntegral.integral_mono_on (by linarith) hItb intervalIntegrable_const
      (fun u hu => hf ⟨by linarith [hu.1], by linarith [hu.2]⟩ htb1 hu.2)
  have hc1 : ∫ u in t..(t + b), f t = b * f t := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hc2 : ∫ u in t..(t + b), f (t + b) = b * f (t + b) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hsplit]
  constructor
  · rw [le_div_iff₀ hb0]; linarith
  · rw [div_le_iff₀ hb0]; linarith

/-- **Forward-average `L¹` bound from primitive closeness**: for two monotone step profiles `x, X`
on `[0, 1]` whose primitives satisfy `F(t) = ∫₀ᵗ x ≤ P(t) = ∫₀ᵗ X`, and any `b ∈ (0, 1)`,
`∫₀¹ |x - X| ≤ 3 b + (2 / b) ∫₀¹ (P - F)`. -/
theorem integral_abs_sub_le_of_primitive_sub {x X : ℝ → ℝ} (hx : IsStepProfile x)
    (hX : IsStepProfile X)
    (hFP : ∀ t ∈ Icc (0 : ℝ) 1, (∫ u in (0 : ℝ)..t, x u) ≤ ∫ u in (0 : ℝ)..t, X u)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ∫ t in (0 : ℝ)..1, |x t - X t| ≤
      3 * b + 2 * (∫ t in (0 : ℝ)..1, ((∫ u in (0 : ℝ)..t, X u) - ∫ u in (0 : ℝ)..t, x u)) / b := by
  have hxmono : MonotoneOn x (Icc 0 1) := hx.1
  have hXmono : MonotoneOn X (Icc 0 1) := hX.1
  have hxbd : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x t ∧ x t ≤ 1 := fun t ht => hx.2.1 t ht
  have hXbd : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ X t ∧ X t ≤ 1 := fun t ht => hX.2.1 t ht
  have hxU : MonotoneOn x (uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact hxmono
  have hXU : MonotoneOn X (uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact hXmono
  have hx01 : IntervalIntegrable x volume 0 1 := hxU.intervalIntegrable
  have hX01 : IntervalIntegrable X volume 0 1 := hXU.intervalIntegrable
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ t, F t = ∫ u in (0 : ℝ)..t, x u :=
    ⟨fun t => ∫ u in (0 : ℝ)..t, x u, fun t => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, ∀ t, P t = ∫ u in (0 : ℝ)..t, X u :=
    ⟨fun t => ∫ u in (0 : ℝ)..t, X u, fun t => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, ∀ t, D t = P t - F t :=
    ⟨fun t => P t - F t, fun t => rfl⟩
  have hDnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ D t := by
    intro t ht
    rw [hD, hP, hF]
    exact sub_nonneg.mpr (hFP t ht)
  have hFc : ContinuousOn F (uIcc (0 : ℝ) 1) := by
    rw [show F = fun t => ∫ u in (0 : ℝ)..t, x u from funext hF]
    exact intervalIntegral.continuousOn_primitive_interval' hx01 left_mem_uIcc
  have hPc : ContinuousOn P (uIcc (0 : ℝ) 1) := by
    rw [show P = fun t => ∫ u in (0 : ℝ)..t, X u from funext hP]
    exact intervalIntegral.continuousOn_primitive_interval' hX01 left_mem_uIcc
  have hD01 : IntervalIntegrable D volume 0 1 := by
    rw [show D = fun t => P t - F t from funext hD]
    exact (hPc.sub hFc).intervalIntegrable
  have hx0 : IntervalIntegrable x volume 0 (1 - b) :=
    intervalIntegrable_of_sub_Icc hx01 le_rfl (by linarith) (by linarith)
  have hX0 : IntervalIntegrable X volume 0 (1 - b) :=
    intervalIntegrable_of_sub_Icc hX01 le_rfl (by linarith) (by linarith)
  have hD0 : IntervalIntegrable D volume 0 (1 - b) :=
    intervalIntegrable_of_sub_Icc hD01 le_rfl (by linarith) (by linarith)
  have hxs : IntervalIntegrable (fun t => x (t + b)) volume 0 (1 - b) := by
    have h := (intervalIntegrable_of_sub_Icc hx01 hb0.le hb1.le le_rfl).comp_add_right b
    rw [sub_self] at h
    exact h
  have hXs : IntervalIntegrable (fun t => X (t + b)) volume 0 (1 - b) := by
    have h := (intervalIntegrable_of_sub_Icc hX01 hb0.le hb1.le le_rfl).comp_add_right b
    rw [sub_self] at h
    exact h
  have hDs : IntervalIntegrable (fun t => D (t + b)) volume 0 (1 - b) := by
    have h := (intervalIntegrable_of_sub_Icc hD01 hb0.le hb1.le le_rfl).comp_add_right b
    rw [sub_self] at h
    exact h
  have hAbs01 : IntervalIntegrable (fun t => |x t - X t|) volume 0 1 :=
    (hx01.sub hX01).abs
  have hAbs0 : IntervalIntegrable (fun t => |x t - X t|) volume 0 (1 - b) :=
    intervalIntegrable_of_sub_Icc hAbs01 le_rfl (by linarith) (by linarith)
  have hAbs1 : IntervalIntegrable (fun t => |x t - X t|) volume (1 - b) 1 :=
    intervalIntegrable_of_sub_Icc hAbs01 (by linarith) (by linarith) le_rfl
  have hg1 : IntervalIntegrable (fun t => x (t + b) - x t) volume 0 (1 - b) :=
    hxs.sub hx0
  have hg2 : IntervalIntegrable (fun t => X (t + b) - X t) volume 0 (1 - b) :=
    hXs.sub hX0
  have hg3 : IntervalIntegrable (fun t => (D t + D (t + b)) / b) volume 0 (1 - b) :=
    (hD0.add hDs).div_const b
  have hgsum : IntervalIntegrable (fun t => (x (t + b) - x t) + (X (t + b) - X t))
      volume 0 (1 - b) :=
    hg1.add hg2
  have hgint : IntervalIntegrable
      (fun t => (x (t + b) - x t) + (X (t + b) - X t) + (D t + D (t + b)) / b)
      volume 0 (1 - b) :=
    hgsum.add hg3
  have hpt : ∀ t ∈ Icc (0 : ℝ) (1 - b), |x t - X t| ≤
      (x (t + b) - x t) + (X (t + b) - X t) + (D t + D (t + b)) / b := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have htb : t + b ≤ 1 := by linarith [ht.2]
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, by linarith [ht.2]⟩
    have htb1 : t + b ∈ Icc (0 : ℝ) 1 := ⟨by linarith, htb⟩
    obtain ⟨hxA, hxB⟩ := le_avg_of_monotoneOn hF hxmono hx01 hb0 ht0 htb
    obtain ⟨hXA, hXB⟩ := le_avg_of_monotoneOn hP hXmono hX01 hb0 ht0 htb
    have hXmon : X t ≤ X (t + b) := hXmono ht1 htb1 (by linarith)
    have hDt : 0 ≤ D t := hDnn t ht1
    have hDtb : 0 ≤ D (t + b) := hDnn (t + b) htb1
    have hdiff1 : (F (t + b) - F t) / b - (P (t + b) - P t) / b
        = (D t - D (t + b)) / b := by
      rw [hD t, hD (t + b)]; ring
    have hdiff2 : (P (t + b) - P t) / b - (F (t + b) - F t) / b
        = (D (t + b) - D t) / b := by
      rw [hD t, hD (t + b)]; ring
    have h1 : (F (t + b) - F t) / b - (P (t + b) - P t) / b ≤ (D t + D (t + b)) / b := by
      rw [hdiff1]; exact div_le_div_of_nonneg_right (by linarith) hb0.le
    have h2 : (P (t + b) - P t) / b - (F (t + b) - F t) / b ≤ (D t + D (t + b)) / b := by
      rw [hdiff2]; exact div_le_div_of_nonneg_right (by linarith) hb0.le
    have key1 : x t - X t ≤ (x (t + b) - x t) + (X (t + b) - X t) + (D t + D (t + b)) / b := by
      linarith
    have key2 : X t - x t ≤ (x (t + b) - x t) + (X (t + b) - X t) + (D t + D (t + b)) / b := by
      linarith
    exact abs_le.mpr ⟨by linarith, key1⟩
  have hI3 : ∫ t in (0 : ℝ)..(1 - b), |x t - X t| ≤
      ∫ t in (0 : ℝ)..(1 - b), ((x (t + b) - x t) + (X (t + b) - X t) + (D t + D (t + b)) / b) :=
    intervalIntegral.integral_mono_on (by linarith) hAbs0 hgint (fun t ht => hpt t ht)
  have hsplit_g : ∫ t in (0 : ℝ)..(1 - b),
        ((x (t + b) - x t) + (X (t + b) - X t) + (D t + D (t + b)) / b)
      = (∫ t in (0 : ℝ)..(1 - b), (x (t + b) - x t))
        + (∫ t in (0 : ℝ)..(1 - b), (X (t + b) - X t))
        + ∫ t in (0 : ℝ)..(1 - b), (D t + D (t + b)) / b := by
    rw [intervalIntegral.integral_add hgsum hg3, intervalIntegral.integral_add hg1 hg2]
  have hJ1 : ∫ t in (0 : ℝ)..(1 - b), (x (t + b) - x t) ≤ b := by
    rw [intervalIntegral.integral_sub hxs hx0]
    exact integral_shift_sub_le_of_Icc hx01 hxbd hb0 hb1
  have hJ2 : ∫ t in (0 : ℝ)..(1 - b), (X (t + b) - X t) ≤ b := by
    rw [intervalIntegral.integral_sub hXs hX0]
    exact integral_shift_sub_le_of_Icc hX01 hXbd hb0 hb1
  have hJ3 : ∫ t in (0 : ℝ)..(1 - b), (D t + D (t + b)) / b
      ≤ (2 * ∫ t in (0 : ℝ)..1, D t) / b := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add hD0 hDs]
    exact div_le_div_of_nonneg_right
      (by linarith [integral_shift_add_le_of_nonneg hD01 hDnn hb0 hb1]) hb0.le
  have hI_last : ∫ t in (1 - b)..1, |x t - X t| ≤ b := by
    have hle : ∀ t ∈ Icc (1 - b) 1, |x t - X t| ≤ 1 := by
      intro t ht
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
      have h1 := hxbd t ht01
      have h2 := hXbd t ht01
      exact abs_le.mpr ⟨by linarith [h1.1, h1.2, h2.1, h2.2],
        by linarith [h1.1, h1.2, h2.1, h2.2]⟩
    have h : ∫ t in (1 - b)..1, |x t - X t| ≤ ∫ t in (1 - b)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) hAbs1 intervalIntegrable_const hle
    have h6 : ∫ t in (1 - b)..1, (1 : ℝ) = b := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_sub_cancel]
    linarith
  have hI01 : ∫ t in (0 : ℝ)..1, |x t - X t| =
      (∫ t in (0 : ℝ)..(1 - b), |x t - X t|) + ∫ t in (1 - b)..1, |x t - X t| :=
    (intervalIntegral.integral_add_adjacent_intervals hAbs0 hAbs1).symm
  have hgoal : (∫ t in (0 : ℝ)..1, ((∫ u in (0 : ℝ)..t, X u) - ∫ u in (0 : ℝ)..t, x u))
      = ∫ t in (0 : ℝ)..1, D t := by
    simp only [hD, hP, hF]
  rw [hgoal, hI01]
  linarith [hI3, hsplit_g, hJ1, hJ2, hJ3, hI_last]

end Percolation
