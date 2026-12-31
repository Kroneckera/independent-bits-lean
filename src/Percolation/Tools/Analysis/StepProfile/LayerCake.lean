/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.StepProfile.Basic

/-!
# Distance between profiles and distance between their laws

For nondecreasing profiles the sublevel sets are nested. Layer cake therefore identifies
the integral of the absolute error with that of the absolute CDF error.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped Topology

namespace Percolation

/-- Values of the midpoint profile lie in `[0, 1]`. -/
theorem midpointProfile_mem {k : ℕ} (hk : 0 < k) (t : ℝ) :
    0 ≤ midpointProfile k t ∧ midpointProfile k t ≤ 1 := by
  have hkR : (0:ℝ) < k := Nat.cast_pos.2 hk
  unfold midpointProfile
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · have hpos : 0 ≤ (k:ℝ) * t := mul_nonneg hkR.le (not_lt.1 h1)
    have hlt : (k:ℝ) * t < k := mul_lt_of_lt_one_right hkR (not_le.1 h2)
    have hfl : ⌊(k:ℝ) * t⌋₊ < k := (Nat.floor_lt hpos).2 hlt
    have hfl' : (⌊(k:ℝ) * t⌋₊ : ℝ) + 1 ≤ k := by exact_mod_cast hfl
    exact ⟨by positivity, (div_le_one hkR).2 (by linarith)⟩

/-- Below zero the midpoint profile is zero. -/
theorem midpointProfile_neg {k : ℕ} {t : ℝ} (ht : t < 0) : midpointProfile k t = 0 := by
  unfold midpointProfile
  simp [ht]

/-- At or above one the midpoint profile is one. -/
theorem midpointProfile_one {k : ℕ} {t : ℝ} (ht : 1 ≤ t) : midpointProfile k t = 1 := by
  unfold midpointProfile
  simp [not_lt.2 (zero_le_one.trans ht), ht]

/-- Formula for the midpoint profile on the half-open unit interval. -/
theorem midpointProfile_mid {k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    midpointProfile k t = ((⌊(k:ℝ) * t⌋₊ : ℝ) + 1 / 2) / k := by
  unfold midpointProfile
  simp [not_lt.2 ht0, not_le.2 ht1]

/-- The midpoint profile is monotone on `ℝ`. -/
theorem midpointProfile_monotone {k : ℕ} (hk : 0 < k) :
    Monotone (midpointProfile k) := by
  intro a b hab
  have hkR : (0:ℝ) < k := Nat.cast_pos.2 hk
  rcases lt_or_ge a 0 with ha0 | ha0
  · rw [midpointProfile_neg ha0]
    exact (midpointProfile_mem hk b).1
  rcases le_or_gt 1 a with ha1 | ha1
  · rw [midpointProfile_one ha1, midpointProfile_one (le_trans ha1 hab)]
  rcases le_or_gt 1 b with hb1 | hb1
  · rw [midpointProfile_one hb1]
    exact (midpointProfile_mem hk a).2
  rw [midpointProfile_mid ha0 ha1, midpointProfile_mid (le_trans ha0 hab) hb1]
  apply div_le_div_of_nonneg_right _ hkR.le
  have hf : ⌊(k:ℝ) * a⌋₊ ≤ ⌊(k:ℝ) * b⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hab hkR.le)
  have hf' : (⌊(k:ℝ) * a⌋₊ : ℝ) ≤ ⌊(k:ℝ) * b⌋₊ := by exact_mod_cast hf
  linarith

/-- On the knot piece `(i/k, (i+1)/k)` the midpoint profile is the constant `(i + 1/2)/k`. -/
theorem midpointProfile_piece {k : ℕ} (hk : 0 < k) {i : ℕ} (hi : i < k) {t : ℝ}
    (ht : t ∈ Ioo ((i : ℝ) / k) (((i : ℝ) + 1) / k)) :
    midpointProfile k t = ((i : ℝ) + 1 / 2) / k := by
  have hkR : (0:ℝ) < k := Nat.cast_pos.2 hk
  have hi0 : (0:ℝ) ≤ (i:ℝ) / k := by positivity
  have hi1 : ((i:ℝ) + 1) / k ≤ 1 := (div_le_one hkR).2 (by exact_mod_cast hi)
  have ht0 : 0 ≤ t := le_trans hi0 ht.1.le
  have ht1 : t < 1 := lt_of_lt_of_le ht.2 hi1
  have hlo : (i:ℝ) < (k:ℝ) * t := by
    have := (div_lt_iff₀ hkR).1 ht.1
    linarith [mul_comm t (k:ℝ)]
  have hhi : (k:ℝ) * t < (i:ℝ) + 1 := by
    have := (lt_div_iff₀ hkR).1 ht.2
    linarith [mul_comm t (k:ℝ)]
  have hfl : ⌊(k:ℝ) * t⌋₊ = i := (Nat.floor_eq_iff (mul_nonneg hkR.le ht0)).2 ⟨hlo.le, hhi⟩
  rw [midpointProfile_mid ht0 ht1, hfl]

/-- The discrete form of the midpoint distribution function. -/
theorem midpointCDF_eq_sum {k : ℕ} (hk : 0 < k) (s : ℝ) :
    midpointCDF k s
      = ∑ j ∈ Finset.range k, (if ((j:ℝ) + 1 / 2) / k ≤ s then (1:ℝ) / k else 0) := by
  have hkR : (0:ℝ) < k := Nat.cast_pos.2 hk
  unfold midpointCDF discreteCDF
  rw [Finset.sum_image]
  intro i _ j _ hij
  have h2 : ((i:ℝ) + 1 / 2) / k = ((j:ℝ) + 1 / 2) / k := hij
  rw [div_left_inj₀ hkR.ne'] at h2
  exact_mod_cast (by linarith : (i:ℝ) = j)

/-- The `t`-integral of the indicator of `{midpointProfile k ≤ s}` is `midpointCDF k s`. -/
private theorem integral_midpoint_indicator {k : ℕ} (hk : 0 < k) (s : ℝ) :
    ∫ t in (0:ℝ)..1, (if midpointProfile k t ≤ s then (1:ℝ) else 0) = midpointCDF k s := by
  have hkR : (0:ℝ) < k := Nat.cast_pos.2 hk
  have hanti : AntitoneOn (fun y : ℝ => if y ≤ s then (1:ℝ) else 0) (Icc 0 1) := by
    intro p _ q _ hpq
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (le_trans hpq h1) h2
    · exact zero_le_one
    · exact le_rfl
  have hint := integrable_comp_of_antitoneOn ((midpointProfile_monotone hk).monotoneOn _)
    (fun t _ => midpointProfile_mem hk t) hanti
  have hA1 : (fun j : ℕ => (j : ℝ) / k) k = 1 := by
    change (k : ℝ) / k = 1
    exact div_self hkR.ne'
  have hAI : ∀ j ≤ k, (fun j : ℕ => (j : ℝ) / k) j ∈ Icc (0 : ℝ) 1 := fun j hj =>
    ⟨by change (0 : ℝ) ≤ (j : ℝ) / k; positivity,
      by change (j : ℝ) / k ≤ 1; exact (div_le_one hkR).2 (by exact_mod_cast hj)⟩
  have hAlt : ∀ j < k, (fun j : ℕ => (j : ℝ) / k) j < (fun j : ℕ => (j : ℝ) / k) (j + 1) :=
    fun j hj => by
      change (j : ℝ) / k < ((j + 1 : ℕ) : ℝ) / k
      exact div_lt_div_of_pos_right (by push_cast; linarith [(Nat.cast_lt (α := ℝ)).2 hj]) hkR
  have hpc : ∀ j < k, ∀ u ∈ Ioo ((fun j : ℕ => (j:ℝ) / k) j) ((fun j : ℕ => (j:ℝ) / k) (j + 1)),
      midpointProfile k u = (fun j : ℕ => ((j:ℝ) + 1 / 2) / k) j := fun j hj u hu => by
    have hu' : u ∈ Ioo ((j:ℝ) / k) (((j:ℝ) + 1) / k) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hu
    exact midpointProfile_piece hk hj hu'
  have h := integral_Ico_pieces (x := midpointProfile k) (A := fun j : ℕ => (j:ℝ) / k)
    (V := fun j : ℕ => ((j:ℝ) + 1 / 2) / k) (m := k)
    (g := fun y => if y ≤ s then (1:ℝ) else 0) (i := 0) (Nat.zero_le k) hA1 hAI hAlt hpc hint
  have e0 : (fun j : ℕ => (j:ℝ) / k) 0 = 0 := by simp
  simp only [e0] at h
  rw [midpointCDF_eq_sum hk s]
  rw [h, Finset.range_eq_Ico]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : ((j + 1 : ℕ):ℝ) / k - (j:ℝ) / k = 1 / k := by push_cast; ring
  rw [hd]
  split_ifs <;> ring

/-- Layer cake for an ordered pair: `∫_{[0,1]} |𝟙[p ≤ s] - 𝟙[q ≤ s]| ds = q - p` for `p ≤ q`. -/
private theorem layer_cake_le {p q : ℝ} (hp0 : 0 ≤ p) (hq1 : q ≤ 1) (hpq : p ≤ q) :
    ∫ s in Icc (0:ℝ) 1, |(if p ≤ s then (1:ℝ) else 0) - (if q ≤ s then (1:ℝ) else 0)|
      = q - p := by
  have hpt : ∀ s : ℝ, |(if p ≤ s then (1:ℝ) else 0) - (if q ≤ s then (1:ℝ) else 0)|
      = (Ico p q).indicator (fun _ => (1:ℝ)) s := by
    intro s
    by_cases h1 : p ≤ s
    · by_cases h2 : q ≤ s
      · simp [h1, h2, Set.mem_Ico, not_lt.2 h2]
      · simp [h1, h2, Set.mem_Ico, not_le.1 h2]
    · have h2 : ¬ q ≤ s := fun h => h1 (le_trans hpq h)
      simp [h1, h2, Set.mem_Ico]
  have hsub : Ico p q ⊆ Icc (0:ℝ) 1 := fun s hs => ⟨le_trans hp0 hs.1, le_trans hs.2.le hq1⟩
  rw [setIntegral_congr_fun measurableSet_Icc (fun s _ => hpt s),
    setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.2 hsub]
  simp [Real.volume_real_Ico_of_le hpq]

/-- Layer cake: `∫_{[0,1]} |𝟙[p ≤ s] - 𝟙[q ≤ s]| ds = |p - q|` for `p, q ∈ [0, 1]`. -/
private theorem layer_cake {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫ s in Icc (0:ℝ) 1, |(if p ≤ s then (1:ℝ) else 0) - (if q ≤ s then (1:ℝ) else 0)|
      = |p - q| := by
  rcases le_total p q with hpq | hqp
  · rw [layer_cake_le hp0 hq1 hpq, abs_of_nonpos (show p - q ≤ 0 by linarith)]
    ring
  · calc ∫ s in Icc (0:ℝ) 1, |(if p ≤ s then (1:ℝ) else 0) - (if q ≤ s then (1:ℝ) else 0)|
        = ∫ s in Icc (0:ℝ) 1, |(if q ≤ s then (1:ℝ) else 0) - (if p ≤ s then (1:ℝ) else 0)| :=
          setIntegral_congr_fun measurableSet_Icc (fun s _ => abs_sub_comm _ _)
      _ = p - q := layer_cake_le hq0 hp1 hqp
      _ = |p - q| := by rw [abs_of_nonneg (show 0 ≤ p - q by linarith)]

/-- Two monotone predicates `p ≤ s` and `q ≤ s` on `ℝ` cannot give opposite signs. -/
private theorem sublevel_order {p q : ℝ → ℝ} (hp : Monotone p) (hq : Monotone q) {s t1 t2 : ℝ}
    (h1 : s < p t1 ∧ q t1 ≤ s) (h2 : p t2 ≤ s ∧ s < q t2) : False := by
  rcases le_total t1 t2 with h | h
  · have := hp h
    linarith [h1.1, h2.1]
  · have := hq h
    linarith [h1.2, h2.2]

/-- The difference of two monotone indicators `𝟙[p t ≤ s] - 𝟙[q t ≤ s]` has constant sign. -/
private theorem sign_dichotomy {p q : ℝ → ℝ} (hp : Monotone p) (hq : Monotone q) (s : ℝ) :
    (∀ t, 0 ≤ (if p t ≤ s then (1:ℝ) else 0) - (if q t ≤ s then (1:ℝ) else 0)) ∨
      (∀ t, (if p t ≤ s then (1:ℝ) else 0) - (if q t ≤ s then (1:ℝ) else 0) ≤ 0) := by
  by_contra hcon
  obtain ⟨hA, hB⟩ := not_or.1 hcon
  obtain ⟨t1, ht1⟩ := not_forall.1 hA
  obtain ⟨t2, ht2⟩ := not_forall.1 hB
  have ht1' := not_le.1 ht1
  have ht2' := not_le.1 ht2
  have key1 : s < p t1 ∧ q t1 ≤ s := by
    rcases le_or_gt (p t1) s with h1 | h1 <;> rcases le_or_gt (q t1) s with h2 | h2
    · norm_num [h1, h2] at ht1'
    · norm_num [h1, not_le.2 h2] at ht1'
    · exact ⟨h1, h2⟩
    · norm_num [not_le.2 h1, not_le.2 h2] at ht1'
  have key2 : p t2 ≤ s ∧ s < q t2 := by
    rcases le_or_gt (p t2) s with h1 | h1 <;> rcases le_or_gt (q t2) s with h2 | h2
    · norm_num [h1, h2] at ht2'
    · exact ⟨h1, h2⟩
    · norm_num [not_le.2 h1, h2] at ht2'
    · norm_num [not_le.2 h1, not_le.2 h2] at ht2'
  exact sublevel_order hp hq key1 key2

/-- The absolute value of the integral of a sign-definite function is the integral of the
absolute value. -/
private theorem abs_setIntegral_of_sign {f : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hf : (∀ t, 0 ≤ f t) ∨ (∀ t, f t ≤ 0)) :
    ∫ t in S, |f t| = |∫ t in S, f t| := by
  rcases hf with h | h
  · have e : ∀ t, |f t| = f t := fun t => abs_of_nonneg (h t)
    simp only [e]
    exact (abs_of_nonneg (setIntegral_nonneg hS fun t _ => h t)).symm
  · have e : ∀ t, |f t| = -f t := fun t => abs_of_nonpos (h t)
    simp only [e]
    rw [integral_neg, abs_of_nonpos (setIntegral_nonpos hS fun t _ => h t)]

/-- A `0/1` indicator of `{p ≤ s}` for monotone `p` is integrable on `[0,1]`. -/
private theorem integrable_ite_le {p : ℝ → ℝ} (hp : Monotone p) (s : ℝ) :
    Integrable (fun t => if p t ≤ s then (1:ℝ) else 0) (volume.restrict (Icc (0:ℝ) 1)) := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun t => ?_)
  · exact (Measurable.ite (measurableSet_le hp.measurable measurable_const) measurable_const
      measurable_const).aestronglyMeasurable
  · split_ifs <;> simp

/-- For any step profile `x` and `k ≥ 1`, the `L¹` distance to `midpointProfile k` equals the `L¹`
distance between their distribution functions. -/
theorem IsStepProfile.integral_abs_sub_midpoint_eq_cdf {x : ℝ → ℝ} (hx : IsStepProfile x)
    {k : ℕ} (hk : 0 < k) :
    ∫ t in (0 : ℝ)..1, |x t - midpointProfile k t| =
      ∫ u in (0 : ℝ)..1, |stepCDF x u - midpointCDF k u| := by
  obtain ⟨hmono, hrange, -⟩ := hx
  obtain ⟨xt, hxt_def⟩ : ∃ f : ℝ → ℝ, ∀ t, f t = x (max 0 (min 1 t)) := ⟨_, fun t => rfl⟩
  have hxt_mono : Monotone xt := by
    intro p q hpq
    rw [hxt_def, hxt_def]
    exact hmono ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      (max_le_max le_rfl (min_le_min le_rfl hpq))
  have hxt_mem : ∀ t, xt t ∈ Icc (0:ℝ) 1 := fun t => by
    rw [hxt_def]
    exact hrange _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hxt_eq : ∀ t ∈ Icc (0:ℝ) 1, xt t = x t := fun t ht => by
    rw [hxt_def, min_eq_right ht.2, max_eq_right ht.1]
  have hy_mono : Monotone (midpointProfile k) := midpointProfile_monotone hk
  have hy_mem : ∀ t, 0 ≤ midpointProfile k t ∧ midpointProfile k t ≤ 1 :=
    midpointProfile_mem hk
  have hL : ∫ t in (0:ℝ)..1, |x t - midpointProfile k t|
      = ∫ t in Icc (0:ℝ) 1, |xt t - midpointProfile k t| := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by
      simp only [hxt_eq t (Ioc_subset_Icc_self ht)]
  have hR : ∫ u in (0:ℝ)..1, |stepCDF x u - midpointCDF k u|
      = ∫ u in Icc (0:ℝ) 1, |stepCDF x u - midpointCDF k u| := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ → ℝ, ∀ t s, H t s
      = |(if xt t ≤ s then (1:ℝ) else 0) - (if midpointProfile k t ≤ s then (1:ℝ) else 0)| :=
    ⟨_, fun t s => rfl⟩
  have hA : ∀ t, ∫ s in Icc (0:ℝ) 1, H t s = |xt t - midpointProfile k t| := fun t => by
    simp only [hH]
    exact layer_cake (hxt_mem t).1 (hxt_mem t).2 (hy_mem t).1 (hy_mem t).2
  have hHm : Measurable (Function.uncurry H) := by
    have e : Function.uncurry H = fun p : ℝ × ℝ =>
        |(if xt p.1 ≤ p.2 then (1:ℝ) else 0)
          - (if midpointProfile k p.1 ≤ p.2 then (1:ℝ) else 0)| := by
      funext ⟨a, b⟩
      simp only [Function.uncurry_apply_pair, hH]
    rw [e]
    have m1 : Measurable fun p : ℝ × ℝ => if xt p.1 ≤ p.2 then (1:ℝ) else 0 :=
      Measurable.ite (measurableSet_le (hxt_mono.measurable.comp measurable_fst) measurable_snd)
        measurable_const measurable_const
    have m2 : Measurable fun p : ℝ × ℝ => if midpointProfile k p.1 ≤ p.2 then (1:ℝ) else 0 :=
      Measurable.ite (measurableSet_le (hy_mono.measurable.comp measurable_fst) measurable_snd)
        measurable_const measurable_const
    exact continuous_abs.measurable.comp (m1.sub m2)
  have hInt : Integrable (Function.uncurry H)
      ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (Icc (0:ℝ) 1))) := by
    refine Integrable.of_bound hHm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => ?_)
    obtain ⟨a, b⟩ := p
    simp only [Function.uncurry_apply_pair, hH, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hS : ∀ s, ∫ t in Icc (0:ℝ) 1, H t s = |stepCDF x s - midpointCDF k s| := by
    intro s
    have h1 : ∫ t in Icc (0:ℝ) 1, (if xt t ≤ s then (1:ℝ) else 0) = stepCDF x s := by
      have h1' : ∫ t in Icc (0:ℝ) 1, (if xt t ≤ s then (1:ℝ) else 0)
          = ∫ t in (0:ℝ)..1, (if x t ≤ s then (1:ℝ) else 0) := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
        exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by
          simp only [hxt_eq t (Ioc_subset_Icc_self ht)]
      rw [h1', ← measureReal_eq_integral_step hmono s]
      rfl
    have h2 : ∫ t in Icc (0:ℝ) 1, (if midpointProfile k t ≤ s then (1:ℝ) else 0)
        = midpointCDF k s := by
      rw [← integral_midpoint_indicator hk s, intervalIntegral.integral_of_le zero_le_one,
        integral_Icc_eq_integral_Ioc]
    simp only [hH]
    rw [abs_setIntegral_of_sign measurableSet_Icc (sign_dichotomy hxt_mono hy_mono s),
      integral_sub (integrable_ite_le hxt_mono s) (integrable_ite_le hy_mono s), h1, h2]
  have hfub := integral_integral_swap hInt
  rw [hL, hR]
  calc ∫ t in Icc (0:ℝ) 1, |xt t - midpointProfile k t|
      = ∫ t in Icc (0:ℝ) 1, ∫ s in Icc (0:ℝ) 1, H t s :=
        setIntegral_congr_fun measurableSet_Icc fun t _ => (hA t).symm
    _ = ∫ s in Icc (0:ℝ) 1, ∫ t in Icc (0:ℝ) 1, H t s := hfub
    _ = ∫ s in Icc (0:ℝ) 1, |stepCDF x s - midpointCDF k s| :=
        setIntegral_congr_fun measurableSet_Icc fun s _ => hS s

end Percolation
