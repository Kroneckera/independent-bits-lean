/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.StepProfile.Basic

/-!
# Profiles from a weighted finite order

Use cumulative weights as knots, ignoring zero-length cells. The exact lift preserves mixed
moments, ordered increments and primitive contrasts.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped Topology

namespace Percolation

/-- Cumulative weight `∑_{z < k} w z` for discrete probability weights `w : Fin m → ℝ`. -/
def cumWeight {m : ℕ} (w : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ z : Fin m, if (z : ℕ) < k then w z else 0

/-- Step profile on `[0, 1]` built from probability weights `w : Fin m → ℝ` and values
`v : Fin m → ℝ` (nondecreasing on positive-weight indices): on the interval
`[cumWeight w s, cumWeight w (s + 1))` of length `w s`, it takes value `v s`. -/
noncomputable def stepProfileOfDiscrete {m : ℕ} (w v : Fin m → ℝ) (t : ℝ) : ℝ :=
  if t < 0 then 0
  else if 1 ≤ t then 1
  else
    letI := Classical.decPred fun s : Fin m => t < cumWeight w (s.val + 1)
    match (Finset.univ.filter fun s : Fin m => t < cumWeight w (s.val + 1)).min with
    | some s => v s
    | none => 1

/-- Weighted ordered increment `W_{j, B} = ∫_{0 < u < v < 1} (x_j(v) - x_j(u)) ∏_{i ∈ B} x_i(v)`. -/
noncomputable def weightedInc {ι : Type*} (x : ι → ℝ → ℝ) (j : ι) (B : Finset ι) : ℝ :=
  ∫ u in (0 : ℝ)..1, ∫ v in u..1, (x j v - x j u) * ∏ i ∈ B, x i v

/-- The empty prefix has zero weight. -/
@[simp] theorem cumWeight_zero {m : ℕ} (w : Fin m → ℝ) : cumWeight w 0 = 0 := by
  simp [cumWeight]

private theorem cumWeight_eq_sum {m : ℕ} (w : Fin m → ℝ) {k : ℕ} (hk : m ≤ k) :
    cumWeight w k = ∑ s : Fin m, w s := by
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : (s : ℕ) < k := lt_of_lt_of_le s.isLt hk
  simp [hs]

/-- Taking one more term adds the weight at that index. -/
theorem cumWeight_succ {m : ℕ} (w : Fin m → ℝ) (s : Fin m) :
    cumWeight w (s.val + 1) = cumWeight w s.val + w s := by
  have hterm : ∀ z : Fin m,
      (if (z : ℕ) < s.val + 1 then w z else 0) =
        (if (z : ℕ) < s.val then w z else 0) + (if z = s then w z else 0) := by
    intro z
    by_cases hlt : (z : ℕ) < s.val
    · have hne : z ≠ s := fun h => by subst h; exact lt_irrefl _ hlt
      have hlt1 : (z : ℕ) < s.val + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt1, hne]
    · by_cases heq : z = s
      · subst heq; simp
      · have hne : (z : ℕ) ≠ s.val := fun h => heq (Fin.ext h)
        have hnot1 : ¬(z : ℕ) < s.val + 1 := by omega
        simp [hlt, hnot1, heq]
  simp only [cumWeight, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private theorem cumWeight_mono {m : ℕ} {w : Fin m → ℝ} (hw0 : ∀ s, 0 ≤ w s) :
    Monotone (cumWeight w) := by
  intro k₁ k₂ hk
  refine Finset.sum_le_sum fun z _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hk) h2
  · exact hw0 z
  · exact le_rfl

private theorem cumWeight_mem_Icc {m : ℕ} {w : Fin m → ℝ} (hw0 : ∀ s, 0 ≤ w s)
    (hw1 : ∑ s, w s = 1) (k : ℕ) : cumWeight w k ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← cumWeight_zero w]
    exact cumWeight_mono hw0 (Nat.zero_le k)
  · rw [← hw1, ← cumWeight_eq_sum w le_rfl]
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd z.isLt h2
    · exact hw0 z
    · exact le_rfl

/-- The profile takes the prescribed value throughout a half-open cell. -/
theorem stepProfileOfDiscrete_eq_of_mem_Ico {m : ℕ} {w v : Fin m → ℝ}
    (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1) {s : Fin m} {t : ℝ}
    (ht1 : cumWeight w s.val ≤ t) (ht2 : t < cumWeight w (s.val + 1)) :
    stepProfileOfDiscrete w v t = v s := by
  have ht0 : ¬t < 0 := not_lt_of_ge ((cumWeight_mem_Icc hw0 hw1 s.val).1.trans ht1)
  have ht1' : ¬1 ≤ t := not_le_of_gt (ht2.trans_le (cumWeight_mem_Icc hw0 hw1 (s.val + 1)).2)
  unfold stepProfileOfDiscrete
  simp only [ht0, ↓reduceIte, ht1']
  let _ := Classical.decPred fun s' : Fin m => t < cumWeight w (s'.val + 1)
  set S := Finset.univ.filter fun s' : Fin m => t < cumWeight w (s'.val + 1)
  have hsS : s ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ s, ht2⟩
  have hne : S.Nonempty := ⟨s, hsS⟩
  have hmin' : S.min' hne = s := by
    refine le_antisymm (Finset.min'_le S s hsS) (Finset.le_min' S hne s fun s' hs' => ?_)
    by_contra hlt
    have hlt' : s'.val + 1 ≤ s.val := by
      have : s' < s := lt_of_not_ge hlt
      exact this
    have hle : cumWeight w (s'.val + 1) ≤ t := (cumWeight_mono hw0 hlt').trans ht1
    exact not_lt_of_ge hle (Finset.mem_filter.1 hs').2
  have hmin : S.min = some s := by
    rw [← Finset.coe_min' hne, hmin']
    rfl
  rw [hmin]

private theorem exists_mem_Ico_of_Ico {m : ℕ} {w : Fin m → ℝ}
    (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ s : Fin m, cumWeight w s.val ≤ t ∧ t < cumWeight w (s.val + 1) ∧ 0 < w s := by
  classical
  have hm : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp at hw1
  set S := Finset.univ.filter fun s' : Fin m => t < cumWeight w (s'.val + 1)
  have hlast : (⟨m - 1, by omega⟩ : Fin m) ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hmeq : m - 1 + 1 = m := by omega
    rwa [hmeq, cumWeight_eq_sum w le_rfl, hw1]
  have hne : S.Nonempty := ⟨_, hlast⟩
  set s := S.min' hne
  have hs_lt : t < cumWeight w (s.val + 1) := (Finset.mem_filter.1 (Finset.min'_mem S hne)).2
  have hs_le : cumWeight w s.val ≤ t := by
    by_cases h0 : s.val = 0
    · rwa [h0, cumWeight_zero]
    · let s' : Fin m := ⟨s.val - 1, by omega⟩
      have hlt : s' < s := by
        change s.val - 1 < s.val
        omega
      have hnot : s' ∉ S := fun hmem => not_le_of_gt hlt (Finset.min'_le S s' hmem)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have heq : s'.val + 1 = s.val := by simp [s']; omega
      rwa [heq] at hnot
  have hws : 0 < w s := by
    have hsucc := cumWeight_succ w s
    linarith
  exact ⟨s, hs_le, hs_lt, hws⟩

private theorem intervalIntegrable_const_of_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Ioo a b, f t = c) :
    IntervalIntegrable f volume a b ∧ ∫ t in a..b, f t = (b - a) * c := by
  exact ⟨grid_intervalIntegrable_of_const hab hf, grid_integral_of_const hab hf⟩

private theorem integral_stepProfile_piecewise {m : ℕ} {w : Fin m → ℝ}
    (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1) (f : ℝ → ℝ) (c : Fin m → ℝ)
    (hf : ∀ s : Fin m, ∀ t ∈ Set.Ioo (cumWeight w s.val) (cumWeight w (s.val + 1)), f t = c s) :
    ∫ t in (0 : ℝ)..1, f t = ∑ s : Fin m, w s * c s := by
  have hpiece : ∀ k, ∀ hk : k < m,
      IntervalIntegrable f volume (cumWeight w k) (cumWeight w (k + 1)) ∧
        ∫ t in cumWeight w k..cumWeight w (k + 1), f t =
          w ⟨k, hk⟩ * c ⟨k, hk⟩ := by
    intro k hk
    have hle : cumWeight w k ≤ cumWeight w (k + 1) := cumWeight_mono hw0 (Nat.le_succ k)
    have hsub : cumWeight w (k + 1) - cumWeight w k = w ⟨k, hk⟩ := by
      linarith [cumWeight_succ w ⟨k, hk⟩]
    have ⟨hint, hval⟩ := intervalIntegrable_const_of_Ioo hle (hf ⟨k, hk⟩)
    rw [hsub] at hval
    exact ⟨hint, hval⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := cumWeight w) (n := m) (fun k hk => (hpiece k hk).1)
  rw [cumWeight_zero, cumWeight_eq_sum w le_rfl, hw1] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact (hpiece s.val s.isLt).2

private theorem integral_ordered_stepProfile {m : ℕ} {w : Fin m → ℝ} {v : Fin 4 → Fin m → ℝ}
    (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1)
    (K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) (hK0 : ∀ a, K a a = 0) :
    let x : Fin 4 → ℝ → ℝ := fun i => stepProfileOfDiscrete w (v i)
    ∫ u in (0 : ℝ)..1, ∫ t in u..1, K (fun i => x i u) (fun i => x i t) =
      ∑ s : Fin m, ∑ t : Fin m,
        if s < t then w s * w t * K (fun i => v i s) (fun i => v i t) else 0 := by
  intro x
  have hinner : ∀ s : Fin m, ∀ u ∈ Set.Ioo (cumWeight w s.val) (cumWeight w (s.val + 1)),
      ∫ t in u..1, K (fun i => x i u) (fun i => x i t) =
        ∑ t : Fin m, if s < t then w t * K (fun i => v i s) (fun i => v i t) else 0 := by
    intro s u hu
    have hxu : (fun i => x i u) = fun i => v i s := funext fun i =>
      stepProfileOfDiscrete_eq_of_mem_Ico hw0 hw1 hu.1.le hu.2
    have hhead : IntervalIntegrable (fun t => K (fun i => x i u) (fun i => x i t))
          volume u (cumWeight w (s.val + 1)) ∧
        ∫ t in u..cumWeight w (s.val + 1), K (fun i => x i u) (fun i => x i t) = 0 := by
      have ⟨hint, hval⟩ := intervalIntegrable_const_of_Ioo hu.2.le
        (f := fun t => K (fun i => x i u) (fun i => x i t)) (c := 0) fun t ht => by
          have hxt : (fun i => x i t) = fun i => v i s := funext fun i =>
            stepProfileOfDiscrete_eq_of_mem_Ico hw0 hw1 (hu.1.trans ht.1).le ht.2
          rw [hxu, hxt, hK0]
      rw [mul_zero] at hval
      exact ⟨hint, hval⟩
    have htail : ∀ k, ∀ hk : k < m,
        IntervalIntegrable (fun t => K (fun i => x i u) (fun i => x i t))
          volume (cumWeight w k) (cumWeight w (k + 1)) ∧
        ∫ t in cumWeight w k..cumWeight w (k + 1), K (fun i => x i u) (fun i => x i t) =
          w ⟨k, hk⟩ * K (fun i => v i s) (fun i => v i ⟨k, hk⟩) := by
      intro k hk
      have hle : cumWeight w k ≤ cumWeight w (k + 1) := cumWeight_mono hw0 (Nat.le_succ k)
      have hsub : cumWeight w (k + 1) - cumWeight w k = w ⟨k, hk⟩ := by
        linarith [cumWeight_succ w ⟨k, hk⟩]
      have ⟨hint, hval⟩ := intervalIntegrable_const_of_Ioo hle
        (f := fun t => K (fun i => x i u) (fun i => x i t))
        (c := K (fun i => v i s) (fun i => v i ⟨k, hk⟩)) fun t ht => by
          have hxt : (fun i => x i t) = fun i => v i ⟨k, hk⟩ := funext fun i =>
            stepProfileOfDiscrete_eq_of_mem_Ico hw0 hw1 ht.1.le ht.2
          rw [hxu, hxt]
      rw [hsub] at hval
      exact ⟨hint, hval⟩
    have htail_sum := intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume)
      (f := fun t => K (fun i => x i u) (fun i => x i t)) (a := cumWeight w)
      (s.isLt : s.val + 1 ≤ m) (fun k hk => (htail k hk.2).1)
    rw [cumWeight_eq_sum w le_rfl, hw1] at htail_sum
    have htail_int : IntervalIntegrable (fun t => K (fun i => x i u) (fun i => x i t))
        volume (cumWeight w (s.val + 1)) 1 := by
      have h1 : IntervalIntegrable (fun t => K (fun i => x i u) (fun i => x i t))
          volume (cumWeight w (s.val + 1)) (cumWeight w m) :=
        IntervalIntegrable.trans_iterate_Ico (s.isLt : s.val + 1 ≤ m)
          (fun k hk => (htail k hk.2).1)
      rwa [cumWeight_eq_sum w le_rfl, hw1] at h1
    rw [← intervalIntegral.integral_add_adjacent_intervals hhead.1 htail_int,
      hhead.2, zero_add, ← htail_sum]
    have hfin : ∑ k ∈ Finset.Ico (s.val + 1) m,
          ∫ t in cumWeight w k..cumWeight w (k + 1), K (fun i => x i u) (fun i => x i t) =
        ∑ k ∈ Finset.Ico (s.val + 1) m,
          if h : k < m then w ⟨k, h⟩ * K (fun i => v i s) (fun i => v i ⟨k, h⟩) else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k < m := (Finset.mem_Ico.1 hk).2
      simp only [hkm, ↓reduceDIte]
      exact (htail k hkm).2
    rw [hfin]
    have hfilt : (Finset.range m).filter (fun k => s.val < k) = Finset.Ico (s.val + 1) m := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [← hfilt, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [t.isLt, ↓reduceDIte, Fin.lt_def]
  rw [integral_stepProfile_piecewise hw0 hw1
    (fun u => ∫ t in u..1, K (fun i => x i u) (fun i => x i t))
    (fun s => ∑ t : Fin m, if s < t then w t * K (fun i => v i s) (fun i => v i t) else 0)
    hinner]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> ring

/-- **Exact step-profile lift**: given discrete probability weights `w : Fin m → ℝ` and four value
vectors `v : Fin 4 → Fin m → ℝ` valued in `[0, 1]` and nondecreasing on `{s | 0 < w s}`, the
lifted functions `x i = stepProfileOfDiscrete w (v i)` are `IsStepProfile` and their Lebesgue
integrals match the discrete averages identically. -/
theorem stepProfileOfDiscrete_spec {m : ℕ} {w : Fin m → ℝ} {v : Fin 4 → Fin m → ℝ}
    (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1)
    (hv_rng : ∀ i s, 0 < w s → v i s ∈ Set.Icc (0 : ℝ) 1)
    (hv_mono : ∀ i s t, 0 < w s → 0 < w t → s ≤ t → v i s ≤ v i t) :
    let x : Fin 4 → ℝ → ℝ := fun i => stepProfileOfDiscrete w (v i)
    (∀ i, IsStepProfile (x i)) ∧
    (∀ B : Finset (Fin 4),
      ∫ t in (0 : ℝ)..1, ∏ i ∈ B, x i t = ∑ s : Fin m, w s * ∏ i ∈ B, v i s) ∧
    (∀ i : Fin 4,
      orderedInc1 (x i) =
        ∑ s : Fin m, ∑ t : Fin m, if s < t then w s * w t * (v i t - v i s) else 0) ∧
    (∀ i j l : Fin 4,
      orderedInc3 (x i) (x j) (x l) =
        ∑ s : Fin m, ∑ t : Fin m,
          if s < t then w s * w t * ((v i t - v i s) * (v j t - v j s) * (v l t - v l s))
          else 0) ∧
    (∀ j i l : Fin 4,
      primitiveContrast (x j) (fun t => x i t - x l t) =
        -(∑ s : Fin m, ∑ t : Fin m,
          if s < t then
            w s * w t * ((v i s - v l s) * (v i t - v l t) * (v j t - v j s))
          else 0)) ∧
    (∀ j : Fin 4, ∀ B : Finset (Fin 4),
      weightedInc x j B =
        ∑ s : Fin m, ∑ t : Fin m,
          if s < t then w s * w t * ((v j t - v j s) * ∏ i ∈ B, v i t) else 0) := by
  intro x
  refine ⟨fun i => ?_, fun B => ?_, fun i => ?_, fun i j l => ?_, fun j i l => ?_, fun j B => ?_⟩
  · -- `IsStepProfile (x i)`
    have hrng : ∀ t ∈ Set.Icc (0 : ℝ) 1, x i t ∈ Set.Icc (0 : ℝ) 1 := by
      intro t ht
      rcases ht.2.eq_or_lt with rfl | ht1
      · norm_num [x, stepProfileOfDiscrete]
      · obtain ⟨s, hs1, hs2, hws⟩ := exists_mem_Ico_of_Ico hw0 hw1 ht.1 ht1
        rw [show x i t = v i s from stepProfileOfDiscrete_eq_of_mem_Ico hw0 hw1 hs1 hs2]
        exact hv_rng i s hws
    have hmono : MonotoneOn (x i) (Set.Icc 0 1) := by
      intro t₁ ht₁ t₂ ht₂ h12
      rcases ht₂.2.eq_or_lt with rfl | ht₂1
      · rw [show x i 1 = 1 by simp [x, stepProfileOfDiscrete]]
        exact (hrng t₁ ht₁).2
      · have ht₁1 : t₁ < 1 := lt_of_le_of_lt h12 ht₂1
        obtain ⟨s₁, hs₁1, hs₁2, hws₁⟩ := exists_mem_Ico_of_Ico hw0 hw1 ht₁.1 ht₁1
        obtain ⟨s₂, hs₂1, hs₂2, hws₂⟩ := exists_mem_Ico_of_Ico hw0 hw1 ht₂.1 ht₂1
        rw [show x i t₁ = v i s₁ from stepProfileOfDiscrete_eq_of_mem_Ico hw0 hw1 hs₁1 hs₁2,
          show x i t₂ = v i s₂ from stepProfileOfDiscrete_eq_of_mem_Ico hw0 hw1 hs₂1 hs₂2]
        have hs12 : s₁ ≤ s₂ := by
          by_contra hlt
          have hlt' : s₂.val + 1 ≤ s₁.val := by
            have : s₂ < s₁ := lt_of_not_ge hlt
            exact this
          have hle : cumWeight w (s₂.val + 1) ≤ cumWeight w s₁.val := cumWeight_mono hw0 hlt'
          linarith
        exact hv_mono i s₁ s₂ hws₁ hws₂ hs12
    refine ⟨hmono, hrng, ?_⟩
    classical
    let P : Finset (Fin m) := Finset.univ.filter fun s => 0 < w s
    let e : Fin P.card ≃o P := P.orderIsoOfFin rfl
    let idx : Fin P.card → Fin m := fun j => (e j).val
    have hidx_pos : ∀ j : Fin P.card, 0 < w (idx j) :=
      fun j => (Finset.mem_filter.1 (e j).property).2
    have hidx_strict : StrictMono idx := fun a b hab => e.strictMono hab
    let a : Fin (P.card + 1) → ℝ := fun k =>
      ∑ r : Fin P.card, if r.val < k.val then w (idx r) else 0
    have ha0 : a 0 = 0 := by simp [a]
    have ha1 : a (Fin.last P.card) = 1 := by
      have h1 : a (Fin.last P.card) = ∑ r : Fin P.card, w (idx r) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp [r.isLt]
      rw [h1, ← hw1]
      have h2 : ∑ r : Fin P.card, w (idx r) = ∑ s ∈ P, w s := by
        refine Finset.sum_nbij (fun r => idx r) (fun r _ => (e r).property)
          (fun r₁ _ r₂ _ h => hidx_strict.injective h)
          (fun s hs => ⟨e.symm ⟨s, hs⟩, Finset.mem_univ _, by simp [idx]⟩) (fun _ _ => rfl)
      rw [h2]
      refine Finset.sum_subset (Finset.subset_univ P) fun s _ hsP => ?_
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hsP
      exact le_antisymm hsP (hw0 s)
    have ha_step : ∀ j : Fin P.card, a j.succ = a j.castSucc + w (idx j) := by
      intro j
      simpa [a, cumWeight] using cumWeight_succ (fun r => w (idx r)) j
    have ha_strict : StrictMono a := Fin.strictMono_iff_lt_succ.2 fun j => by
      rw [ha_step j]; linarith [hidx_pos j]
    have ha_cum : ∀ j : Fin P.card,
        a j.castSucc = cumWeight w (idx j).val ∧ a j.succ = cumWeight w ((idx j).val + 1) := by
      intro j
      have hdrop : ∀ n : ℕ, cumWeight w n = ∑ r : Fin P.card,
          if (idx r).val < n then w (idx r) else 0 := by
        intro n
        rw [cumWeight, ← Finset.sum_subset (Finset.subset_univ P) (fun s _ hsP => by
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hsP
          have hwz : w s = 0 := le_antisymm hsP (hw0 s)
          simp [hwz])]
        symm
        refine Finset.sum_nbij (fun r => idx r) (fun r _ => (e r).property)
          (fun r₁ _ r₂ _ h => hidx_strict.injective h)
          (fun s hs => ⟨e.symm ⟨s, hs⟩, Finset.mem_univ _, by simp [idx]⟩) (fun _ _ => rfl)
      constructor
      · rw [hdrop (idx j).val]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hiff : r.val < j.val ↔ (idx r).val < (idx j).val :=
          (hidx_strict.lt_iff_lt (a := r) (b := j)).symm
        simp [hiff]
      · rw [hdrop ((idx j).val + 1)]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hiff : r.val < j.val + 1 ↔ (idx r).val < (idx j).val + 1 := by
          simp only [Nat.lt_succ_iff]
          exact (hidx_strict.le_iff_le (a := r) (b := j)).symm
        simp [hiff]
    refine ⟨P.card, a, fun j => v i (idx j), ha0, ha1, ha_strict, fun j t ht => ?_⟩
    rw [(ha_cum j).1, (ha_cum j).2] at ht
    exact stepProfileOfDiscrete_eq_of_mem_Ico hw0 hw1 ht.1.le ht.2
  · -- Product integral
    exact integral_stepProfile_piecewise hw0 hw1 (fun t => ∏ i ∈ B, x i t)
      (fun s => ∏ i ∈ B, v i s) fun s t ht => Finset.prod_congr rfl fun i _ =>
        stepProfileOfDiscrete_eq_of_mem_Ico hw0 hw1 ht.1.le ht.2
  · -- `orderedInc1`
    exact integral_ordered_stepProfile hw0 hw1 (fun a b => b i - a i) (fun a => sub_self _)
  · -- `orderedInc3`
    exact integral_ordered_stepProfile hw0 hw1
      (fun a b => (b i - a i) * (b j - a j) * (b l - a l)) (fun a => by ring)
  · -- `primitiveContrast`
    rw [primitiveContrast]
    congr 1
    exact integral_ordered_stepProfile hw0 hw1
      (fun a b => (a i - a l) * (b i - b l) * (b j - a j)) (fun a => by ring)
  · -- `weightedInc`
    exact integral_ordered_stepProfile hw0 hw1
      (fun a b => (b j - a j) * ∏ i ∈ B, b i) (fun a => by ring)

/-- An empty weight product gives the first ordered increment. -/
@[simp] theorem weightedInc_empty {ι : Type*} (x : ι → ℝ → ℝ) (j : ι) :
    weightedInc x j ∅ = orderedInc1 (x j) := by
  simp only [weightedInc, orderedInc1, Finset.prod_empty, mul_one]

end Percolation
