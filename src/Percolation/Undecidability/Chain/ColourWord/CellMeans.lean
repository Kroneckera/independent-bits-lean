/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.ColourWord.Defs

/-!
# Recovering the means on the midpoint cells

See `GUIDE.md` §10. Apply Abel summation to the primitive gap on the equal grid.
Every interior jump of the midpoint profile has size `1/k`. The endpoint error and the
jump bound on the original grid thus control each boundary value separately.
-/

@[expose] public section

namespace Percolation.BondChain.ColourWord

open Finset MeasureTheory intervalIntegral

/-- Boundary `m` of the equal partition into `k` cells. -/
noncomputable def cut {k : ℕ} (m : Fin (k + 1)) : ℝ := (m.val : ℝ) / k

/-- The initial boundary is zero. -/
@[simp] theorem cut_zero (k : ℕ) : cut (0 : Fin (k + 1)) = 0 := by simp [cut]

/-- The final boundary is one. -/
@[simp] theorem cut_last {k : ℕ} (hk : 0 < k) : cut (Fin.last k) = 1 := by
  simp [cut, hk.ne']

/-- The cuts are strictly increasing. -/
theorem cut_strictMono {k : ℕ} (hk : 0 < k) : StrictMono (@cut k) :=
  fun _ _ h => div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (Nat.cast_pos.mpr hk)

/-- Every cut is in the unit interval. -/
theorem cut_mem {k : ℕ} (hk : 0 < k) (m : Fin (k + 1)) : cut m ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(cut_zero k).symm.le.trans ((cut_strictMono hk).monotone (Fin.zero_le _)),
    ((cut_strictMono hk).monotone (Fin.le_last _)).trans (cut_last hk).le⟩

/-- All cell lengths are equal. -/
theorem cut_sub {k : ℕ} (l : Fin k) : cut l.succ - cut l.castSucc = 1 / (k : ℝ) := by
  simp only [cut, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- Sum a function's integrals over the equal partition. -/
theorem integral_eq_sum_cells {k : ℕ} (hk : 0 < k) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    (∫ t in (0 : ℝ)..1, f t) = ∑ l : Fin k, ∫ t in cut l.castSucc..cut l.succ, f t := by
  have hi (l : Fin k) : IntervalIntegrable f volume (cut l.castSucc) (cut l.succ) := by
    apply hf.mono_set
    rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (cut_strictMono hk Fin.castSucc_lt_succ).le]
    exact Set.Icc_subset_Icc (cut_mem hk _).1 (cut_mem hk _).2
  simpa only [cut_last hk, Fin.val_last, Fin.isLt, ite_true] using
    grid_integral_prefix (cut_zero k) hi (Fin.last k)

private theorem mul_integrable {f g : ℝ → ℝ} (hf : IsStepProfile f) (hg : IsStepProfile g) :
    IntervalIntegrable (fun t => f t * g t) volume 0 1 := by
  apply MonotoneOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact fun _ ha _ hb hab => mul_le_mul (hf.1 ha hb hab) (hg.1 ha hb hab)
    (hg.mapsTo ha).1 (hf.mapsTo hb).1

private theorem midpoint_step {k : ℕ} (hk : 0 < k) : IsStepProfile (midpointProfile k) := by
  refine ⟨(midpointProfile_monotone hk).monotoneOn _, fun t _ => midpointProfile_mem hk t,
    k, cut, center, cut_zero _, cut_last hk, cut_strictMono hk, ?_⟩
  intro l t ht
  apply midpointProfile_piece hk l.isLt
  simpa only [cut, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] using ht

private theorem gap_mul_midpoint {X f : ℝ → ℝ} (hX : IsStepProfile X) (hf : IsStepProfile f)
    {k : ℕ} (hk : 0 < k) {η : ℝ}
    (hgap : |∫ t in (0 : ℝ)..1, (X t - f t) * X t| ≤ η)
    (hclose : (∫ t in (0 : ℝ)..1, |X t - midpointProfile k t|) ≤ η) :
    |∫ t in (0 : ℝ)..1, (X t - f t) * midpointProfile k t| ≤ 2 * η := by
  have hi (g : ℝ → ℝ) (hg : IsStepProfile g) :
      IntervalIntegrable (fun t => (X t - f t) * g t) volume 0 1 := by
    simp_rw [sub_mul]
    exact (mul_integrable hX hg).sub (mul_integrable hf hg)
  have hm := midpoint_step hk
  have hd := integral_mono_on zero_le_one ((hi X hX).sub (hi _ hm)).abs
    (hX.intervalIntegrable.sub hm.intervalIntegrable).abs (by
      intro t ht
      simp only [← mul_sub, abs_mul]
      have hb : |X t - f t| ≤ 1 := abs_sub_le_iff.mpr (by
        constructor <;> linarith only [(hX.mapsTo ht).1, (hX.mapsTo ht).2,
          (hf.mapsTo ht).1, (hf.mapsTo ht).2])
      exact mul_le_of_le_one_left (abs_nonneg _) hb)
  have hb := (abs_integral_le_integral_abs zero_le_one).trans (hd.trans hclose)
  rw [integral_sub (hi X hX) (hi _ hm), abs_sub_comm] at hb
  rw [two_mul]
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp hb).1, (abs_le.mp hb).2,
    (abs_le.mp hgap).1, (abs_le.mp hgap).2])

private theorem cut_jump {k : ℕ} (l : Fin k) (hl : 0 < l.val) :
    gridJump center l = 1 / (k : ℝ) := by
  rw [gridJump, dite_eq_left hl]
  simp only [center, Nat.cast_sub hl, Nat.cast_one]
  ring

private theorem boundary_gap {k : ℕ} (hk : 0 < k) (G : Fin (k + 1) → ℝ) (h0 : G 0 = 0)
    (hG : ∀ m, 0 ≤ G m) {η : ℝ} (hL : G (Fin.last k) ≤ η)
    (hA : |∑ l : Fin k, (G l.succ - G l.castSucc) * center l| ≤ 2 * η)
    (m : Fin (k + 1)) : G m ≤ 3 * k * η := by
  have hη := (hG _).trans hL
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hbig : η ≤ (k : ℝ) * η := le_mul_of_one_le_left hη hk1
  refine Fin.lastCases ?_ (fun l => ?_) m
  · linarith only [hL, hbig, hη]
  by_cases hl : l.val = 0
  · rw [show l.castSucc = (0 : Fin (k + 1)) from Fin.ext hl, h0]
    positivity
  rw [grid_abel hk h0] at hA
  have hterm := single_le_sum (f := fun r : Fin k => G r.castSucc * gridJump center r)
    (fun r _ => mul_nonneg (hG _) (gridJump_nonneg (fun a b hab =>
      div_le_div_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hab) _) (by positivity)) r))
    (mem_univ l)
  rw [cut_jump l (Nat.pos_of_ne_zero hl), ← div_eq_mul_one_div] at hterm
  have he := mul_le_of_le_one_right (hG (Fin.last k)) (center_mem (⟨k - 1, by omega⟩ : Fin k)).2
  have h : G l.castSucc / k ≤ 3 * η := by
    linarith only [hterm, he, hL, (abs_le.mp hA).1]
  exact (div_le_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).mp h |>.trans_eq (by ring)

/-- Bound every cell mean by testing the primitive gap against the midpoint staircase. -/
theorem cell_mean_close {X f : ℝ → ℝ} (hX : IsStepProfile X) (hf : IsStepProfile f)
    {k : ℕ} (hk : 0 < k) {η : ℝ}
    (hdom : ∀ t ∈ Set.Icc (0 : ℝ) 1, (∫ u in (0 : ℝ)..t, f u) ≤ ∫ u in (0 : ℝ)..t, X u)
    (hend : (∫ t in (0 : ℝ)..1, X t) - (∫ t in (0 : ℝ)..1, f t) ≤ η)
    (hgap : |∫ t in (0 : ℝ)..1, (X t - f t) * X t| ≤ η)
    (hclose : (∫ t in (0 : ℝ)..1, |X t - midpointProfile k t|) ≤ η) (l : Fin k) :
    |(k : ℝ) * (∫ t in cut l.castSucc..cut l.succ, f t) - center l| ≤ 4 * k ^ 2 * η := by
  let G (m : Fin (k + 1)) := ∫ t in (0 : ℝ)..cut m, X t - f t
  have h0 : G 0 = 0 := by simp [G]
  have hi {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) (m : Fin (k + 1)) :
      IntervalIntegrable g volume 0 (cut m) := by
    apply hg.mono_set
    rw [Set.uIcc_of_le (cut_mem hk m).1, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl (cut_mem hk m).2
  have hG (m) : 0 ≤ G m := by
    rw [show G m = _ from integral_sub (hi hX.intervalIntegrable m) (hi hf.intervalIntegrable m)]
    exact sub_nonneg.mpr (hdom _ (cut_mem hk m))
  have hL : G (Fin.last k) ≤ η := by
    simpa only [G, cut_last hk, integral_sub hX.intervalIntegrable hf.intervalIntegrable] using
      (show (∫ t in (0 : ℝ)..1, X t - f t) ≤ η by
        rw [integral_sub hX.intervalIntegrable hf.intervalIntegrable]; exact hend)
  have hstep (r : Fin k) (t : ℝ) (ht : t ∈ Set.Ioo (cut r.castSucc) (cut r.succ)) :
      midpointProfile k t = center r := by
    apply midpointProfile_piece hk r.isLt
    simpa only [cut, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] using ht
  have diff {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) (r : Fin k) :=
    integral_interval_sub_left (hi hg r.succ) (hi hg r.castSucc)
  have hA := gap_mul_midpoint hX hf hk hgap hclose
  have hm := midpoint_step hk
  have hint : IntervalIntegrable (fun t => (X t - f t) * midpointProfile k t) volume 0 1 := by
    simp_rw [sub_mul]
    exact (mul_integrable hX hm).sub (mul_integrable hf hm)
  rw [integral_eq_sum_cells hk hint] at hA
  have hsum (r : Fin k) : (G r.succ - G r.castSucc) * center r =
      ∫ t in cut r.castSucc..cut r.succ, (X t - f t) * midpointProfile k t := by
    unfold G
    rw [diff (hX.intervalIntegrable.sub hf.intervalIntegrable),
      ← intervalIntegral.integral_mul_const]
    rw [integral_of_le (cut_strictMono hk Fin.castSucc_lt_succ).le,
      integral_of_le (cut_strictMono hk Fin.castSucc_lt_succ).le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [hstep r t ht]
  have hb := boundary_gap hk G h0 hG hL (by simp_rw [hsum]; exact hA)
  let D (m : Fin (k + 1)) := ∫ t in (0 : ℝ)..cut m, X t - midpointProfile k t
  have hD : |D l.succ - D l.castSucc| ≤ η := by
    unfold D
    rw [diff (hX.intervalIntegrable.sub hm.intervalIntegrable)]
    have hle := (cut_strictMono hk (Fin.castSucc_lt_succ (i := l))).le
    refine (abs_integral_le_integral_abs hle).trans (le_trans ?_ hclose)
    exact integral_mono_interval (cut_mem hk _).1 hle (cut_mem hk _).2
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (hX.intervalIntegrable.sub hm.intervalIntegrable).abs
  have heq : (k : ℝ) * (∫ t in cut l.castSucc..cut l.succ, f t) - center l =
      k * ((D l.succ - D l.castSucc) - (G l.succ - G l.castSucc)) := by
    have hmid : (∫ t in cut l.castSucc..cut l.succ, midpointProfile k t) =
        1 / (k : ℝ) * center l := by
      rw [grid_integral_of_const (cut_strictMono hk Fin.castSucc_lt_succ).le (hstep l), cut_sub]
    unfold D G
    simp only [integral_sub (hi hX.intervalIntegrable _) (hi hm.intervalIntegrable _),
      integral_sub (hi hX.intervalIntegrable _) (hi hf.intervalIntegrable _)]
    rw [← diff hf.intervalIntegrable l]
    rw [← diff hm.intervalIntegrable l] at hmid
    have hk' : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    field_simp at hmid
    linear_combination hmid
  rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hη := (hG _).trans hL
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdiff : |G l.succ - G l.castSucc| ≤ 3 * k * η := abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (hG _)).trans (hb _), (sub_le_self _ (hG _)).trans (hb _)⟩
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hD hdiff))
    (Nat.cast_nonneg k)).trans ?_
  have hη' := le_mul_of_one_le_left hη hk1
  nlinarith only [mul_le_mul_of_nonneg_left hη' (Nat.cast_nonneg k)]

end Percolation.BondChain.ColourWord
