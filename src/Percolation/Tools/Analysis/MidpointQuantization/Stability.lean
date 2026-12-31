/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.MidpointQuantization.CDFStability
public import Percolation.Tools.Analysis.StepProfile.PrimitiveL1
public import Percolation.Tools.Analysis.StepProfile.ChordDeficit

/-!
# Midpoint stability for one and four step profiles

The six statistics bound the energy of a single profile. For four profiles the common
grid retains the jumps and the errors needed to localize the estimates to individual cells.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped Topology

namespace Percolation

/-- A perturbation times a uniformly bounded coefficient is at most the tolerance. -/
private theorem perturbation_le {a x η : ℝ} (ha : |a| ≤ 1) (hx : |x| ≤ η) : a * x ≤ η := by
  calc a * x ≤ |a * x| := le_abs_self _
    _ = |a| * |x| := abs_mul a x
    _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right ha (abs_nonneg x)
    _ ≤ η := by linarith only [hx]

/-- Expand around the target, collecting both nonlinear terms into the first coefficient. -/
private theorem energyOfMoments_expand (s : ℝ) (D : MomentData) :
    energyOfMoments s D =
      (1 / 6 - s ^ 2 / 120 + (D.m 0 - midpointMoment 1 s) -
        (D.m 1 - midpointMoment 2 s) / 2) * (D.m 0 - midpointMoment 1 s) +
      (-1 / 4 + s ^ 2 / 120) * (D.m 1 - midpointMoment 2 s) +
      1 / 6 * (D.m 2 - midpointMoment 3 s) + (-1 / 12) * (D.m 3 - midpointMoment 4 s) +
      1 / 6 * (D.d₃ - targetD 3 s) + s ^ 2 / 30 * (D.d₁ - targetD 1 s) := by
  simp only [energyOfMoments, midpointMoment_one, midpointMoment_two, midpointMoment_three,
    midpointMoment_four, targetD]
  ring

/-- The first collected coefficient is bounded on the unit square. -/
private theorem energy_first_coeff_le {s x y : ℝ} (hs : s ^ 2 ≤ 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |1 / 6 - s ^ 2 / 120 + (x - midpointMoment 1 s) - (y - midpointMoment 2 s) / 2| ≤ 1 := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  simp only [midpointMoment_one, midpointMoment_two]
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg s, hs, hx0, hx1, hy0, hy1]

/-- The last two conclusions from a bound on the remainder after the first increment. -/
private theorem energy_isolate_first {s η e d t : ℝ} (hs : 0 < s ^ 2) (hs' : s ^ 2 ≤ 1)
    (hη : 0 ≤ η) (hd : d ≤ t + η) (he : e ≤ 5 * η + s ^ 2 / 30 * (d - t)) :
    e ≤ 10 * η ∧ (0 ≤ e → t - 300 * η / s ^ 2 ≤ d) := by
  have hp : s ^ 2 ≠ 0 := hs.ne'
  have h1 : s ^ 2 * (d - t) ≤ s ^ 2 * η :=
    mul_le_mul_of_nonneg_left (by linarith only [hd]) (sq_nonneg s)
  have h2 : s ^ 2 * η ≤ η := mul_le_of_le_one_left hη hs'
  refine ⟨by linarith only [he, h1, h2, hη], fun h0 => ?_⟩
  have key : -150 * η ≤ s ^ 2 * (d - t) := by linarith only [he, h0]
  have h3 : t - d ≤ 300 * η / s ^ 2 := by
    rw [le_div_iff₀ hs]
    linarith only [key, hη]
  linarith only [h3]

/-- Moment errors control energy and, when it is nonnegative, the first ordered increment. -/
theorem energyOfMoments_le_of_bounds {s η : ℝ} (D : MomentData) (hs : s ∈ Ioc (0 : ℝ) 1)
    (hη : 0 ≤ η) (h₁ : |D.m 0 - midpointMoment 1 s| ≤ η)
    (h₂ : |D.m 1 - midpointMoment 2 s| ≤ η) (h₃ : |D.m 2 - midpointMoment 3 s| ≤ η)
    (h₄ : |D.m 3 - midpointMoment 4 s| ≤ η) (hd₁ : D.d₁ ≤ targetD 1 s + η)
    (hd₃ : D.d₃ ≤ targetD 3 s + η) (hm₁ : D.m 0 ∈ Icc (0 : ℝ) 1) (hm₂ : D.m 1 ∈ Icc (0 : ℝ) 1) :
    energyOfMoments s D ≤ 10 * η ∧
      (0 ≤ energyOfMoments s D → targetD 1 s - 300 * η / s ^ 2 ≤ D.d₁) := by
  have hp := sq_pos_of_pos hs.1
  have hu : s ^ 2 ≤ 1 := pow_le_one₀ hs.1.le hs.2
  apply energy_isolate_first hp hu hη hd₁
  rw [energyOfMoments_expand]
  apply add_le_add_left
  have hb : |(-1 / 4 : ℝ) + s ^ 2 / 120| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [hp, hu]
  have ha := perturbation_le (energy_first_coeff_le hu hm₁ hm₂) h₁
  have hb' := perturbation_le hb h₂
  have hc := perturbation_le (a := 1 / 6) (by norm_num) h₃
  have hd := perturbation_le (a := -1 / 12) (by norm_num) h₄
  linarith only [ha, hb', hc, hd, hd₃, hη]

private theorem profile_energy_bounds {X : ℝ → ℝ} (hX : IsStepProfile X) {s η : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hη : 0 < η)
    (hM : ∀ d ∈ ({1, 2, 3, 4} : Finset ℕ), |(∫ t in (0 : ℝ)..1, X t ^ d) - midpointMoment d s| ≤ η)
    (hI1 : orderedInc1 X ≤ targetD 1 s + η) (hI3 : orderedInc3 X X X ≤ targetD 3 s + η) :
    targetD 1 s - 300 * η / s ^ 2 ≤ orderedInc1 X ∧
      ∃ (S : Finset ℝ) (w : ℝ → ℝ), (∀ a ∈ S, a ∈ Icc (0 : ℝ) 1) ∧ (∀ a ∈ S, 0 ≤ w a) ∧
        ∑ a ∈ S, w a = 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, stepCDF X t = discreteCDF S w t) ∧
        midpointEnergy (discreteCDF S w) s ≤ 10 * η ∧ |∑ a ∈ S, w a * a - 1 / 2| ≤ η := by
  obtain ⟨S, w, hS, hw, hsum, hF, hmom, hinc1, hinc3⟩ := hX.exists_discrete_law
  have hm_eq (d : ℕ) : ∑ a ∈ S, w a * a ^ d = ∫ t in (0 : ℝ)..1, X t ^ d := (hmom d).symm
  have hm1_eq : ∑ a ∈ S, w a * a = ∫ t in (0 : ℝ)..1, X t ^ 1 := by
    simpa [pow_one] using hm_eq 1
  have hm1_icc : ∑ a ∈ S, w a * a ∈ Icc (0 : ℝ) 1 := by
    refine ⟨sum_nonneg fun a ha => mul_nonneg (hw a ha) (hS a ha).1, ?_⟩
    calc ∑ a ∈ S, w a * a ≤ ∑ a ∈ S, w a * 1 :=
          sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hS a ha).2 (hw a ha)
      _ = 1 := by simp [hsum]
  have hm2_icc : ∑ a ∈ S, w a * a ^ 2 ∈ Icc (0 : ℝ) 1 := by
    refine ⟨sum_nonneg fun a ha => mul_nonneg (hw a ha) (sq_nonneg a), ?_⟩
    calc ∑ a ∈ S, w a * a ^ 2 ≤ ∑ a ∈ S, w a * 1 :=
          sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
            (pow_le_one₀ (hS a ha).1 (hS a ha).2) (hw a ha)
      _ = 1 := by simp [hsum]
  have hEeq := midpointEnergy_eq_energyOfMoments S w hS hw hsum s
  have hM1' : |∑ a ∈ S, w a * a - midpointMoment 1 s| ≤ η := by
    rw [hm1_eq]; exact hM 1 (by simp)
  have hM2' : |∑ a ∈ S, w a * a ^ 2 - midpointMoment 2 s| ≤ η := by
    rw [hm_eq 2]; exact hM 2 (by simp)
  have hM3' : |∑ a ∈ S, w a * a ^ 3 - midpointMoment 3 s| ≤ η := by
    rw [hm_eq 3]; exact hM 3 (by simp)
  have hM4' : |∑ a ∈ S, w a * a ^ 4 - midpointMoment 4 s| ≤ η := by
    rw [hm_eq 4]; exact hM 4 (by simp)
  have hI1' : 1 / 2 * ∑ a ∈ S, ∑ b ∈ S, w a * w b * |a - b| ≤ targetD 1 s + η := by
    rwa [← hinc1]
  have hI3' : 1 / 2 * ∑ a ∈ S, ∑ b ∈ S, w a * w b * |a - b| ^ 3 ≤ targetD 3 s + η := by
    rwa [← hinc3]
  have hEbnd := (energyOfMoments_le_of_bounds (.ofFinset S w) hs hη.le
    hM1' hM2' hM3' hM4' hI1' hI3' hm1_icc hm2_icc)
  have hsign := midpointEnergy_nonneg hS hw hsum s
  rw [hEeq] at hsign
  refine ⟨?_, S, w, hS, hw, hsum, hF, hEeq.trans_le hEbnd.1, ?_⟩
  · rw [hinc1]; exact hEbnd.2 hsign
  · rw [midpointMoment_one] at hM1'; exact hM1'

/-- **Single-profile midpoint stability**: if one step profile `X` has moments within `η` of
`midpointMoment d s` (`d = 1..4`), `orderedInc1 X ≤ targetD 1 s + η`, and
`orderedInc3 X X X ≤ targetD 3 s + η`, with `√η ≤ c s⁵`, then
`|1 / s - k| + ‖X - X_k‖₁ ≤ C √η s⁻³` for some `k ≥ 1`. -/
theorem midpoint_single_stability :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ (X : ℝ → ℝ), IsStepProfile X →
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ η : ℝ, 0 < η → Real.sqrt η ≤ c * s ^ 5 →
        (∀ d ∈ ({1, 2, 3, 4} : Finset ℕ),
          |(∫ t in (0 : ℝ)..1, X t ^ d) - midpointMoment d s| ≤ η) →
        orderedInc1 X ≤ targetD 1 s + η →
        orderedInc3 X X X ≤ targetD 3 s + η →
        ∃ k : ℕ, 0 < k ∧
          |1 / s - (k : ℝ)| + ∫ t in (0 : ℝ)..1, |X t - midpointProfile k t| ≤
            C * Real.sqrt η / s ^ 3 := by
  obtain ⟨c0, C0, hc0, hC0, hcdf⟩ := exists_nat_dist_add_l1_cdf_le
  refine ⟨c0 / 4, 4 * C0, by positivity, by positivity,
    fun X hX s hs η hη hsmall hM hI1 hI3 => ?_⟩
  obtain ⟨-, S, w, hS, hw, hsum, hF, hEbnd, hmean⟩ :=
    profile_energy_bounds hX hs hη hM hI1 hI3
  set δ := 4 * Real.sqrt η
  have hδpos : 0 < δ := by positivity
  have hδsq : δ ^ 2 = 16 * η := by
    simp only [δ, mul_pow, Real.sq_sqrt hη.le]
    ring
  have hδsmall : δ ≤ c0 * s ^ 5 := by
    have : 4 * (c0 / 4 * s ^ 5) = c0 * s ^ 5 := by ring
    exact (mul_le_mul_of_nonneg_left hsmall (by norm_num : (0 : ℝ) ≤ 4)).trans_eq this
  have hE_le : midpointEnergy (discreteCDF S w) s ≤ δ ^ 2 := by
    rw [hδsq]; linarith only [hEbnd, hη]
  have hmean_le : |∑ a ∈ S, w a * a - 1 / 2| ≤ δ ^ 2 := by
    rw [hδsq]; linarith only [hmean, hη]
  obtain ⟨k, hk, hdist⟩ := hcdf S w hS hw hsum s hs δ hδpos hδsmall hE_le hmean_le
  refine ⟨k, hk, ?_⟩
  have hl1 : ∫ t in (0 : ℝ)..1, |X t - midpointProfile k t| =
      ∫ t in (0 : ℝ)..1, |discreteCDF S w t - midpointCDF k t| := by
    rw [hX.integral_abs_sub_midpoint_eq_cdf hk]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [hF t ht]
  rw [hl1]
  refine hdist.trans_eq ?_
  simp only [δ]
  ring

/-- A single common profile and its grid. The mixed moments and contrasts determine an
upper envelope of the four primitives at every knot. Only the first profile needs a first
increment bound. The conclusion includes the final-knot and jump-weighted gap estimates. -/
theorem exists_common_profile_of_four {x : Fin 4 → ℝ → ℝ} (hx : ∀ i, IsStepProfile (x i))
    {s ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hM : ∀ B : Finset (Fin 4), B.Nonempty →
      |(∫ t in (0 : ℝ)..1, ∏ i ∈ B, x i t) - midpointMoment B.card s| ≤ ε)
    (hI1 : orderedInc1 (x 0) ≤ targetD 1 s + ε)
    (hI3 : ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
      orderedInc3 (x i) (x j) (x l) ≤ targetD 3 s + ε)
    (hT : ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
      primitiveContrast (x j) (fun t => x i t - x l t) ≤ ε) :
    ∃ (X : ℝ → ℝ) (N : ℕ) (_hN : 0 < N) (c : Fin (N + 1) → ℝ)
      (xv : Fin 4 → Fin N → ℝ) (Xv : Fin N → ℝ),
      IsStepProfile X ∧ c 0 = 0 ∧ c (Fin.last N) = 1 ∧ StrictMono c ∧
      (∀ i, MatchesGrid c (xv i) (x i)) ∧ MatchesGrid c Xv X ∧
      (∀ i : Fin 4, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∫ u in (0 : ℝ)..t, x i u) ≤ ∫ u in (0 : ℝ)..t, X u) ∧
      (∀ i : Fin 4, gridPrim c Xv (Fin.last N) - gridPrim c (xv i) (Fin.last N) ≤ 2 * ε) ∧
      (∀ i : Fin 4, ∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c (xv i) r.castSucc) *
        gridJump Xv r ≤ 80 * ε ^ (1 / 3 : ℝ)) ∧
      (∀ d ∈ ({1, 2, 3, 4} : Finset ℕ),
        |(∫ t in (0 : ℝ)..1, X t ^ d) - midpointMoment d s| ≤ 700 * ε ^ (1 / 3 : ℝ)) ∧
      orderedInc1 X ≤ targetD 1 s + 700 * ε ^ (1 / 3 : ℝ) ∧
      orderedInc3 X X X ≤ targetD 3 s + 700 * ε ^ (1 / 3 : ℝ) ∧
      ∀ i : Fin 4,
        2 * (∫ t in (0 : ℝ)..1, ((∫ u in (0 : ℝ)..t, X u) - ∫ u in (0 : ℝ)..t, x i u)) ≤
          orderedInc1 (x i) - orderedInc1 X + 2 * ε := by
  obtain ⟨X, N, hN, c, xv, Xv, hX, hc0, hc1, hc, hmx, hmX, hdom_int, hP⟩ :=
    exists_common_max_grid x hx
  have hε3 : ε ≤ ε ^ (1 / 3 : ℝ) := by
    calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ ≤ ε ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by norm_num)
  have hdom : ∀ i : Fin 4, ∀ k : Fin (N + 1), gridPrim c (xv i) k ≤ gridPrim c Xv k := by
    intro i k; rw [hP k]; fin_cases i
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hFi_end : ∀ i : Fin 4, gridPrim c (xv i) (Fin.last N) = ∫ t in (0 : ℝ)..1, x i t :=
    fun i => by rw [← grid_integral_knot hc0 hc.monotone (hmx i).2.2 (Fin.last N), hc1]
  have hM1 : ∀ i : Fin 4, |gridPrim c (xv i) (Fin.last N) - midpointMoment 1 s| ≤ ε := fun i => by
    have h := hM {i} (Finset.singleton_nonempty i)
    simp only [Finset.prod_singleton, Finset.card_singleton] at h
    rwa [hFi_end i]
  have hend : ∀ i l : Fin 4,
      |gridPrim c (xv i) (Fin.last N) - gridPrim c (xv l) (Fin.last N)| ≤ 2 * ε := fun i l => by
    have h1 := abs_le.1 (hM1 i)
    have h2 := abs_le.1 (hM1 l)
    rw [abs_le]; constructor <;> linarith
  have hP_end : ∀ i : Fin 4,
      gridPrim c Xv (Fin.last N) - gridPrim c (xv i) (Fin.last N) ≤ 2 * ε := by
    intro i
    rw [hP (Fin.last N)]
    have hle : ∀ l : Fin 4, gridPrim c (xv l) (Fin.last N) ≤
        gridPrim c (xv i) (Fin.last N) + 2 * ε := fun l => by
      linarith [(abs_le.1 (hend l i)).2]
    have hmax : max (max (gridPrim c (xv 0) (Fin.last N)) (gridPrim c (xv 1) (Fin.last N)))
        (max (gridPrim c (xv 2) (Fin.last N)) (gridPrim c (xv 3) (Fin.last N))) ≤
        gridPrim c (xv i) (Fin.last N) + 2 * ε :=
      max_le (max_le (hle 0) (hle 1)) (max_le (hle 2) (hle 3))
    linarith
  have hmarkov : ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
      ∑ r : Fin N, gridJump (xv j) r *
        (gridPrim c (xv i) r.castSucc - gridPrim c (xv l) r.castSucc) ^ 2 ≤ 3 * ε := by
    intro i j l hij hil hjl
    have hTc := grid_primitiveContrast_eq hc0 hc1 hc (hmx i) (hmx j) (hmx l)
    have hTj : primitiveContrast (x j) (fun t => x i t - x l t) ≤ ε := hT i j l hij hil hjl
    have hjsum : ∑ r : Fin N, gridJump (xv j) r ≤ 1 := gridJump_sum_le_one (hmx j).2.1 hN
    have hpt : ∀ r : Fin N, gridJump (xv j) r *
        (gridPrim c (xv i) r.castSucc - gridPrim c (xv l) r.castSucc) ^ 2 ≤
        gridJump (xv j) r * (gridPrim c (xv i) r.castSucc - gridPrim c (xv l) r.castSucc) *
          ((gridPrim c (xv i) r.castSucc - gridPrim c (xv l) r.castSucc) -
            (gridPrim c (xv i) (Fin.last N) - gridPrim c (xv l) (Fin.last N))) +
        2 * ε * gridJump (xv j) r := by
      intro r
      have hjnn : 0 ≤ gridJump (xv j) r := gridJump_nonneg (hmx j).1 r
      have hDi := gridPrim_mem_Icc hc0 hc1 hc (hmx i).2.1 r.castSucc
      have hDl := gridPrim_mem_Icc hc0 hc1 hc (hmx l).2.1 r.castSucc
      have hDr : |gridPrim c (xv i) r.castSucc - gridPrim c (xv l) r.castSucc| ≤ 1 :=
        abs_le.2 ⟨by linarith [hDi.1, hDl.2], by linarith [hDi.2, hDl.1]⟩
      have hprod : (gridPrim c (xv i) r.castSucc - gridPrim c (xv l) r.castSucc) *
          (gridPrim c (xv i) (Fin.last N) - gridPrim c (xv l) (Fin.last N)) ≤ 2 * ε := by
        calc _ ≤ |(gridPrim c (xv i) r.castSucc - gridPrim c (xv l) r.castSucc) *
              (gridPrim c (xv i) (Fin.last N) - gridPrim c (xv l) (Fin.last N))| := le_abs_self _
          _ = |gridPrim c (xv i) r.castSucc - gridPrim c (xv l) r.castSucc| *
              |gridPrim c (xv i) (Fin.last N) - gridPrim c (xv l) (Fin.last N)| := abs_mul _ _
          _ ≤ 1 * (2 * ε) := mul_le_mul hDr (hend i l) (abs_nonneg _) zero_le_one
          _ = 2 * ε := one_mul _
      nlinarith [mul_le_mul_of_nonneg_left hprod hjnn]
    calc ∑ r : Fin N, gridJump (xv j) r *
          (gridPrim c (xv i) r.castSucc - gridPrim c (xv l) r.castSucc) ^ 2
        ≤ ∑ r : Fin N, (gridJump (xv j) r *
            (gridPrim c (xv i) r.castSucc - gridPrim c (xv l) r.castSucc) *
            ((gridPrim c (xv i) r.castSucc - gridPrim c (xv l) r.castSucc) -
              (gridPrim c (xv i) (Fin.last N) - gridPrim c (xv l) (Fin.last N))) +
            2 * ε * gridJump (xv j) r) := Finset.sum_le_sum fun r _ => hpt r
      _ = primitiveContrast (x j) (fun t => x i t - x l t) +
            2 * ε * ∑ r : Fin N, gridJump (xv j) r := by
          rw [Finset.sum_add_distrib, ← hTc, ← Finset.mul_sum]
      _ ≤ ε + 2 * ε * 1 := by nlinarith [hε.1]
      _ = 3 * ε := by ring
  obtain ⟨hcross, henv⟩ := grid_markov_and_chord_bounds hN hc0 hc1 hc
    (fun i => (hmx i).1) (fun i => (hmx i).2.1) hmX.1 hmX.2.1 hP hε hend hmarkov
  have hcross' : ∀ i j : Fin 4, i ≠ j →
      ∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c (xv i) r.castSucc) *
        gridJump (xv j) r ≤ 30 * ε ^ (1 / 3 : ℝ) := fun i j hij => by
    simpa [mul_comm] using hcross i j hij
  have henv' : ∀ i : Fin 4,
      ∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c (xv i) r.castSucc) *
        gridJump Xv r ≤ 80 * ε ^ (1 / 3 : ℝ) := fun i => by
    simpa [mul_comm] using henv i
  have hstep3 : ∀ (i : Fin 4) {gv hv : Fin N → ℝ} {g h : ℝ → ℝ},
      MatchesGrid c gv g → MatchesGrid c hv h →
      |orderedInc3 X g h - orderedInc3 (x i) g h| ≤
        2 * ε + 2 * ∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c (xv i) r.castSucc) *
          (gridJump gv r + gridJump hv r) := fun i gv hv g h hmg hmh => by
    linarith [(grid_replace_bounds hN hc0 hc1 hc hmX (hmx i) (hdom i)).2 hmg hmh, hP_end i]
  have hprim_bound : ∀ i : Fin 4,
      2 * (∫ t in (0 : ℝ)..1, ((∫ u in (0 : ℝ)..t, X u) - ∫ u in (0 : ℝ)..t, x i u)) ≤
        orderedInc1 (x i) - orderedInc1 X + 2 * ε := by
    intro i
    have h1 := grid_orderedInc1_eq hc0 hc1 hc (hmx i)
    have h2 := grid_orderedInc1_eq hc0 hc1 hc hmX
    have hx_int : IntervalIntegrable (x i) volume 0 1 :=
      ((hx i).1.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    have hX_int : IntervalIntegrable X volume 0 1 :=
      (hX.1.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    have hFc : ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, x i u) (uIcc (0 : ℝ) 1) :=
      intervalIntegral.continuousOn_primitive_interval' hx_int left_mem_uIcc
    have hPc : ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, X u) (uIcc (0 : ℝ) 1) :=
      intervalIntegral.continuousOn_primitive_interval' hX_int left_mem_uIcc
    rw [intervalIntegral.integral_sub hPc.intervalIntegrable hFc.intervalIntegrable]
    linarith [hP_end i]
  refine ⟨X, N, hN, c, xv, Xv, hX, hc0, hc1, hc, hmx, hmX, hdom_int, hP_end, henv',
    grid_moments_of_bounds (target := fun d => midpointMoment d s) hN hc0 hc1 hc
      hmx hmX hdom hε hM hP_end hcross' henv', ?_, ?_,
    hprim_bound⟩
  · have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, ((∫ u in (0 : ℝ)..t, X u) - ∫ u in (0 : ℝ)..t, x 0 u) :=
      intervalIntegral.integral_nonneg zero_le_one fun t ht => sub_nonneg.2 (hdom_int 0 t ht)
    linarith [hprim_bound 0, hI1, hε3, hε.1]
  · have hs1 := hstep3 0 (hmx 1) (hmx 2)
    have hs2 := hstep3 1 hmX (hmx 2)
    have hs3 := hstep3 2 hmX hmX
    have hsum1 : ∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c (xv 0) r.castSucc) *
        (gridJump (xv 1) r + gridJump (xv 2) r) ≤ 60 * ε ^ (1 / 3 : ℝ) := by
      simp only [mul_add, Finset.sum_add_distrib]
      linarith [hcross' 0 1 (by decide), hcross' 0 2 (by decide)]
    have hsum2 : ∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c (xv 1) r.castSucc) *
        (gridJump Xv r + gridJump (xv 2) r) ≤ 110 * ε ^ (1 / 3 : ℝ) := by
      simp only [mul_add, Finset.sum_add_distrib]
      linarith [henv' 1, hcross' 1 2 (by decide)]
    have hsum3 : ∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c (xv 2) r.castSucc) *
        (gridJump Xv r + gridJump Xv r) ≤ 160 * ε ^ (1 / 3 : ℝ) := by
      simp only [mul_add, Finset.sum_add_distrib]
      linarith [henv' 2]
    have c1 : orderedInc3 (x 1) X (x 2) = orderedInc3 X (x 1) (x 2) := orderedInc3_comm_left _ _ _
    have c2 : orderedInc3 (x 2) X X = orderedInc3 X X (x 2) := by
      rw [orderedInc3_comm_left, orderedInc3_comm_right]
    have a1 := (abs_le.1 hs1).2
    have a2 := (abs_le.1 hs2).2
    have a3 := (abs_le.1 hs3).2
    linarith [hI3 0 1 2 (by decide) (by decide) (by decide), c1, c2, hε3, hε.1]

/-- **Four-profile spline stability**:
for four nondecreasing finite step profiles `x : Fin 4 → ℝ → ℝ`, `0 < s ≤ 1`, `0 < ε ≤ 1`,
satisfying the mixed-moment, ordered-increment, and contrast bounds with `δ = ε ^ (1 / 6) ≤ c s⁸`,
there is an integer `k ≥ 1` such that `|1 / s - k| + max_i ‖x_i - X_k‖₁ ≤ C δ s⁻³`. -/
theorem midpoint_four_stability :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ (x : Fin 4 → ℝ → ℝ), (∀ i, IsStepProfile (x i)) →
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) 1,
        ε ^ (1 / 6 : ℝ) ≤ c * s ^ 8 →
        (∀ B : Finset (Fin 4), B.Nonempty →
          |(∫ t in (0 : ℝ)..1, ∏ i ∈ B, x i t) - midpointMoment B.card s| ≤ ε) →
        (∀ i : Fin 4, orderedInc1 (x i) ≤ targetD 1 s + ε) →
        (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
          orderedInc3 (x i) (x j) (x l) ≤ targetD 3 s + ε) →
        (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
          primitiveContrast (x j) (fun t => x i t - x l t) ≤ ε) →
        ∃ k : ℕ, 0 < k ∧ ∀ i : Fin 4,
          |1 / s - (k : ℝ)| + ∫ t in (0 : ℝ)..1, |x i t - midpointProfile k t| ≤
            C * ε ^ (1 / 6 : ℝ) / s ^ 3 := by
  let C0 : ℝ := 700
  have hC0_ge : 1 ≤ C0 := by norm_num [C0]
  obtain ⟨c1, C1, hc1, hC1, hsingle⟩ := midpoint_single_stability
  have hC0_pos : 0 < C0 := zero_lt_one.trans_le hC0_ge
  let c : ℝ := min (c1 / Real.sqrt C0) (1 / 2)
  have hc_pos : 0 < c := lt_min (div_pos hc1 (Real.sqrt_pos.2 hC0_pos)) (by norm_num)
  let C : ℝ := C1 * Real.sqrt C0 + 3 + 303 * C0
  refine ⟨c, C, hc_pos, by positivity, fun x hx s hs ε hε hsmall hM hI1 hI3 hT => ?_⟩
  obtain ⟨X, _, _, _, _, _, hX, -, -, -, -, -, hFP, -, -, hXM, hXI1, hXI3, hprim⟩ :=
    exists_common_profile_of_four hx hε hM (hI1 0) hI3 hT
  set δ := ε ^ (1 / 6 : ℝ)
  set η := C0 * ε ^ (1 / 3 : ℝ)
  have hδpos : 0 < δ := Real.rpow_pos_of_pos hε.1 _
  have hηpos : 0 < η := mul_pos hC0_pos (Real.rpow_pos_of_pos hε.1 _)
  have hδsq : δ ^ 2 = ε ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.1.le]
    norm_num
  have hsqrtη : Real.sqrt η = Real.sqrt C0 * δ := by
    rw [show η = C0 * δ ^ 2 by rw [hδsq], Real.sqrt_mul hC0_pos.le, Real.sqrt_sq hδpos.le]
  have hs5 : s ^ 8 ≤ s ^ 5 := pow_le_pow_of_le_one hs.1.le hs.2 (by norm_num)
  have hηsmall : Real.sqrt η ≤ c1 * s ^ 5 := by
    rw [hsqrtη]
    calc Real.sqrt C0 * δ ≤ Real.sqrt C0 * (c * s ^ 8) :=
          mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt C0 * ((c1 / Real.sqrt C0) * s ^ 5) := by
          gcongr
          exact min_le_left _ _
      _ = c1 * s ^ 5 := by field_simp [(Real.sqrt_pos.2 hC0_pos).ne']
  obtain ⟨k, hk, hXstab⟩ := hsingle X hX s hs η hηpos hηsmall hXM hXI1 hXI3
  have hI1_low := (profile_energy_bounds hX hs hηpos hXM hXI1 hXI3).1
  have hε_le_η : ε ≤ η := by
    have h1 : ε ≤ ε ^ (1 / 3 : ℝ) := by
      calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
        _ ≤ ε ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by norm_num)
    calc ε ≤ ε ^ (1 / 3 : ℝ) := h1
      _ ≤ C0 * ε ^ (1 / 3 : ℝ) := le_mul_of_one_le_left (Real.rpow_nonneg hε.1.le _) hC0_ge
  refine ⟨k, hk, fun i => ?_⟩
  set b := δ / s
  have hb0 : 0 < b := div_pos hδpos hs.1
  have hb1 : b < 1 := by
    have hs7 : s ^ 8 ≤ s := by
      calc s ^ 8 = s * s ^ 7 := by ring
        _ ≤ s * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hs.1.le hs.2) hs.1.le
        _ = s := mul_one s
    have hδlt : δ < s := by
      calc δ ≤ c * s ^ 8 := hsmall
        _ ≤ (1 / 2) * s := mul_le_mul (min_le_right _ _) hs7 (pow_nonneg hs.1.le _) (by norm_num)
        _ < s := by linarith only [hs.1]
    exact (div_lt_one hs.1).2 hδlt
  have hprim_i : 2 * (∫ t in (0 : ℝ)..1, ((∫ u in (0 : ℝ)..t, X u) - ∫ u in (0 : ℝ)..t, x i u)) ≤
      303 * η / s ^ 2 := by
    have hs2_le : s ^ 2 ≤ 1 := pow_le_one₀ hs.1.le hs.2
    have h3η : 3 * η ≤ 3 * η / s ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hs.1)]
      exact mul_le_of_le_one_right (by positivity) hs2_le
    have hsum_frac : 300 * η / s ^ 2 + 3 * η / s ^ 2 = 303 * η / s ^ 2 := by ring
    linarith only [hprim i, hI1 i, hI1_low, hε_le_η, hsum_frac, h3η]
  have hl1_xi : ∫ t in (0 : ℝ)..1, |x i t - X t| ≤ (3 + 303 * C0) * δ / s := by
    have hfa := integral_abs_sub_le_of_primitive_sub (hx i) hX (hFP i) hb0 hb1
    have hdiv : 2 * (∫ t in (0 : ℝ)..1, ((∫ u in (0 : ℝ)..t, X u) - ∫ u in (0 : ℝ)..t, x i u)) /
        b ≤ 303 * C0 * δ / s := by
      calc _ ≤ (303 * η / s ^ 2) / (δ / s) := div_le_div_of_nonneg_right hprim_i hb0.le
        _ = 303 * C0 * δ / s := by
            rw [show η = C0 * δ ^ 2 by rw [hδsq]]
            field_simp [hs.1.ne', hδpos.ne']
    calc ∫ t in (0 : ℝ)..1, |x i t - X t|
        ≤ 3 * (δ / s) + 303 * C0 * δ / s := hfa.trans (add_le_add le_rfl hdiv)
      _ = (3 + 303 * C0) * δ / s := by ring
  have htri : ∫ t in (0 : ℝ)..1, |x i t - midpointProfile k t| ≤
      (∫ t in (0 : ℝ)..1, |x i t - X t|) + ∫ t in (0 : ℝ)..1, |X t - midpointProfile k t| := by
    have hxi_int := (hx i).intervalIntegrable
    have hX_int := hX.intervalIntegrable
    have hmid_int : IntervalIntegrable (midpointProfile k) volume 0 1 :=
      (midpointProfile_monotone hk).intervalIntegrable
    have hint1 : IntervalIntegrable (fun t => |x i t - X t|) volume 0 1 :=
      (hxi_int.sub hX_int).abs
    have hint2 : IntervalIntegrable (fun t => |X t - midpointProfile k t|) volume 0 1 :=
      (hX_int.sub hmid_int).abs
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_mono_on zero_le_one (hxi_int.sub hmid_int).abs
      (hint1.add hint2) fun t _ => abs_sub_le (x i t) (X t) (midpointProfile k t)
  have hinv_le : δ / s ≤ δ / s ^ 3 := by
    refine div_le_div_of_nonneg_left hδpos.le (pow_pos hs.1 3) ?_
    calc s ^ 3 = s * s ^ 2 := by ring
      _ ≤ s * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hs.1.le hs.2) hs.1.le
      _ = s := mul_one s
  have hcoeff_nn : 0 ≤ 3 + 303 * C0 := by positivity
  calc |1 / s - (k : ℝ)| + ∫ t in (0 : ℝ)..1, |x i t - midpointProfile k t|
      ≤ (|1 / s - (k : ℝ)| + ∫ t in (0 : ℝ)..1, |X t - midpointProfile k t|) +
          ∫ t in (0 : ℝ)..1, |x i t - X t| := by linarith only [htri]
    _ ≤ C1 * Real.sqrt η / s ^ 3 + (3 + 303 * C0) * δ / s := add_le_add hXstab hl1_xi
    _ ≤ C1 * (Real.sqrt C0 * δ) / s ^ 3 + (3 + 303 * C0) * (δ / s ^ 3) := by
        rw [hsqrtη, mul_div_assoc (3 + 303 * C0)]
        gcongr
    _ = C * δ / s ^ 3 := by simp only [C]; ring

end Percolation
