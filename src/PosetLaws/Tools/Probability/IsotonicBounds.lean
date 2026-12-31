/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Probability.IsotonicProjection
public import BernoulliCube.Product
public import BernoulliCube.Event

/-!
# Bounds and level calibration of the isotonic projection

Tool on Mathlib and BernoulliCube. Outline: GUIDE.md §12 (with the projection of §6.5).

Statements in words, for the least-squares projection `P = isoProj p` onto the increasing
functions of a full-support Bernoulli cube:
* *calibration on levels* (`bernExp_isoProj_mul_comp`): `E[P y · ψ(P y)] = E[y · ψ(P y)]` for
  every `ψ : ℝ → ℝ`; in particular the projection and the data have the same integral over every
  level set of the projection;
* *bounds* (`bernExp_le_isoProj_of_antitone`, `isoProj_le_bernExp_of_antitone`): data above
  (below) antitone data `z` project above (below) the mean of `z`; in particular a constant bound
  on the data passes to the projection (`le_isoProj_of_le`, `isoProj_le_of_le`). More sharply
  (`isoProj_le_of_forall_isUpperSet`), if `E[(y - M) 1_U] ≤ 0` for every up-set `U`, then
  `P y ≤ M`, and dually on down-sets (`le_isoProj_of_forall_isLowerSet`). The proof calibrates on
  the up-set `{P y > M}`, which then has mass zero;
* *cuts to a down-set* `L`: for increasing nonnegative `y`, `P(y 1_L) ≤ y`
  (`isoProj_mul_indicator_le`); for data `0 ≤ y ≤ M`, `P(y 1_L) ≤ M P(L)`
  (`isoProj_mul_indicator_le_mul`), since `M 1_L` is decreasing and projects to its mean; and
  against an increasing `V`, `E[P(y 1_L) V] ≤ E[y V] - E[y 1_{Lᶜ}] E V`
  (`bernExp_isoProj_mul_indicator_mul_le`), the covariance contraction (`contraction`) with
  `f = y` and `g = y 1_{Lᶜ}`.
-/

@[expose] public section

namespace PosetLaws.Tools

open BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

/-! ### Calibration on levels and bounds -/

/-- Calibration on the levels of the projection: the projection and its data have the same
integral against every function of the projection. -/
theorem bernExp_isoProj_mul_comp (hp : FullSupport p) (y : (ι → Bool) → ℝ) (ψ : ℝ → ℝ) :
    bernExp p (fun x => isoProj p y x * ψ (isoProj p y x)) =
      bernExp p (fun x => y x * ψ (isoProj p y x)) := by
  have h := bernExp_sub_isoProj_mul_comp hp y ψ
  simp only [sub_mul, bernExp_sub] at h
  linarith

/-- Data above antitone data `z` project above the mean of `z`, which is the projection
of `z`. -/
theorem bernExp_le_isoProj_of_antitone (hp : FullSupport p) {y z : (ι → Bool) → ℝ}
    (hz : Antitone z) (h : ∀ x, z x ≤ y x) (x : ι → Bool) : bernExp p z ≤ isoProj p y x := by
  simpa [isoProj_of_antitone hp hz] using isoProj_mono hp h x

/-- Data below antitone data `z` project below the mean of `z`, which is the projection
of `z`. -/
theorem isoProj_le_bernExp_of_antitone (hp : FullSupport p) {y z : (ι → Bool) → ℝ}
    (hz : Antitone z) (h : ∀ x, y x ≤ z x) (x : ι → Bool) : isoProj p y x ≤ bernExp p z := by
  simpa [isoProj_of_antitone hp hz] using isoProj_mono hp h x

/-- A lower bound on the data passes to the projection. -/
theorem le_isoProj_of_le (hp : FullSupport p) {y : (ι → Bool) → ℝ} {m : ℝ}
    (h : ∀ x, m ≤ y x) (x : ι → Bool) : m ≤ isoProj p y x := by
  simpa only [bernExp_const] using bernExp_le_isoProj_of_antitone hp antitone_const h x

/-- An upper bound on the data passes to the projection. -/
theorem isoProj_le_of_le (hp : FullSupport p) {y : (ι → Bool) → ℝ} {M : ℝ}
    (h : ∀ x, y x ≤ M) (x : ι → Bool) : isoProj p y x ≤ M := by
  simpa only [bernExp_const] using isoProj_le_bernExp_of_antitone hp antitone_const h x

/-- If the data exceed `M` by a nonpositive integral on every upper set, the projection is at
most `M`. -/
theorem isoProj_le_of_forall_isUpperSet (hp : FullSupport p) {y : (ι → Bool) → ℝ} {M : ℝ}
    (h : ∀ U : Set (ι → Bool), IsUpperSet U →
      bernExp p (fun x => (y x - M) * U.indicator 1 x) ≤ 0)
    (x : ι → Bool) : isoProj p y x ≤ M := by
  by_contra! hx
  set U : Set (ι → Bool) := {z | M < isoProj p y z} with hU_def
  have hU : IsUpperSet U := fun a b hab ha => lt_of_lt_of_le ha (monotone_isoProj hp y hab)
  have hind : ∀ z, U.indicator (1 : (ι → Bool) → ℝ) z = if M < isoProj p y z then 1 else 0 :=
    fun z => by simp [hU_def, Set.indicator_apply]
  -- calibrate on `U`, where `P y - M > 0`; then `U ∋ x` has positive mass
  have hcal := bernExp_isoProj_mul_comp hp y fun t => if M < t then 1 else 0
  have hpos : 0 < bernExp p (fun z => (isoProj p y z - M) * U.indicator 1 z) :=
    bernExp_pos hp (fun z => by rw [hind]; split_ifs <;> linarith) (x₀ := x)
      (by rw [hind, ite_eq_left hx]; linarith)
  have hU0 := h U hU
  simp only [sub_mul, bernExp_sub, bernExp_const_mul, hind] at hpos hU0
  linarith

/-- If the data exceed `m` by a nonnegative integral on every lower set, the projection is at
least `m`. -/
theorem le_isoProj_of_forall_isLowerSet (hp : FullSupport p) {y : (ι → Bool) → ℝ} {m : ℝ}
    (h : ∀ L : Set (ι → Bool), IsLowerSet L →
      0 ≤ bernExp p (fun x => (y x - m) * L.indicator 1 x))
    (x : ι → Bool) : m ≤ isoProj p y x := by
  by_contra! hx
  set L : Set (ι → Bool) := {z | isoProj p y z < m} with hL_def
  have hL : IsLowerSet L := fun a b hba ha => lt_of_le_of_lt (monotone_isoProj hp y hba) ha
  have hind : ∀ z, L.indicator (1 : (ι → Bool) → ℝ) z = if isoProj p y z < m then 1 else 0 :=
    fun z => by simp [hL_def, Set.indicator_apply]
  -- calibrate on `L`, where `m - P y > 0`; then `L ∋ x` has positive mass
  have hcal := bernExp_isoProj_mul_comp hp y fun t => if t < m then 1 else 0
  have hpos : 0 < bernExp p (fun z => (m - isoProj p y z) * L.indicator 1 z) :=
    bernExp_pos hp (fun z => by rw [hind]; split_ifs <;> linarith) (x₀ := x)
      (by rw [hind, ite_eq_left hx]; linarith)
  have hL0 := h L hL
  simp only [sub_mul, bernExp_sub, bernExp_const_mul, hind] at hpos hL0
  linarith

/-! ### Cuts to a down-set -/

/-- Cutting nonnegative data to a set does not raise the projection of increasing data. -/
theorem isoProj_mul_indicator_le (hp : FullSupport p) {y : (ι → Bool) → ℝ} (hy : Monotone y)
    (hy0 : ∀ x, 0 ≤ y x) (L : Set (ι → Bool)) (x : ι → Bool) :
    isoProj p (fun z => y z * L.indicator 1 z) x ≤ y x := by
  have hle : ∀ z, y z * L.indicator 1 z ≤ y z := by
    intro z
    by_cases hz : z ∈ L <;> simp [hz, hy0 z]
  have h := isoProj_mono hp hle x
  rwa [isoProj_of_monotone hp hy] at h

/-- Data at most `M ≥ 0` cut to a lower set `L` project below `M P(L)`. -/
theorem isoProj_mul_indicator_le_mul (hp : FullSupport p) {y : (ι → Bool) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hy : ∀ x, y x ≤ M) {L : Set (ι → Bool)} (hL : IsLowerSet L) (x : ι → Bool) :
    isoProj p (fun z => y z * L.indicator 1 z) x ≤ M * bernProb p L := by
  have hle : ∀ z, y z * L.indicator 1 z ≤ M * L.indicator 1 z := by
    intro z
    by_cases hz : z ∈ L
    · simpa [hz] using hy z
    · simp [hz]
  calc isoProj p (fun z => y z * L.indicator 1 z) x
      ≤ bernExp p (fun z => M * L.indicator 1 z) :=
        isoProj_le_bernExp_of_antitone hp (hL.antitone_indicator_one.const_mul hM) hle x
    _ = M * bernProb p L := by
      rw [bernExp_const_mul, bernProb_def]

/-- **Cut to a lower set, upper comparison.** For increasing nonnegative `y`, a lower set `L`
and increasing `V`, `E[P(y 1_L) V] ≤ E[y V] - E[y 1_{Lᶜ}] E[V]`. -/
theorem bernExp_isoProj_mul_indicator_mul_le (hp : FullSupport p) {y V : (ι → Bool) → ℝ}
    (hy : Monotone y) (hy0 : ∀ x, 0 ≤ y x) {L : Set (ι → Bool)} (hL : IsLowerSet L)
    (hV : Monotone V) :
    bernExp p (fun x => isoProj p (fun z => y z * L.indicator 1 z) x * V x) ≤
      bernExp p (fun x => y x * V x) -
        (bernExp p y - bernExp p (fun x => y x * L.indicator 1 x)) * bernExp p V := by
  have hU : IsUpperSet Lᶜ := hL.compl
  have hg : Monotone (fun x => y x * Lᶜ.indicator 1 x) := by
    have e : (fun x => y x * Lᶜ.indicator (1 : (ι → Bool) → ℝ) x) = Lᶜ.indicator y := by
      funext x
      by_cases hx : x ∈ Lᶜ <;> simp [hx]
    rw [e]
    exact hU.monotone_indicator hy fun x _ => hy0 x
  have hfg : (fun x => y x - y x * Lᶜ.indicator (1 : (ι → Bool) → ℝ) x) =
      fun z => y z * L.indicator 1 z := by
    funext x
    by_cases hx : x ∈ L
    · simp [hx]
    · simp [hx]
  have hgh : bernExp p (fun x => y x * Lᶜ.indicator (1 : (ι → Bool) → ℝ) x) =
      bernExp p y - bernExp p (fun x => y x * L.indicator 1 x) := by
    rw [← bernExp_sub]
    exact bernExp_congr p fun x => by
      by_cases hx : x ∈ L <;> simp [hx]
  obtain ⟨_, c2, _⟩ := contraction hp hy hg hV
  rw [hfg] at c2
  rw [hgh] at c2
  have e : bernExp p (fun x => (y x - isoProj p (fun z => y z * L.indicator 1 z) x) * V x) =
      bernExp p (fun x => y x * V x) -
        bernExp p (fun x => isoProj p (fun z => y z * L.indicator 1 z) x * V x) := by
    rw [← bernExp_sub]
    exact bernExp_congr p fun x => by ring
  linarith

end PosetLaws.Tools
