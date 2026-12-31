/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Step.Sound.Recover

/-!
# Contacts before attaching one star

The same calibration argument works on the dependent arm alphabet of every centre. Its
conclusion bounds contacts with any of the centre's own arms before its star is restored.
See `GUIDE.md` §10, bond pairs.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair.StepTemplate.RecoveredStep

variable {G : StepGeom} {T : StepTemplate G} {ε : ℚ} {μ : G.PreLaw} {d : ℝ}
variable (R : RecoveredStep T ε μ d)

/-- Law before attaching the stars with centres in `S`. -/
noncomputable def omitStars (S : Set G.Center) := G.without R.base R.q S

/-- Every intermediate law is a bond law. -/
theorem omit_bond (S : Set G.Center) : R.omitStars S ∈ bondLaws G.KStruct :=
  G.without_mem_bondLaws R.bond R.bias S

/-- Every intermediate law is nonnegative. -/
theorem omit_nonneg (S : Set G.Center) (π : Setoid G.KStruct) : 0 ≤ R.omitStars S π :=
  nonneg_of_mem_bondClosure (bondLaws_subset_bondClosure _ (R.omit_bond S)) π

/-- Every intermediate law has mass one. -/
theorem sum_omit (S : Set G.Center) : ∑ π, R.omitStars S π = 1 :=
  sum_eq_one_of_mem_bondClosure (bondLaws_subset_bondClosure _ (R.omit_bond S))

/-- Recovered biases at a single centre. -/
theorem arm_isBias (w : G.Center) : IsBias (G.armRate R.q w) := fun i => R.bias ⟨w, i⟩

/-- Restoring a star costs at most half the old pair product in total arm rate. -/
theorem sum_arm_le_half (w : G.Center) : ∑ i, G.armRate R.q w i ≤ G.p0Val μ / 2 := by
  refine (sum_le_sum fun i _ => R.upper w i).trans ?_
  rw [← Finset.mul_sum]
  linarith only [R.checks.rate_lt w]

private theorem small_total {n m : ℝ} (hn : 0 < n) (hm : n ≤ m) :
    n * (2 * (1 / (100 * m ^ 2))) ≤ 1 / (16 * n) := by
  have hm' := hn.trans_le hm
  field_simp
  nlinarith only [sq_nonneg m, pow_le_pow_left₀ hn.le hm 2]

/-- The actual rates lie in the range of the calibration theorem. -/
theorem sum_arm_le (w : G.Center) :
    ∑ i, G.armRate R.q w i ≤ 1 / (16 * (Fintype.card (G.Arm w) : ℝ)) := by
  have hi (i) : G.armRate R.q w i ≤ 2 * (1 / (100 * ((G.m + 1 : ℕ) : ℝ) ^ 2)) := by
    refine (R.upper w i).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    have hb := T.bias_mem_Icc R.checks.tau_mem ⟨w, i⟩
    refine (pow_le_of_le_one hb.1 (hb.2.trans (by norm_num)) (by decide : (3 : ℕ) ≠ 0)).trans ?_
    exact (mul_le_of_le_one_right (T.pathD_pos _).le R.checks.tau_mem.2).trans (T.bounds _).2.le
  refine (sum_le_sum fun i _ => hi i).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact small_total (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_le.mpr ((G.card_arm_le w).trans (Nat.le_succ _)))

/-- A weaker total rate bound suffices for the Lipschitz estimates. -/
theorem sum_arm_le_quarter (w : G.Center) : ∑ i, G.armRate R.q w i ≤ 1 / 4 := by
  have hn : (1 : ℝ) ≤ Fintype.card (G.Arm w) := Nat.one_le_cast.mpr Fintype.card_pos
  exact (R.sum_arm_le w).trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [hn]))

/-- Bound the total variation of the rates by the number of arms times the pointwise error. -/
theorem arm_error (w : G.Center) :
    ∑ i, |G.armRate R.q w i - T.rate w (G.tau μ) i| ≤ G.m * (108 * T.tolerance ε μ) := by
  refine (sum_le_sum fun i _ => R.dist w i).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.card_arm_le w))
    (mul_nonneg (by norm_num) R.checks.tol_pos.le)

private theorem star_error (w : G.Center) :
    |starPsi univ (T.rate w (G.tau μ)) (lawComap (G.armPre w) μ) -
      starPsi univ (G.armRate R.q w) (lawComap (G.armPre w) μ)| ≤
        10 * G.m * (G.m * (108 * T.tolerance ε μ)) := by
  have hν := bondLaws_subset_bondClosure _ (lawComap_mem_bondLaws (G.armPre w) R.checks.bond)
  have hl := l1Norm_eq_one_of_nonneg_sum (nonneg_of_mem_bondClosure hν)
    (sum_eq_one_of_mem_bondClosure hν)
  rw [abs_sub_comm]
  refine (abs_starPsi_sub_le univ (R.arm_isBias w) (T.rate_isBias w R.checks.tau_mem)
    (R.sum_arm_le_quarter w) (T.sum_rate_le_quarter w R.checks.tau_mem) hl.le).trans ?_
  rw [card_univ]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (G.card_arm_le w)) (by norm_num))
    (R.arm_error w) (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)

private theorem calibrated (w : G.Center) :
    lawProb (lawComap (G.place w) (R.omitStars {w})) {π | ∃ i, π none (some i)} / 2 ≤
      (∑ i, connProb μ (G.center w) (G.armPre w i)) -
        starPsi univ (G.armRate R.q w) (lawComap (G.armPre w) μ) := by
  have h := starPsi_calibration_sound (lawComap_nonneg (G.place w) (R.omit_nonneg {w}))
    (by rw [sum_lawComap, R.sum_omit]) (R.arm_isBias w) (R.sum_arm_le w)
  dsimp only [omitStars] at h
  rw [← G.trace_singleton, ← R.trace, ← lawComap_comp, ← lawComap_comp] at h
  simp only [connProb_lawComap] at h
  exact h

/-- Constant controlling pre-existing contacts with the arms. -/
noncomputable def contactCost (G : StepGeom) : ℝ := 2 + 2160 * (G.m : ℝ) ^ 2

/-- The contact constant is positive. -/
theorem contactCost_pos (G : StepGeom) : 0 < contactCost G := by unfold contactCost; positivity

/-- Any specific arm is unlikely to meet its centre before the corresponding star is added. -/
theorem precontact (w : G.Center) (i : G.Arm w) :
    connProb (R.omitStars {w}) (.inr w) (.inl (G.armEmb w i)) ≤
      contactCost G * T.tolerance ε μ := by
  have hle := lawProb_mono (lawComap_nonneg (G.place w) (R.omit_nonneg {w}))
    (show {π : Setoid (Option (G.Arm w)) | π none (some i)} ⊆ {π | ∃ j, π none (some j)} from
      fun _ h => ⟨i, h⟩)
  rw [← connProb_def, connProb_lawComap] at hle
  have hc := R.checks.calibration_lt w
  unfold calibration at hc
  change connProb (R.omitStars {w}) (G.place w none) (G.place w (some i)) ≤ _
  unfold contactCost
  linarith only [hle, R.calibrated w, hc, (abs_le.mp (R.star_error w)).2]

end Percolation.BondPair.StepTemplate.RecoveredStep
