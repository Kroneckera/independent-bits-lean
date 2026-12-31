/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Phase.Alternative
public import Percolation.Lattice.ShortStepsSubcritical
public import Percolation.Undecidability.Lattice.Tests.Readings

/-!
# What the acceptance of the tests means

Outline: `GUIDE.md` §10.13.

If a list of tests accepts the readings of a placement, then the real inequalities behind the
residuals hold. For each group of tests:

* `phase_of_accepts`: the bias is strictly between `0` and `p_c`, and the scale `w` bounds `B(p)`;
* `shortStepResidual_lt_one_of_accepts`, `div_two_lt_twoPoint_of_accepts`: the anchor passes its
  test, and the designated short pairs have `T > u / 2`;
* `supNorm_sub_le_stepBound`: the designated short pairs have length at most `stepBound d`;
* `ClockAt.accepts`: the clock is accepted;
* `ReaderAt.accepts`, `ReaderAt.isShort`: the reader is accepted, and its steps are short.
-/

@[expose] public section

open Finset

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval}

/-! ### The phase -/

/-- **Soundness of the phase test.** -/
theorem phase_of_accepts (hd : 2 ≤ d) {o : ℕ} {x : ℕ → Site d}
    (h : Accepts (phaseTests o d) (pairReading p x)) :
    (0 < p ∧ p < criticalBias d) ∧ (0 < (scaleForm o d).eval (pairReading p x) ∧
      (scaleForm o d).eval (pairReading p x) < 1 / 2) ∧
        subcriticalScale d p ≤ 1 / (scaleForm o d).eval (pairReading p x) := by
  rw [eval_scaleForm]
  refine lt_criticalBias_of_forall_lt_chainBound hd fun j hj => ?_
  have hmem := List.mem_map_of_mem
    (f := fun j => pairVar (o + 2) (o + 2 + phaseLength d) / boundForm o d j) (List.mem_range.2 hj)
  have hd₁ := (RatForm.defined_div.1 (h.defined hmem)).2.2
  have hlt := h.abs_eval_lt_one hmem
  rw [RatForm.eval_div, eval_boundForm, eval_pairVar] at hlt
  rw [eval_boundForm] at hd₁
  have h₀ : 0 ≤ chainBound p (x o) (x (o + 1)) (fun j => x (o + 2 + j)) j := by
    have := twoPoint_nonneg p (x o) (x (o + 1))
    have := sub_nonneg.2 (twoPoint_le_one p (x o) (x (o + 1)))
    have := twoPoint_nonneg p (x (o + 2 + j)) (x (o + 2 + (j + 1)))
    unfold chainBound anchorMass
    positivity
  rw [abs_of_nonneg (div_nonneg (twoPoint_nonneg p _ _) h₀),
    div_lt_one (h₀.lt_of_ne' hd₁)] at hlt
  exact hlt

/-! ### The anchor and the short pairs -/

/-- The anchor of an accepted placement passes the residual test of a short step. -/
theorem shortStepResidual_lt_one_of_accepts {o : ℕ} {x : ℕ → Site d}
    (h : Accepts (anchorTests o d) (pairReading p x)) : x o ≠ x (o + 1) ∧ x (o + 1) ≠ x (o + 2) ∧
      shortStepResidual p (x o) (x (o + 1)) (x (o + 2)) < 1 := by
  have hmem : ∀ r ∈ anchorTests o d, r.Defined (pairReading p x) ∧
      |r.eval (pairReading p x)| < 1 := fun r hr => ⟨h.defined hr, h.abs_eval_lt_one hr⟩
  simp only [anchorTests, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at hmem
  obtain ⟨⟨h₁, -⟩, ⟨h₂, -⟩, -, h₃⟩ := hmem
  have key : ∀ i j, (1 - pairVar i j).neZero.Defined (pairReading p x) → x i ≠ x j :=
    fun i j hij e => (RatForm.defined_neZero.1 hij).2 (by
      rw [RatForm.eval_sub RatForm.defined_one (defined_pairVar _ _ _), RatForm.eval_one,
        eval_pairVar, e, twoPoint_self, sub_self])
  refine ⟨key _ _ h₁, key _ _ h₂, lt_of_abs_lt (lt_of_eq_of_lt (congrArg _ ?_) h₃)⟩
  simp [shortStepResidual_def]

/-- A designated short pair of an accepted placement has `T > u / 2`. -/
theorem div_two_lt_twoPoint_of_accepts {o q : ℕ} (hq : q ≠ 0) {x : ℕ → Site d} {l : List (ℕ × ℕ)}
    (h : Accepts (shortTests o q l) (pairReading p x)) {e : ℕ × ℕ} (he : e ∈ l) :
    twoPoint p (x o) (x (o + 1)) / 2 < twoPoint p (x e.1) (x e.2) := by
  have hmem := List.mem_map_of_mem (f := fun e : ℕ × ℕ =>
    (pairVar o (o + 1) / (.const 2 * pairVar e.1 e.2)) ^ q) he
  have h₁ := h.defined hmem
  have h₂ := h.abs_eval_lt_one hmem
  simp only [RatForm.defined_pow hq, RatForm.defined_div, RatForm.eval_mul, RatForm.eval_const,
    eval_pairVar, ne_eq, mul_eq_zero, not_or] at h₁
  have hT : 0 < twoPoint p (x e.1) (x e.2) := (twoPoint_nonneg p _ _).lt_of_ne' h₁.2.2.2
  rw [RatForm.eval_pow, abs_pow, pow_lt_one_iff_of_nonneg (abs_nonneg _) hq, RatForm.eval_div,
    RatForm.eval_mul, RatForm.eval_const, eval_pairVar, eval_pairVar, Rat.cast_ofNat,
    abs_of_nonneg (div_nonneg (twoPoint_nonneg p _ _) (by positivity)),
    div_lt_one (by positivity)] at h₂
  linarith

/-- The bound for the short steps is at least `1`. -/
theorem one_le_stepBound (hd : 0 < d) : 1 ≤ stepBound d :=
  Nat.mul_pos (one_le_armConst d) (by positivity)

/-- **Designated short pairs are short.** Below the critical bias, if the anchor `a, b, c` passes
the test and `τ(a, b) / 2 < τ(x, y)`, then `|y - x| ≤ stepBound d`. -/
theorem supNorm_sub_le_stepBound (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d)
    {a b c x y : Site d} (hab : a ≠ b) (hbc : b ≠ c) (h : shortStepResidual p a b c < 1)
    (hxy : twoPoint p a b / 2 < twoPoint p x y) : supNorm (y - x) ≤ stepBound d := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  rcases le_total (p : ℝ) (subcriticalStepBias d) with hpb | hpb
  · have h₁ := oneNorm_sub_eq_one_of_le_subcriticalStepBias hd hp hpc hpb hab hbc h hne hxy
    exact ((supNorm_le_oneNorm _).trans h₁.le).trans (one_le_stepBound (by omega))
  · have h₁ := sq_subcriticalStepBias_lt hd hpc hpb hab hbc h
    set N : ℕ := 2 ^ 23 * d ^ 17 * 40 ^ (4 * d) with hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by positivity : 0 < N)
    have hb : ((subcriticalStepBias d : ℚ) : ℝ) = 1 / N := by
      simp only [subcriticalStepBias, hN, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_pow,
        Rat.cast_ofNat, Rat.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hb] at h₁
    have ht : (0 : ℝ) < 1 / (2 * N ^ 2) := by positivity
    have h₂ : 1 / (2 * (N : ℝ) ^ 2) ≤ twoPoint p x y := by
      refine le_of_lt (lt_of_le_of_lt (le_of_eq ?_)
        ((div_lt_div_of_pos_right h₁ two_pos).trans hxy))
      field_simp
    have h₃ := supNorm_mul_pow_le_of_le_twoPoint hd hp hpc ht h₂
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h₃
    exact_mod_cast h₃

/-! ### Clocks -/

section Clock

variable {m o : ℕ} {x : ℕ → Site d} {c : Clock d}

private theorem mem_clockTests {r : RatForm (ℕ × ℕ)} : r ∈ clockTests o d m ↔
    r = (unitForm o d m).testPos ∨ ∃ k < (m + 1) ^ d, r = (spreadForm o d m k).testPos ∨
      ∃ i < d, ∃ s < 2, (sensorForm o d m k i s).testBounded = r := by
  simp only [clockTests, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range]

/-- The arguments of the logarithms in the unit of a clock are nonnegative. -/
theorem argsNonneg_unitForm (o d' m : ℕ) (x : ℕ → Site d) :
    (unitForm o d' m).ArgsNonneg (pairReading p x) := by
  simp [unitForm]

/-- The arguments of the logarithms in the time of a clock are nonnegative. -/
theorem argsNonneg_timeForm (o : ℕ) (x : ℕ → Site d) :
    (timeForm o).ArgsNonneg (pairReading p x) := by
  simp [timeForm]

/-- **Soundness of the clock tests.** -/
theorem ClockAt.accepts [NeZero d] (h : ClockAt m o x c) (hm : 0 < m)
    (hL : Accepts (clockTests o d m) (pairReading p x)) : c.Accepts p m where
  unit_pos := by
    rw [← h.eval_unitForm hm]
    exact (hL.eval_pos (argsNonneg_unitForm _ _ _ _) (mem_clockTests.2 (.inl rfl))).2
  logDist_grid_lt z hz := by
    obtain ⟨k, hk, rfl⟩ := exists_lt_digit_eq hz
    have h₁ := (hL.eval_pos (E := spreadForm o d m k) (by simp [spreadForm, unitForm])
      (mem_clockTests.2 (.inr ⟨k, hk, .inl rfl⟩))).2
    rwa [h.eval_spreadForm hm hk, sub_pos] at h₁
  abs_logDist_sensor_lt i s z hz := by
    obtain ⟨k, hk, rfl⟩ := exists_lt_digit_eq hz
    obtain ⟨s, hs, rfl⟩ := exists_lt_two_neg_one_pow_eq s
    rw [← h.eval_sensorForm hm hk hs]
    exact (hL.abs_logForm_lt_one (by simp [sensorForm, unitForm])
      (mem_clockTests.2 (.inr ⟨k, hk, .inr ⟨i, i.isLt, s, hs, rfl⟩⟩))).2

end Clock

/-! ### The reader -/

section Reader

variable {n m l o₁ o₂ o o' o₃ : ℕ} {x : ℕ → Site d} {a : Reader d (Fin n)}

/-- The residuals of the inverse matrix: the determinant of the increments is nonzero, and the
entries of the inverse matrix are bounded. -/
theorem ReaderAt.abs_inv_slope_lt (h : ReaderAt m l o₁ o₂ o o' o₃ x a) [NeZero d] (hp : 0 < p)
    (hm : 2 ≤ m) (hl : 0 < l) (hL : Accepts (inverseTests o₂ o o' d l) (pairReading p x))
    (i j : Fin d) : (a.slope p).det ≠ 0 ∧
      |(a.slope p)⁻¹ i j| < Real.exp (Reader.slopeRate d * a.time p) := by
  have h₁ := hL.abs_eval_lt_exp (E := (-Reader.slopeRate d) • timeForm o₂)
    (r := invForm d (slopeForm o o' l) i j)
    ((LogForm.argsNonneg_smul _).2 (argsNonneg_timeForm _ _)) (by
      simp only [inverseTests, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i, i.isLt, j, j.isLt, rfl⟩)
  refine ⟨(h.defined_invForm hp hl i j).1 h₁.2.1, ?_⟩
  have h₂ := h₁.2.2
  rwa [h.eval_invForm hp hl, LogForm.eval_smul, h.clock₂.eval_timeForm hm, Rat.cast_neg, neg_mul,
    neg_neg] at h₂

/-- The labels of the grid are distinct. -/
theorem ReaderAt.grid_injOn (h : ReaderAt m l o₁ o₂ o o' o₃ x a)
    (hL : Accepts (distinctTests o ((l + 1) ^ d)) (pairReading p x)) :
    Set.InjOn a.grid {z | ∀ i, z i ≤ l} := by
  have hne : ∀ k < (l + 1) ^ d, ∀ k' < k, x (o + k) ≠ x (o + k') := fun k hk k' hk' e => by
    have h₁ := hL.defined (r := (1 - pairVar (o + k) (o + k')).neZero) (by
      simp only [distinctTests, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨k, hk, k', hk', rfl⟩)
    refine (RatForm.defined_neZero.1 h₁).2 ?_
    rw [RatForm.eval_sub RatForm.defined_one (defined_pairVar _ _ _), RatForm.eval_one,
      eval_pairVar, e, twoPoint_self, sub_self]
  intro z hz z' hz' e
  obtain ⟨k, hk, rfl⟩ := exists_lt_digit_eq hz
  obtain ⟨k', hk', rfl⟩ := exists_lt_digit_eq hz'
  rw [← h.grid k hk, ← h.grid k' hk'] at e
  rcases lt_trichotomy k k' with hlt | rfl | hlt
  exacts [(hne k' hk' k hlt e.symm).elim, rfl, (hne k hk k' hlt e).elim]

/-- The comparison of the first clock with the scale `w`. -/
theorem ClockAt.log_lt_time {c : Clock d} [NeZero d] (h : ClockAt m o x c) (hm : 2 ≤ m)
    {w : RatForm (ℕ × ℕ)} (hw : 0 < w.eval (pairReading p x)) {M : ℕ}
    (hL : Accepts [(firstForm o M w).testPos] (pairReading p x)) :
    M * Real.log (2 / w.eval (pairReading p x)) < c.time p := by
  have h₁ := (hL.eval_pos (E := firstForm o M w)
    (by simp [firstForm, timeForm, hw.le]) (List.mem_singleton.2 rfl)).2
  rw [firstForm, LogForm.eval_sub, LogForm.eval_smul, LogForm.eval_sub, LogForm.eval_log,
    LogForm.eval_log, h.eval_timeForm hm, RatForm.eval_const, Rat.cast_natCast,
    Rat.cast_ofNat] at h₁
  rw [Real.log_div two_ne_zero hw.ne']
  linarith

/-- The comparison of the distances in the first clock with the time of the second clock. -/
theorem ReaderAt.logDist_add_log_lt_time (h : ReaderAt m l o₁ o₂ o o' o₃ x a) [NeZero d]
    (hm : 2 ≤ m) {w : RatForm (ℕ × ℕ)} (hw : 0 < w.eval (pairReading p x)) {M H : ℕ} (hH : 0 < H)
    (hL : Accepts ((heightForms o₁ o₂ d m M H w).map LogForm.testPos) (pairReading p x))
    (i : Fin d) (u : ℤˣ) {z : Fin d → ℕ} (hz : ∀ j, z j ≤ m) :
    logDist p (a.clock₁.sensor i u) (a.clock₁.grid z) +
      M * Real.log (2 * H / w.eval (pairReading p x)) < a.time p := by
  obtain ⟨k, hk, rfl⟩ := exists_lt_digit_eq hz
  obtain ⟨s, hs, rfl⟩ := exists_lt_two_neg_one_pow_eq u
  have h₁ := (hL.eval_pos (E := (timeForm o₂ - pairLog (sensorLabel o₁ d m i s) (o₁ + k) -
    (M : ℚ) • (.log (.const (2 * H : ℕ)) - .log w) : LogForm (ℕ × ℕ))) (by simp [timeForm, hw.le])
    (List.mem_map_of_mem (by
      simp only [heightForms, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨k, hk, i, i.isLt, s, hs, rfl⟩))).2
  rw [LogForm.eval_sub, LogForm.eval_sub, LogForm.eval_smul, LogForm.eval_sub, LogForm.eval_log,
    LogForm.eval_log, h.clock₂.eval_timeForm hm, eval_pairLog_eq_logDist, RatForm.eval_const,
    Rat.cast_natCast, Rat.cast_natCast, h.clock₁.grid k hk, h.clock₁.sensor i s hs, Nat.cast_mul,
    Nat.cast_ofNat] at h₁
  rw [Real.log_div (by positivity) hw.ne', Reader.time_def]
  linarith

/-- The comparison of the distances in the second clock with the probes. -/
theorem ReaderAt.logDist_lt_logDist_probe (h : ReaderAt m l o₁ o₂ o o' o₃ x a)
    (hL : Accepts ((orderForms o₂ o o' d m).map LogForm.testPos) (pairReading p x))
    (i : Fin d) (u : ℤˣ) {z : Fin d → ℕ} (hz : ∀ j, z j ≤ m) (j : Fin d) :
    logDist p (a.clock₂.sensor i u) (a.clock₂.grid z) < logDist p a.origin (a.probe j) := by
  obtain ⟨k, hk, rfl⟩ := exists_lt_digit_eq hz
  obtain ⟨s, hs, rfl⟩ := exists_lt_two_neg_one_pow_eq u
  have h₁ := (hL.eval_pos (E := pairLog (o + 0) (o' + 2 * j) -
    pairLog (sensorLabel o₂ d m i s) (o₂ + k)) (by simp) (List.mem_map_of_mem (by
      simp only [orderForms, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨k, hk, i, i.isLt, s, hs, j, j.isLt, rfl⟩))).2
  rwa [LogForm.eval_sub, eval_pairLog_eq_logDist, eval_pairLog_eq_logDist, sub_pos, h.origin,
    h.probe, h.clock₂.grid k hk, h.clock₂.sensor i s hs] at h₁

/-- **Soundness of the tests of the reader.** -/
theorem ReaderAt.accepts [NeZero d] (h : ReaderAt m l o₁ o₂ o o' o₃ x a) (hp : 0 < p) (hm : 2 ≤ m)
    (hl : 0 < l) {w : RatForm (ℕ × ℕ)} (hw : 0 < w.eval (pairReading p x)) {M H : ℕ}
    (hH : 0 < H)
    (hclock₁ : Accepts (clockTests o₁ d m) (pairReading p x))
    (hclock₂ : Accepts (clockTests o₂ d m) (pairReading p x))
    (hfirst : Accepts [(firstForm o₁ M w).testPos] (pairReading p x))
    (horder : Accepts ((orderForms o₂ o o' d m).map LogForm.testPos) (pairReading p x))
    (hheight : Accepts ((heightForms o₁ o₂ d m M H w).map LogForm.testPos) (pairReading p x))
    (hdistinct : Accepts (distinctTests o ((l + 1) ^ d)) (pairReading p x))
    (hinverse : Accepts (inverseTests o₂ o o' d l) (pairReading p x))
    (hfit : Accepts (fitTests o₂ o o' d l) (pairReading p x))
    (hrange : Accepts ((rangeForms o₂ o o₃ d n).map LogForm.testPos) (pairReading p x)) :
    a.Accepts p (w.eval (pairReading p x)) m l M H where
  clock₁ := h.clock₁.accepts (by omega) hclock₁
  clock₂ := h.clock₂.accepts (by omega) hclock₂
  log_lt_time₁ := h.clock₁.log_lt_time hm hw hfirst
  logDist_add_log_lt_time i s _ hz := h.logDist_add_log_lt_time hm hw hH hheight i s hz
  logDist_lt_logDist_probe i s _ hz j := h.logDist_lt_logDist_probe horder i s hz j
  grid_injOn := h.grid_injOn hdistinct
  det_slope_ne_zero := (h.abs_inv_slope_lt hp hm hl hinverse 0 0).1
  abs_inv_slope_lt i j := (h.abs_inv_slope_lt hp hm hl hinverse i j).2
  abs_ratio_sub_lt i z hz := by
    obtain ⟨k, hk, rfl⟩ := exists_lt_digit_eq hz
    have h₁ := (hfit.abs_eval_lt_exp (E := Reader.fitRate d • timeForm o₂)
      ((LogForm.argsNonneg_smul _).2 (argsNonneg_timeForm _ _)) (by
        simp only [fitTests, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨k, hk, i, i.isLt, rfl⟩)).2.2
    rwa [h.eval_fit hp hl hk, LogForm.eval_smul, h.clock₂.eval_timeForm hm] at h₁
  logDist_var_lt j := by
    have h₁ := (hrange.eval_pos (E := Reader.rangeRate d • timeForm o₂ - pairLog (o + 0) (o₃ + j))
      (by simp [timeForm]) (List.mem_map_of_mem (by
        simp only [rangeForms, List.mem_map, List.mem_range]
        exact ⟨j, j.isLt, rfl⟩))).2
    rwa [LogForm.eval_sub, LogForm.eval_smul, h.clock₂.eval_timeForm hm, eval_pairLog_eq_logDist,
      h.origin, h.var, sub_pos] at h₁

/-- **The steps of an accepted reader are short.** -/
theorem ReaderAt.isShort (h : ReaderAt m l o₁ o₂ o o' o₃ x a) (hd : 2 ≤ d) (hp : 0 < p)
    (hpc : p < criticalBias d) {oa q : ℕ} (hq : q ≠ 0)
    (hanchor : Accepts (anchorTests oa d) (pairReading p x))
    (hshort : Accepts (shortTests oa q (shortPairs o o' d l)) (pairReading p x)) :
    a.IsShort l (stepBound d) := by
  obtain ⟨hab, hbc, hres⟩ := shortStepResidual_lt_one_of_accepts hanchor
  have key : ∀ e ∈ shortPairs o o' d l, supNorm (x e.2 - x e.1) ≤ stepBound d := fun e he =>
    supNorm_sub_le_stepBound hd hp hpc hab hbc hres (div_two_lt_twoPoint_of_accepts hq hshort he)
  refine ⟨fun i => ?_, fun z hz j hj => ?_⟩
  · rw [← h.probe, ← h.probe']
    refine key (o' + 2 * i, o' + 2 * i + 1) (List.mem_append_left _ ?_)
    exact List.mem_map.2 ⟨i, List.mem_range.2 i.isLt, rfl⟩
  · obtain ⟨k, hk, rfl⟩ := exists_lt_digit_eq hz
    have hj' : digit (l + 1) k j + 1 < l + 1 := Nat.succ_lt_succ hj
    have e : (fun i : Fin d => digit (l + 1) k i) + Pi.single j 1 =
        fun i : Fin d => digit (l + 1) (k + (l + 1) ^ (j : ℕ)) i := by
      funext i
      rw [digit_add_pow hj', Pi.add_apply, Pi.single_apply]
      simp only [Fin.val_inj]
    rw [e, ← h.grid _ (add_pow_lt hk j.isLt hj'), ← h.grid k hk]
    refine key (o + k, o + (k + (l + 1) ^ (j : ℕ))) (List.mem_append_right _ ?_)
    simp only [List.mem_flatMap, List.mem_range]
    exact ⟨k, hk, j, j.isLt, by rw [ite_eq_right hj.ne]; exact List.mem_singleton.2 rfl⟩

end Reader

end Percolation.Lattice
