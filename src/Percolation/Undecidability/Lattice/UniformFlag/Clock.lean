/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.UniformFlag.Constants
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Blocks

/-!
# A flag clock in pair variables

Outline: `GUIDE.md` §10.18. Each pair of arms occupies two consecutive labels. The clock shares
label zero with the other blocks. Its residuals test the radii, the defects and the differences
of cross distances from radii. Interpreting the labels as a `FlagClock` gives the bound on the
time; placing its arms as in `FlagClock.ofScale` gives witnesses with vanishing residuals.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Percolation.Lattice.UniformFlag

variable {d o M : ℕ} {p : unitInterval}

/-! ### Enumerating the arms and the cross pairs -/

/-- The positive arm gets the first label of its pair, the negative arm the second. -/
def flagArmLabel (o i : ℕ) (σ : ℤˣ) : ℕ :=
  if σ = 1 then o + 2 * i else o + 2 * i + 1

/-- Label of the positive arm. -/
@[simp] theorem flagArmLabel_one (o i : ℕ) : flagArmLabel o i 1 = o + 2 * i := ite_eq_left rfl

/-- Label of the negative arm. -/
@[simp] theorem flagArmLabel_neg_one (o i : ℕ) : flagArmLabel o i (-1) = o + 2 * i + 1 :=
  ite_eq_right (by decide)

/-- Each arm lies in the block of `2 * d` fresh labels. -/
theorem flagArmLabel_mem (o : ℕ) (i : Fin d) (σ : ℤˣ) :
    o ≤ flagArmLabel o i σ ∧ flagArmLabel o i σ < o + 2 * d := by
  unfold flagArmLabel
  split <;> omega

/-- The labels in one pair of arms. -/
def flagPair (o i : ℕ) : List ℕ := [o + 2 * i, o + 2 * i + 1]

/-- All arm labels, in pairs. -/
def flagArms (d o : ℕ) : List ℕ := (List.range d).flatMap (flagPair o)

/-- For each pair `j`, compare its two arms with each arm of each earlier pair. -/
def flagCrossPairs (d o : ℕ) : List (ℕ × ℕ) :=
  (List.range d).flatMap fun j =>
    (flagArms j o).flatMap fun a => (flagPair o j).map fun b => (a, b)

/-- Quantifying over one pair amounts to choosing a sign. -/
theorem forall_mem_flagPair {P : ℕ → Prop} {i : ℕ} :
    (∀ a ∈ flagPair o i, P a) ↔ ∀ σ, P (flagArmLabel o i σ) := by
  rw [flagPair, List.forall_mem_cons, List.forall_mem_singleton]
  constructor
  · rintro ⟨h, h'⟩ σ
    rcases Int.units_eq_one_or σ with rfl | rfl
    · rwa [flagArmLabel_one]
    · rwa [flagArmLabel_neg_one]
  · exact fun h => ⟨by simpa using h 1, by simpa using h (-1)⟩

/-- The indices of all arm labels are a pair number and a sign. -/
theorem forall_mem_flagArms {P : ℕ → Prop} :
    (∀ a ∈ flagArms d o, P a) ↔ ∀ (i : Fin d) σ, P (flagArmLabel o i σ) := by
  simp only [flagArms, List.forall_mem_flatMap, List.mem_range, forall_mem_flagPair,
    Fin.forall_iff]

/-- The cross pairs are indexed by `i < j` and two signs. -/
theorem forall_mem_flagCrossPairs {P : ℕ × ℕ → Prop} :
    (∀ e ∈ flagCrossPairs d o, P e) ↔ ∀ i j : Fin d, i < j → ∀ σ τ,
      P (flagArmLabel o i σ, flagArmLabel o j τ) := by
  simp only [flagCrossPairs, List.forall_mem_flatMap, List.mem_range, forall_mem_flagArms,
    List.forall_mem_map, forall_mem_flagPair]
  exact ⟨fun h i j hij => h j j.isLt ⟨i, hij⟩,
    fun h j hj i => h ⟨i, i.isLt.trans hj⟩ ⟨j, hj⟩ i.isLt⟩

/-! ### The syntax of the clock -/

/-- The triangle defect of the `i`-th pair of arms. -/
def flagClockDefectLog (o i : ℕ) : LogForm (ℕ × ℕ) :=
  pairLog 0 (o + 2 * i) + pairLog 0 (o + 2 * i + 1) - pairLog (o + 2 * i) (o + 2 * i + 1)

/-- Distance from the center to the positive arm of the last pair. -/
def flagClockUnitLog (d o : ℕ) : LogForm (ℕ × ℕ) := pairLog 0 (o + 2 * (d - 1))

/-- The time is the last defect multiplied by `3 ^ (d - 1)`. -/
def flagClockTime (d o : ℕ) : LogForm (ℕ × ℕ) :=
  (3 ^ (d - 1) : ℚ) • flagClockDefectLog o (d - 1)

/-- Test the arm radii, the defects and the distances between different pairs of arms. -/
def flagClockTests (d o : ℕ) : List (RatForm (ℕ × ℕ)) :=
  let R := flagClockUnitLog d o
  ((flagArms d o).map fun a => (pairLog 0 a - (1 / 2 : ℚ) • R).testPos) ++
  ((List.range d).map fun i => (flagEta d • R - flagClockDefectLog o i).testPos) ++
  ((flagCrossPairs d o).map fun e => (pairLog e.1 e.2 - pairLog 0 e.1).testBounded)

/-- The radii, distances between opposite arms and cross distances measured by the clock. -/
def flagClockDists (d o : ℕ) : List (LogForm (ℕ × ℕ)) :=
  (flagArms d o).map (pairLog 0) ++
  ((List.range d).map fun i => pairLog (o + 2 * i) (o + 2 * i + 1)) ++
  ((flagCrossPairs d o).map fun e => pairLog e.1 e.2)

/-- The flag clock block uses `2 * d` labels besides the shared origin. -/
def flagClockSyntax (d : ℕ) : ClockBlock :=
  ⟨2 * d, flagClockTests d, flagClockTime d, flagClockDists d⟩

/-- Number of fresh labels used by the clock. -/
@[simp] theorem flagClockSyntax_extraLabels (d : ℕ) : (flagClockSyntax d).extraLabels = 2 * d :=
  rfl

/-- A property of the clock tests amounts to the corresponding three families of assertions. -/
theorem forall_mem_flagClockTests {P : RatForm (ℕ × ℕ) → Prop} :
    (∀ r ∈ flagClockTests d o, P r) ↔
      (∀ (i : Fin d) σ,
        P (pairLog 0 (flagArmLabel o i σ) - (1 / 2 : ℚ) • flagClockUnitLog d o).testPos) ∧
      (∀ i : Fin d, P (flagEta d • flagClockUnitLog d o - flagClockDefectLog o i).testPos) ∧
      ∀ i j : Fin d, i < j → ∀ σ τ,
        P (pairLog (flagArmLabel o i σ) (flagArmLabel o j τ) -
          pairLog 0 (flagArmLabel o i σ)).testBounded := by
  simp only [flagClockTests, List.forall_mem_append, List.forall_mem_map, forall_mem_flagArms,
    List.mem_range, forall_mem_flagCrossPairs, and_assoc, Fin.forall_iff]

/-- A property of the displayed distances can be checked on the three kinds of pairs. -/
theorem forall_mem_flagClockDists {P : LogForm (ℕ × ℕ) → Prop} :
    (∀ E ∈ flagClockDists d o, P E) ↔
      (∀ (i : Fin d) σ, P (pairLog 0 (flagArmLabel o i σ))) ∧
      (∀ i : Fin d, P (pairLog (o + 2 * i) (o + 2 * i + 1))) ∧
      ∀ i j : Fin d, i < j → ∀ σ τ, P (pairLog (flagArmLabel o i σ) (flagArmLabel o j τ)) := by
  simp only [flagClockDists, List.forall_mem_append, List.forall_mem_map, forall_mem_flagArms,
    List.mem_range, forall_mem_flagCrossPairs, and_assoc, Fin.forall_iff]

/-! ### Computability and variables -/

section Primrec

variable {α : Type*} [Primcodable α] {d o : α → ℕ}

/-- The time expression is primitive recursive in the dimension and offset. -/
@[fun_prop]
theorem primrec_flagClockTime (hd : Primrec d) (ho : Primrec o) :
    Primrec fun x => flagClockTime (d x) (o x) := by
  unfold flagClockTime flagClockDefectLog
  primrec

/-- The residuals are primitive recursive in the dimension and offset. -/
@[fun_prop]
theorem primrec_flagClockTests (hd : Primrec d) (ho : Primrec o) :
    Primrec fun x => flagClockTests (d x) (o x) := by
  unfold flagClockTests flagClockUnitLog flagClockDefectLog flagCrossPairs flagArms flagPair
  primrec

/-- The list of distances is primitive recursive in the dimension and offset. -/
@[fun_prop]
theorem primrec_flagClockDists (hd : Primrec d) (ho : Primrec o) :
    Primrec fun x => flagClockDists (d x) (o x) := by
  unfold flagClockDists flagCrossPairs flagArms flagPair
  primrec

end Primrec

private theorem usesOnly_flagClockDefectLog {i : ℕ} (hi : i < d) (hM : o + 2 * d ≤ M) :
    (flagClockDefectLog o i).UsesOnly (labelPairs M) := by
  unfold flagClockDefectLog
  uses_labels

/-- The time uses only the labels below `M` if the entire block fits below `M`. -/
theorem usesOnly_flagClockTime (hd : 1 ≤ d) (hM : o + 2 * d ≤ M) :
    (flagClockTime d o).UsesOnly (labelPairs M) :=
  (usesOnly_flagClockDefectLog (Nat.sub_lt hd one_pos) hM).smul _

/-- All distances use only the labels below `M` if the entire block fits below `M`. -/
theorem usesOnly_flagClockDists (hd : 1 ≤ d) (hM : o + 2 * d ≤ M) :
    ∀ E ∈ flagClockDists d o, E.UsesOnly (labelPairs M) := by
  have ha (i : Fin d) (σ : ℤˣ) := (flagArmLabel_mem o i σ).2.trans_le hM
  exact forall_mem_flagClockDists.2 ⟨fun i σ => usesOnly_pairLog (by omega) (ha i σ),
    fun i => usesOnly_pairLog (by omega) (by omega),
    fun i j _ σ τ => usesOnly_pairLog (ha i σ) (ha j τ)⟩

/-- All residuals use only the labels below `M` if the entire block fits below `M`. -/
theorem usesOnly_flagClockTests (hd : 1 ≤ d) (hM : o + 2 * d ≤ M) :
    ∀ r ∈ flagClockTests d o, r.UsesOnly (labelPairs M) := by
  have h0 : 0 < M := by omega
  have hR : (flagClockUnitLog d o).UsesOnly (labelPairs M) := usesOnly_pairLog h0 (by omega)
  have ha (i : Fin d) (σ : ℤˣ) := (flagArmLabel_mem o i σ).2.trans_le hM
  exact forall_mem_flagClockTests.2
    ⟨fun i σ => ((usesOnly_pairLog h0 (ha i σ)).sub (hR.smul _)).testPos,
      fun i => ((hR.smul _).sub (usesOnly_flagClockDefectLog i.isLt hM)).testPos,
      fun i j _ σ τ => ((usesOnly_pairLog (ha i σ) (ha j τ)).sub
        (usesOnly_pairLog h0 (ha i σ))).testBounded⟩

/-! ### Interpreting the clock at a placement -/

/-- Read the center and the arms at the given offset. -/
def flagClockAt (o : ℕ) (x : ℕ → Site d) : FlagClock d :=
  ⟨x 0, fun i σ => x (flagArmLabel o i σ)⟩

/-- Value of the defect expression at a placement. -/
theorem eval_flagClockDefectLog (p : unitInterval) (x : ℕ → Site d) (o : ℕ) (i : Fin d) :
    (flagClockDefectLog o i).eval (pairReading p x) = (flagClockAt o x).defect p i := by
  simp only [flagClockDefectLog, LogForm.eval_sub, LogForm.eval_add, eval_pairLog,
    FlagClock.defect_def, flagClockAt, flagArmLabel_one, flagArmLabel_neg_one, logDist_def]

/-- Each displayed distance is defined at positive bias and has nonnegative arguments and value. -/
theorem defined_flagClockDists (hp : 0 < p) (x : ℕ → Site d) (o : ℕ) :
    ∀ E ∈ flagClockDists d o, E.Defined (pairReading p x) ∧ E.ArgsNonneg (pairReading p x) ∧
      0 ≤ E.eval (pairReading p x) := by
  have h (a b : ℕ) : (pairLog a b).Defined (pairReading p x) ∧
      (pairLog a b).ArgsNonneg (pairReading p x) ∧ 0 ≤ (pairLog a b).eval (pairReading p x) :=
    ⟨(defined_pairLog p x a b).2 (twoPoint_pos hp _ _), argsNonneg_pairLog p x a b,
      by rw [eval_pairLog]; exact logDist_nonneg p _ _⟩
  exact forall_mem_flagClockDists.2
    ⟨fun _ _ => h _ _, fun _ => h _ _, fun _ _ _ _ _ => h _ _⟩

/-- Bounding every displayed distance is equivalent to bounding the geometric clock. -/
theorem flagClockAt_bounded_iff (p : unitInterval) (x : ℕ → Site d) (o : ℕ) (L : ℝ) :
    (flagClockAt o x).Bounded p L ↔
      ∀ E ∈ flagClockDists d o, E.eval (pairReading p x) ≤ L := by
  rw [forall_mem_flagClockDists]
  simp only [eval_pairLog, ← logDist_def]
  constructor
  · intro h
    exact ⟨h.arm_le, fun i => by
      simpa only [flagClockAt, flagArmLabel_one, flagArmLabel_neg_one] using h.opp_le i,
      h.cross_le⟩
  · rintro ⟨ha, hb, hc⟩
    refine ⟨ha, fun i => ?_, hc⟩
    simpa only [flagClockAt, flagArmLabel_one, flagArmLabel_neg_one] using hb i

/-- The expression for time is defined at every positive bias. -/
theorem defined_flagClockTime (hp : 0 < p) (x : ℕ → Site d) (o : ℕ) :
    (flagClockTime d o).Defined (pairReading p x) := by
  simp [flagClockTime, flagClockDefectLog, twoPoint_pos hp]

section Interpretation

variable [NeZero d]

/-- The reference radius is the unit of the geometric clock. -/
theorem eval_flagClockUnitLog (p : unitInterval) (x : ℕ → Site d) (o : ℕ) :
    (flagClockUnitLog d o).eval (pairReading p x) = (flagClockAt o x).unit p := by
  simp only [flagClockUnitLog, eval_pairLog, FlagClock.unit_def, flagClockAt, flagArmLabel_one,
    Fin.val_top, logDist_def]

/-- Reading the time expression gives the geometric clock time. -/
theorem eval_flagClockTime (p : unitInterval) (x : ℕ → Site d) (o : ℕ) :
    (flagClockTime d o).eval (pairReading p x) = (flagClockAt o x).time p := by
  rw [flagClockTime, LogForm.eval_smul, FlagClock.time_def,
    ← eval_flagClockDefectLog, Fin.val_top, Rat.cast_pow, Rat.cast_ofNat]

private theorem eval_radius_margin (p : unitInterval) (x : ℕ → Site d) (o : ℕ)
    (i : Fin d) (σ : ℤˣ) :
    (pairLog 0 (flagArmLabel o i σ) - (1 / 2 : ℚ) • flagClockUnitLog d o).eval (pairReading p x) =
      logDist p (flagClockAt o x).center ((flagClockAt o x).arm i σ) -
        (flagClockAt o x).unit p / 2 := by
  rw [LogForm.eval_sub, LogForm.eval_smul, eval_flagClockUnitLog, eval_pairLog,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, one_div_mul_eq_div]
  rfl

omit [NeZero d] in
private theorem eval_cross_error (p : unitInterval) (x : ℕ → Site d) (o : ℕ)
    (i j : Fin d) (σ τ : ℤˣ) :
    (pairLog (flagArmLabel o i σ) (flagArmLabel o j τ) - pairLog 0 (flagArmLabel o i σ)).eval
        (pairReading p x) =
      logDist p ((flagClockAt o x).arm i σ) ((flagClockAt o x).arm j τ) -
        logDist p (flagClockAt o x).center ((flagClockAt o x).arm i σ) := by
  rw [LogForm.eval_sub, eval_pairLog, eval_pairLog]
  rfl

/-- The three groups of residuals imply the three geometric tests of a flag clock. -/
theorem flagClockAt_accepts {x : ℕ → Site d}
    (h : Accepts (flagClockTests d o) (pairReading p x)) : (flagClockAt o x).Accepts p := by
  obtain ⟨hr, hd, hc⟩ := (forall_mem_flagClockTests (d := d) (o := o)
    (P := fun r => r ∈ flagClockTests d o)).1 fun _ hm => hm
  constructor
  · intro i σ
    have hpos := (h.eval_pos (by simp [flagClockUnitLog]) (hr i σ)).2
    rwa [eval_radius_margin, sub_pos] at hpos
  · intro i
    have hpos := (h.eval_pos (by simp [flagClockUnitLog, flagClockDefectLog]) (hd i)).2
    rwa [LogForm.eval_sub, LogForm.eval_smul, eval_flagClockUnitLog, eval_flagClockDefectLog,
      sub_pos] at hpos
  · intro i j hij σ τ
    have hlt := (h.abs_logForm_lt_one (by simp) (hc i j hij σ τ)).2
    rwa [eval_cross_error] at hlt

end Interpretation

/-- An accepted clock has nonnegative time, at most logarithmic in the largest distance. -/
theorem flagClockSyntax_sound (hd : 2 ≤ d) :
    (flagClockSyntax d).Sound d (flagClockTimeConst d) := by
  let : NeZero d := ⟨(zero_lt_two.trans_le hd).ne'⟩
  refine ⟨flagClockTimeConst_pos d, fun o p hp hpc x h => ?_⟩
  dsimp only [flagClockSyntax] at h ⊢
  rw [eval_flagClockTime]
  refine ⟨defined_flagClockTime hp x o, by simp [flagClockTime, flagClockDefectLog],
    (flagClockAt o x).time_nonneg p, defined_flagClockDists hp x o, fun L _ hL => ?_⟩
  exact (flagClockAt_accepts h).time_le (invCorrLength_pos (one_le_two.trans hd) hp hpc)
    ((flagClockAt_bounded_iff p x o L).2 hL)

/-! ### Witnesses -/

/-- Place a geometric clock at the prescribed offset. Outside the block use its center. -/
private def placeClock (o : ℕ) (c : FlagClock d) (k : ℕ) : Site d :=
  if k < o then c.center else
  if h : (k - o) / 2 < d then c.arm ⟨_, h⟩ (if (k - o) % 2 = 0 then 1 else -1) else c.center

private theorem placeClock_arm (o : ℕ) (c : FlagClock d) (i : Fin d) (σ : ℤˣ) :
    placeClock o c (flagArmLabel o i σ) = c.arm i σ := by
  obtain ⟨hlo, hhi⟩ := flagArmLabel_mem o i σ
  have hidx : (flagArmLabel o i σ - o) / 2 = i := by
    unfold flagArmLabel
    split <;> omega
  have hsign : (if (flagArmLabel o i σ - o) % 2 = 0 then (1 : ℤˣ) else -1) = σ := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · rw [flagArmLabel_one, ite_eq_left (by omega)]
    · rw [flagArmLabel_neg_one, ite_eq_right (by omega)]
  rw [placeClock, ite_eq_right hlo.not_gt, dite_eq_left (hidx.trans_lt i.isLt), hsign]
  exact congrArg (fun j => c.arm j σ) (Fin.ext hidx)

/-- Modifications outside the block and its common center do not change the clock. -/
private theorem flagClockAt_eq {c : FlagClock d} {x : ℕ → Site d} (hx : x 0 = c.center)
    (ha : ∀ k < 2 * d, x (o + k) = placeClock o c (o + k)) : flagClockAt o x = c := by
  have h (i : Fin d) (σ : ℤˣ) : x (flagArmLabel o i σ) = c.arm i σ := by
    obtain ⟨hlo, hhi⟩ := flagArmLabel_mem o i σ
    have he := ha (flagArmLabel o i σ - o) (by omega)
    rw [Nat.add_sub_of_le hlo, placeClock_arm] at he
    exact he
  exact congrArg₂ FlagClock.mk hx (funext fun i => funext (h i))

private theorem vanishes_flagClockTests [NeZero d] (hd : 2 ≤ d) (hp : 0 < p)
    (hpc : p < criticalBias d) {x : ℕ → ℕ → Site d}
    (hx : ∀ h, flagClockAt o (x h) = FlagClock.ofScale d h) :
    ∀ r ∈ flagClockTests d o, r.Vanishes atTop fun h => pairReading p (x h) := by
  refine forall_mem_flagClockTests.2 ⟨fun i σ => ?_, fun i => ?_, fun i j hij σ τ => ?_⟩
  · refine LogForm.vanishes_testPos (.of_forall fun h => ?_) ?_
    · simp [flagClockUnitLog, twoPoint_pos hp]
    · simp only [eval_radius_margin, hx]
      exact FlagClock.tendsto_logDist_sub_half_unit_ofScale hp
        (invCorrLength_pos (one_le_two.trans hd) hp hpc) i σ
  · refine LogForm.vanishes_testPos (.of_forall fun h => ?_) ?_
    · simp [flagClockUnitLog, flagClockDefectLog, twoPoint_pos hp]
    · simp only [LogForm.eval_sub, LogForm.eval_smul, eval_flagClockUnitLog,
        eval_flagClockDefectLog, hx]
      exact FlagClock.tendsto_mul_unit_sub_defect_ofScale hd hp hpc i
  · refine LogForm.vanishes_testBounded (.of_forall fun h => ?_) ?_
    · simp [twoPoint_pos hp]
    · simp only [eval_cross_error, hx]
      exact FlagClock.tendsto_logDist_cross_sub_ofScale hd hp hpc hij σ τ

/-- The witnesses from `FlagClock.ofScale` give vanishing residuals and the required logarithmic
asymptotic time, uniformly under changes to the unused labels. -/
theorem flagClockSyntax_complete (hd : 2 ≤ d) : (flagClockSyntax d).Complete d := by
  let : NeZero d := ⟨(zero_lt_two.trans_le hd).ne'⟩
  intro o ho p hp hpc
  obtain ⟨C, hC⟩ := FlagClock.exists_tendsto_time_sub_ofScale hd hp hpc
  have hB : 0 < 2 * d * subcriticalScale d p :=
    mul_pos (mul_pos two_pos (Nat.cast_pos.2 (NeZero.pos d))) (subcriticalScale_pos d p)
  refine ⟨fun h => placeClock o (FlagClock.ofScale d h), C, _, hB, fun h => ?_, fun x hx ha => ?_⟩
  · change placeClock o (FlagClock.ofScale d h) 0 = 0
    rw [placeClock, ite_eq_left (show 0 < o from ho), FlagClock.ofScale_center]
  have he (h : ℕ) : flagClockAt o (x h) = FlagClock.ofScale d h :=
    flagClockAt_eq (hx h) (ha h)
  dsimp only [flagClockSyntax]
  refine ⟨vanishes_flagClockTests hd hp hpc he, hC.congr fun h => ?_, .of_forall fun h => ?_⟩
  · rw [eval_flagClockTime, he]
  · have hbound := FlagClock.bounded_ofScale (d := d) h hp
    rw [← he, flagClockAt_bounded_iff] at hbound
    refine ⟨defined_flagClockTime hp _ _, fun E hE =>
      ⟨(defined_flagClockDists hp (x h) o E hE).1, (hbound E hE).trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) h) hB.le

end Percolation.Lattice.UniformFlag
