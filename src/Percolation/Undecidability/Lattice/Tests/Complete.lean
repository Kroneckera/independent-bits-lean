/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.Tests.Readings
public import Percolation.Undecidability.Lattice.Witnesses.Reader

/-!
# The residuals vanish along the witnesses

Outline: `GUIDE.md` §10.14.

Let `0 < p < p_c`. For the chain `U_j = j n eᵢ` of the phase test, for the clocks
`Clock.ofSpacing d h` and for the readers `Reader.ofSpacing k h₁ h`, the residuals of the tests tend
to `0` as `n → ∞`, `h → ∞`; the anchor `0, eᵢ, 2 eᵢ` and the short pairs have a small fixed sum of
squares. This file restates the limits of the real quantities as `RatForm.Vanishes`.

The statements are about families of placements that carry the given labels, with any filter along
which the spacing tends to infinity. So they also hold uniformly over all placements that carry the
labels with the same spacing.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval}

/-! ### The phase test -/

/-- The labels from `o` on of the placement `x` are the witnesses of the phase test with the step
length `n`: `Z = 0`, `Z' = eᵢ`, `U_j = j n eᵢ`. -/
structure ChainAt (o n : ℕ) (i : Fin d) (x : ℕ → Site d) : Prop where
  /-- The label `Z`. -/
  left : x o = 0
  /-- The label `Z'`. -/
  right : x (o + 1) = step i
  /-- The chain. -/
  chain : ∀ j ≤ phaseLength d, x (o + 2 + j) = (j * n) • step i

section Phase

variable {o n : ℕ} {i : Fin d} {x : ℕ → Site d}

/-- The scale `w` is positive at the witnesses. -/
theorem ChainAt.scaleForm_pos (h : ChainAt o n i x) (hp : 0 < p) (hp₁ : p < 1) :
    0 < (scaleForm o d).eval (pairReading p x) := by
  rw [eval_scaleForm, h.left, h.right, chainScale]
  have h₁ := anchorMass_pos hp hp₁ (step_ne_zero i).symm
  have h₂ : ∀ j ∈ range (phaseLength d),
      0 < twoPoint p (x (o + 2 + j)) (x (o + 2 + (j + 1))) ^ armExp d := fun j _ =>
    pow_pos (twoPoint_pos hp _ _) _
  have h₃ : (0 : ℝ) < phaseScale d := by
    rw [phaseScale]
    positivity
  exact div_pos (mul_pos h₁ (prod_pos h₂)) h₃

/-- The scale `w` depends only on the step length. -/
theorem ChainAt.eval_scaleForm_eq {x' : ℕ → Site d} (h : ChainAt o n i x)
    (h' : ChainAt o n i x') :
    (scaleForm o d).eval (pairReading p x) = (scaleForm o d).eval (pairReading p x') := by
  rw [eval_scaleForm, eval_scaleForm, h.left, h.right, h'.left, h'.right, chainScale, chainScale]
  refine congrArg (· / _) (congrArg _ (prod_congr rfl fun j hj => ?_))
  have hj := mem_range.1 hj
  rw [h.chain j hj.le, h.chain (j + 1) hj, h'.chain j hj.le, h'.chain (j + 1) hj]

/-- **The residuals of the phase test vanish** as the step length of the chain tends to infinity. -/
theorem vanishes_phaseTests (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) {ι : Type*}
    {l : Filter ι} {n : ι → ℕ} (hn : Tendsto n l atTop) {x : ι → ℕ → Site d}
    (h : ∀ a, ChainAt o (n a) i (x a)) :
    ∀ r ∈ phaseTests o d, r.Vanishes l fun a => pairReading p (x a) := by
  have hp₁ : p < 1 := hpc.trans_le le_top
  refine List.forall_mem_map.2 fun j hj => ?_
  have hj := List.mem_range.1 hj
  have hC : (0 : ℝ) < phaseConst d := by
    have := one_le_armConst d
    rw [phaseConst]
    positivity
  have hd₀ : (d : ℝ) ≠ 0 := by positivity
  refine ⟨.of_forall fun a => ?_, ?_⟩
  · rw [RatForm.defined_div, eval_boundForm, (h a).left, (h a).right]
    refine ⟨defined_pairVar _ _ _, ?_, (div_pos (mul_pos (pow_pos (anchorMass_pos hp hp₁
      (step_ne_zero i).symm) _)
      (pow_pos (twoPoint_pos hp _ _) _)) hC).ne'⟩
    simp only [boundForm, RatForm.defined_div, RatForm.defined_mul, RatForm.defined_const,
      RatForm.eval_const, true_and]
    refine ⟨⟨RatForm.Defined.pow ?_ _, (defined_pairVar _ _ _).pow _⟩, by exact_mod_cast hC.ne'⟩
    simp [massForm, hd₀]
  · refine ((tendsto_twoPoint_div_chainBound hd hp hpc i j).comp hn).congr fun a => ?_
    rw [RatForm.eval_div, eval_boundForm, eval_pairVar, (h a).left, (h a).right,
      Function.comp_apply]
    have h₀ := (h a).chain 0 (Nat.zero_le _)
    rw [add_zero] at h₀
    simp only [chainBound, h₀, (h a).chain _ le_rfl, (h a).chain j hj.le, (h a).chain (j + 1) hj]

end Phase

/-! ### The anchor and the short pairs -/

/-- The anchor `0, eᵢ, 2 eᵢ` passes its tests within `1 / 32`. -/
theorem acceptsWithin_anchorTests (hp : 0 < p) (hp₁ : p < 1) {o : ℕ} (i : Fin d) {x : ℕ → Site d}
    (h₀ : x o = 0) (h₁ : x (o + 1) = step i) (h₂ : x (o + 2) = 2 • step i) :
    AcceptsWithin (1 / 32) (anchorTests o d) (pairReading p x) := by
  have hne : step i ≠ 2 • step i := fun e => step_ne_zero i (by
    rwa [two_nsmul, left_eq_add] at e)
  have hu := twoPoint_pos hp 0 (step i)
  have hv := twoPoint_pos hp (step i) (2 • step i)
  have hu₁ := (twoPoint_lt_one hp₁ (step_ne_zero i).symm).ne'
  have hv₁ := (twoPoint_lt_one hp₁ hne).ne'
  have hd : (d : ℝ) ≠ 0 := (Nat.cast_pos.2 i.pos).ne'
  have hr := shortStepResidual_step_le p i
  have hr₀ : 0 ≤ shortStepResidual p 0 (step i) (2 • step i) := by
    rw [shortStepResidual_def]
    positivity
  refine ⟨?_, ?_⟩
  · generalize 2 • step i = y at h₂ hv hv₁
    simp [anchorTests, h₀, h₁, h₂, sub_eq_zero, hu.ne', hv.ne', hu₁, hv₁, shortStepConst, hd]
  · have e : (anchorTests o d).map (fun r => r.eval (pairReading p x) ^ 2) =
        [0, 0, shortStepResidual p 0 (step i) (2 • step i) ^ 2] := by
      simp [anchorTests, h₀, h₁, h₂, shortStepResidual_def]
    rw [e]
    simp only [List.sum_cons, List.sum_nil, zero_add, add_zero]
    nlinarith

/-- Designated short pairs with the same value `T = u` as the anchor pass their tests within
`1 / 16`, if the exponent is large in comparison with their number. -/
theorem acceptsWithin_shortTests (hp : 0 < p) {o q : ℕ} {x : ℕ → Site d} {l : List (ℕ × ℕ)}
    (hq : q = l.length + 2)
    (h : ∀ e ∈ l, twoPoint p (x e.1) (x e.2) = twoPoint p (x o) (x (o + 1))) :
    AcceptsWithin (1 / 16) (shortTests o q l) (pairReading p x) := by
  have hu := twoPoint_pos hp (x o) (x (o + 1))
  have hval : ∀ e ∈ l, ((pairVar o (o + 1) / (.const 2 * pairVar e.1 e.2)) ^ q :
      RatForm (ℕ × ℕ)).eval (pairReading p x) = (1 / 2) ^ q := fun e he => by
    rw [RatForm.eval_pow, RatForm.eval_div, RatForm.eval_mul, eval_pairVar, eval_pairVar, h e he,
      RatForm.eval_const, Rat.cast_ofNat]
    congr 1
    field_simp
  refine acceptsWithin_of_abs_le (ε := (1 / 2) ^ q) (List.forall_mem_map.2 fun e he => ?_)
    (List.forall_mem_map.2 fun e he => ?_) ?_
  · refine RatForm.Defined.pow (RatForm.defined_div.2 ⟨defined_pairVar _ _ _, ?_, ?_⟩) _
    · exact RatForm.defined_mul.2 ⟨RatForm.defined_const _, defined_pairVar _ _ _⟩
    · rw [RatForm.eval_mul, eval_pairVar, h e he, RatForm.eval_const]
      exact mul_ne_zero (by norm_num) hu.ne'
  · rw [hval e he, abs_of_pos (by positivity)]
  · have h₁ : (l.length : ℝ) < 4 ^ l.length := by exact_mod_cast Nat.lt_pow_self (by norm_num)
    have h₂ : (0 : ℝ) < 4 ^ l.length := by positivity
    have h₃ : ((1 / 2 : ℝ) ^ q) ^ 2 = 1 / (4 ^ l.length * 16) := by
      rw [hq, ← pow_mul, mul_comm, pow_mul, one_div_pow, one_div_pow, pow_add]
      norm_num
    rw [shortTests, List.length_map, h₃, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-! ### Clocks -/

/-- The unit of a clock is defined at a positive bias. -/
theorem defined_unitForm (hp : 0 < p) (o d' m : ℕ) (x : ℕ → Site d) :
    (unitForm o d' m).Defined (pairReading p x) := by
  simp [unitForm, twoPoint_pos hp]

/-- The time of a clock is defined at a positive bias. -/
theorem defined_timeForm (hp : 0 < p) (o : ℕ) (x : ℕ → Site d) :
    (timeForm o).Defined (pairReading p x) := by
  simp [timeForm, twoPoint_pos hp]

section Clock

variable [NeZero d] {ι : Type*} {l : Filter ι} {h : ι → ℕ} {x : ι → ℕ → Site d} {m o : ℕ}

/-- **The residuals of a clock vanish** as its spacing tends to infinity. -/
theorem vanishes_clockTests (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) (hm : 0 < m)
    (hh : Tendsto h l atTop) (hx : ∀ a, ClockAt m o (x a) (.ofSpacing d (h a))) :
    ∀ r ∈ clockTests o d m, r.Vanishes l fun a => pairReading p (x a) := by
  refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_flatMap.2 fun k hk =>
    List.forall_mem_cons.2 ⟨?_, List.forall_mem_flatMap.2 fun i hi =>
      List.forall_mem_map.2 fun s hs => ?_⟩⟩
  · refine LogForm.vanishes_testPos (.of_forall fun a => defined_unitForm hp _ _ _ _) ?_
    exact ((Clock.tendsto_unit_ofSpacing hd hp hpc).comp hh).congr fun a =>
      ((hx a).eval_unitForm hm).symm
  · have hk := List.mem_range.1 hk
    refine LogForm.vanishes_testPos (.of_forall fun a => ?_) ?_
    · simp [spreadForm, unitForm, twoPoint_pos hp]
    · exact ((Clock.tendsto_mul_unit_sub_logDist_ofSpacing hd hp hpc hm
        fun i => digit_le m k i).comp hh).congr fun a => ((hx a).eval_spreadForm hm hk).symm
  · have hk := List.mem_range.1 hk
    have hs := List.mem_range.1 hs
    have hi := List.mem_range.1 hi
    refine LogForm.vanishes_testBounded (.of_forall fun a => ?_) ?_
    · simp [sensorForm, unitForm, twoPoint_pos hp]
    · exact ((Clock.tendsto_logDist_sensor_ofSpacing hd hp hpc ⟨i, hi⟩ ((-1) ^ s) _).comp
        hh).congr fun a => ((hx a).eval_sensorForm hm hk hs ⟨i, hi⟩).symm

/-- The comparison of the first clock with a fixed scale `w` vanishes as the spacing tends to
infinity. -/
theorem vanishes_firstForm (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) (hm : 2 ≤ m)
    (hh : Tendsto h l atTop) (hx : ∀ a, ClockAt m o (x a) (.ofSpacing d (h a)))
    {w : RatForm (ℕ × ℕ)} {w₀ : ℝ} (hw₀ : 0 < w₀) (hwd : ∀ a, w.Defined (pairReading p (x a)))
    (hw : ∀ a, w.eval (pairReading p (x a)) = w₀) (M : ℕ) :
    (firstForm o M w).testPos.Vanishes l fun a => pairReading p (x a) := by
  refine LogForm.vanishes_testPos (.of_forall fun a => ?_) ?_
  · simp [firstForm, defined_timeForm hp, hwd, hw, hw₀]
  · refine (((Clock.tendsto_time_ofSpacing hd hp hpc).comp hh).atTop_add
      (tendsto_const_nhds (x := -(M * (Real.log 2 - Real.log w₀))))).congr fun a => ?_
    simp [firstForm, (hx a).eval_timeForm hm, hw, sub_eq_add_neg]

end Clock

/-! ### The reader -/

section Reader

variable [NeZero d] {ι : Type*} {F : Filter ι} {h : ι → ℕ} {x : ι → ℕ → Site d}
  {n m l o₁ o₂ o o' o₃ h₁ : ℕ} {k : Fin n → ℤ}

/-- The comparisons of the second clock with the probes vanish as the spacing of the second clock
tends to infinity. -/
theorem vanishes_orderForms (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d)
    (hh : Tendsto h F atTop)
    (hx : ∀ a, ReaderAt m l o₁ o₂ o o' o₃ (x a) (.ofSpacing k h₁ (h a))) :
    ∀ E ∈ orderForms o₂ o o' d m, E.testPos.Vanishes F fun a => pairReading p (x a) := by
  refine List.forall_mem_flatMap.2 fun c hc => List.forall_mem_flatMap.2 fun i hi =>
    List.forall_mem_flatMap.2 fun s hs => List.forall_mem_map.2 fun j hj => ?_
  have hc := List.mem_range.1 hc
  have hs := List.mem_range.1 hs
  have hi := List.mem_range.1 hi
  have hj := List.mem_range.1 hj
  refine LogForm.vanishes_testPos (.of_forall fun a => by simp [twoPoint_pos hp]) ?_
  have hprobe := fun a => (hx a).probe ⟨j, hj⟩
  refine ((Reader.tendsto_logDist_probe_sub_ofSpacing k h₁ hd hp hpc ⟨i, hi⟩ ((-1) ^ s)
    (fun i => digit (m + 1) c i) ⟨j, hj⟩).comp hh).congr fun a => ?_
  rw [LogForm.eval_sub, eval_pairLog_eq_logDist, eval_pairLog_eq_logDist, (hx a).origin, hprobe a,
    (hx a).clock₂.grid c hc, (hx a).clock₂.sensor ⟨i, hi⟩ s hs, Function.comp_apply]

/-- The comparisons with the number `H` vanish as the spacing tends to infinity. -/
theorem vanishes_heightForms (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) (hm : 2 ≤ m)
    (hh : Tendsto h F atTop)
    (hx : ∀ a, ReaderAt m l o₁ o₂ o o' o₃ (x a) (.ofSpacing k h₁ (h a)))
    {w : RatForm (ℕ × ℕ)} {w₀ : ℝ} (hw₀ : 0 < w₀) (hwd : ∀ a, w.Defined (pairReading p (x a)))
    (hw : ∀ a, w.eval (pairReading p (x a)) = w₀) (M : ℕ) {H : ℕ} (hH : 0 < H) :
    ∀ E ∈ heightForms o₁ o₂ d m M H w, E.testPos.Vanishes F fun a => pairReading p (x a) := by
  refine List.forall_mem_flatMap.2 fun c hc => List.forall_mem_flatMap.2 fun i hi =>
    List.forall_mem_map.2 fun s hs => ?_
  have hc := List.mem_range.1 hc
  have hs := List.mem_range.1 hs
  have hi := List.mem_range.1 hi
  have hH' : (0 : ℝ) < H := Nat.cast_pos.2 hH
  refine LogForm.vanishes_testPos (.of_forall fun a => ?_) ?_
  · simp [defined_timeForm hp, twoPoint_pos hp, hwd, hw, hw₀, hH]
  · have key : ∀ y : ℝ, Tendsto (fun a => (Reader.ofSpacing (d := d) k h₁ (h a)).time p - y)
        F atTop := fun y => (Reader.tendsto_time_sub_ofSpacing k h₁ hd hp hpc y).comp hh
    refine (key (logDist p ((Clock.ofSpacing d h₁).sensor ⟨i, hi⟩ ((-1) ^ s))
      ((Clock.ofSpacing d h₁).grid fun i => digit (m + 1) c i) +
        M * (Real.log ((2 * H : ℕ) : ℝ) - Real.log w₀))).congr fun a => ?_
    rw [LogForm.eval_sub, LogForm.eval_sub, eval_pairLog_eq_logDist,
      (hx a).clock₂.eval_timeForm hm, (hx a).clock₁.grid c hc,
      (hx a).clock₁.sensor ⟨i, hi⟩ s hs, LogForm.eval_smul, LogForm.eval_sub, LogForm.eval_log,
      LogForm.eval_log, hw, RatForm.eval_const, Rat.cast_natCast, Rat.cast_natCast, sub_sub,
      Reader.time_def]
    rfl

/-- The comparisons for the unknowns vanish as the spacing tends to infinity. -/
theorem vanishes_rangeForms (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) (hm : 2 ≤ m)
    (hh : Tendsto h F atTop)
    (hx : ∀ a, ReaderAt m l o₁ o₂ o o' o₃ (x a) (.ofSpacing k h₁ (h a))) :
    ∀ E ∈ rangeForms o₂ o o₃ d n, E.testPos.Vanishes F fun a => pairReading p (x a) := by
  refine List.forall_mem_map.2 fun j hj => ?_
  have hj := List.mem_range.1 hj
  refine LogForm.vanishes_testPos (.of_forall fun a => ?_) ?_
  · simp [defined_timeForm hp, twoPoint_pos hp]
  · refine ((Reader.tendsto_mul_time_sub_logDist_var_ofSpacing k h₁ hd hp hpc ⟨j, hj⟩).comp
      hh).congr fun a => ?_
    have hvar := (hx a).var ⟨j, hj⟩
    rw [LogForm.eval_sub, LogForm.eval_smul, eval_pairLog_eq_logDist,
      (hx a).clock₂.eval_timeForm hm, (hx a).origin, hvar, Function.comp_apply, Reader.time_def]

/-- The grid labels are different along the witnesses, so the residuals of these conditions vanish.
-/
theorem vanishes_distinctTests (hp₁ : p < 1)
    (hx : ∀ a, ReaderAt m l o₁ o₂ o o' o₃ (x a) (.ofSpacing k h₁ (h a))) :
    ∀ r ∈ distinctTests o ((l + 1) ^ d), r.Vanishes F fun a => pairReading p (x a) := by
  refine List.forall_mem_flatMap.2 fun c hc => List.forall_mem_map.2 fun c' hc' => ?_
  have hc := List.mem_range.1 hc
  have hc' := List.mem_range.1 hc'
  refine RatForm.vanishes_neZero (.of_forall fun a => ⟨by simp, ?_⟩)
  have hne : x a (o + c) ≠ x a (o + c') := fun e => by
    rw [(hx a).grid c hc, (hx a).grid c' (hc'.trans hc)] at e
    exact hc'.ne' (digit_ext hc (hc'.trans hc) fun i hi =>
      congrFun (Reader.grid_ofSpacing_injective k h₁ (h a) e) ⟨i, hi⟩)
  rw [RatForm.eval_sub RatForm.defined_one (defined_pairVar _ _ _), RatForm.eval_one, eval_pairVar]
  exact (sub_pos.2 (twoPoint_lt_one hp₁ hne)).ne'

/-- The residuals of the inverse matrix vanish as the spacing tends to infinity. -/
theorem vanishes_inverseTests (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) (hm : 2 ≤ m)
    (hl : 0 < l) (hh : Tendsto h F atTop)
    (hx : ∀ a, ReaderAt m l o₁ o₂ o o' o₃ (x a) (.ofSpacing k h₁ (h a))) :
    ∀ r ∈ inverseTests o₂ o o' d l, r.Vanishes F fun a => pairReading p (x a) := by
  refine List.forall_mem_flatMap.2 fun i hi => List.forall_mem_map.2 fun j hj => ?_
  have hi := List.mem_range.1 hi
  have hj := List.mem_range.1 hj
  refine LogForm.vanishes_testExpMul (.of_forall fun a => ?_) ?_ ?_
  · simp [defined_timeForm hp]
  · exact (hh.eventually (Reader.eventually_det_slope_ofSpacing_ne_zero k h₁ hd hp hpc)).mono
      fun a ha => ((hx a).defined_invForm hp hl i j).2 ha
  · refine ((Reader.tendsto_exp_mul_inv_slope_ofSpacing k h₁ hd hp hpc ⟨i, hi⟩ ⟨j, hj⟩).comp
      hh).congr fun a => ?_
    have hinv := (hx a).eval_invForm hp hl ⟨i, hi⟩ ⟨j, hj⟩
    rw [hinv, LogForm.eval_smul, (hx a).clock₂.eval_timeForm hm, Function.comp_apply,
      Reader.time_def, Rat.cast_neg, neg_mul]

/-- The residuals of the affine approximation vanish as the spacing tends to infinity. -/
theorem vanishes_fitTests (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) (hm : 2 ≤ m)
    (hl : 0 < l) (hh : Tendsto h F atTop)
    (hx : ∀ a, ReaderAt m l o₁ o₂ o o' o₃ (x a) (.ofSpacing k h₁ (h a))) :
    ∀ r ∈ fitTests o₂ o o' d l, r.Vanishes F fun a => pairReading p (x a) := by
  refine List.forall_mem_flatMap.2 fun c hc => List.forall_mem_map.2 fun i hi => ?_
  have hi := List.mem_range.1 hi
  have hc := List.mem_range.1 hc
  refine LogForm.vanishes_testExpMul (.of_forall fun a => ?_) (.of_forall fun a => ?_) ?_
  · simp [defined_timeForm hp]
  · simp [defined_ratioForm hp, defined_slopeForm hp]
  · refine ((Reader.tendsto_exp_mul_ratio_sub_ofSpacing k h₁ hd hp hpc ⟨i, hi⟩
      fun i => digit (l + 1) c i).comp hh).congr fun a => ?_
    have hfit := (hx a).eval_fit hp hl hc ⟨i, hi⟩
    rw [hfit, LogForm.eval_smul, (hx a).clock₂.eval_timeForm hm, Function.comp_apply,
      Reader.time_def]

/-- The pairs of labels that are designated short have the value of a genuine short step. -/
theorem ReaderAt.twoPoint_shortPairs {x : ℕ → Site d} {h : ℕ}
    (hx : ReaderAt m l o₁ o₂ o o' o₃ x (.ofSpacing k h₁ h)) :
    ∀ e ∈ shortPairs o o' d l, twoPoint p (x e.1) (x e.2) = twoPoint p 0 (step 0 : Site d) := by
  refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun i hi => ?_,
    List.forall_mem_flatMap.2 fun c hc => List.forall_mem_flatMap.2 fun i hi e he => ?_⟩
  · have hi := List.mem_range.1 hi
    have h₁ := hx.probe ⟨i, hi⟩
    have h₂ := hx.probe' ⟨i, hi⟩
    rw [h₁, h₂]
    exact Reader.twoPoint_probe_ofSpacing k _ h ⟨i, hi⟩
  · have hi := List.mem_range.1 hi
    have hc := List.mem_range.1 hc
    split_ifs at he with hl
    · exact absurd he List.not_mem_nil
    · obtain rfl := List.mem_singleton.1 he
      have hj : digit (l + 1) c i + 1 < l + 1 :=
        Nat.succ_lt_succ ((digit_le l c i).lt_of_ne hl)
      rw [hx.grid c hc, hx.grid _ (add_pow_lt hc hi hj),
        ← Reader.twoPoint_grid_ofSpacing k h₁ h (fun i => digit (l + 1) c i) ⟨i, hi⟩]
      congr 2
      funext j
      rw [digit_add_pow hj, Pi.add_apply, Pi.single_apply]
      simp only [Fin.ext_iff]

end Reader

end Percolation.Lattice
