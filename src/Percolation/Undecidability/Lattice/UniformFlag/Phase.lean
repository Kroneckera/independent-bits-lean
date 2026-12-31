/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Phase.ShortChain.Test
public import Percolation.Lattice.Planar.ScaleTest
public import Percolation.Undecidability.Lattice.UniformFlag.Constants
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Blocks

/-!
# Reading the subcritical scale from pair variables

Outline: `GUIDE.md` §10.18. The three-label planar test and the short chain test give scale
blocks. Both estimates assume subcriticality; neither test has to recognize the phase. On an
axis the residuals and the scale tend to zero together. At bias zero neither block accepts.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Percolation.Lattice.UniformFlag

variable {d : ℕ} {p : unitInterval} {α : Type*} [Primcodable α]

/-- A sequence with vanishing residuals and scale supplies witnesses on just the required
labels. Soundness gives definedness and positivity of the scale on the chosen placement. -/
private theorem complete_of_vanishes {ph : ScaleBlock} (hs : ph.Sound d)
    (ht : ∀ r ∈ ph.tests, r.UsesOnly (labelPairs ph.labels))
    (hw : ph.scale.UsesOnly (labelPairs ph.labels))
    (h : ∀ p : unitInterval, 0 < p → p < criticalBias d → ∃ f : ℕ → ℕ → Site d,
      (∀ n, f n 0 = 0) ∧ (∀ r ∈ ph.tests, r.Vanishes atTop fun n => pairReading p (f n)) ∧
      Tendsto (fun n => ph.scale.eval (pairReading p (f n))) atTop (𝓝 0)) : ph.Complete d := by
  intro p hp hpc ε hε
  obtain ⟨f, hzero, hv, hlim⟩ := h p hp hpc
  obtain ⟨n, hn, hsmall⟩ := ((eventually_acceptsWithin (lt_min hε one_pos) hv).and
    (hlim.eventually_lt_const hε)).exists
  refine ⟨f n, hzero n, fun x hx => ?_⟩
  have he : ∀ e ∈ labelPairs ph.labels, pairReading p x e = pairReading p (f n) e := by
    intro e he
    rw [pairReading, pairReading, hx e.1 (he.1.trans he.2), hx e.2 he.2]
  have ha : AcceptsWithin (min ε 1) ph.tests (pairReading p x) := by
    refine ⟨fun r hr => ?_, ?_⟩
    · rw [RatForm.defined_iff, (ht r hr).2.eval_congr he]
      exact hn.defined hr
    · have heval : (ph.tests.map fun r => r.eval (pairReading p x) ^ 2) =
          ph.tests.map fun r => r.eval (pairReading p (f n)) ^ 2 :=
        List.map_congr_left fun r hr => congrArg (· ^ 2) ((ht r hr).eval_congr he)
      rw [heval]
      exact hn.2
  obtain ⟨hdef, hpos, -⟩ := hs p hp hpc x (ha.accepts (min_le_right _ _))
  exact ⟨ha.mono (min_le_left _ _), hdef, hpos, (hw.eval_congr he).trans_lt hsmall⟩

/-! ### The planar scale block -/

/-- Compare the end-to-end probability with the probability on each of two links. -/
def planePhaseTests : List (RatForm (ℕ × ℕ)) :=
  [pairVar 0 2 / (.const planePhaseConst * pairVar 0 1),
   pairVar 0 2 / (.const planePhaseConst * pairVar 1 2)]

/-- The planar scale is a constant times a power of the product of the link probabilities. -/
def planePhaseScale : RatForm (ℕ × ℕ) :=
  .const planePhaseConst * (pairVar 0 1 * pairVar 1 2) ^ planePhaseExp

/-- The planar scale block uses three labels, including the origin. -/
def planePhaseSyntax : ScaleBlock :=
  ⟨3, planePhaseTests, planePhaseScale⟩

/-- The planar residuals use only the three indicated labels. -/
theorem usesOnly_planePhaseTests : ∀ r ∈ planePhaseTests, r.UsesOnly (labelPairs 3) := by
  intro r hr
  simp only [planePhaseTests, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> uses_labels

/-- The planar scale uses the same three labels. -/
theorem usesOnly_planePhaseScale : planePhaseScale.UsesOnly (labelPairs 3) := by
  unfold planePhaseScale
  uses_labels

/-- Value of the planar scale on a placement. -/
theorem eval_planePhaseScale (p : unitInterval) (x : ℕ → Site d) :
    planePhaseScale.eval (pairReading p x) = (planePhaseConst : ℝ) *
      (twoPoint p (x 0) (x 1) * twoPoint p (x 1) (x 2)) ^ planePhaseExp := by
  rw [planePhaseScale, RatForm.eval_mul, RatForm.eval_const, RatForm.eval_pow,
    RatForm.eval_mul, eval_pairVar, eval_pairVar]

private theorem plane_comparison {x : ℕ → Site d}
    (h : Accepts planePhaseTests (pairReading p x)) {i j : ℕ}
    (hm : pairVar 0 2 / (.const planePhaseConst * pairVar i j) ∈ planePhaseTests) :
    twoPoint p (x 0) (x 2) < (planePhaseConst : ℝ) * twoPoint p (x i) (x j) := by
  have hne := (RatForm.defined_div.mp (h.defined hm)).2.2
  rw [RatForm.eval_mul, RatForm.eval_const, eval_pairVar] at hne
  have hpos := lt_of_le_of_ne (mul_nonneg (Rat.cast_pos.2 planePhaseConst_bounds.1).le
    (twoPoint_nonneg p (x i) (x j))) (Ne.symm hne)
  have hlt := (le_abs_self _).trans_lt (h.abs_eval_lt_one hm)
  rwa [RatForm.eval_div, RatForm.eval_mul, RatForm.eval_const, eval_pairVar, eval_pairVar,
    div_lt_one hpos] at hlt

/-- The reciprocal of an accepted planar scale bounds the full subcritical scale. -/
theorem planePhaseSyntax_sound : planePhaseSyntax.Sound 2 := by
  intro p hp hpc x h
  change Accepts planePhaseTests _ at h
  dsimp only [planePhaseSyntax]
  refine ⟨RatForm.defined_mul.2 ⟨RatForm.defined_const _,
    (RatForm.defined_mul.2 ⟨defined_pairVar 0 1 _, defined_pairVar 1 2 _⟩).pow _⟩, ?_⟩
  rw [eval_planePhaseScale]
  exact plane_scaleTest_sound hp hpc _ _ _
    (plane_comparison h (i := 0) (j := 1) (List.mem_cons_self ..))
    (plane_comparison h (i := 1) (j := 2) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

/-- The equally spaced triple on an axis makes both residuals and the scale arbitrarily small. -/
theorem planePhaseSyntax_complete : planePhaseSyntax.Complete 2 := by
  apply complete_of_vanishes planePhaseSyntax_sound usesOnly_planePhaseTests
    usesOnly_planePhaseScale
  intro p hp hpc
  obtain ⟨hr, hw⟩ := plane_scaleTest_complete hp hpc
  let f : ℕ → ℕ → Site 2 := fun n k => (k * n) • step (0 : Fin 2)
  have hc : (0 : ℝ) < planePhaseConst := Rat.cast_pos.2 planePhaseConst_bounds.1
  refine ⟨f, fun n => by simp [f], ?_, hw.congr fun n => ?_⟩
  · have hlink (n : ℕ) : twoPoint p (n • step (0 : Fin 2)) ((2 * n) • step (0 : Fin 2)) =
        twoPoint p 0 (n • step (0 : Fin 2)) := by
      rw [twoPoint_eq_zero_sub, two_mul, add_nsmul, add_sub_cancel_left]
    intro r hr'
    simp only [planePhaseSyntax, planePhaseTests, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl <;>
      refine ⟨.of_forall fun n => by simp [hc.ne', (twoPoint_pos hp _ _).ne'], hr.congr ?_⟩ <;>
      intro n <;>
      simp only [RatForm.eval_div, RatForm.eval_mul, RatForm.eval_const, eval_pairVar, f,
        zero_mul, zero_smul, one_mul, hlink]
  · simp only [planePhaseSyntax, eval_planePhaseScale, f, zero_mul, zero_smul, one_mul]

/-! ### The short chain scale block -/

/-- The negative logarithm of the ratio of the end-to-end probability to the threshold
for link `i`. -/
def chainLinkLog (d i : ℕ) : LogForm (ℕ × ℕ) :=
  pairLog 0 (shortChainLen d) - ((shortChainLen d : ℚ) - shortChainEps d) • pairLog i (i + 1) +
    .log (.const (shortChainConst d))

/-- One positive-logarithm test per link. -/
def chainPhaseTests (d : ℕ) : List (RatForm (ℕ × ℕ)) :=
  (List.range (shortChainLen d)).map fun i => (chainLinkLog d i).testPos

/-- The scale obtained from the product of the fifth powers of the link probabilities. -/
def chainPhaseScale (d : ℕ) : RatForm (ℕ × ℕ) :=
  .const (shortChainConst d) *
    ((List.range (shortChainLen d)).map fun i => pairVar i (i + 1) ^ 5).prod

/-- The short chain block requires one more label than there are links. -/
def chainPhaseSyntax (d : ℕ) : ScaleBlock :=
  ⟨shortChainLen d + 1, chainPhaseTests d, chainPhaseScale d⟩

/-- Constructing the short chain tests is primitive recursive in the dimension. -/
@[fun_prop]
theorem primrec_chainPhaseTests {d : α → ℕ} (hd : Primrec d) :
    Primrec fun x => chainPhaseTests (d x) := by
  unfold chainPhaseTests chainLinkLog
  primrec

/-- Constructing the short chain scale is primitive recursive in the dimension. -/
@[fun_prop]
theorem primrec_chainPhaseScale {d : α → ℕ} (hd : Primrec d) :
    Primrec fun x => chainPhaseScale (d x) := by
  unfold chainPhaseScale
  primrec

/-- The short chain tests use only pairs of labels on the chain. -/
theorem usesOnly_chainPhaseTests (d : ℕ) :
    ∀ r ∈ chainPhaseTests d, r.UsesOnly (labelPairs (shortChainLen d + 1)) := by
  intro r hr
  simp only [chainPhaseTests, List.mem_map, List.mem_range] at hr
  obtain ⟨i, hi, rfl⟩ := hr
  unfold chainLinkLog
  uses_labels

/-- The short chain scale uses only pairs of labels on the chain. -/
theorem usesOnly_chainPhaseScale (d : ℕ) :
    (chainPhaseScale d).UsesOnly (labelPairs (shortChainLen d + 1)) := by
  refine (RatForm.usesOnly_const _).mul (RatForm.usesOnly_list_prod ?_)
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
  exact (usesOnly_pairVar (Nat.lt_succ_of_lt (List.mem_range.1 hi))
    (Nat.succ_lt_succ (List.mem_range.1 hi))).pow 5

/-- The scale expression evaluates to the scale in the short chain estimate. -/
theorem eval_chainPhaseScale (p : unitInterval) (x : ℕ → Site d) :
    (chainPhaseScale d).eval (pairReading p x) = shortChainScale d p x := by
  simp only [chainPhaseScale, RatForm.eval_mul, RatForm.eval_const, RatForm.eval_prod_range,
    RatForm.eval_pow, eval_pairVar, shortChainScale_def]

/-- Value of a single link comparison at a positive bias. -/
theorem eval_chainLinkLog (hd : 2 ≤ d) (hp : 0 < p) (x : ℕ → Site d) (i : ℕ) :
    (chainLinkLog d i).eval (pairReading p x) =
      -Real.log (twoPoint p (x 0) (x (shortChainLen d)) / ((shortChainConst d : ℝ) *
        twoPoint p (x i) (x (i + 1)) ^ ((shortChainLen d : ℝ) - shortChainEps d))) := by
  have hc : (0 : ℝ) < shortChainConst d := Rat.cast_pos.2 (shortChainConst_bounds hd).1
  have hi := twoPoint_pos hp (x i) (x (i + 1))
  simp only [chainLinkLog, LogForm.eval_add, LogForm.eval_sub, LogForm.eval_smul,
    LogForm.eval_log, RatForm.eval_const, eval_pairLog, Rat.cast_sub, Rat.cast_natCast]
  rw [Real.log_div (twoPoint_pos hp _ _).ne' (mul_pos hc (Real.rpow_pos_of_pos hi _)).ne',
    Real.log_mul hc.ne' (Real.rpow_pos_of_pos hi _).ne', Real.log_rpow hi]
  ring

private theorem chainLinkLog_pos (hd : 2 ≤ d) {x : ℕ → Site d}
    (h : Accepts (chainPhaseTests d) (pairReading p x)) {i : ℕ} (hi : i < shortChainLen d) :
    0 < (chainLinkLog d i).eval (pairReading p x) := by
  have hc : (0 : ℝ) < shortChainConst d := Rat.cast_pos.2 (shortChainConst_bounds hd).1
  have harg : (chainLinkLog d i).ArgsNonneg (pairReading p x) := by
    simp [chainLinkLog, hc.le]
  exact (h.eval_pos harg (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)).2

/-- The reciprocal of an accepted chain scale bounds the full subcritical scale. -/
theorem chainPhaseSyntax_sound (hd : 2 ≤ d) : (chainPhaseSyntax d).Sound d := by
  intro p hp hpc x h
  dsimp only [chainPhaseSyntax] at h ⊢
  refine ⟨by simp [chainPhaseScale], ?_⟩
  rw [eval_chainPhaseScale]
  refine shortChain_scaleTest_sound hd hp hpc x fun i hi => ?_
  have hc : (0 : ℝ) < shortChainConst d := Rat.cast_pos.2 (shortChainConst_bounds hd).1
  have hden := mul_pos hc (Real.rpow_pos_of_pos (twoPoint_pos hp (x i) (x (i + 1)))
    ((shortChainLen d : ℝ) - shortChainEps d))
  have hpos := chainLinkLog_pos hd h hi
  rwa [eval_chainLinkLog hd hp, neg_pos, Real.log_neg_iff (div_pos (twoPoint_pos hp _ _) hden),
    div_lt_one hden] at hpos

/-- Equally spaced points on an axis make the short chain residuals and scale arbitrarily small. -/
theorem chainPhaseSyntax_complete (hd : 2 ≤ d) : (chainPhaseSyntax d).Complete d := by
  apply complete_of_vanishes (chainPhaseSyntax_sound hd) (usesOnly_chainPhaseTests d)
    (usesOnly_chainPhaseScale d)
  intro p hp hpc
  let e : Fin d := ⟨0, zero_lt_two.trans_le hd⟩
  obtain ⟨hr, hw⟩ := shortChain_scaleTest_complete hd hp hpc e
  let f : ℕ → ℕ → Site d := fun n k => (k * n) • step e
  refine ⟨f, fun n => by simp [f], ?_, hw.congr fun n => (eval_chainPhaseScale p (f n)).symm⟩
  intro r hmem
  simp only [chainPhaseSyntax, chainPhaseTests, List.mem_map, List.mem_range] at hmem
  obtain ⟨i, hi, rfl⟩ := hmem
  have hc : (0 : ℝ) < shortChainConst d := Rat.cast_pos.2 (shortChainConst_bounds hd).1
  refine LogForm.vanishes_testPos (.of_forall fun n => ?_) ?_
  · simp [chainLinkLog, twoPoint_pos hp, hc]
  · simp only [eval_chainLinkLog hd hp]
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hr i hi)
        (.of_forall fun n => div_pos (twoPoint_pos hp _ _)
          (mul_pos hc (Real.rpow_pos_of_pos (twoPoint_pos hp _ _) _)))))

/-! ### Selection by dimension -/

/-- Use the three-label test in the plane and the short chain in higher dimensions. -/
def uniformFlagPhase (d : ℕ) : ScaleBlock :=
  if d = 2 then planePhaseSyntax else chainPhaseSyntax d

/-- The number of labels used by the scale block. -/
theorem uniformFlagPhase_labels (d : ℕ) :
    (uniformFlagPhase d).labels = if d = 2 then 3 else shortChainLen d + 1 := by
  unfold uniformFlagPhase
  split <;> rfl

/-- The scale block always includes the common origin. -/
theorem one_le_uniformFlagPhase_labels (d : ℕ) : 1 ≤ (uniformFlagPhase d).labels := by
  rw [uniformFlagPhase_labels]
  split <;> exact Nat.succ_pos _

/-- Primitive recursiveness of the number of labels in the scale block. -/
@[fun_prop]
theorem primrec_uniformFlagPhase_labels {d : α → ℕ} (hd : Primrec d) :
    Primrec fun x => (uniformFlagPhase (d x)).labels := by
  simp only [uniformFlagPhase_labels]
  primrec

/-- Primitive recursiveness of the selected scale tests. -/
@[fun_prop]
theorem primrec_uniformFlagPhase_tests {d : α → ℕ} (hd : Primrec d) :
    Primrec fun x => (uniformFlagPhase (d x)).tests := by
  refine (Primrec.ite (Primrec.eq.comp hd (Primrec.const 2))
    (Primrec.const planePhaseTests) (primrec_chainPhaseTests hd)).of_eq fun x => ?_
  unfold uniformFlagPhase
  split <;> rfl

/-- Primitive recursiveness of the selected scale expression. -/
@[fun_prop]
theorem primrec_uniformFlagPhase_scale {d : α → ℕ} (hd : Primrec d) :
    Primrec fun x => (uniformFlagPhase (d x)).scale := by
  refine (Primrec.ite (Primrec.eq.comp hd (Primrec.const 2))
    (Primrec.const planePhaseScale) (primrec_chainPhaseScale hd)).of_eq fun x => ?_
  unfold uniformFlagPhase
  split <;> rfl

/-- All scale tests stay within the selected label budget. -/
theorem usesOnly_uniformFlagPhase_tests (d : ℕ) :
    ∀ r ∈ (uniformFlagPhase d).tests, r.UsesOnly (labelPairs (uniformFlagPhase d).labels) := by
  unfold uniformFlagPhase
  split
  · exact usesOnly_planePhaseTests
  · exact usesOnly_chainPhaseTests d

/-- The scale expression stays within the selected label budget. -/
theorem usesOnly_uniformFlagPhase_scale (d : ℕ) :
    (uniformFlagPhase d).scale.UsesOnly (labelPairs (uniformFlagPhase d).labels) := by
  unfold uniformFlagPhase
  split
  · exact usesOnly_planePhaseScale
  · exact usesOnly_chainPhaseScale d

/-- The selected scale block is sound in every dimension at least two. -/
theorem uniformFlagPhase_sound (hd : 2 ≤ d) : (uniformFlagPhase d).Sound d := by
  unfold uniformFlagPhase
  split
  · subst d; exact planePhaseSyntax_sound
  · exact chainPhaseSyntax_sound hd

/-- The selected scale block is complete in every dimension at least two. -/
theorem uniformFlagPhase_complete (hd : 2 ≤ d) : (uniformFlagPhase d).Complete d := by
  unfold uniformFlagPhase
  split
  · subst d; exact planePhaseSyntax_complete
  · exact chainPhaseSyntax_complete hd

/-- At zero bias the planar comparisons are incompatible, and every pair logarithm vanishes,
so even the first short chain comparison fails. -/
theorem not_accepts_uniformFlagPhase_zero (hd : 2 ≤ d) (x : ℕ → Site d) :
    ¬Accepts (uniformFlagPhase d).tests (pairReading 0 x) := by
  intro h
  have le_one {c : ℚ} (hc : c < 1 / 2) : (c : ℝ) ≤ 1 := by
    exact_mod_cast hc.le.trans (by norm_num : (1 / 2 : ℚ) ≤ 1)
  unfold uniformFlagPhase at h
  split at h
  · change Accepts planePhaseTests _ at h
    by_cases he : x 0 = x 1
    · have hv := plane_comparison h (i := 1) (j := 2)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rw [he] at hv
      exact hv.not_ge (mul_le_of_le_one_left (twoPoint_nonneg _ _ _)
        (le_one planePhaseConst_bounds.2))
    · have hu := plane_comparison h (i := 0) (j := 1) (List.mem_cons_self ..)
      rw [twoPoint_zero_of_ne he, mul_zero] at hu
      exact hu.not_ge (twoPoint_nonneg _ _ _)
  · have hpos := chainLinkLog_pos hd h (shortChainLen_pos d)
    simp only [chainLinkLog, LogForm.eval_add, LogForm.eval_sub, LogForm.eval_smul,
      LogForm.eval_log, RatForm.eval_const, eval_pairLog, log_twoPoint_zero_bias, neg_zero,
      mul_zero, sub_zero, zero_add] at hpos
    exact hpos.not_ge (Real.log_nonpos (Rat.cast_pos.2 (shortChainConst_bounds hd).1).le
      (le_one (shortChainConst_bounds hd).2))

end Percolation.Lattice.UniformFlag
