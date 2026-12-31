/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Screen

/-!
# Survival comparison at one threshold multiplier

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {A : ArmTest E} {s : Search V E} {p : DelayParameters} {ν : Measure ℝ}
  {P : Pass E} {b l : ℝ}

open Classical in
/-- The passing part of the survival mass. -/
noncomputable def ArmTest.passTest (A : ArmTest E) (P : Pass E) (b l ξ : ℝ)
    (w : List (E × ℝ)) : ℝ≥0∞ := if P l ξ w then A.alive b l w else 0

omit [Fintype E] in
/-- A fixed multiplier gives a symmetric measurable completion test. -/
theorem ArmTest.Screen.test_pass (hs : A.Screen s p ν P b l) (h : A.Regular b) (ξ : ℝ) :
    Search.Test (A.passTest P b l ξ) where
  perm w z hw := by
    simp only [ArmTest.passTest]
    by_cases hP : P l ξ w
    · have hz := (hs.perm ξ w z hw).mp hP
      simp only [hP, hz, ↓reduceIte]
      exact (h.test_alive b l).perm w z hw
    · have hz : ¬P l ξ z := fun hz => hP ((hs.perm ξ w z hw).mpr hz)
      simp only [hP, hz, ↓reduceIte]
  meas m π := by
    have hAlive : Measurable fun q : Placement E => A.alive b l q.word :=
      Placement.measurable_iff.mpr fun m π => (h.test_alive b l).meas m π
    have hset : MeasurableSet {q : Placement E | P l ξ q.word} :=
      hs.measurable.preimage ((measurable_const (a := ξ)).prodMk measurable_id)
    have hPass : Measurable fun q : Placement E => A.passTest P b l ξ q.word := by
      simp only [ArmTest.passTest]
      exact Measurable.ite hset hAlive measurable_const
    exact Placement.measurable_iff.mp hPass m π

/-- A discounted likelihood lower bound at a fixed wait score. -/
private theorem discount_le_of_prefix {t : Timing} {p : DelayParameters} {h l ξ : ℝ}
    {W : ℕ → ℝ} {y : ℝ}
    (hy : Real.exp (-(ξ * p.linear * score h l W + p.quadratic * ξ ^ 2)) ≤ y) :
    ENNReal.ofReal (p.discount t ξ (score h l W)) *
      ENNReal.ofReal (Real.exp (ξ * p.shift / t.budget)) ≤ ENNReal.ofReal y := by
  have hdnn : 0 ≤ p.discount t ξ (score h l W) := Real.exp_nonneg _
  have hd : p.discount t ξ (score h l W) * Real.exp (ξ * p.shift / t.budget) =
      Real.exp (-(ξ * p.linear * score h l W + p.quadratic * ξ ^ 2)) := by
    rw [DelayParameters.discount, ← Real.exp_add]
    congr 1
    ring
  rw [← ENNReal.ofReal_mul hdnn, hd]
  exact ENNReal.ofReal_le_ofReal hy

/-- A successful promoted prefix passes, after paying the clock displacement. -/
theorem ArmTest.Screen.prefix_pass (hs : A.Screen s p ν P b l) (h : A.Regular b)
    (hr : ∀ e, 0 ≤ s.rate e) :
    ∀ᵐ ξ ∂ν, let k := threshIdx A.threshold l
      s.mean 1 k (A.alive b l) (fun W => ENNReal.ofReal (p.discount A.timing ξ
        (score A.threshold l W))) ≤ poissonLIntegral s.rate (A.passTest P b l ξ) := by
  filter_upwards [hs.pass, hs.range, hs.prefix_le] with ξ hpass hrange hpre
  intro k
  have hu : 0 ≤ ξ * Real.exp (-l) := mul_nonneg hrange.1 (Real.exp_nonneg _)
  have hu' : ξ * Real.exp (-l) < 1 := hrange.2
  have hC : ENNReal.ofReal (Real.exp (ξ * p.shift / A.timing.budget)) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have hT := s.mean_restore_transfer hu hu' hr k (h.test_alive b l) (hs.test_pass h ξ)
    (f := fun _ => (1 : ℝ≥0∞)) measurable_const (fun _ => ENNReal.one_ne_top)
    (fun _ _ _ => rfl) hC (by
      intro W M hW hM
      dsimp only
      intro lo rem hlo hrem
      by_cases h0 : A.alive b l ((s.run k W M).1 ++ rem) = 0
      · rw [h0]
        exact zero_le
      · obtain ⟨hP, hle⟩ := hpass W M hW hM lo rem hlo hrem h0
        simp only [ArmTest.passTest, promoted] at hP hle ⊢
        simp only [k] at hP hle ⊢
        simp only [hP, ↓reduceIte]
        exact hle)
  rw [s.mean_restore_one hu hu' hr k (hs.test_pass h ξ)] at hT
  have hE0 : ENNReal.ofReal (Real.exp (ξ * p.shift / A.timing.budget)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  refine (ENNReal.mul_le_mul_iff_right hE0 hC).mp ?_
  calc ENNReal.ofReal (Real.exp (ξ * p.shift / A.timing.budget)) *
        s.mean 1 k (A.alive b l) (fun W => ENNReal.ofReal (p.discount A.timing ξ
          (score A.threshold l W)))
      = s.mean 1 k (A.alive b l) (fun W => ENNReal.ofReal (Real.exp (ξ * p.shift /
          A.timing.budget)) * ENNReal.ofReal (p.discount A.timing ξ (score A.threshold l W))) := by
        simp only [Search.mean, mul_assoc]
        rw [lintegral_const_mul' _ _ hC]
    _ ≤ s.mean 1 k (A.alive b l) (fun W => ENNReal.ofReal
          (prefixLikelihood (ξ * Real.exp (-l)) (waitSum k W) k) * 1) := by
        simp only [Search.mean]
        refine lintegral_mono fun W => mul_le_mul_of_nonneg_right ?_ zero_le
        rw [mul_one]
        exact (mul_comm _ _).trans_le (discount_le_of_prefix (hpre W))
    _ ≤ _ := hT

end Percolation.Influence.Clock
