/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ArmEstimate

/-!
# Two-arm delay algebra

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.Clock

/-- Convert the nonnegative integral comparison to a real inequality and record finiteness. -/
theorem score_real_le {s : ℝ≥0∞} {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r)
    (h : s + ENNReal.ofReal r ≤ ENNReal.ofReal d) : s ≠ ⊤ ∧ s.toReal + r ≤ d := by
  have hd_top : ENNReal.ofReal d ≠ ⊤ := ENNReal.ofReal_ne_top
  have hs : s ≠ ⊤ := ne_top_of_le_ne_top hd_top (le_trans le_self_add h)
  refine ⟨hs, ?_⟩
  have hm := ENNReal.toReal_mono hd_top h
  rwa [ENNReal.toReal_add hs ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal hd] at hm

/-- Convert the nonnegative-integral payment of one side to a finite real payment. -/
theorem loss_real_le {g s : ℝ≥0∞} {a c D R : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hd : 0 ≤ D) (hr : 0 ≤ R) (hs : s ≠ ⊤)
    (h : 2 * g ≤ ENNReal.ofReal a * ENNReal.ofReal D + ENNReal.ofReal c * s +
      2 * ENNReal.ofReal R) :
    g ≠ ⊤ ∧ 2 * g.toReal ≤ a * D + c * s.toReal + 2 * R := by
  have hAD : ENNReal.ofReal a * ENNReal.ofReal D ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hCS : ENNReal.ofReal c * s ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs
  have hR2 : 2 * ENNReal.ofReal R ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hsum : ENNReal.ofReal a * ENNReal.ofReal D + ENNReal.ofReal c * s +
      2 * ENNReal.ofReal R ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hAD, hCS⟩, hR2⟩
  have h2g : 2 * g ≠ ⊤ := ne_top_of_le_ne_top hsum h
  have hg : g ≠ ⊤ := by
    rintro rfl
    exact h2g (ENNReal.mul_top (by norm_num))
  refine ⟨hg, ?_⟩
  have hm := ENNReal.toReal_mono hsum h
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hAD, hCS⟩) hR2,
    ENNReal.toReal_add hAD hCS] at hm
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hc,
    ENNReal.toReal_ofReal hd, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofNat] at hm
  linarith

/-- Summing the two one-sided comparisons and the initial budget gives the mean delay. -/
theorem two_arm_delay {D a c τ θ w H H' : ℝ} {S R : Bool → ℝ} {g : Bool → ℝ≥0∞}
    (hD : 0 ≤ D) (hw : 0 < w) (hθ : 0 ≤ θ) (hH : H = (S true + S false) / 2)
    (hH' : H' = (R true + R false) / 2)
    (hd : ENNReal.ofReal D ≤ ENNReal.ofReal w + (g true + g false) +
      ENNReal.ofReal θ * ENNReal.ofReal D)
    (hg : ∀ z, g z ≠ ⊤ ∧ 2 * (g z).toReal ≤ a * D + c *
      ((1052 / 1000 + 1 / w) * D + Real.log 6 + S z - R z) + 2 * (τ * (S z + Real.log 2))) :
    D ≤ w + (a + θ) * D + c * ((1052 / 1000 + 1 / w) * D + (H - H') + Real.log 6) +
      2 * τ * (H + Real.log 2) := by
  have hgt := hg true
  have hgf := hg false
  have hgsum : ENNReal.ofReal w + (g true + g false) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.add_ne_top.2 ⟨hgt.1, hgf.1⟩⟩
  have hfin : ENNReal.ofReal w + (g true + g false) + ENNReal.ofReal θ * ENNReal.ofReal D ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hgsum, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have hm := ENNReal.toReal_mono hfin hd
  rw [ENNReal.toReal_add hgsum (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hgt.1, hgf.1⟩),
    ENNReal.toReal_add hgt.1 hgf.1] at hm
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw.le, ENNReal.toReal_ofReal hθ,
    ENNReal.toReal_ofReal hD] at hm
  subst hH hH'
  have ht := hgt.2
  have hf := hgf.2
  linarith

end Percolation.Influence.Clock
