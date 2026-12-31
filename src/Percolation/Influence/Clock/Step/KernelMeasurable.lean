/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Endpoint

/-!
# Joint measurability of a wait-weighted scan

The rate, arrival budget, completion test and wait payment may depend on the same parameter.
We integrate scaled waits against one fixed probability law at positive rates. At nonpositive
rates the exponential sequence law is zero. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {X : Type*} [MeasurableSpace X]

/-- At a nonpositive rate the exponential density vanishes, so the product construction
for a family of probability measures returns the zero measure. -/
theorem expSeqLaw_eq_zero_of_nonpos {v : ℝ} (hv : v ≤ 0) : expSeqLaw v = 0 := by
  have hd : exponentialPDF v = 0 := by
    funext x
    rcases lt_or_ge x 0 with hx | hx
    · exact exponentialPDF_of_neg hx
    rw [exponentialPDF_of_nonneg hx]
    exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hv (Real.exp_pos _).le)
  have he : expMeasure v = 0 := by
    change volume.withDensity (exponentialPDF v) = 0
    rw [hd, withDensity_zero]
  have hn : ¬ ∀ _ : ℕ, IsProbabilityMeasure (expMeasure v) := by
    intro h
    have hmass := (h 0).measure_univ
    rw [he] at hmass
    exact zero_ne_one hmass
  rw [expSeqLaw, Measure.infinitePi, dite_eq_right hn]

/-- Integrate a jointly measurable nonnegative test of exponential waits with a varying rate.
No restriction to a finite prefix, or to strictly positive rate parameters, is needed. -/
theorem measurable_lintegral_expSeqLaw {v : X → ℝ} (hv : Measurable v)
    {g : X → (ℕ → ℝ) → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    Measurable fun x => ∫⁻ W, g x W ∂expSeqLaw (v x) := by
  let f := fun x (W : ℕ → ℝ) => g x (fun i => W i / v x)
  have hf : Measurable (Function.uncurry f) :=
    hg.comp (measurable_fst.prodMk (Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_snd).div (hv.comp measurable_fst)))
  have heq (x : X) : (∫⁻ W, g x W ∂expSeqLaw (v x)) =
      if 0 < v x then ∫⁻ W, f x W ∂expSeqLaw 1 else 0 := by
    split
    · rename_i hx
      have hm : Measurable fun (W : ℕ → ℝ) i => v x * W i :=
        Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i)
      rw [← map_scale_expSeqLaw hx, lintegral_map (hf.of_uncurry_left (x := x)) hm]
      simp only [f, mul_div_cancel_left₀ _ hx.ne']
    · rename_i hx
      rw [expSeqLaw_eq_zero_of_nonpos (not_lt.mp hx), lintegral_zero_measure]
  simp_rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_const hv)
    hf.lintegral_prod_right measurable_const

namespace Search

variable {V E : Type*} {F : X → List (E × ℝ) → ℝ≥0∞}

-- The parameter entering the test can be shared by both blocks of marks.
private theorem measurable_append_param {Y : Type*} [MeasurableSpace Y]
    (hF : ∀ (n : ℕ) (π : Fin n → E), Measurable fun p : X × (Fin n → ℝ) =>
      F p.1 (List.ofFn fun i => (π i, p.2 i)))
    {m n : ℕ} (π : Fin m → E) (ρ : Fin n → E) {x : Y → X}
    {u : Y → Fin m → ℝ} {w : Y → Fin n → ℝ}
    (hx : Measurable x) (hu : Measurable u) (hw : Measurable w) :
    Measurable fun y => F (x y) (List.ofFn (fun i => (π i, u y i)) ++
      List.ofFn (fun i => (ρ i, w y i))) := by
  have hm : Measurable fun y => Fin.append (u y) (w y) := by
    refine Measurable.of_eval fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact (measurable_pi_apply j).comp hu
    · simp only [Fin.append_right]
      exact (measurable_pi_apply j).comp hw
  convert (hF _ (Fin.append π ρ)).comp (hx.prodMk hm) using 1
  funext y
  rw [← List.ofFn_fin_append]
  dsimp only [Function.comp_apply]
  congr 2
  funext i
  exact Fin.addCases (fun j => by simp) (fun j => by simp) i

variable [Fintype E] (s : Search V E)

/-- Restoring the low marks preserves joint measurability on every mark cube, even when
both the split point and the completion test depend on the parameter. -/
theorem measurable_restore {u : X → ℝ} (hu : Measurable u)
    (hF : ∀ (n : ℕ) (π : Fin n → E), Measurable fun p : X × (Fin n → ℝ) =>
      F p.1 (List.ofFn fun i => (π i, p.2 i)))
    (n : ℕ) (π : Fin n → E) :
    Measurable fun p : X × (Fin n → ℝ) =>
      s.restore (u p.1) (F p.1) (List.ofFn fun i => (π i, p.2 i)) := by
  unfold restore
  refine measurable_poissonLIntegral (Measurable.of_eval fun e =>
    (hu.comp measurable_fst).mul_const (s.rate e)) ?_
  intro m ρ
  simp only [List.map_ofFn]
  refine measurable_append_param hF π ρ measurable_fst.fst ?_ ?_
  · exact Measurable.of_eval fun i => (hu.comp measurable_fst.fst).add
      ((measurable_const.sub (hu.comp measurable_fst.fst)).mul
        ((measurable_pi_apply i).comp measurable_fst.snd))
  · exact Measurable.of_eval fun i => (hu.comp measurable_fst.fst).mul
      ((measurable_pi_apply i).comp measurable_snd)

variable [Fintype V] [DecidableEq V] [DecidableEq E] {v : X → ℝ} {k : X → ℕ}

/-- Joint measurability in a parameter and the entire sequence of waits. The scan budget
may vary measurably; the completion test need not be symmetric. -/
theorem measurable_kernel_param (hv : Measurable v) (hk : Measurable k)
    (hF : ∀ (n : ℕ) (π : Fin n → E), Measurable fun p : X × (Fin n → ℝ) =>
      F p.1 (List.ofFn fun i => (π i, p.2 i))) :
    Measurable fun p : X × (ℕ → ℝ) => s.kernel (v p.1) (k p.1) (F p.1) p.2 := by
  suffices Measurable fun p : (X × (ℕ → ℝ)) × ℕ =>
      s.kernel (v p.1.1) p.2 (F p.1.1) p.1.2 from
    this.comp (f := fun p : X × (ℕ → ℝ) => (p, k p.1))
      (measurable_id.prodMk (hk.comp measurable_fst))
  refine measurable_from_prod_countable_left fun j => ?_
  unfold kernel
  refine Measurable.lintegral_prod_right (ν := unitSeqLaw) ?_
  refine measurable_scanPrefixWithFuel s.network s.partition s.chooseNext s.allAtoms s.fuel
    (α := (X × (ℕ → ℝ)) × (ℕ → ℝ)) j s.fuel s.initial s.done
    (measurable_const (a := s.rate)) measurable_fst.snd measurable_snd
    (fun p a q => poissonLIntegral (fun e => v p.1.1 * q e) (fun w => F p.1.1 (a ++ w))) ?_
  intro n π u q hu hq
  refine measurable_poissonLIntegral (Measurable.of_eval fun e =>
    (hv.comp measurable_fst.fst).mul ((measurable_pi_apply e).comp hq)) ?_
  exact fun _ ρ => measurable_append_param hF π ρ measurable_fst.fst.fst
    (hu.comp measurable_fst) measurable_snd

/-- The wait-weighted mean is measurable for any jointly measurable payment and any
completion test jointly measurable on the mark cubes. -/
theorem measurable_mean (hv : Measurable v) (hk : Measurable k)
    (hF : ∀ (n : ℕ) (π : Fin n → E), Measurable fun p : X × (Fin n → ℝ) =>
      F p.1 (List.ofFn fun i => (π i, p.2 i)))
    {f : X → (ℕ → ℝ) → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable fun x => s.mean (v x) (k x) (F x) (f x) :=
  measurable_lintegral_expSeqLaw hv (g := fun x W => f x W * s.kernel (v x) (k x) (F x) W)
    (hf.mul (s.measurable_kernel_param hv hk hF))

end Search
end Percolation.Influence.Clock
