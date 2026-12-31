/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.Merger
public import Percolation.Tools.Analysis.CapKernel

/-!
# A potential for capped mergers

Outline: `GUIDE.md` §8. At scale `s`, a merger decreases the expected number of marked
classes by the probability that both merging classes are marked. We integrate this count
up to `a / 2` and add an atom at `a / 2`. The negative of the resulting weighted sum,
normalized by `8 / 11`, increases by at least the smaller of the two masses and the cap.

Consequently adding or subtracting a function with capped mergers gives two increasing
functions on the bond cube. Neither conclusion requires the weights to sum to one.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory

namespace Setoid

variable {V : Type*} [Fintype V] {r : Setoid V} {w : V → ℝ} {a : ℝ}

/-- A class sum of functions integrable in the scale at each nonnegative mass is integrable. -/
theorem intervalIntegrable_classSum (r : Setoid V) (hw : ∀ v, 0 ≤ w v) {f : ℝ → ℝ → ℝ}
    {b : ℝ} (hf : ∀ m, 0 ≤ m → IntervalIntegrable (fun s => f s m) volume a b) :
    IntervalIntegrable (fun s => r.classSum w (f s)) volume a b := by
  classical
  simpa only [classSum, sum_fn] using
    IntervalIntegrable.sum univ fun q (_ : q ∈ (univ : Finset (Quotient r))) =>
      hf (∑ v with Quotient.mk r v = q, w v) (sum_nonneg fun v _ => hw v)

/-- The drop in the marked class count is the product of the two hit probabilities. -/
theorem classSum_one_sub_exp_neg_div_sub {x y : V} (hxy : ¬r x y) (s : ℝ) :
    (r.classSum w fun m => 1 - Real.exp (-(m / s))) -
      ((r ⊔ block {x, y}).classSum w fun m => 1 - Real.exp (-(m / s))) =
        (1 - Real.exp (-(r.mass w {x} / s))) * (1 - Real.exp (-(r.mass w {y} / s))) := by
  rw [classSum_sup_block hxy, add_div, neg_add, Real.exp_add]
  ring

private theorem capKernel_le_classSum_sub {x y : V} (hxy : ¬r x y) {z s : ℝ} (hz : 0 ≤ z)
    (hx : z ≤ r.mass w {x}) (hy : z ≤ r.mass w {y}) (hs : 0 ≤ s) :
    Real.capKernel (z / s) ≤ (r.classSum w fun m => 1 - Real.exp (-(m / s))) -
      ((r ⊔ block {x, y}).classSum w fun m => 1 - Real.exp (-(m / s))) := by
  have h : 0 ≤ 1 - Real.exp (-(z / s)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hz hs)))
  have mono : Monotone fun m : ℝ => 1 - Real.exp (-(m / s)) := fun _ _ hle =>
    sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hle hs))) _
  rw [classSum_one_sub_exp_neg_div_sub hxy, Real.capKernel_def, sq]
  exact mul_le_mul (mono hx) (mono hy) h (h.trans (mono hx))

/-- The negative marked class count integrated over `0 < s ≤ a / 2`, with an additional
atom of mass `5 a / 4` at `a / 2` and normalization `8 / 11`. -/
noncomputable def cappedMergerPotential (r : Setoid V) (w : V → ℝ) (a : ℝ) : ℝ :=
  -(8 / 11) * (5 / 4 * a * (r.classSum w fun m => 1 - Real.exp (-(m / (a / 2)))) +
    ∫ s in 0..a / 2, r.classSum w fun m => 1 - Real.exp (-(m / s)))

/-- Expansion into the endpoint and integral terms. -/
theorem cappedMergerPotential_def (r : Setoid V) (w : V → ℝ) (a : ℝ) :
    r.cappedMergerPotential w a =
      -(8 / 11) * (5 / 4 * a * (r.classSum w fun m => 1 - Real.exp (-(m / (a / 2)))) +
        ∫ s in 0..a / 2, r.classSum w fun m => 1 - Real.exp (-(m / s))) := rfl

/-- A zero cap needs no potential. -/
@[simp] theorem cappedMergerPotential_zero (r : Setoid V) (w : V → ℝ) :
    r.cappedMergerPotential w 0 = 0 := by simp [cappedMergerPotential]

/-- A merger raises the potential by at least the minimum of the two masses and the cap. -/
theorem min_le_cappedMergerPotential_sub (hw : ∀ v, 0 ≤ w v) (ha : 0 ≤ a) {x y : V}
    (hxy : ¬r x y) :
    min (min (r.mass w {x}) (r.mass w {y})) a ≤
      (r ⊔ block {x, y}).cappedMergerPotential w a - r.cappedMergerPotential w a := by
  let z := min (min (r.mass w {x}) (r.mass w {y})) a
  have hz : 0 ≤ z := le_min (le_min (mass_nonneg hw _) (mass_nonneg hw _)) ha
  have hx : z ≤ r.mass w {x} := (min_le_left _ _).trans (min_le_left _ _)
  have hy : z ≤ r.mass w {y} := (min_le_left _ _).trans (min_le_right _ _)
  have hb : 0 ≤ a / 2 := by positivity
  have hint (π : Setoid V) := π.intervalIntegrable_classSum hw
    (f := fun s m => 1 - Real.exp (-(m / s))) fun _ hm =>
      Real.intervalIntegrable_one_sub_exp_neg_div hm hb
  have h := Real.mul_le_capKernel_add_integral hz (min_le_right _ _)
  have hend := mul_le_mul_of_nonneg_left (capKernel_le_classSum_sub hxy hz hx hy hb)
    (show 0 ≤ 5 / 4 * a by positivity)
  have hint' := intervalIntegral.integral_mono_on hb (Real.intervalIntegrable_capKernel_div hz hb)
    ((hint r).sub (hint (r ⊔ block {x, y}))) fun _ hs =>
      capKernel_le_classSum_sub hxy hz hx hy hs.1
  rw [intervalIntegral.integral_sub (hint r) (hint (r ⊔ block {x, y}))] at hint'
  have hsum := h.trans (add_le_add hend hint')
  rw [cappedMergerPotential_def, cappedMergerPotential_def]
  change z ≤ _
  linear_combination (8 / 11) * hsum

end Setoid

namespace Percolation.HasCappedMergers

variable {V E : Type*} [Fintype V] [DecidableEq E] {G : Network V E} {w : V → ℝ} {a : ℝ}
  {F : Setoid V → ℝ}

/-- On opening an edge, the potential increment dominates the absolute increment of `F`. -/
theorem abs_sub_le_cappedMergerPotential_sub_update (hG : G.IsBond) (hw : ∀ v, 0 ≤ w v)
    (ha : 0 ≤ a) (hF : HasCappedMergers G w a F) (ω : E → Bool) (e : E) :
    |F (G.conn (Function.update ω e true)) - F (G.conn ω)| ≤
      (G.conn (Function.update ω e true)).cappedMergerPotential w a -
        (G.conn ω).cappedMergerPotential w a := by
  by_cases h : ∃ x ∈ G.members e, ∃ y ∈ G.members e, ¬G.conn ω x y
  · obtain ⟨x, hx, y, hy, hxy⟩ := h
    refine (hF ω e x hx y hy hxy).trans ?_
    rw [hG.conn_update_true hx hy hxy]
    exact Setoid.min_le_cappedMergerPotential_sub hw ha hxy
  · push Not at h
    rw [G.conn_update_true_of_conn h, sub_self, abs_zero, sub_self]

/-- Adding any multiple of `F` with coefficient of absolute value at most one preserves
monotonicity of the capped potential. -/
theorem monotone_cappedMergerPotential [Finite E] (hG : G.IsBond) (hw : ∀ v, 0 ≤ w v)
    (ha : 0 ≤ a) (hF : HasCappedMergers G w a F) {c : ℝ} (hc : |c| ≤ 1) :
    Monotone fun ω => (G.conn ω).cappedMergerPotential w a + c * F (G.conn ω) := by
  refine monotone_of_le_update fun ω e => ?_
  have h := hF.abs_sub_le_cappedMergerPotential_sub_update hG hw ha ω e
  rw [abs_sub_comm] at h
  rw [← sub_le_iff_le_add, add_sub_assoc, ← mul_sub, add_comm, ← le_sub_iff_add_le]
  exact (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
    (mul_le_of_le_one_left (abs_nonneg _) hc).trans h

end Percolation.HasCappedMergers
