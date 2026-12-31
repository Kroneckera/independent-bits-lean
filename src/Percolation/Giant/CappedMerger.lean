/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Variance
public import Percolation.Giant.MergerPotential
public import Percolation.Giant.PoissonMarks
public import Percolation.Tools.Analysis.IntervalIntegral

/-!
# Variance of a function with capped mergers

Outline: `GUIDE.md` §8. At scale `s`, the variance of the marked class count is at most
`2 / s`. Thus the integral up to `a / 2` and the atom there contribute at most `2 √a` and
`(5 / 2) √a` respectively to the standard deviation before normalization. The resulting
potential has variance at most `11 a`. Harris' inequality transfers this bound to every
function whose absolute increments are dominated by those of the potential.
-/

@[expose] public section

open BernoulliCube MeasureTheory

namespace Percolation

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E] {p : E → ℝ} {w : V → ℝ}
  {a : ℝ}

/-! ### The two contributions to the standard deviation -/

private theorem bernCov_endpoint_le (ha : 0 ≤ a) {Z : (E → Bool) → ℝ}
    (hZ : bernCov p Z Z ≤ 2 / (a / 2)) :
    bernCov p (fun ω => 5 / 4 * a * Z ω) (fun ω => 5 / 4 * a * Z ω) ≤ (5 / 2 * √a) ^ 2 := by
  rw [bernCov_const_mul_left, bernCov_const_mul_right, ← mul_assoc, ← sq]
  refine (mul_le_mul_of_nonneg_left hZ (sq_nonneg _)).trans ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt ha]
  rcases ha.eq_or_lt with rfl | ha
  · simp
  · field_simp
    norm_num

private theorem bernCov_scaleIntegral_le (hp : IsBias p) (ha : 0 ≤ a)
    {Z : ℝ → (E → Bool) → ℝ}
    (hint : ∀ ω, IntervalIntegrable (fun s => Z s ω) volume 0 (a / 2))
    (hZ : ∀ s : ℝ, 0 < s → bernCov p (Z s) (Z s) ≤ 2 / s) :
    bernCov p (fun ω => ∫ s in 0..a / 2, Z s ω) (fun ω => ∫ s in 0..a / 2, Z s ω) ≤
      (2 * √a) ^ 2 := by
  have hb : 0 ≤ a / 2 := by positivity
  refine (bernCov_intervalIntegral_le hp hb hint
    ((intervalIntegrable_inv_sqrt _ _).const_mul √2) fun s hs => ?_).trans ?_
  · refine (Real.sqrt_le_sqrt (hZ s hs.1)).trans_eq ?_
    rw [Real.sqrt_div zero_le_two, div_eq_mul_inv]
  · rw [intervalIntegral.integral_const_mul, integral_inv_sqrt hb, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt zero_le_two, Real.sq_sqrt hb, Real.sq_sqrt ha]
    exact le_of_eq (by ring)

private theorem bernCov_add_le_sq (hp : IsBias p) {X Y : (E → Bool) → ℝ} {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hX : bernCov p X X ≤ u ^ 2) (hY : bernCov p Y Y ≤ v ^ 2) :
    bernCov p (fun ω => X ω + Y ω) (fun ω => X ω + Y ω) ≤ (u + v) ^ 2 := by
  have h : √(bernCov p (fun ω => X ω + Y ω) (fun ω => X ω + Y ω)) ≤
      √(bernCov p X X) + √(bernCov p Y Y) := by
    simp only [bernCov_self_eq_bernExp_sub_sq, bernExp_add]
    simp_rw [show ∀ ω, X ω + Y ω - (bernExp p X + bernExp p Y) =
      (X ω - bernExp p X) + (Y ω - bernExp p Y) from fun _ => add_sub_add_comm ..]
    exact sqrt_bernExp_add_sq_le hp (fun ω => X ω - bernExp p X) (fun ω => Y ω - bernExp p Y)
  have hX' := Real.sqrt_le_iff.mpr ⟨hu, hX⟩
  have hY' := Real.sqrt_le_iff.mpr ⟨hv, hY⟩
  exact (Real.sqrt_le_iff.mp (h.trans (add_le_add hX' hY'))).2

/-- For any random partition with the marked-count variance bound at all intensities, the
capped merger potential has variance at most `11 a`. -/
theorem bernCov_cappedMergerPotential_le {ρ : (E → Bool) → Setoid V} (hp : IsBias p)
    (hw : ∀ v, 0 ≤ w v) (ha : 0 ≤ a)
    (hmarks : ∀ h : ℝ, 0 ≤ h →
      bernCov p (fun ω => (ρ ω).classSum w fun m => 1 - Real.exp (-(h * m)))
        (fun ω => (ρ ω).classSum w fun m => 1 - Real.exp (-(h * m))) ≤ 2 * h) :
    bernCov p (fun ω => (ρ ω).cappedMergerPotential w a)
      (fun ω => (ρ ω).cappedMergerPotential w a) ≤ 11 * a := by
  let Z (s : ℝ) (ω : E → Bool) := (ρ ω).classSum w fun m => 1 - Real.exp (-(m / s))
  have hZ (s : ℝ) (hs : 0 ≤ s) : bernCov p (Z s) (Z s) ≤ 2 / s := by
    simpa only [Z, div_eq_inv_mul, mul_comm s⁻¹ (2 : ℝ)] using hmarks s⁻¹ (inv_nonneg.mpr hs)
  have h₁ := bernCov_endpoint_le ha (hZ (a / 2) (by positivity))
  have h₂ := bernCov_scaleIntegral_le hp ha (Z := Z)
    (fun ω => (ρ ω).intervalIntegrable_classSum hw (f := fun s m => 1 - Real.exp (-(m / s)))
      fun _ hm => Real.intervalIntegrable_one_sub_exp_neg_div hm (by positivity))
    (fun s hs => hZ s hs.le)
  have h := bernCov_add_le_sq hp (by positivity) (by positivity) h₁ h₂
  simp only [Setoid.cappedMergerPotential_def]
  rw [bernCov_const_mul_left, bernCov_const_mul_right, ← mul_assoc, ← sq]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  rw [← add_mul, mul_pow, Real.sq_sqrt ha, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) ha

/-! ### Comparison by Harris' inequality -/

variable {G : Network V E} {F : Setoid V → ℝ}

/-- The variance of a function with capped mergers is bounded by that of the potential.
This comparison needs no normalization of the vertex weights. -/
theorem HasCappedMergers.bernCov_le_cappedMergerPotential (hG : G.IsBond) (hp : IsBias p)
    (hw : ∀ v, 0 ≤ w v) (ha : 0 ≤ a) (hF : HasCappedMergers G w a F) :
    bernCov p (fun ω => F (G.conn ω)) (fun ω => F (G.conn ω)) ≤
      bernCov p (fun ω => (G.conn ω).cappedMergerPotential w a)
        (fun ω => (G.conn ω).cappedMergerPotential w a) := by
  have h₁ := hF.monotone_cappedMergerPotential hG hw ha (c := 1) (by simp)
  have h₂ := hF.monotone_cappedMergerPotential hG hw ha (c := -1) (by simp)
  simpa only [one_pow, one_mul] using bernCov_self_le_of_monotone hp (c := 1)
    (g := fun ω => (G.conn ω).cappedMergerPotential w a) (f := fun ω => F (G.conn ω))
    (by simpa only [one_mul] using h₁)
    (by simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using h₂)

/-- **Variance bound for capped mergers.** If opening a bond changes `F` by at most the
minimum of the two merging masses and `a`, its variance is at most `11 a`. -/
theorem HasCappedMergers.bernCov_le (hG : G.IsBond) (hp : IsBias p) (hw : IsProbWeight w)
    (ha : 0 ≤ a) (hF : HasCappedMergers G w a F) :
    bernCov p (fun ω => F (G.conn ω)) (fun ω => F (G.conn ω)) ≤ 11 * a :=
  (hF.bernCov_le_cappedMergerPotential hG hp hw.nonneg ha).trans <|
    bernCov_cappedMergerPotential_le hp hw.nonneg ha fun _ hh =>
      hG.bernCov_classSum_one_sub_exp_le hp hw hh

end Percolation
