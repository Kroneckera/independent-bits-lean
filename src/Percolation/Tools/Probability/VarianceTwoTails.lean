/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Probability.Moments.Variance

/-!
# A lower bound of the variance by two tails

If a real random variable `X` lies below `a` with probability at least `q₁` and above `b ≥ a` with
probability at least `q₂`, then `Var X ≥ (b - a)² q₁ q₂ / (q₁ + q₂)`
(`ProbabilityTheory.sq_sub_mul_mul_le_add_mul_variance`, stated without division). The proof
compares `(X - E X)²` with the two tail indicators and minimizes `q₁ x² + q₂ y²` over
`x + y ≥ b - a`.

Outline: `GUIDE.md` §1.9; used for the counterexample to Aldous's conjecture (catalog Theorem 5.6).
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- For `t : ℝ`, the squares of the positive part of `t` and of `-t` add up to `t ^ 2`. -/
private theorem max_sq_add_max_neg_sq (t : ℝ) :
    max t 0 ^ 2 + max (-t) 0 ^ 2 = t ^ 2 := by
  rcases le_total 0 t with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring

/-- **A lower bound of the variance by two tails**: if `X ≤ a` with probability at least `q₁`
and `X ≥ b` with probability at least `q₂`, then `Var X ≥ (b - a)² q₁ q₂ / (q₁ + q₂)`. The bound
is stated without division. -/
theorem sq_sub_mul_mul_le_add_mul_variance [IsFiniteMeasure μ] (hX : MemLp X 2 μ)
    {a b q₁ q₂ : ℝ} (hab : a ≤ b) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (h₁ : q₁ ≤ μ.real {ω | X ω ≤ a}) (h₂ : q₂ ≤ μ.real {ω | b ≤ X ω}) :
    (b - a) ^ 2 * (q₁ * q₂) ≤ (q₁ + q₂) * Var[X; μ] := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = max (μ[X] - a) 0 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = max (b - μ[X]) 0 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact le_max_right _ _
  have hy0 : 0 ≤ y := by rw [hy]; exact le_max_right _ _
  have hxy : b - a ≤ x + y := by
    have h1 : μ[X] - a ≤ x := by rw [hx]; exact le_max_left _ _
    have h2 : b - μ[X] ≤ y := by rw [hy]; exact le_max_left _ _
    linarith
  -- the two tail events are null-measurable
  have hS₁ : NullMeasurableSet {ω | X ω ≤ a} μ :=
    nullMeasurableSet_le hX.aestronglyMeasurable.aemeasurable aemeasurable_const
  have hS₂ : NullMeasurableSet {ω | b ≤ X ω} μ :=
    nullMeasurableSet_le aemeasurable_const hX.aestronglyMeasurable.aemeasurable
  have hm : MemLp (fun ω => X ω - μ[X]) 2 μ := hX.sub (memLp_const _)
  have hsq : Integrable (fun ω => (X ω - μ[X]) ^ 2) μ := hm.integrable_sq
  have hI₁ : Integrable ({ω | X ω ≤ a}.indicator fun _ => x ^ 2) μ :=
    (integrable_const _).indicator₀ hS₁
  have hI₂ : Integrable ({ω | b ≤ X ω}.indicator fun _ => y ^ 2) μ :=
    (integrable_const _).indicator₀ hS₂
  -- pointwise domination of the squared deviation by the two tail indicators
  have hpt : ∀ ω, {ω | X ω ≤ a}.indicator (fun _ => x ^ 2) ω
      + {ω | b ≤ X ω}.indicator (fun _ => y ^ 2) ω ≤ (X ω - μ[X]) ^ 2 := by
    intro ω
    by_cases h₁ : X ω ≤ a <;> by_cases h₂ : b ≤ X ω
    · have hXa : X ω = a := le_antisymm h₁ (by linarith)
      have hb : b = a := le_antisymm (by linarith) hab
      have hyy : y = max (-(μ[X] - a)) 0 := by
        rw [hy]
        congr 1
        linarith
      rw [Set.indicator_of_mem (show ω ∈ {ω | X ω ≤ a} from h₁),
        Set.indicator_of_mem (show ω ∈ {ω | b ≤ X ω} from h₂), hXa, hx, hyy,
        max_sq_add_max_neg_sq]
      exact le_of_eq (by ring)
    · rw [Set.indicator_of_mem (show ω ∈ {ω | X ω ≤ a} from h₁),
        Set.indicator_of_notMem (show ω ∉ {ω | b ≤ X ω} from h₂), add_zero]
      have hle : x ≤ |X ω - μ[X]| := by
        rw [hx]
        exact max_le (by linarith [neg_le_abs (X ω - μ[X])]) (abs_nonneg _)
      calc x ^ 2 ≤ |X ω - μ[X]| ^ 2 := pow_le_pow_left₀ hx0 hle 2
        _ = (X ω - μ[X]) ^ 2 := sq_abs _
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | X ω ≤ a} from h₁),
        Set.indicator_of_mem (show ω ∈ {ω | b ≤ X ω} from h₂), zero_add]
      have hle : y ≤ |X ω - μ[X]| := by
        rw [hy]
        exact max_le (by linarith [le_abs_self (X ω - μ[X])]) (abs_nonneg _)
      calc y ^ 2 ≤ |X ω - μ[X]| ^ 2 := pow_le_pow_left₀ hy0 hle 2
        _ = (X ω - μ[X]) ^ 2 := sq_abs _
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | X ω ≤ a} from h₁),
        Set.indicator_of_notMem (show ω ∉ {ω | b ≤ X ω} from h₂), add_zero]
      exact sq_nonneg _
  -- integrate the domination
  have hint : ∫ ω, ({ω | X ω ≤ a}.indicator (fun _ => x ^ 2) ω
      + {ω | b ≤ X ω}.indicator (fun _ => y ^ 2) ω) ∂μ ≤ ∫ ω, (X ω - μ[X]) ^ 2 ∂μ :=
    integral_mono (hI₁.add hI₂) hsq hpt
  rw [integral_add hI₁ hI₂, integral_indicator₀ hS₁, integral_indicator₀ hS₂] at hint
  simp only [setIntegral_const, smul_eq_mul] at hint
  have hV : Var[X; μ] = ∫ ω, (X ω - μ[X]) ^ 2 ∂μ := variance_eq_integral hX.aemeasurable
  have hW : q₁ * x ^ 2 + q₂ * y ^ 2 ≤ Var[X; μ] := by
    have e1 : q₁ * x ^ 2 ≤ μ.real {ω | X ω ≤ a} * x ^ 2 :=
      mul_le_mul_of_nonneg_right h₁ (sq_nonneg x)
    have e2 : q₂ * y ^ 2 ≤ μ.real {ω | b ≤ X ω} * y ^ 2 :=
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg y)
    linarith
  have hab' : (b - a) ^ 2 ≤ (x + y) ^ 2 := pow_le_pow_left₀ (by linarith) hxy 2
  have halg : (b - a) ^ 2 * (q₁ * q₂) ≤ q₁ * q₂ * (x + y) ^ 2 := by
    calc (b - a) ^ 2 * (q₁ * q₂) = q₁ * q₂ * (b - a) ^ 2 := by ring
      _ ≤ q₁ * q₂ * (x + y) ^ 2 := mul_le_mul_of_nonneg_left hab' (mul_nonneg hq₁ hq₂)
  have hid : (q₁ + q₂) * (q₁ * x ^ 2 + q₂ * y ^ 2) - q₁ * q₂ * (x + y) ^ 2
      = (q₁ * x - q₂ * y) ^ 2 := by ring
  have hmul : (q₁ + q₂) * (q₁ * x ^ 2 + q₂ * y ^ 2) ≤ (q₁ + q₂) * Var[X; μ] :=
    mul_le_mul_of_nonneg_left hW (by linarith)
  linarith [sq_nonneg (q₁ * x - q₂ * y)]

end ProbabilityTheory
