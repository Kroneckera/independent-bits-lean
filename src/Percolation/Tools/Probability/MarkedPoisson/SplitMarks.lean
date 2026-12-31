/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.MarkedPoisson.ThinPlacement

/-!
# Independent marked processes from a threshold split

We sum the placement identity over both block sizes to obtain the two marked
expectations at their thinned rates.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {E : Type*} [Fintype E]

/-- The block term of the split: the rates `(1 - t) r` on the first `a` atoms and `t r` on the
last `b`, with the integral of the rescaled integrand over the two blocks. -/
private noncomputable def splitTerm (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (r t : E → ℝ) (a b : ℕ) : ℝ :=
  Real.exp (-∑ e, r e) / ((a.factorial : ℝ) * (b.factorial : ℝ)) *
    ∑ π₁ : Fin a → E, ∑ π₂ : Fin b → E,
      ((∏ k, (1 - t (π₁ k)) * r (π₁ k)) * (∏ k, t (π₂ k) * r (π₂ k))) *
        ∫ q, splitF F t a b π₁ π₂ q ∂(splitMeas a b)

/-- **Antidiagonal form of the Poisson term**: the `N`-atom term is the sum of the block terms
over all splittings `N = a + b`. -/
private theorem poissonTerm_eq_sum_antidiagonal (r t : E → ℝ)
    (ht : ∀ e, 0 ≤ t e ∧ t e ≤ 1)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {C : ℝ}
    (hFbd : ∀ n π s u, 0 ≤ F n π s u ∧ F n π s u ≤ C * ((n : ℝ) + 1))
    (hsym : ∀ n (σ : Equiv.Perm (Fin n)) π s u, F n (π ∘ σ) (s ∘ σ) (u ∘ σ) = F n π s u)
    (hmeas : ∀ n π, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2)
      ((unitCubeMeas n).prod (unitCubeMeas n))) (N : ℕ) :
    poissonTerm r F N = ∑ ab ∈ Finset.antidiagonal N, splitTerm F r t ab.1 ab.2 := by
  have key : ∀ g : ℕ → ℝ, ∑ m ∈ Finset.range (N + 1), g m =
      ∑ ab ∈ Finset.antidiagonal N, g ab.1 :=
    fun g => (Nat.sum_antidiagonal_eq_sum_range_succ (fun k _ => g k) N).symm
  rw [poissonTerm_placeTf r t ht F hFbd hsym hmeas N, Finset.mul_sum, key]
  refine Finset.sum_congr rfl fun ab hab => ?_
  obtain ⟨a, b⟩ := ab
  have hN : a + b = N := Finset.mem_antidiagonal.mp hab
  subst hN
  dsimp only
  rw [placeTf_block r t F a b (a + b) rfl]
  unfold splitTerm
  have hC : ((a + b).choose a : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ) =
      ((a + b).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have h1 : ((a + b).choose a : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right a b)).ne'
  have h2 : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have h3 : (b.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
  rw [← hC]
  field_simp

/-- `n x^n / n!` is summable for `x ≥ 0`. -/
private theorem summable_nat_mul_pow_div_factorial (x : ℝ) :
    Summable (fun n : ℕ => (n : ℝ) * x ^ n / (n.factorial : ℝ)) := by
  have h := (Real.summable_pow_div_factorial x).mul_left x
  rw [← summable_nat_add_iff 1]
  refine h.congr fun n => ?_
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- `(c + n) x^n / n!` is summable for `x ≥ 0`. -/
private theorem summable_add_mul_pow_div_factorial (c x : ℝ) :
    Summable (fun n : ℕ => (c + (n : ℝ)) * x ^ n / (n.factorial : ℝ)) := by
  have h1 := (Real.summable_pow_div_factorial x).mul_left c
  have h2 := summable_nat_mul_pow_div_factorial x
  refine (h1.add h2).congr fun n => ?_
  ring

/-- A series of nonnegative functions dominated by a summable sequence has an almost everywhere
strongly measurable sum. -/
private theorem aestronglyMeasurable_tsum_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {B : ℕ → ℝ} (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (h0 : ∀ i x, 0 ≤ f i x) (hB : ∀ i x, f i x ≤ B i) (hBs : Summable B) :
    AEStronglyMeasurable (fun x => ∑' i, f i x) μ :=
  aestronglyMeasurable_of_tendsto_ae (u := Filter.atTop)
    (f := fun N x => ∑ i ∈ Finset.range N, f i x)
    (fun _ => Finset.aestronglyMeasurable_fun_sum _ fun i _ => hf i)
    (ae_of_all _ fun x =>
      (Summable.of_nonneg_of_le (fun i => h0 i x) (fun i => hB i x) hBs).hasSum.tendsto_sum_nat)

omit [Fintype E] in
/-- A product of thinning weights is nonzero when the two blocks have nonzero rates. -/
private theorem thin_weight_ne_zero (t r : E → ℝ) {a b : ℕ} (π₁ : Fin a → E) (π₂ : Fin b → E)
    (hc₁ : ∏ k, (1 - t (π₁ k)) * r (π₁ k) ≠ 0) (hc₂ : ∏ k, t (π₂ k) * r (π₂ k) ≠ 0) :
    ∏ k : Fin (a + b), thinW (decide ((k : ℕ) < a)) (t (Fin.append π₁ π₂ k)) ≠ 0 := by
  have h1 : ∏ k, (1 - t (π₁ k)) ≠ 0 := fun h => hc₁ (by rw [Finset.prod_mul_distrib, h, zero_mul])
  have h2 : ∏ k, t (π₂ k) ≠ 0 := fun h => hc₂ (by rw [Finset.prod_mul_distrib, h, zero_mul])
  rw [Fin.prod_univ_add]
  have hf : ∀ i : Fin b, decide (a + (i : ℕ) < a) = false :=
    fun i => decide_eq_false (Nat.not_lt.mpr (Nat.le_add_right a _))
  simp only [thinW, Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd,
    Fin.is_lt, decide_true, hf, Bool.cond_true, Bool.cond_false]
  exact mul_ne_zero h1 h2

/-- The block term of the inner expectation: the `b` atoms of the second block, at the first
block's marks `p₁`, as a product integral over the second block. -/
private noncomputable def blockSlice (r t : E → ℝ)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (a b : ℕ) (π₁ : Fin a → E)
    (p₁ : (Fin a → ℝ) × (Fin a → ℝ)) : ℝ :=
  Real.exp (-∑ e, t e * r e) / (b.factorial : ℝ) * ∑ π₂ : Fin b → E,
    (∏ k, t (π₂ k) * r (π₂ k)) *
      ∫ q₂, splitF F t a b π₁ π₂ (p₁, q₂) ∂((unitCubeMeas b).prod (unitCubeMeas b))

/-- The inner Poisson expectation of the split, at the first block's marks. -/
private noncomputable def splitInner (r t : E → ℝ)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (a : ℕ) (π₁ : Fin a → E)
    (s₁ u₁ : Fin a → ℝ) : ℝ :=
  markedPoissonExp (fun e => t e * r e) fun n₂ π₂ s₂ u₂ =>
    F (a + n₂) (Fin.append π₁ π₂) (Fin.append s₁ s₂)
      (Fin.append (fun k => t (π₁ k) + (1 - t (π₁ k)) * u₁ k) (fun k => t (π₂ k) * u₂ k))

omit [Fintype E] in
/-- The block slice is integrable in the first block's marks, once the first block has nonzero
rates. -/
private theorem integrable_slice_term (r t : E → ℝ)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {C : ℝ}
    (hFbd : ∀ n π s u, 0 ≤ F n π s u ∧ F n π s u ≤ C * ((n : ℝ) + 1))
    (hmeas : ∀ n π, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2)
      ((unitCubeMeas n).prod (unitCubeMeas n)))
    (ht : ∀ e, 0 ≤ t e ∧ t e ≤ 1) (a b : ℕ) (π₁ : Fin a → E) (π₂ : Fin b → E)
    (hc₁ : ∏ k, (1 - t (π₁ k)) * r (π₁ k) ≠ 0) :
    Integrable (fun p₁ : (Fin a → ℝ) × (Fin a → ℝ) => (∏ k, t (π₂ k) * r (π₂ k)) *
      ∫ q₂, splitF F t a b π₁ π₂ (p₁, q₂) ∂((unitCubeMeas b).prod (unitCubeMeas b)))
      ((unitCubeMeas a).prod (unitCubeMeas a)) := by
  by_cases hc₂ : ∏ k, t (π₂ k) * r (π₂ k) = 0
  · simp [hc₂]
  · have hK := integrable_splitF F hFbd hmeas t ht a b π₁ π₂
      (thin_weight_ne_zero t r π₁ π₂ hc₁ hc₂)
    exact (hK.integral_prod_left).const_mul _

omit [Fintype E] in
/-- Fubini for one placement of the second block: integrating its slice over the first block gives
the integral over the split measure. -/
private theorem integral_slice_term (r t : E → ℝ)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {C : ℝ}
    (hFbd : ∀ n π s u, 0 ≤ F n π s u ∧ F n π s u ≤ C * ((n : ℝ) + 1))
    (hmeas : ∀ n π, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2)
      ((unitCubeMeas n).prod (unitCubeMeas n)))
    (ht : ∀ e, 0 ≤ t e ∧ t e ≤ 1) (a b : ℕ) (π₁ : Fin a → E) (π₂ : Fin b → E)
    (hc₁ : ∏ k, (1 - t (π₁ k)) * r (π₁ k) ≠ 0) :
    ∫ p₁, (∏ k, t (π₂ k) * r (π₂ k)) *
        ∫ q₂, splitF F t a b π₁ π₂ (p₁, q₂) ∂((unitCubeMeas b).prod (unitCubeMeas b))
          ∂((unitCubeMeas a).prod (unitCubeMeas a)) =
      (∏ k, t (π₂ k) * r (π₂ k)) * ∫ q, splitF F t a b π₁ π₂ q ∂(splitMeas a b) := by
  by_cases hc₂ : ∏ k, t (π₂ k) * r (π₂ k) = 0
  · simp [hc₂]
  · have hK := integrable_splitF F hFbd hmeas t ht a b π₁ π₂
      (thin_weight_ne_zero t r π₁ π₂ hc₁ hc₂)
    rw [integral_const_mul, integral_prod _ hK]

/-- The block slice is integrable in the first block's marks. -/
private theorem integrable_blockSlice (r t : E → ℝ)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {C : ℝ}
    (hFbd : ∀ n π s u, 0 ≤ F n π s u ∧ F n π s u ≤ C * ((n : ℝ) + 1))
    (hmeas : ∀ n π, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2)
      ((unitCubeMeas n).prod (unitCubeMeas n)))
    (ht : ∀ e, 0 ≤ t e ∧ t e ≤ 1) (a b : ℕ) (π₁ : Fin a → E)
    (hc₁ : ∏ k, (1 - t (π₁ k)) * r (π₁ k) ≠ 0) :
    Integrable (blockSlice r t F a b π₁) ((unitCubeMeas a).prod (unitCubeMeas a)) := by
  unfold blockSlice
  exact (integrable_finsetSum _ fun π₂ _ =>
    integrable_slice_term r t F hFbd hmeas ht a b π₁ π₂ hc₁).const_mul _

/-- Pointwise bounds of the block slice: it is nonnegative and at most the block bound. -/
private theorem blockSlice_bounds (r t : E → ℝ) (hr : ∀ e, 0 ≤ r e) (ht : ∀ e, 0 ≤ t e ∧ t e ≤ 1)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {C : ℝ}
    (hFbd : ∀ n π s u, 0 ≤ F n π s u ∧ F n π s u ≤ C * ((n : ℝ) + 1)) (a b : ℕ)
    (π₁ : Fin a → E) (p₁ : (Fin a → ℝ) × (Fin a → ℝ)) :
    0 ≤ blockSlice r t F a b π₁ p₁ ∧ blockSlice r t F a b π₁ p₁ ≤
      Real.exp (-∑ e, t e * r e) / (b.factorial : ℝ) *
        ((∑ e, t e * r e) ^ b * (C * (((a + b : ℕ) : ℝ) + 1))) := by
  have hw : ∀ π₂ : Fin b → E, 0 ≤ ∏ k, t (π₂ k) * r (π₂ k) := fun π₂ =>
    Finset.prod_nonneg fun k _ => mul_nonneg (ht _).1 (hr _)
  have hin : ∀ π₂ : Fin b → E,
      0 ≤ ∫ q₂, splitF F t a b π₁ π₂ (p₁, q₂) ∂((unitCubeMeas b).prod (unitCubeMeas b)) ∧
        ∫ q₂, splitF F t a b π₁ π₂ (p₁, q₂) ∂((unitCubeMeas b).prod (unitCubeMeas b)) ≤
          C * (((a + b : ℕ) : ℝ) + 1) := fun π₂ =>
    integral_bdd_of_prob (fun q₂ => (hFbd _ _ _ _).1) (fun q₂ => (hFbd _ _ _ _).2)
  have hexp : 0 ≤ Real.exp (-∑ e, t e * r e) / (b.factorial : ℝ) :=
    div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
  have hpow : ∑ π₂ : Fin b → E, ∏ k, t (π₂ k) * r (π₂ k) = (∑ e, t e * r e) ^ b := by
    have h := (Fintype.sum_pow (fun e => t e * r e) b).symm
    beta_reduce at h
    exact h
  have hsum : ∑ π₂ : Fin b → E, (∏ k, t (π₂ k) * r (π₂ k)) *
        ∫ q₂, splitF F t a b π₁ π₂ (p₁, q₂) ∂((unitCubeMeas b).prod (unitCubeMeas b)) ≤
      (∑ e, t e * r e) ^ b * (C * (((a + b : ℕ) : ℝ) + 1)) := by
    calc ∑ π₂ : Fin b → E, (∏ k, t (π₂ k) * r (π₂ k)) *
          ∫ q₂, splitF F t a b π₁ π₂ (p₁, q₂) ∂((unitCubeMeas b).prod (unitCubeMeas b))
        ≤ ∑ π₂ : Fin b → E, (∏ k, t (π₂ k) * r (π₂ k)) * (C * (((a + b : ℕ) : ℝ) + 1)) :=
          Finset.sum_le_sum fun π₂ _ => mul_le_mul_of_nonneg_left (hin π₂).2 (hw π₂)
      _ = (∑ e, t e * r e) ^ b * (C * (((a + b : ℕ) : ℝ) + 1)) := by
          rw [← Finset.sum_mul, hpow]
  unfold blockSlice
  exact ⟨mul_nonneg hexp (Finset.sum_nonneg fun π₂ _ => mul_nonneg (hw π₂) (hin π₂).1),
    mul_le_mul_of_nonneg_left hsum hexp⟩

/-- The block bounds are summable in the number `b` of second-block atoms. -/
private theorem summable_blockBound (r t : E → ℝ) (a : ℕ) (C : ℝ) :
    Summable (fun b : ℕ => Real.exp (-∑ e, t e * r e) / (b.factorial : ℝ) *
      ((∑ e, t e * r e) ^ b * (C * (((a + b : ℕ) : ℝ) + 1)))) := by
  refine ((summable_add_mul_pow_div_factorial ((a : ℝ) + 1) (∑ e, t e * r e)).mul_left
    (Real.exp (-∑ e, t e * r e) * C)).congr fun b => ?_
  push_cast
  ring

/-- Each block slice has its product integral bounded by the same summable sequence. -/
private theorem integral_blockSlice_le (r t : E → ℝ) (hr : ∀ e, 0 ≤ r e)
    (ht : ∀ e, 0 ≤ t e ∧ t e ≤ 1)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {C : ℝ}
    (hFbd : ∀ n π s u, 0 ≤ F n π s u ∧ F n π s u ≤ C * ((n : ℝ) + 1)) (a b : ℕ)
    (π₁ : Fin a → E) :
    ∫ p₁, ‖blockSlice r t F a b π₁ p₁‖ ∂((unitCubeMeas a).prod (unitCubeMeas a)) ≤
      Real.exp (-∑ e, t e * r e) / (b.factorial : ℝ) *
        ((∑ e, t e * r e) ^ b * (C * (((a + b : ℕ) : ℝ) + 1))) :=
  (integral_bdd_of_prob (fun p₁ => norm_nonneg _) fun p₁ => by
    rw [Real.norm_of_nonneg (blockSlice_bounds r t hr ht F hFbd a b π₁ p₁).1]
    exact (blockSlice_bounds r t hr ht F hFbd a b π₁ p₁).2).2

/-- Almost everywhere in the first block's marks, the inner Poisson expectation is the sum of the
block slices (Fubini on each placement of the second block). -/
private theorem splitInner_ae (r t : E → ℝ) (ht : ∀ e, 0 ≤ t e ∧ t e ≤ 1)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {C : ℝ}
    (hFbd : ∀ n π s u, 0 ≤ F n π s u ∧ F n π s u ≤ C * ((n : ℝ) + 1))
    (hmeas : ∀ n π, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2)
      ((unitCubeMeas n).prod (unitCubeMeas n)))
    (a : ℕ) (π₁ : Fin a → E) (hc₁ : ∏ k, (1 - t (π₁ k)) * r (π₁ k) ≠ 0) :
    (fun p₁ : (Fin a → ℝ) × (Fin a → ℝ) => splitInner r t F a π₁ p₁.1 p₁.2) =ᵐ[
        (unitCubeMeas a).prod (unitCubeMeas a)] fun p₁ => ∑' b, blockSlice r t F a b π₁ p₁ := by
  have hae : ∀ᵐ p₁ ∂((unitCubeMeas a).prod (unitCubeMeas a)), ∀ b : ℕ, ∀ π₂ : Fin b → E,
      (∏ k, t (π₂ k) * r (π₂ k)) *
        ∫ s₂, (∫ u₂, splitF F t a b π₁ π₂ (p₁, (s₂, u₂)) ∂(unitCubeMeas b)) ∂(unitCubeMeas b) =
      (∏ k, t (π₂ k) * r (π₂ k)) *
        ∫ q₂, splitF F t a b π₁ π₂ (p₁, q₂) ∂((unitCubeMeas b).prod (unitCubeMeas b)) := by
    rw [ae_all_iff]
    intro b
    rw [ae_all_iff]
    intro π₂
    by_cases hc₂ : ∏ k, t (π₂ k) * r (π₂ k) = 0
    · exact ae_of_all _ fun _ => by simp [hc₂]
    · have hK := integrable_splitF F hFbd hmeas t ht a b π₁ π₂
        (thin_weight_ne_zero t r π₁ π₂ hc₁ hc₂)
      filter_upwards [hK.prod_right_ae] with p₁ hp₁
      rw [integral_iter_prod (fun s₂ u₂ => splitF F t a b π₁ π₂ (p₁, (s₂, u₂))) hp₁]
  filter_upwards [hae] with p₁ hp₁
  unfold splitInner markedPoissonExp
  refine tsum_congr fun b => ?_
  unfold poissonTerm blockSlice
  congr 1
  exact Finset.sum_congr rfl fun π₂ _ => hp₁ b π₂

/-- **First-block identity**: for a placement `π₁` of the first block with nonzero rates, the
first-block integral of the inner expectation is the sum of the block slices. -/
private theorem integral_splitInner_eq (r t : E → ℝ) (hr : ∀ e, 0 ≤ r e)
    (ht : ∀ e, 0 ≤ t e ∧ t e ≤ 1)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {C : ℝ}
    (hFbd : ∀ n π s u, 0 ≤ F n π s u ∧ F n π s u ≤ C * ((n : ℝ) + 1))
    (hmeas : ∀ n π, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2)
      ((unitCubeMeas n).prod (unitCubeMeas n)))
    (a : ℕ) (π₁ : Fin a → E) (hc₁ : ∏ k, (1 - t (π₁ k)) * r (π₁ k) ≠ 0) :
    ∫ s₁, (∫ u₁, splitInner r t F a π₁ s₁ u₁ ∂(unitCubeMeas a)) ∂(unitCubeMeas a) =
      ∑' b, ∫ p₁, blockSlice r t F a b π₁ p₁ ∂((unitCubeMeas a).prod (unitCubeMeas a)) := by
  have hae := splitInner_ae r t ht F hFbd hmeas a π₁ hc₁
  have hsumB : ∀ p₁ : (Fin a → ℝ) × (Fin a → ℝ),
      Summable (fun b => blockSlice r t F a b π₁ p₁) := fun p₁ =>
    Summable.of_nonneg_of_le (fun b => (blockSlice_bounds r t hr ht F hFbd a b π₁ p₁).1)
      (fun b => (blockSlice_bounds r t hr ht F hFbd a b π₁ p₁).2) (summable_blockBound r t a C)
  have hBm : AEStronglyMeasurable (fun p₁ => ∑' b, blockSlice r t F a b π₁ p₁)
      ((unitCubeMeas a).prod (unitCubeMeas a)) :=
    aestronglyMeasurable_tsum_of_le
      (f := fun b p₁ => blockSlice r t F a b π₁ p₁)
      (fun b => (integrable_blockSlice r t F hFbd hmeas ht a b π₁ hc₁).aestronglyMeasurable)
      (fun b p₁ => (blockSlice_bounds r t hr ht F hFbd a b π₁ p₁).1)
      (fun b p₁ => (blockSlice_bounds r t hr ht F hFbd a b π₁ p₁).2)
      (summable_blockBound r t a C)
  have hint : Integrable (fun p₁ : (Fin a → ℝ) × (Fin a → ℝ) => splitInner r t F a π₁ p₁.1 p₁.2)
      ((unitCubeMeas a).prod (unitCubeMeas a)) :=
    Integrable.congr
      (integrable_of_bdd hBm
        (fun p₁ => tsum_nonneg fun b => (blockSlice_bounds r t hr ht F hFbd a b π₁ p₁).1)
        (fun p₁ => Summable.tsum_le_tsum (fun b => (blockSlice_bounds r t hr ht F hFbd a b π₁ p₁).2)
          (hsumB p₁) (summable_blockBound r t a C)))
      hae.symm
  have hnorm : Summable fun b => ∫ p₁, ‖blockSlice r t F a b π₁ p₁‖
      ∂((unitCubeMeas a).prod (unitCubeMeas a)) :=
    Summable.of_nonneg_of_le (fun b => integral_nonneg fun p₁ => norm_nonneg _)
      (fun b => integral_blockSlice_le r t hr ht F hFbd a b π₁) (summable_blockBound r t a C)
  calc ∫ s₁, (∫ u₁, splitInner r t F a π₁ s₁ u₁ ∂(unitCubeMeas a)) ∂(unitCubeMeas a)
      = ∫ p₁, splitInner r t F a π₁ p₁.1 p₁.2 ∂((unitCubeMeas a).prod (unitCubeMeas a)) :=
        integral_iter_prod (fun s₁ u₁ => splitInner r t F a π₁ s₁ u₁) hint
    _ = ∫ p₁, ∑' b, blockSlice r t F a b π₁ p₁ ∂((unitCubeMeas a).prod (unitCubeMeas a)) :=
        integral_congr_ae hae
    _ = ∑' b, ∫ p₁, blockSlice r t F a b π₁ p₁ ∂((unitCubeMeas a).prod (unitCubeMeas a)) :=
        (integral_tsum_of_summable_integral_norm
          (fun b => integrable_blockSlice r t F hFbd hmeas ht a b π₁ hc₁) hnorm).symm

/-- The first-block integral of a block slice, as the sum over placements of the second block. -/
private theorem integral_blockSlice_eq (r t : E → ℝ)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {C : ℝ}
    (hFbd : ∀ n π s u, 0 ≤ F n π s u ∧ F n π s u ≤ C * ((n : ℝ) + 1))
    (hmeas : ∀ n π, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2)
      ((unitCubeMeas n).prod (unitCubeMeas n)))
    (ht : ∀ e, 0 ≤ t e ∧ t e ≤ 1) (a b : ℕ) (π₁ : Fin a → E)
    (hc₁ : ∏ k, (1 - t (π₁ k)) * r (π₁ k) ≠ 0) :
    ∫ p₁, blockSlice r t F a b π₁ p₁ ∂((unitCubeMeas a).prod (unitCubeMeas a)) =
      Real.exp (-∑ e, t e * r e) / (b.factorial : ℝ) * ∑ π₂ : Fin b → E,
        (∏ k, t (π₂ k) * r (π₂ k)) * ∫ q, splitF F t a b π₁ π₂ q ∂(splitMeas a b) := by
  unfold blockSlice
  rw [integral_const_mul, integral_finsetSum _ fun π₂ _ =>
    integrable_slice_term r t F hFbd hmeas ht a b π₁ π₂ hc₁]
  congr 1
  exact Finset.sum_congr rfl fun π₂ _ => integral_slice_term r t F hFbd hmeas ht a b π₁ π₂ hc₁

/-- The block term of the split, in the summed form produced by the first-block identity. -/
private theorem splitTerm_eq (r t : E → ℝ)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (a b : ℕ) :
    Real.exp (-∑ e, (1 - t e) * r e) / (a.factorial : ℝ) * ∑ π₁ : Fin a → E,
      (∏ k, (1 - t (π₁ k)) * r (π₁ k)) * (Real.exp (-∑ e, t e * r e) / (b.factorial : ℝ) *
        ∑ π₂ : Fin b → E,
          (∏ k, t (π₂ k) * r (π₂ k)) * ∫ q, splitF F t a b π₁ π₂ q ∂(splitMeas a b)) =
      splitTerm F r t a b := by
  have hs : ∑ e, r e = ∑ e, (1 - t e) * r e + ∑ e, t e * r e := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hexp : Real.exp (-∑ e, r e) =
      Real.exp (-∑ e, (1 - t e) * r e) * Real.exp (-∑ e, t e * r e) := by
    rw [← Real.exp_add, hs, neg_add]
  unfold splitTerm
  rw [hexp]
  have h1 : ∀ π₁ : Fin a → E,
      (∏ k, (1 - t (π₁ k)) * r (π₁ k)) * (Real.exp (-∑ e, t e * r e) / (b.factorial : ℝ) *
        ∑ π₂ : Fin b → E,
          (∏ k, t (π₂ k) * r (π₂ k)) * ∫ q, splitF F t a b π₁ π₂ q ∂(splitMeas a b)) =
      Real.exp (-∑ e, t e * r e) / (b.factorial : ℝ) * ∑ π₂ : Fin b → E,
        ((∏ k, (1 - t (π₁ k)) * r (π₁ k)) * (∏ k, t (π₂ k) * r (π₂ k))) *
          ∫ q, splitF F t a b π₁ π₂ q ∂(splitMeas a b) := by
    intro π₁
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π₂ _ => ?_
    ring
  simp only [h1]
  rw [← Finset.mul_sum]
  ring

/-- **Outer Poisson term of the split**: the outer Poisson term with the inner expectation is the
sum over the number of second-block atoms of the block terms. -/
private theorem poissonTerm_outer_eq (r t : E → ℝ) (hr : ∀ e, 0 ≤ r e)
    (ht : ∀ e, 0 ≤ t e ∧ t e ≤ 1)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {C : ℝ}
    (hFbd : ∀ n π s u, 0 ≤ F n π s u ∧ F n π s u ≤ C * ((n : ℝ) + 1))
    (hmeas : ∀ n π, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2)
      ((unitCubeMeas n).prod (unitCubeMeas n))) (a : ℕ) :
    poissonTerm (fun e => (1 - t e) * r e) (splitInner r t F) a = ∑' b, splitTerm F r t a b := by
  have hc1 : ∀ π₁ : Fin a → E, 0 ≤ ∏ k, (1 - t (π₁ k)) * r (π₁ k) := fun π₁ =>
    Finset.prod_nonneg fun k _ => mul_nonneg (sub_nonneg.mpr (ht _).2) (hr _)
  have hblock : ∀ (π₁ : Fin a → E) (b : ℕ),
      (∏ k, (1 - t (π₁ k)) * r (π₁ k)) *
          ∫ p₁, blockSlice r t F a b π₁ p₁ ∂((unitCubeMeas a).prod (unitCubeMeas a)) =
        (∏ k, (1 - t (π₁ k)) * r (π₁ k)) * (Real.exp (-∑ e, t e * r e) / (b.factorial : ℝ) *
          ∑ π₂ : Fin b → E,
            (∏ k, t (π₂ k) * r (π₂ k)) * ∫ q, splitF F t a b π₁ π₂ q ∂(splitMeas a b)) := by
    intro π₁ b
    by_cases hc₁ : ∏ k, (1 - t (π₁ k)) * r (π₁ k) = 0
    · simp [hc₁]
    · rw [integral_blockSlice_eq r t F hFbd hmeas ht a b π₁ hc₁]
  have hsumb : ∀ π₁ : Fin a → E, Summable (fun b : ℕ =>
      (∏ k, (1 - t (π₁ k)) * r (π₁ k)) *
        ∫ p₁, blockSlice r t F a b π₁ p₁ ∂((unitCubeMeas a).prod (unitCubeMeas a))) := by
    intro π₁
    refine Summable.of_nonneg_of_le (fun b => ?_) (fun b => ?_)
      ((summable_blockBound r t a C).mul_left (∏ k, (1 - t (π₁ k)) * r (π₁ k)))
    · exact mul_nonneg (hc1 π₁)
        (integral_nonneg fun p₁ => (blockSlice_bounds r t hr ht F hFbd a b π₁ p₁).1)
    · exact mul_le_mul_of_nonneg_left
        (integral_bdd_of_prob (fun p₁ => (blockSlice_bounds r t hr ht F hFbd a b π₁ p₁).1)
          (fun p₁ => (blockSlice_bounds r t hr ht F hFbd a b π₁ p₁).2)).2 (hc1 π₁)
  have hpi : ∀ π₁ : Fin a → E,
      (∏ k, (1 - t (π₁ k)) * r (π₁ k)) *
          ∫ s₁, (∫ u₁, splitInner r t F a π₁ s₁ u₁ ∂(unitCubeMeas a)) ∂(unitCubeMeas a) =
        ∑' b, (∏ k, (1 - t (π₁ k)) * r (π₁ k)) *
          ∫ p₁, blockSlice r t F a b π₁ p₁ ∂((unitCubeMeas a).prod (unitCubeMeas a)) := by
    intro π₁
    by_cases hc₁ : ∏ k, (1 - t (π₁ k)) * r (π₁ k) = 0
    · simp [hc₁]
    · rw [integral_splitInner_eq r t hr ht F hFbd hmeas a π₁ hc₁, tsum_mul_left]
  unfold poissonTerm
  simp only [hpi]
  rw [← Summable.tsum_finsetSum (fun π₁ _ => hsumb π₁), ← tsum_mul_left]
  refine tsum_congr fun b => ?_
  rw [Finset.sum_congr rfl fun π₁ _ => hblock π₁ b]
  exact splitTerm_eq r t F a b

/-- The `N`-atom Poisson term is bounded by the Poisson majorant `exp(-M) M^N C (N + 1) / N!`. -/
private theorem poissonTerm_bounds (r : E → ℝ) (hr : ∀ e, 0 ≤ r e)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {C : ℝ}
    (hFbd : ∀ n π s u, 0 ≤ F n π s u ∧ F n π s u ≤ C * ((n : ℝ) + 1)) (N : ℕ) :
    0 ≤ poissonTerm r F N ∧ poissonTerm r F N ≤
      Real.exp (-∑ e, r e) / (N.factorial : ℝ) * ((∑ e, r e) ^ N * (C * ((N : ℝ) + 1))) := by
  have hin : ∀ (π : Fin N → E) (s : Fin N → ℝ),
      0 ≤ ∫ u, F N π s u ∂(unitCubeMeas N) ∧
        ∫ u, F N π s u ∂(unitCubeMeas N) ≤ C * ((N : ℝ) + 1) :=
    fun π s => integral_bdd_of_prob (fun u => (hFbd N π s u).1) (fun u => (hFbd N π s u).2)
  have hout : ∀ π : Fin N → E,
      0 ≤ ∫ s, (∫ u, F N π s u ∂(unitCubeMeas N)) ∂(unitCubeMeas N) ∧
        ∫ s, (∫ u, F N π s u ∂(unitCubeMeas N)) ∂(unitCubeMeas N) ≤ C * ((N : ℝ) + 1) :=
    fun π => integral_bdd_of_prob (fun s => (hin π s).1) (fun s => (hin π s).2)
  have hc : ∀ π : Fin N → E, 0 ≤ ∏ k, r (π k) := fun π => Finset.prod_nonneg fun k _ => hr _
  have hexp : 0 ≤ Real.exp (-∑ e, r e) / (N.factorial : ℝ) :=
    div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
  unfold poissonTerm
  constructor
  · exact mul_nonneg hexp (Finset.sum_nonneg fun π _ => mul_nonneg (hc π) (hout π).1)
  · refine mul_le_mul_of_nonneg_left ?_ hexp
    calc ∑ π : Fin N → E, (∏ k, r (π k)) *
          ∫ s, (∫ u, F N π s u ∂(unitCubeMeas N)) ∂(unitCubeMeas N)
        ≤ ∑ π : Fin N → E, (∏ k, r (π k)) * (C * ((N : ℝ) + 1)) :=
          Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hout π).2 (hc π)
      _ = (∑ e, r e) ^ N * (C * ((N : ℝ) + 1)) := by
          rw [← Finset.sum_mul, ← Fintype.sum_pow]

/-- The Poisson majorant is summable. -/
private theorem summable_poisson_bound (r : E → ℝ) (C : ℝ) :
    Summable (fun N : ℕ => Real.exp (-∑ e, r e) / (N.factorial : ℝ) *
      ((∑ e, r e) ^ N * (C * ((N : ℝ) + 1)))) := by
  refine ((summable_add_mul_pow_div_factorial 1 (∑ e, r e)).mul_left
    (Real.exp (-∑ e, r e) * C)).congr fun N => ?_
  ring

/-- The block terms are nonnegative. -/
private theorem splitTerm_nonneg (r t : E → ℝ) (hr : ∀ e, 0 ≤ r e) (ht : ∀ e, 0 ≤ t e ∧ t e ≤ 1)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {C : ℝ}
    (hFbd : ∀ n π s u, 0 ≤ F n π s u ∧ F n π s u ≤ C * ((n : ℝ) + 1)) (a b : ℕ) :
    0 ≤ splitTerm F r t a b := by
  unfold splitTerm
  refine mul_nonneg (div_nonneg (Real.exp_pos _).le
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (Finset.sum_nonneg fun π₁ _ =>
      Finset.sum_nonneg fun π₂ _ => mul_nonneg (mul_nonneg
        (Finset.prod_nonneg fun k _ => mul_nonneg (sub_nonneg.mpr (ht _).2) (hr _))
        (Finset.prod_nonneg fun k _ => mul_nonneg (ht _).1 (hr _)))
        (integral_nonneg fun q => (hFbd (a + b) _ _ _).1))

/-- The block terms are summable over all pairs `(a, b)`: their antidiagonal sums are the Poisson
terms, which are summable. -/
private theorem summable_splitTerm (r t : E → ℝ) (hr : ∀ e, 0 ≤ r e)
    (ht : ∀ e, 0 ≤ t e ∧ t e ≤ 1)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {C : ℝ}
    (hFbd : ∀ n π s u, 0 ≤ F n π s u ∧ F n π s u ≤ C * ((n : ℝ) + 1))
    (hsym : ∀ n (σ : Equiv.Perm (Fin n)) π s u, F n (π ∘ σ) (s ∘ σ) (u ∘ σ) = F n π s u)
    (hmeas : ∀ n π, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2)
      ((unitCubeMeas n).prod (unitCubeMeas n))) :
    Summable (fun p : ℕ × ℕ => splitTerm F r t p.1 p.2) := by
  have hP : Summable (fun N => poissonTerm r F N) :=
    Summable.of_nonneg_of_le (fun N => (poissonTerm_bounds r hr F hFbd N).1)
      (fun N => (poissonTerm_bounds r hr F hFbd N).2) (summable_poisson_bound r C)
  have hnn : ∀ x : (Σ n : ℕ, Finset.antidiagonal n),
      0 ≤ splitTerm F r t (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd x).1
        (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd x).2 := fun x =>
    splitTerm_nonneg r t hr ht F hFbd _ _
  have hout : Summable fun N : ℕ => ∑' y : Finset.antidiagonal N,
      splitTerm F r t (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨N, y⟩).1
        (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨N, y⟩).2 := by
    refine hP.congr fun N => ?_
    rw [poissonTerm_eq_sum_antidiagonal r t ht F hFbd hsym hmeas N]
    exact ((tsum_fintype _).trans (Finset.sum_coe_sort _ _)).symm
  exact (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff
    (f := fun p : ℕ × ℕ => splitTerm F r t p.1 p.2)).mp
    ((summable_sigma_of_nonneg hnn).mpr
      ⟨fun N => (hasSum_fintype _).summable, hout⟩)

/-- Split at a threshold for each label. After rescaling the marks, the two parts
have independent marked laws with the corresponding thinned rates. -/
theorem markedPoissonExp_split_marks {r t : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    (ht : ∀ e, 0 ≤ t e ∧ t e ≤ 1)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    {C : ℝ} (hFbd : ∀ n π s u, 0 ≤ F n π s u ∧ F n π s u ≤ C * ((n : ℝ) + 1))
    (hsym : ∀ n (σ : Equiv.Perm (Fin n)) π s u, F n (π ∘ σ) (s ∘ σ) (u ∘ σ) = F n π s u)
    (hmeas : ∀ n π, AEStronglyMeasurable
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2)
      ((unitCubeMeas n).prod (unitCubeMeas n))) :
    markedPoissonExp r F =
      markedPoissonExp (fun e => (1 - t e) * r e) fun n₁ π₁ s₁ u₁ =>
        markedPoissonExp (fun e => t e * r e) fun n₂ π₂ s₂ u₂ =>
          F (n₁ + n₂)
            (Fin.append π₁ π₂)
            (Fin.append s₁ s₂)
            (Fin.append (fun k => t (π₁ k) + (1 - t (π₁ k)) * u₁ k)
              (fun k => t (π₂ k) * u₂ k)) := by
  have hsplit : markedPoissonExp (fun e => (1 - t e) * r e) (splitInner r t F) =
      ∑' a, ∑' b, splitTerm F r t a b :=
    tsum_congr fun a => poissonTerm_outer_eq r t hr ht F hFbd hmeas a
  have hgroup : ∀ f : ℕ × ℕ → ℝ, Summable f →
      ∑' p, f p = ∑' N, ∑ ab ∈ Finset.antidiagonal N, f ab := by
    intro f hf
    rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq f]
    refine (Summable.tsum_sigma' (fun N => (hasSum_fintype _).summable)
      ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff (f := f)).mpr hf)).trans ?_
    exact tsum_congr fun N => (tsum_fintype _).trans (Finset.sum_coe_sort _ _)
  have hs := summable_splitTerm r t hr ht F hFbd hsym hmeas
  calc markedPoissonExp r F
      = ∑' N, poissonTerm r F N := rfl
    _ = ∑' N, ∑ ab ∈ Finset.antidiagonal N, splitTerm F r t ab.1 ab.2 :=
        tsum_congr fun N => poissonTerm_eq_sum_antidiagonal r t ht F hFbd hsym hmeas N
    _ = ∑' p : ℕ × ℕ, splitTerm F r t p.1 p.2 := (hgroup _ hs).symm
    _ = ∑' a, ∑' b, splitTerm F r t a b := hs.tsum_prod
    _ = markedPoissonExp (fun e => (1 - t e) * r e) (splitInner r t F) := hsplit.symm

end ProbabilityTheory
