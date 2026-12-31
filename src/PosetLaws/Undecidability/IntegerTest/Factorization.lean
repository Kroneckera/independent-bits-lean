/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Algebra.ProductEstimates
public import PosetLaws.Undecidability.IntegerTest.FactorizationCov

/-!
# Conditional factorization of the projected chances

Conditional factorization of the projected chances (GUIDE.md §6.7, (9)).

Statement in words (9): for a setup with small `t`, distinct types `i, j, k`, partial sums
`U' = ∑_{a ∈ A} Uᵢⱼᵃ` and `V' = ∑_{a ∈ A'} Uᵢₖᵃ` of the projected chances of `i` against the two
opponents, and functions `F, F'` bounded by one and `b`-Lipschitz on `[0, 3]` (`b ≥ 1`), the
covariance conditional on all three types being present is small:
`|E_H[F(U') F'(V')] - E_H[F(U')] E_H[F'(V')]| = O(b² √t)`, uniformly in `s`, the setup, the
functions and `b`.

Route: with `f = F(U') - F(0)` and `g = F'(V') - F'(0)` the conditional covariance is
`E[H f g]/E H - (E[H f]/E H)(E[H g]/E H)`. Conditioning on `H = GᵢGⱼGₖ` drops the opponent guards
by the leakage (6) and factors out the guard probabilities by the covariance bounds (6):
`E[H f g] ≈ pᵢ E[f g]`, `E[H f] ≈ pᵢ pₖ E f`, `E[H g] ≈ pᵢ pⱼ E g` and `E H ≈ pᵢ pⱼ pₖ`. A
perturbation bound for ratios then leaves `Cov(f, g)/(pⱼ pₖ)`, which is
`O(b² Cov(U, V)/t²) = O(b² √t)` by `LipschitzCov` and `FactorizationCov`.
-/

@[expose] public section

namespace PosetLaws.Undecidability.IntegerTest

open Finset BernoulliCube PosetLaws.Tools Filter

namespace Fact

/-! ### Perturbation of ratios -/

/-- Perturbation of a covariance written through ratios. -/
theorem abs_ratio_sub_le {N₁ Nf Ng D A₁ Af Ag D₀ ε : ℝ} (hD : 0 < D) (hD₀ : 0 < D₀)
    (hε : 0 ≤ ε) (h1 : |N₁| ≤ 4 * D) (hf : |Nf| ≤ 2 * D) (hg : |Ng| ≤ 2 * D)
    (e1 : |N₁ - A₁| ≤ ε) (ef : |Nf - Af| ≤ ε) (eg : |Ng - Ag| ≤ ε) (eD : |D - D₀| ≤ ε) :
    |N₁ / D - Nf / D * (Ng / D)| ≤ |A₁ / D₀ - Af / D₀ * (Ag / D₀)| + 26 * ε / D₀ := by
  have hr0 : 0 ≤ ε / D₀ := div_nonneg hε hD₀.le
  have hu : |Nf / D| ≤ 2 := by rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]; exact hf
  have hv : |Ng / D| ≤ 2 := by rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]; exact hg
  rw [show 26 * ε / D₀ = 26 * (ε / D₀) by ring]
  rcases le_or_gt (ε / D₀) 1 with hr | hr
  · have e1' := abs_div_sub_div_le hD hD₀ h1 e1 eD
    have ef' := abs_div_sub_div_le hD hD₀ hf ef eD
    have eg' := abs_div_sub_div_le hD hD₀ hg eg eD
    rw [show (1 + 4) * ε / D₀ = 5 * (ε / D₀) by ring] at e1'
    rw [show (1 + 2) * ε / D₀ = 3 * (ε / D₀) by ring] at ef' eg'
    have hv0 : |Ag / D₀| ≤ 2 + 3 * (ε / D₀) := by
      linarith [abs_sub_abs_le_abs_sub (Ag / D₀) (Ng / D), abs_sub_comm (Ag / D₀) (Ng / D)]
    have hA : |Nf / D * (Ng / D - Ag / D₀)| ≤ 2 * (3 * (ε / D₀)) := by
      rw [abs_mul]; exact mul_le_mul hu eg' (abs_nonneg _) (by norm_num)
    have hB : |Ag / D₀ * (Nf / D - Af / D₀)| ≤ (2 + 3 * (ε / D₀)) * (3 * (ε / D₀)) := by
      rw [abs_mul]; exact mul_le_mul hv0 ef' (abs_nonneg _) (by linarith)
    rw [show N₁ / D - Nf / D * (Ng / D) =
        (N₁ / D - A₁ / D₀) + (A₁ / D₀ - Af / D₀ * (Ag / D₀)) -
          (Nf / D * (Ng / D - Ag / D₀) + Ag / D₀ * (Nf / D - Af / D₀)) by ring]
    linarith [abs_sub ((N₁ / D - A₁ / D₀) + (A₁ / D₀ - Af / D₀ * (Ag / D₀)))
        (Nf / D * (Ng / D - Ag / D₀) + Ag / D₀ * (Nf / D - Af / D₀)),
      abs_add_le (N₁ / D - A₁ / D₀) (A₁ / D₀ - Af / D₀ * (Ag / D₀)),
      abs_add_le (Nf / D * (Ng / D - Ag / D₀)) (Ag / D₀ * (Nf / D - Af / D₀)),
      mul_le_of_le_one_left hr0 hr]
  · have hN1 : |N₁ / D| ≤ 4 := by rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]; exact h1
    have huv : |Nf / D * (Ng / D)| ≤ 2 * 2 := by
      rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) (by norm_num)
    linarith [abs_sub (N₁ / D) (Nf / D * (Ng / D)), abs_nonneg (A₁ / D₀ - Af / D₀ * (Ag / D₀))]

/-! ### Conditioning on all three guards -/

/-- The product of the three guard probabilities in any order. -/
theorem pr_mul_pr_mul_pr (σ : Setup) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : σ.pr i * σ.pr j * σ.pr k = σ.pr 0 * σ.pr 1 * σ.pr 2 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> (simp at hij hik hjk) <;>
    (simp only [Fin.reduceFinMk]) <;> ring

/-- `|F z - F 0| ≤ 2` for `|F| ≤ 1` on `[0, 3]`. -/
theorem abs_sub_zero_le_two {F : ℝ → ℝ} (hF1 : ∀ z ∈ Set.Icc (0 : ℝ) 3, |F z| ≤ 1) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 3) : |F z - F 0| ≤ 2 :=
  (abs_sub _ _).trans (by linarith [hF1 z hz, hF1 0 ⟨le_rfl, by norm_num⟩])

/-- `|E[H φ]| ≤ c E H` for `|φ| ≤ c`. -/
theorem abs_E_H_mul_le (σ : Setup) {φ : (Fin σ.n → Bool) → ℝ} {c : ℝ}
    (h : ∀ x, |φ x| ≤ c) : |bernExp σ.p (fun x => σ.H x * φ x)| ≤ c * bernExp σ.p σ.H := by
  rw [← bernExp_const_mul]
  refine abs_bernExp_le σ.isBias fun x => ?_
  rw [abs_mul, abs_of_nonneg (σ.H_nonneg x), mul_comm]
  exact mul_le_mul_of_nonneg_right (h x) (σ.H_nonneg x)

/-- The conditional covariance does not see constant shifts. -/
theorem EH_mul_sub_eq (σ : Setup) (hH : 0 < bernExp σ.p σ.H) (φ ψ : (Fin σ.n → Bool) → ℝ)
    (c d : ℝ) :
    σ.EH (fun x => (φ x + c) * (ψ x + d)) - σ.EH (fun x => φ x + c) * σ.EH (fun x => ψ x + d) =
      σ.EH (fun x => φ x * ψ x) - σ.EH φ * σ.EH ψ := by
  rw [σ.EH_congr fun x => show (φ x + c) * (ψ x + d) =
    (φ x * ψ x + d * φ x) + (c * ψ x + c * d) by ring]
  simp only [σ.EH_add, σ.EH_const_mul, σ.EH_const hH]
  ring

/-- The joint numerator: `E[H g] - pᵢ E g = Cov(Gᵢ, g) - E[Gᵢ (1 - GⱼGₖ) g]`. -/
theorem E_H_mul_sub_eq_cov_G (σ : Setup) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (g : (Fin σ.n → Bool) → ℝ) :
    bernExp σ.p (fun x => σ.H x * g x) - σ.pr i * bernExp σ.p g =
      bernCov σ.p (σ.G i) g - bernExp σ.p (fun x => σ.G i x * (1 - σ.G j x * σ.G k x) * g x) := by
  have e : bernExp σ.p (fun x => σ.H x * g x) = bernExp σ.p (fun x => σ.G i x * g x) -
      bernExp σ.p (fun x => σ.G i x * (1 - σ.G j x * σ.G k x) * g x) := by
    rw [← bernExp_sub]
    exact bernExp_congr _ fun x => by rw [σ.H_eq_mul hij hik hjk x]; ring
  rw [e, σ.bernExp_G_mul]
  ring

/-- The marginal numerator:
`E[H f] - pᵢ pₖ E f = Cov(GᵢGₖ, f) + Cov(Gᵢ, Gₖ) E f - E[GᵢGₖ (1 - Gⱼ) f]`. -/
theorem E_H_mul_sub_eq_cov_GG (σ : Setup) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (f : (Fin σ.n → Bool) → ℝ) :
    bernExp σ.p (fun x => σ.H x * f x) - σ.pr i * σ.pr k * bernExp σ.p f =
      bernCov σ.p (fun x => σ.G i x * σ.G k x) f + bernCov σ.p (σ.G i) (σ.G k) * bernExp σ.p f -
        bernExp σ.p (fun x => σ.G i x * σ.G k x * (1 - σ.G j x) * f x) := by
  have e : bernExp σ.p (fun x => σ.H x * f x) =
      bernExp σ.p (fun x => σ.G i x * σ.G k x * f x) -
        bernExp σ.p (fun x => σ.G i x * σ.G k x * (1 - σ.G j x) * f x) := by
    rw [← bernExp_sub]
    exact bernExp_congr _ fun x => by rw [σ.H_eq_mul hij hik hjk x]; ring
  have e3 : bernExp σ.p (fun x => σ.G i x * σ.G k x) =
      bernCov σ.p (σ.G i) (σ.G k) + σ.pr i * σ.pr k := σ.bernExp_G_mul i (σ.G k)
  rw [e, bernExp_mul_eq_bernCov_add σ.p (fun x => σ.G i x * σ.G k x) f, e3]
  ring

/-- The opponent-guard product against a transform. -/
theorem abs_cov_GG_comp_le (σ : Setup) (i j k : Fin 3) (A : Finset (Fin 3)) {F : ℝ → ℝ}
    {b : ℝ} (ht : σ.t ≤ 1) (hF : LipIcc F b) {c : ℝ}
    (h1 : ∀ a, bernCov σ.p (σ.G i) (σ.U i j a) ≤ c)
    (h2 : ∀ a, bernCov σ.p (σ.G k) (σ.U i j a) ≤ c) :
    |bernCov σ.p (fun x => σ.G i x * σ.G k x) (fun x => F (∑ a ∈ A, σ.U i j a x) - F 0)| ≤
      12 * b * c := by
  have hb := hF.nonneg
  have hbd := bernCov_mul_le σ.isBias (σ.monotone_G i) (σ.monotone_G k)
    (σ.monotone_sum_U i j A) (σ.G_mem_Icc i) (σ.G_mem_Icc k)
  rw [bernCov_comm] at hbd
  rw [bernCov_comm, bernCov_sub_left, bernCov_const_left, sub_zero]
  calc _ ≤ 2 * b * bernCov σ.p (fun x => ∑ a ∈ A, σ.U i j a x) (fun x => σ.G i x * σ.G k x) :=
        abs_bernCov_comp_left_le σ.isBias (σ.monotone_sum_U i j A) (σ.monotone_G_mul i k)
          (σ.sum_U_mem_Icc ht i j A) hF
    _ ≤ 2 * b * (3 * c + 3 * c) := mul_le_mul_of_nonneg_left (hbd.trans
        (add_le_add (cov_G_sum_U_mem σ i j i A h1).2 (cov_G_sum_U_mem σ i j k A h2).2))
          (by positivity)
    _ = 12 * b * c := by ring

/-- The transform off the opponent guard. -/
theorem abs_E_GG_leak_le (σ : Setup) (i j k : Fin 3) (A : Finset (Fin 3)) {F : ℝ → ℝ}
    {b : ℝ} (ht : σ.t ≤ 1) (hF : LipIcc F b) {c : ℝ}
    (h : ∀ a, bernExp σ.p (fun x => σ.U i j a x * (1 - σ.G j x)) ≤ c) :
    |bernExp σ.p (fun x => σ.G i x * σ.G k x * (1 - σ.G j x) *
      (F (∑ a ∈ A, σ.U i j a x) - F 0))| ≤ 3 * b * c := by
  have hb := hF.nonneg
  refine (abs_bernExp_le σ.isBias
    (g := fun x => b * ((∑ a ∈ A, σ.U i j a x) * (1 - σ.G j x))) fun x => ?_).trans ?_
  · obtain ⟨hi0, hi1⟩ := σ.G_mem_Icc i x
    obtain ⟨hk0, hk1⟩ := σ.G_mem_Icc k x
    have hj := sub_nonneg.2 (σ.G_mem_Icc j x).2
    have hg := mul_nonneg (mul_nonneg hi0 hk0) hj
    rw [abs_mul, abs_of_nonneg hg]
    calc _ ≤ (1 - σ.G j x) * (b * ∑ a ∈ A, σ.U i j a x) :=
          mul_le_mul (mul_le_of_le_one_left hj ((mul_le_of_le_one_left hk0 hi1).trans hk1))
            (hF.abs_sub_zero_le (σ.sum_U_mem_Icc ht i j A x)) (abs_nonneg _) hj
      _ = b * ((∑ a ∈ A, σ.U i j a x) * (1 - σ.G j x)) := by ring
  · rw [bernExp_const_mul]
    linarith [mul_le_mul_of_nonneg_left (E_sum_U_mul_one_sub_G_le σ ht i j A h) hb]

/-- The marginal numerator: `E[H f] ≈ pᵢ pₖ E f`. -/
theorem abs_E_H_comp_sub_le (σ : Setup) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (A : Finset (Fin 3)) {F : ℝ → ℝ} {b : ℝ} (ht : σ.t ≤ 1)
    (hF1 : ∀ z ∈ Set.Icc (0 : ℝ) 3, |F z| ≤ 1) (hF : LipIcc F b) {c₁ c₂ c₃ : ℝ}
    (h1 : ∀ a, bernCov σ.p (σ.G i) (σ.U i j a) ≤ c₁)
    (h2 : ∀ a, bernCov σ.p (σ.G k) (σ.U i j a) ≤ c₁)
    (h3 : ∀ a, bernExp σ.p (fun x => σ.U i j a x * (1 - σ.G j x)) ≤ c₂)
    (h4 : |bernCov σ.p (σ.G i) (σ.G k)| ≤ c₃) :
    |bernExp σ.p (fun x => σ.H x * (F (∑ a ∈ A, σ.U i j a x) - F 0)) -
      σ.pr i * σ.pr k * bernExp σ.p (fun x => F (∑ a ∈ A, σ.U i j a x) - F 0)| ≤
        12 * b * c₁ + 3 * b * c₂ + 2 * c₃ := by
  have hEf : |bernExp σ.p (fun x => F (∑ a ∈ A, σ.U i j a x) - F 0)| ≤ 2 :=
    (abs_bernExp_le σ.isBias fun x => abs_sub_zero_le_two hF1 (σ.sum_U_mem_Icc ht i j A x)).trans_eq
      (bernExp_const _ _)
  have hprod : |bernCov σ.p (σ.G i) (σ.G k) *
      bernExp σ.p (fun x => F (∑ a ∈ A, σ.U i j a x) - F 0)| ≤ c₃ * 2 := by
    rw [abs_mul]
    exact mul_le_mul h4 hEf (abs_nonneg _) ((abs_nonneg _).trans h4)
  obtain ⟨a1, a2⟩ := abs_le.1 (abs_cov_GG_comp_le σ i j k A ht hF h1 h2)
  obtain ⟨b1, b2⟩ := abs_le.1 hprod
  obtain ⟨c1, c2⟩ := abs_le.1 (abs_E_GG_leak_le σ i j k A ht hF h3)
  rw [E_H_mul_sub_eq_cov_GG σ hij hik hjk, abs_le]
  constructor <;> linarith

/-- The own guard against a product of transforms. -/
theorem abs_cov_G_comp_mul_le (σ : Setup) (i j k : Fin 3) (A A' : Finset (Fin 3))
    {F F' : ℝ → ℝ} {b : ℝ} (ht : σ.t ≤ 1) (hF : LipIcc F b) (hF' : LipIcc F' b) {c : ℝ}
    (h1 : ∀ a, bernCov σ.p (σ.G i) (σ.U i j a) ≤ c)
    (h1' : ∀ a, bernCov σ.p (σ.G i) (σ.U i k a) ≤ c) :
    |bernCov σ.p (σ.G i) (fun x => (F (∑ a ∈ A, σ.U i j a x) - F 0) *
      (F' (∑ a ∈ A', σ.U i k a x) - F' 0))| ≤ 144 * b ^ 2 * c := by
  rw [bernCov_comm]
  refine (abs_bernCov_comp_mul_le σ.isBias (σ.monotone_sum_U i j A) (σ.monotone_sum_U i k A')
    (σ.monotone_G i) (σ.sum_U_mem_Icc ht i j A) (σ.sum_U_mem_Icc ht i k A') hF hF').trans ?_
  rw [bernCov_comm σ.p (fun x => ∑ a ∈ A, σ.U i j a x),
    bernCov_comm σ.p (fun x => ∑ a ∈ A', σ.U i k a x)]
  exact (mul_le_mul_of_nonneg_left (add_le_add (cov_G_sum_U_mem σ i j i A h1).2
    (cov_G_sum_U_mem σ i k i A' h1').2) (by positivity)).trans_eq (by ring)

/-- Pointwise bound for two transforms off the opponent guards. -/
theorem abs_leak_pointwise_le {gi gj gk f g X Y b : ℝ} (hi0 : 0 ≤ gi) (hi1 : gi ≤ 1)
    (hj0 : 0 ≤ gj) (hj1 : gj ≤ 1) (hk1 : gk ≤ 1)
    (hf2 : |f| ≤ 2) (hfb : |f| ≤ b * X) (hg2 : |g| ≤ 2) (hgb : |g| ≤ b * Y) :
    |gi * (1 - gj * gk) * (f * g)| ≤ 2 * b * (X * (1 - gj)) + 2 * b * (Y * (1 - gk)) := by
  have hw1 : 0 ≤ 1 - gj * gk := sub_nonneg.2 ((mul_le_of_le_one_right hj0 hk1).trans hj1)
  have hw : gi * (1 - gj * gk) ≤ (1 - gj) + (1 - gk) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hi1) hw1, mul_nonneg (sub_nonneg.2 hj1) (sub_nonneg.2 hk1)]
  rw [abs_mul, abs_mul f g, abs_of_nonneg (mul_nonneg hi0 hw1)]
  calc gi * (1 - gj * gk) * (|f| * |g|) ≤ ((1 - gj) + (1 - gk)) * (|f| * |g|) :=
        mul_le_mul_of_nonneg_right hw (mul_nonneg (abs_nonneg f) (abs_nonneg g))
    _ ≤ (1 - gj) * (b * X * 2) + (1 - gk) * (2 * (b * Y)) := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul hfb hg2 (abs_nonneg _)
          ((abs_nonneg f).trans hfb)) (sub_nonneg.2 hj1))
          (mul_le_mul_of_nonneg_left (mul_le_mul hf2 hgb (abs_nonneg _) (by norm_num))
            (sub_nonneg.2 hk1))
    _ = 2 * b * (X * (1 - gj)) + 2 * b * (Y * (1 - gk)) := by ring

/-- A product of transforms off the two opponent guards. -/
theorem abs_E_G_leak_mul_le (σ : Setup) (i j k : Fin 3) (A A' : Finset (Fin 3))
    {F F' : ℝ → ℝ} {b : ℝ} (ht : σ.t ≤ 1) (hF1 : ∀ z ∈ Set.Icc (0 : ℝ) 3, |F z| ≤ 1)
    (hF'1 : ∀ z ∈ Set.Icc (0 : ℝ) 3, |F' z| ≤ 1) (hF : LipIcc F b) (hF' : LipIcc F' b)
    {c : ℝ} (h : ∀ a, bernExp σ.p (fun x => σ.U i j a x * (1 - σ.G j x)) ≤ c)
    (h' : ∀ a, bernExp σ.p (fun x => σ.U i k a x * (1 - σ.G k x)) ≤ c) :
    |bernExp σ.p (fun x => σ.G i x * (1 - σ.G j x * σ.G k x) *
      ((F (∑ a ∈ A, σ.U i j a x) - F 0) * (F' (∑ a ∈ A', σ.U i k a x) - F' 0)))| ≤
        12 * b * c := by
  have hb2 : 0 ≤ 2 * b := by linarith [hF.nonneg]
  refine (abs_bernExp_le σ.isBias fun x => abs_leak_pointwise_le (σ.G_mem_Icc i x).1
    (σ.G_mem_Icc i x).2 (σ.G_mem_Icc j x).1 (σ.G_mem_Icc j x).2 (σ.G_mem_Icc k x).2
    (abs_sub_zero_le_two hF1 (σ.sum_U_mem_Icc ht i j A x))
    (hF.abs_sub_zero_le (σ.sum_U_mem_Icc ht i j A x))
    (abs_sub_zero_le_two hF'1 (σ.sum_U_mem_Icc ht i k A' x))
    (hF'.abs_sub_zero_le (σ.sum_U_mem_Icc ht i k A' x))).trans ?_
  rw [bernExp_add, bernExp_const_mul, bernExp_const_mul]
  linarith [mul_le_mul_of_nonneg_left (E_sum_U_mul_one_sub_G_le σ ht i j A h) hb2,
    mul_le_mul_of_nonneg_left (E_sum_U_mul_one_sub_G_le σ ht i k A' h') hb2]

/-- The joint numerator: `E[H f g] ≈ pᵢ E[f g]`. -/
theorem abs_E_H_comp_mul_sub_le (σ : Setup) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (A A' : Finset (Fin 3)) {F F' : ℝ → ℝ} {b : ℝ} (ht : σ.t ≤ 1)
    (hF1 : ∀ z ∈ Set.Icc (0 : ℝ) 3, |F z| ≤ 1) (hF'1 : ∀ z ∈ Set.Icc (0 : ℝ) 3, |F' z| ≤ 1)
    (hF : LipIcc F b) (hF' : LipIcc F' b) {c₁ c₂ : ℝ}
    (h1 : ∀ a, bernCov σ.p (σ.G i) (σ.U i j a) ≤ c₁)
    (h1' : ∀ a, bernCov σ.p (σ.G i) (σ.U i k a) ≤ c₁)
    (h3 : ∀ a, bernExp σ.p (fun x => σ.U i j a x * (1 - σ.G j x)) ≤ c₂)
    (h3' : ∀ a, bernExp σ.p (fun x => σ.U i k a x * (1 - σ.G k x)) ≤ c₂) :
    |bernExp σ.p (fun x => σ.H x * ((F (∑ a ∈ A, σ.U i j a x) - F 0) *
        (F' (∑ a ∈ A', σ.U i k a x) - F' 0))) -
      σ.pr i * bernExp σ.p (fun x => (F (∑ a ∈ A, σ.U i j a x) - F 0) *
        (F' (∑ a ∈ A', σ.U i k a x) - F' 0))| ≤ 144 * b ^ 2 * c₁ + 12 * b * c₂ := by
  rw [E_H_mul_sub_eq_cov_G σ hij hik hjk]
  exact (abs_sub _ _).trans (add_le_add (abs_cov_G_comp_mul_le σ i j k A A' ht hF hF' h1 h1')
    (abs_E_G_leak_mul_le σ i j k A A' ht hF1 hF'1 hF hF' h3 h3'))

/-! ### Assembly -/

/-- The conditional covariance of the transforms is the unconditional one over `pⱼ pₖ`, up to the
normalized errors of the numerators. -/
theorem abs_EH_mul_sub_le_ratio (σ : Setup) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (A A' : Finset (Fin 3)) {F F' : ℝ → ℝ} {b : ℝ} (ht : σ.t ≤ 1) (hb : 1 ≤ b)
    (hF1 : ∀ z ∈ Set.Icc (0 : ℝ) 3, |F z| ≤ 1) (hF'1 : ∀ z ∈ Set.Icc (0 : ℝ) 3, |F' z| ≤ 1)
    (hF : LipIcc F b) (hF' : LipIcc F' b) {c : ℝ} (hc0 : 0 ≤ c)
    (b1 : ∀ a, bernCov σ.p (σ.G i) (σ.U i j a) ≤ c)
    (b2 : ∀ a, bernCov σ.p (σ.G k) (σ.U i j a) ≤ c)
    (b1' : ∀ a, bernCov σ.p (σ.G i) (σ.U i k a) ≤ c)
    (b2' : ∀ a, bernCov σ.p (σ.G j) (σ.U i k a) ≤ c)
    (b3 : ∀ a, bernExp σ.p (fun x => σ.U i j a x * (1 - σ.G j x)) ≤ c)
    (b3' : ∀ a, bernExp σ.p (fun x => σ.U i k a x * (1 - σ.G k x)) ≤ c)
    (b4 : |bernCov σ.p (σ.G i) (σ.G k)| ≤ c) (b4' : |bernCov σ.p (σ.G i) (σ.G j)| ≤ c)
    (b5 : |bernExp σ.p σ.H - σ.pr i * σ.pr j * σ.pr k| ≤ c)
    (hpi0 : 0 < σ.pr i) (hpj0 : 0 < σ.pr j) (hpk0 : 0 < σ.pr k) (hD : 0 < bernExp σ.p σ.H) :
    |σ.EH (fun x => F (∑ a ∈ A, σ.U i j a x) * F' (∑ a ∈ A', σ.U i k a x)) -
      σ.EH (fun x => F (∑ a ∈ A, σ.U i j a x)) *
        σ.EH (fun x => F' (∑ a ∈ A', σ.U i k a x))| ≤
      |bernCov σ.p (fun x => F (∑ a ∈ A, σ.U i j a x) - F 0)
          (fun x => F' (∑ a ∈ A', σ.U i k a x) - F' 0)| / (σ.pr j * σ.pr k) +
        26 * (156 * b ^ 2 * c) / (σ.pr i * σ.pr j * σ.pr k) := by
  have hbc : b * c ≤ b ^ 2 * c := mul_le_mul_of_nonneg_right (by nlinarith) hc0
  have hc : c ≤ b ^ 2 * c := le_mul_of_one_le_left hc0 (by nlinarith)
  have hε : 0 ≤ 156 * b ^ 2 * c := by positivity
  have hf2 : ∀ x, |F (∑ a ∈ A, σ.U i j a x) - F 0| ≤ 2 := fun x =>
    abs_sub_zero_le_two hF1 (σ.sum_U_mem_Icc ht i j A x)
  have hg2 : ∀ x, |F' (∑ a ∈ A', σ.U i k a x) - F' 0| ≤ 2 := fun x =>
    abs_sub_zero_le_two hF'1 (σ.sum_U_mem_Icc ht i k A' x)
  have hfg : ∀ x, |(F (∑ a ∈ A, σ.U i j a x) - F 0) * (F' (∑ a ∈ A', σ.U i k a x) - F' 0)| ≤
      4 := fun x => by
    rw [abs_mul]
    exact (mul_le_mul (hf2 x) (hg2 x) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have e1 := abs_E_H_comp_mul_sub_le σ hij hik hjk A A' ht hF1 hF'1 hF hF' b1 b1' b3 b3'
  have ef := abs_E_H_comp_sub_le σ hij hik hjk A ht hF1 hF b1 b2 b3 b4
  have eg := abs_E_H_comp_sub_le σ hik hij hjk.symm A' ht hF'1 hF' b1' b2' b3' b4'
  have key := abs_ratio_sub_le hD (by positivity) hε (abs_E_H_mul_le σ hfg)
    (abs_E_H_mul_le σ hf2) (abs_E_H_mul_le σ hg2) (e1.trans (by linarith))
    (ef.trans (by linarith)) (eg.trans (by linarith)) (b5.trans (by linarith))
  have hA : σ.pr i * bernExp σ.p (fun x => (F (∑ a ∈ A, σ.U i j a x) - F 0) *
        (F' (∑ a ∈ A', σ.U i k a x) - F' 0)) / (σ.pr i * σ.pr j * σ.pr k) -
      σ.pr i * σ.pr k * bernExp σ.p (fun x => F (∑ a ∈ A, σ.U i j a x) - F 0) /
          (σ.pr i * σ.pr j * σ.pr k) *
        (σ.pr i * σ.pr j * bernExp σ.p (fun x => F' (∑ a ∈ A', σ.U i k a x) - F' 0) /
          (σ.pr i * σ.pr j * σ.pr k)) =
      bernCov σ.p (fun x => F (∑ a ∈ A, σ.U i j a x) - F 0)
          (fun x => F' (∑ a ∈ A', σ.U i k a x) - F' 0) / (σ.pr j * σ.pr k) := by
    rw [bernExp_mul_eq_bernCov_add]
    field_simp
    ring
  rw [hA, abs_div, abs_of_pos (by positivity : (0 : ℝ) < σ.pr j * σ.pr k)] at key
  have eq := EH_mul_sub_eq σ hD (fun x => F (∑ a ∈ A, σ.U i j a x) - F 0)
    (fun x => F' (∑ a ∈ A', σ.U i k a x) - F' 0) (F 0) (F' 0)
  simp only [sub_add_cancel] at eq
  rw [eq]
  exact key

/-- The unconditional covariance of the transforms, by that of the full sums. -/
theorem abs_cov_comp_le (σ : Setup) (ht : σ.t ≤ 1) (i j k : Fin 3) (A A' : Finset (Fin 3))
    {F F' : ℝ → ℝ} {b : ℝ} (hF : LipIcc F b) (hF' : LipIcc F' b) :
    |bernCov σ.p (fun x => F (∑ a ∈ A, σ.U i j a x) - F 0)
        (fun x => F' (∑ a ∈ A', σ.U i k a x) - F' 0)| ≤
      8 * b ^ 2 * bernCov σ.p (fun x => ∑ a, σ.U i j a x) (fun x => ∑ a, σ.U i k a x) := by
  rw [bernCov_sub_left, bernCov_const_left, sub_zero, bernCov_sub_right, bernCov_const_right,
    sub_zero]
  exact (abs_bernCov_comp_le σ.isBias (σ.monotone_sum_U i j A) (σ.monotone_sum_U i k A')
    (σ.sum_U_mem_Icc ht i j A) (σ.sum_U_mem_Icc ht i k A') hF hF').trans
    (mul_le_mul_of_nonneg_left (cov_sum_U_mem σ i j k A A').2 (by positivity))

/-- The final arithmetic of (9). -/
theorem final_bound {L Q c₆ C b t pi pj pk : ℝ} (ht0 : 0 < t) (ht : t ≤ 1) (hC : 0 ≤ C)
    (hpi : t / 2 ≤ pi) (hpj : t / 2 ≤ pj) (hpk : t / 2 ≤ pk)
    (hc₆ : 0 ≤ c₆) (hQ : |Q| ≤ 8 * b ^ 2 * (c₆ * t ^ 2 * √t))
    (hL : L ≤ |Q| / (pj * pk) + 26 * (156 * b ^ 2 * (C * t ^ 29)) / (pi * pj * pk)) :
    L ≤ (32 * c₆ + 32448 * C) * b ^ 2 * √t := by
  have hpi0 : 0 < pi := (half_pos ht0).trans_le hpi
  have hpj0 : 0 < pj := (half_pos ht0).trans_le hpj
  have hpk0 : 0 < pk := (half_pos ht0).trans_le hpk
  have hjk : t ^ 2 / 4 ≤ pj * pk :=
    (by ring : t ^ 2 / 4 = t / 2 * (t / 2)).trans_le (mul_le_mul hpj hpk (by positivity) hpj0.le)
  have hijk : t ^ 3 / 8 ≤ pi * pj * pk :=
    (by ring : t ^ 3 / 8 = t / 2 * (t ^ 2 / 4)).trans_le
      ((mul_le_mul hpi hjk (by positivity) hpi0.le).trans_eq (mul_assoc _ _ _).symm)
  have h1 : |Q| / (pj * pk) ≤ 32 * c₆ * b ^ 2 * √t := by
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    linarith [mul_le_mul_of_nonneg_left hjk (by positivity : 0 ≤ 32 * c₆ * b ^ 2 * √t)]
  have h2 : 26 * (156 * b ^ 2 * (C * t ^ 29)) / (pi * pj * pk) ≤ 32448 * C * b ^ 2 * √t := by
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    linarith [mul_le_mul_of_nonneg_left hijk (by positivity : 0 ≤ 32448 * C * b ^ 2 * √t),
      mul_le_mul_of_nonneg_left (pow_le_pow_mul_sqrt ht0.le ht (by norm_num : 3 < 29))
        (by positivity : 0 ≤ C * b ^ 2)]
  linarith

end Fact

/-- (9) **Conditional factorization.** -/
theorem abs_EH_mul_sub_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∀ (A A' : Finset (Fin 3)) (F F' : ℝ → ℝ) (b : ℝ), 1 ≤ b →
      (∀ z ∈ Set.Icc (0 : ℝ) 3, |F z| ≤ 1) → (∀ z ∈ Set.Icc (0 : ℝ) 3, |F' z| ≤ 1) →
      (∀ z ∈ Set.Icc (0 : ℝ) 3, ∀ z' ∈ Set.Icc (0 : ℝ) 3, |F z - F z'| ≤ b * |z - z'|) →
      (∀ z ∈ Set.Icc (0 : ℝ) 3, ∀ z' ∈ Set.Icc (0 : ℝ) 3, |F' z - F' z'| ≤ b * |z - z'|) →
        |σ.EH (fun x => F (∑ a ∈ A, σ.U i j a x) * F' (∑ a ∈ A', σ.U i k a x)) -
          σ.EH (fun x => F (∑ a ∈ A, σ.U i j a x)) *
            σ.EH (fun x => F' (∑ a ∈ A', σ.U i k a x))| ≤
              2 ^ 32 * b ^ 2 * σ.t ^ ((1 : ℝ) / 2) := by
  filter_upwards [cov_G_U_self_le, cov_G_U_other_le, E_U_mul_one_sub_G_le, cov_sum_U_le,
    eventually_t_le_one, eventually_pr_bounds, eventually_E_H_bounds] with
    σ h₁ h₂ h₃ h₆ ht hpr hEH
  intro i j k hij hik hjk A A' F F' b hb hF1 hF'1 hF hF'
  have h₀ := cov_guard_bounds σ
  have htp := σ.t_pos
  -- every error term is at most `12 t²⁹`
  have hup : ∀ {K : ℝ} {n : ℕ}, K ≤ 12 → 29 ≤ n → K * σ.t ^ n ≤ 12 * σ.t ^ 29 := fun hK hn =>
    mul_le_mul hK (pow_le_pow_of_le_one htp.le ht hn) (by positivity) (by norm_num)
  have h₁' : ∀ i j a : Fin 3, bernCov σ.p (σ.G i) (σ.U i j a) ≤ 12 * σ.t ^ 29 := fun i j a =>
    (h₁ i j a).trans (by linarith [pow_pos htp 29])
  have b5 : |bernExp σ.p σ.H - σ.pr i * σ.pr j * σ.pr k| ≤ 12 * σ.t ^ 29 := by
    rw [Fact.pr_mul_pr_mul_pr σ hij hik hjk]
    exact (abs_E_H_sub_le σ).trans (hup (by norm_num) (by norm_num))
  have hL := Fact.abs_EH_mul_sub_le_ratio σ hij hik hjk A A' ht hb hF1 hF'1 hF hF'
    (by positivity)
    (h₁' i j) (fun a => (h₂ i j k a hij hik hjk).trans (hup le_rfl (by norm_num)))
    (h₁' i k) (fun a => (h₂ i k j a hik hij hjk.symm).trans (hup le_rfl (by norm_num)))
    (fun a => (h₃ i j a hij).trans (hup le_rfl (by norm_num)))
    (fun a => (h₃ i k a hik).trans (hup le_rfl (by norm_num)))
    ((h₀.1 i k hik).trans (hup (by norm_num) (by norm_num)))
    ((h₀.1 i j hij).trans (hup (by norm_num) (by norm_num)))
    b5 ((half_pos htp).trans_le (hpr i).1) ((half_pos htp).trans_le (hpr j).1)
    ((half_pos htp).trans_le (hpr k).1) ((by positivity : (0 : ℝ) < σ.t ^ 3 / 16).trans_le hEH.1)
  have hQ := (Fact.abs_cov_comp_le σ ht i j k A A' hF hF').trans
    (mul_le_mul_of_nonneg_left (h₆ i j k hij hik hjk) (by positivity))
  rw [← Real.sqrt_eq_rpow]
  refine (Fact.final_bound htp ht (by norm_num) (hpr i).1 (hpr j).1 (hpr k).1 (by norm_num) hQ
    hL).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end PosetLaws.Undecidability.IntegerTest
