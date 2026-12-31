/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.Gaussian.Tails

/-!
# Expansion of oscillatory Gaussian integrals with an error of order `n ^ (-2)`

Outline: `GUIDE.md` §12.14a.

For the data `D : GaussianData m s₀ r_s r_θ` and real `s` near `s₀`,

`n ^ (m / 2) (2 π) ^ (-m) ∫_{|θ| ≤ δ} A (s, θ) exp (-n φ (s, θ)) dθ
  = A₀ (s) + A₁ (s) / n + O (n ^ (-2))`

for all `n ≥ 1`, with an error bounded by an explicit power of the parameters, uniformly in `s`.

* `Percolation.Expansion.GaussianData.norm_integral_sub_lead_add_sublead_le`: the expansion with the
  explicit constant.
* `Percolation.Expansion.GaussianData.gaussian_integral_expansion`: the same with a named constant.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Set
open scoped Topology

namespace Percolation.Expansion.GaussianData

variable {m : ℕ} {s₀ : Fin m → ℂ} {r_s r_θ : ℝ} (D : GaussianData m s₀ r_s r_θ)

/-- All constants of the expansion are absorbed by one power. -/
private theorem const_mul_le_pow (m : ℕ) {a b S : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hS : 1 ≤ S)
    {j k l : ℕ} (hj : j ≤ m + 12) (hk : k ≤ m + 12) (hl : l ≤ m + 12) :
    16 ^ l * (a * b ^ j * S ^ k) ≤ (16 * (m + 1) * a * b * S) ^ (m + 12) := by
  have hm : (1 : ℝ) ≤ (m + 1 : ℝ) ^ (m + 12) := one_le_pow₀ (by linarith [m.cast_nonneg (α := ℝ)])
  calc 16 ^ l * (a * b ^ j * S ^ k)
      ≤ 16 ^ (m + 12) * (a ^ (m + 12) * b ^ (m + 12) * S ^ (m + 12)) := by
        gcongr
        · norm_num
        · exact le_self_pow₀ ha (by omega)
    _ ≤ 16 ^ (m + 12) * (m + 1 : ℝ) ^ (m + 12) *
          (a ^ (m + 12) * b ^ (m + 12) * S ^ (m + 12)) := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) hm
    _ = (16 * (m + 1) * a * b * S) ^ (m + 12) := by
        simp only [mul_pow]
        ring

/-- The error of the expansion in the rescaled variable. -/
private theorem integral_sub_lead_add_sublead_eq {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) {n : ℕ}
    (hn : 1 ≤ n) :
    (((n : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
        (((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ *
          ∫ θ in {θ : Fin m → ℝ | euclidSq θ ≤ D.δ ^ 2},
            D.A (s, fun i => (θ i : ℂ)) *
              Complex.exp (-((n : ℂ) * D.φ (s, fun i => (θ i : ℂ))))) -
      (gaussianLead D.A D.Q s + gaussianSublead D.A D.φ D.Q s / (n : ℂ)) =
      ((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ *
        ((∫ u in {u : Fin m → ℝ | euclidSq u ≤ D.δ ^ 2 * n}, D.rescaled n s u) -
          ∫ u : Fin m → ℝ, D.taylor n s u) := by
  rw [mul_left_comm, D.setIntegral_eq_rescaled s hn, D.lead_add_sublead_eq_integral_taylor hs hn,
    mul_sub]

/-- The decomposition of the error into the Taylor remainder and the two tails. -/
private theorem integral_rescaled_sub_taylor_eq {sr : Fin m → ℝ}
    (hs : (fun i => (sr i : ℂ)) ∈ ball s₀ r_s) {n : ℕ} (hn : 1 ≤ n) :
    let s : Fin m → ℂ := fun i => (sr i : ℂ)
    (∫ u in {u : Fin m → ℝ | euclidSq u ≤ D.δ ^ 2 * n}, D.rescaled n s u) -
        ∫ u : Fin m → ℝ, D.taylor n s u =
      (∫ u in {u : Fin m → ℝ | euclidSq u < D.cutoff n ^ 2},
          (D.rescaled n s u - D.taylor n s u)) +
        (∫ u in {u : Fin m → ℝ | euclidSq u ≤ D.δ ^ 2 * n} ∩ {u | D.cutoff n ^ 2 ≤ euclidSq u},
          D.rescaled n s u) -
        ∫ u in {u : Fin m → ℝ | D.cutoff n ^ 2 ≤ euclidSq u}, D.taylor n s u := by
  intro s
  have hin : MeasurableSet {u : Fin m → ℝ | euclidSq u < D.cutoff n ^ 2} :=
    (isOpen_lt continuous_euclidSq continuous_const).measurableSet
  have hout : {u : Fin m → ℝ | euclidSq u < D.cutoff n ^ 2}ᶜ =
      {u | D.cutoff n ^ 2 ≤ euclidSq u} := by
    ext u
    simp
  have hsub : {u : Fin m → ℝ | euclidSq u < D.cutoff n ^ 2} ⊆
      {u | euclidSq u ≤ D.δ ^ 2 * n} := fun u hu => by
    have h : D.radius / 4 ≤ D.δ := by linarith [D.radius_le_half, D.hδ]
    have hr := D.radius_pos
    change euclidSq u < _ at hu
    refine hu.le.trans ?_
    rw [cutoff, mul_pow, Real.sq_sqrt n.cast_nonneg]
    gcongr
  have hf := D.integrableOn_rescaled hs hn
  have hg := D.integrable_taylor hs n
  have h1 := integral_inter_add_sdiff hin hf
  rw [inter_eq_self_of_subset_right hsub, Set.sdiff_eq, hout] at h1
  have h2 := integral_add_compl hin hg
  rw [hout] at h2
  rw [← h1, ← h2, integral_sub (hf.mono_set hsub) hg.integrableOn]
  ring

/-- The error for large `n`. -/
private theorem norm_error_le_of_one_le_cutoff {sr : Fin m → ℝ}
    (hs : (fun i => (sr i : ℂ)) ∈ ball s₀ r_s) {n : ℕ} (hn : 1 ≤ n) (hcut : 1 ≤ D.cutoff n) :
    ‖((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ *
        ((∫ u in {u : Fin m → ℝ | euclidSq u ≤ D.δ ^ 2 * n},
            D.rescaled n (fun i => (sr i : ℂ)) u) -
          ∫ u : Fin m → ℝ, D.taylor n (fun i => (sr i : ℂ)) u)‖ ≤
      (16 * (m + 1) * D.mA * D.mφ * D.scale) ^ (m + 12) / n ^ 2 := by
  rw [D.integral_rescaled_sub_taylor_eq hs hn, norm_inv_two_pi_pow_mul]
  have h1 := D.norm_setIntegral_remainder_le hs hn hcut
  have h2 := D.norm_setIntegral_rescaled_tail_le hs hn
  have h3 := D.norm_setIntegral_taylor_tail_le hs hn hcut
  set X := D.mA * D.mφ ^ 4 * D.scale ^ (m + 8)
  have hX : 0 ≤ X := by
    have := D.mA_pos
    have := D.one_le_scale
    positivity
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add_left (norm_add_le _ _) _)) (by positivity)).trans ?_
  rw [mul_add, mul_add]
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  rw [← add_div, ← add_div]
  gcongr
  refine le_trans ?_ (const_mul_le_pow m D.hMA D.hMφ D.one_le_scale (j := 4) (k := m + 8) (l := 11)
    (by omega) (by omega) (by omega))
  rw [← add_mul, ← add_mul]
  gcongr
  norm_num

/-- The error for bounded `n`: every term is bounded, and so is `n ^ 2`. -/
private theorem norm_error_le_of_cutoff_lt_one {sr : Fin m → ℝ}
    (hs : (fun i => (sr i : ℂ)) ∈ ball s₀ r_s) {n : ℕ} (hn : 1 ≤ n) (hcut : D.cutoff n < 1) :
    ‖((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ *
        ((∫ u in {u : Fin m → ℝ | euclidSq u ≤ D.δ ^ 2 * n},
            D.rescaled n (fun i => (sr i : ℂ)) u) -
          ∫ u : Fin m → ℝ, D.taylor n (fun i => (sr i : ℂ)) u)‖ ≤
      (16 * (m + 1) * D.mA * D.mφ * D.scale) ^ (m + 12) / n ^ 2 := by
  have hA := D.hMA
  have hA0 := D.mA_pos
  have hφ := D.hMφ
  have hS := D.one_le_scale
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : ‖((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ *
      ∫ u in {u : Fin m → ℝ | euclidSq u ≤ D.δ ^ 2 * n},
        D.rescaled n (fun i => (sr i : ℂ)) u‖ ≤ D.mA * D.scale ^ m := by
    rw [norm_inv_two_pi_pow_mul]
    refine inv_two_pi_pow_mul_norm_setIntegral_le (measurableSet_euclidSq_le _) hA0.le D.hcφ ?_
      fun u hu => D.norm_rescaled_le hs hn hu
    refine le_trans ?_ D.inv_cφ_add_one_le_scale
    have := D.hcφ
    gcongr
    linarith
  have hlead : ‖gaussianLead D.A D.Q fun i => (sr i : ℂ)‖ ≤ D.mA * D.scale ^ m := by
    refine (D.norm_gaussianLead_le hs).trans ?_
    have := one_div_pos.2 D.hcQ
    gcongr
    exact D.inv_cQ_add_one_le_scale₁.trans D.scale₁_le_scale
  have hsub : ‖gaussianSublead D.A D.φ D.Q (fun i => (sr i : ℂ)) / (n : ℂ)‖ ≤
      2 ^ 11 * D.mA * D.mφ ^ 2 * D.scale ^ (m + 3) := by
    rw [norm_div, Complex.norm_natCast]
    refine (div_le_self (norm_nonneg _) hn1).trans ((D.norm_gaussianSublead_le_scale hs).trans ?_)
    have := D.one_le_scale₁
    gcongr
    exact D.scale₁_le_scale
  set X := D.mA * D.mφ ^ 2 * D.scale ^ (m + 3)
  have hX : D.mA * D.scale ^ m ≤ X := by
    calc D.mA * D.scale ^ m = D.mA * 1 * D.scale ^ m := by ring
      _ ≤ X := by
        simp only [X]
        gcongr
        · exact one_le_pow₀ hφ
        · omega
  have hX0 : 0 ≤ X := by positivity
  have htotal : ‖((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ *
      ((∫ u in {u : Fin m → ℝ | euclidSq u ≤ D.δ ^ 2 * n}, D.rescaled n (fun i => (sr i : ℂ)) u) -
        ∫ u : Fin m → ℝ, D.taylor n (fun i => (sr i : ℂ)) u)‖ ≤ 2 ^ 12 * X := by
    rw [mul_sub, ← D.lead_add_sublead_eq_integral_taylor hs hn]
    refine (norm_sub_le _ _).trans ((add_le_add hK ((norm_add_le _ _).trans
      (add_le_add hlead hsub))).trans ?_)
    linarith
  have hone : 1 ≤ 2 ^ 20 * D.mφ ^ 4 * D.scale ^ 4 / (n : ℝ) ^ 2 := by
    refine le_trans ?_ (D.one_div_cutoff_pow_four_le hn)
    exact one_le_one_div (pow_pos (D.cutoff_pos hn) 4)
      (pow_le_one₀ (D.cutoff_pos hn).le hcut.le)
  refine htotal.trans ((le_mul_of_one_le_right (by positivity) hone).trans ?_)
  rw [← mul_div_assoc]
  gcongr
  refine le_trans (le_of_eq ?_) (const_mul_le_pow m hA hφ hS (j := 6) (k := m + 7) (l := 8)
    (by omega) (by omega) (by omega))
  simp only [X]
  ring

/-- **Expansion of an oscillatory Gaussian integral** with an explicit error of order `n ^ (-2)`,
for real `s ∈ ball s₀ r_s` and all `n ≥ 1`. -/
theorem norm_integral_sub_lead_add_sublead_le {sr : Fin m → ℝ}
    (hs : (fun i => (sr i : ℂ)) ∈ ball s₀ r_s) {n : ℕ} (hn : 1 ≤ n) :
    ‖(((n : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
        (((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ *
          ∫ θ in {θ : Fin m → ℝ | euclidSq θ ≤ D.δ ^ 2},
            D.A (fun i => (sr i : ℂ), fun i => (θ i : ℂ)) *
              Complex.exp (-((n : ℂ) * D.φ (fun i => (sr i : ℂ), fun i => (θ i : ℂ))))) -
        (gaussianLead D.A D.Q (fun i => (sr i : ℂ)) +
          gaussianSublead D.A D.φ D.Q (fun i => (sr i : ℂ)) / (n : ℂ))‖ ≤
      (16 * (m + 1) * D.mA * D.mφ *
        (1 / D.cQ + 1 / D.cφ + 1 / D.δ + 1 / r_θ + 1)) ^ (m + 12) / (n : ℝ) ^ 2 := by
  rw [D.integral_sub_lead_add_sublead_eq hs hn]
  rcases lt_or_ge (D.cutoff n) 1 with h | h
  · exact D.norm_error_le_of_cutoff_lt_one hs hn h
  · exact D.norm_error_le_of_one_le_cutoff hs hn h

/-- **Expansion of an oscillatory Gaussian integral** with one constant for all real
`s ∈ ball s₀ r_s` and all `n ≥ 1`. -/
theorem gaussian_integral_expansion :
    ∃ C : ℝ, 0 < C ∧
      C ≤ (16 * (m + 1) * D.mA * D.mφ *
        (1 / D.cQ + 1 / D.cφ + 1 / D.δ + 1 / r_θ + 1)) ^ (m + 12) ∧
      ∀ sr : Fin m → ℝ, (fun i => (sr i : ℂ)) ∈ ball s₀ r_s → ∀ n : ℕ, 1 ≤ n →
        ‖(((n : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
            (((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ *
              ∫ θ in {θ : Fin m → ℝ | euclidSq θ ≤ D.δ ^ 2},
                D.A (fun i => (sr i : ℂ), fun i => (θ i : ℂ)) *
                  Complex.exp (-((n : ℂ) * D.φ (fun i => (sr i : ℂ), fun i => (θ i : ℂ))))) -
            (gaussianLead D.A D.Q (fun i => (sr i : ℂ)) +
              gaussianSublead D.A D.φ D.Q (fun i => (sr i : ℂ)) / (n : ℂ))‖ ≤
          C / (n : ℝ) ^ 2 := by
  have hA := D.mA_pos
  have hφ := D.mφ_pos
  have hS : 0 < 1 / D.cQ + 1 / D.cφ + 1 / D.δ + 1 / r_θ + 1 := zero_lt_one.trans_le D.one_le_scale
  exact ⟨_, by positivity, le_rfl, fun sr hs n hn =>
    D.norm_integral_sub_lead_add_sublead_le hs hn⟩

end Percolation.Expansion.GaussianData
