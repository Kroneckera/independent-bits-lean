/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Patch.Transform
public import Percolation.Lattice.Subcritical.Expansion.Surface.Main
public import Percolation.Tools.Renewal.FourierInversion

/-!
# Inversion along a shifted vertical line

Outline: `GUIDE.md` §12.14a. Fourier inversion at positive height separates the longitudinal
frequency from the transverse variables.
-/

@[expose] public section

open Finset MeasureTheory Metric Set

namespace Percolation.Expansion

open Percolation.Lattice

variable {m : ℕ} {p : unitInterval} {s₀ : Fin m → ℝ}

/-- `(m + 1)`-dimensional Fourier inversion + Fubini for the renewal convolution term
`H = renewalStep p T.t₀ false ⋆ᵣ₊ tilted T.t₀ ((tiltHeight T.t₀).reach p true)` at `(n, k)` with
slope `sr = k / n ∈ ball s₀ (E₀ ^ 130)⁻¹`. -/
theorem fourier_inversion_renewal (T : TiltSurfaceData m p s₀) {sr : Fin m → ℝ}
    (hsr : sr ∈ ball s₀ ((cutLength (m + 1) p ^ 130)⁻¹)) {n : ℕ} (hn : 1 ≤ n)
    {k : Fin m → ℤ} (hksr : (fun j => (k j : ℝ) / n) = sr) :
    let E₀ := cutLength (m + 1) p
    let a : ℝ := (T.R (T.β (ofRealVec sr))).re - (E₀ ^ 116)⁻¹
    let x : Site (m + 1) := Fin.cons (n : ℤ) k
    ((Real.exp (∑ i, T.tLoc sr i * (x i : ℝ)) * twoPoint p 0 x : ℝ) : ℂ) =
      ((Real.exp (∑ i, (T.tLoc sr i - T.t₀ i) * (x i : ℝ)) *
          tilted T.t₀ ((tiltHeight T.t₀).direct p false) x : ℝ) : ℂ) +
        ((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ *
          ∫ θ' in Set.Icc (fun _ : Fin m => -Real.pi) (fun _ => Real.pi),
            (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ θ₀ in Set.Icc (-Real.pi) Real.pi,
                T.G (Fin.cons (a + θ₀ * Complex.I)
                    (T.β (ofRealVec sr) + Complex.I • ofRealVec θ')) /
                  (1 - T.F (Fin.cons (a + θ₀ * Complex.I)
                    (T.β (ofRealVec sr) + Complex.I • ofRealVec θ'))) *
                  Complex.exp (-((n : ℂ) * (a + θ₀ * Complex.I)))) *
            Complex.exp ((n : ℂ) * T.R (T.β (ofRealVec sr)) -
              (∑ j, (θ' j : ℂ) * (k j : ℂ)) * Complex.I) := by
  have hl := T.rate_pos
  open DiscreteConvolution in
  intro E₀ a x
  have hp1 : p < 1 := lt_one_of_invCorrLength_pos hl
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hβ_real := T.β_real sr (ofRealVec_mem_ball_iff.mpr hsr)
  let b₀ : Fin m → ℝ := fun j => (T.β (ofRealVec sr) j).re
  let u : Fin (m + 1) → ℝ := Fin.cons a b₀
  have hsub := T.subcritical_left sr hsr
  have hu_le : ∀ i, |u i| ≤ (2 * ((m + 1 : ℕ) : ℝ) * E₀)⁻¹ := fun i => (hsub.1 i).le
  have hF_lt : ∑' y : Site (m + 1),
      renewalStep p T.t₀ true y * Real.exp (∑ i, u i * (y i : ℝ)) < 1 := hsub.2
  have hx_eq : ∀ i : Fin (m + 1),
      (x i : ℝ) = (n : ℝ) * (Fin.cons (1 : ℝ) sr : Fin (m + 1) → ℝ) i := fun i => by
    refine Fin.cases ?_ ?_ i
    · simp [x]
    · intro j
      have hkj : (k j : ℝ) / (n : ℝ) = sr j := congr_fun hksr j
      simp only [x, Fin.cons_succ]
      rw [← hkj, mul_div_cancel₀ _ hn_pos.ne']
  have hheight_pos : 0 < tiltHeight T.t₀ x := by
    have hdot : ∑ i, T.t₀ i * (x i : ℝ) =
        (n : ℝ) * ∑ i, T.t₀ i * (Fin.cons (1 : ℝ) sr : Fin (m + 1) → ℝ) i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [hx_eq i]; ring
    exact div_pos (hdot ▸ mul_pos hn_pos (T.tiltHeight_pos sr hsr))
      (norm_pos_iff.2 (ne_zero_of_invCorrLength_le_mul_norm hl T.le_mul_norm_t₀))
  have hfin : law (m + 1) p {ω | (cluster ω (0 : Site (m + 1))).Infinite} = 0 :=
    (MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)).1
      (percProb_eq_zero_of_lt ((invCorrLength_pos_iff (Nat.succ_pos m)).1 hl).2)
  have hreach_x : tilted T.t₀ ((tiltHeight T.t₀).reach p false) x =
      Real.exp (∑ i, T.t₀ i * (x i : ℝ)) * twoPoint p 0 x := by
    rw [tilted, (tiltHeight T.t₀).reach_false_of_pos hheight_pos, clusterMass_mem_clusterSites hfin,
      ENNReal.toReal_ofReal (twoPoint_nonneg p 0 x)]
  let H : Site (m + 1) → ℝ :=
    renewalStep p T.t₀ false ⋆ᵣ₊ tilted T.t₀ ((tiltHeight T.t₀).reach p true)
  have hsplit_real : Real.exp (∑ i, T.tLoc sr i * (x i : ℝ)) * twoPoint p 0 x =
      Real.exp (∑ i, (T.tLoc sr i - T.t₀ i) * (x i : ℝ)) *
        tilted T.t₀ ((tiltHeight T.t₀).direct p false) x +
      Real.exp (∑ i, (T.tLoc sr i - T.t₀ i) * (x i : ℝ)) * H x := by
    have hdot : ∑ i, T.tLoc sr i * (x i : ℝ) =
        (∑ i, (T.tLoc sr i - T.t₀ i) * (x i : ℝ)) + ∑ i, T.t₀ i * (x i : ℝ) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [hdot, Real.exp_add, mul_assoc, ← hreach_x, tilted_reach_eq hp1 T.t₀ false x, mul_add]
  rw [hsplit_real, Complex.ofReal_add]
  congr 1
  obtain ⟨hH_sum, hH_lap⟩ := renewalConv_laplace_props hl T hu_le hF_lt
  let ay : Site (m + 1) → ℂ := fun y => ((Real.exp (∑ i, u i * (y i : ℝ)) * H y : ℝ) : ℂ)
  have hfour := Percolation.Renewal.setIntegral_cube_tsum_mul_exp hH_sum x
  have h2pi_ne : (((2 * Real.pi) ^ Fintype.card (Fin (m + 1)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos Real.two_pi_pos _).ne'
  have hax : ay x = (((2 * Real.pi) ^ (m + 1) : ℝ) : ℂ)⁻¹ *
      ∫ θ in Set.Icc (fun _ : Fin (m + 1) => -Real.pi) (fun _ => Real.pi),
        (∑' z, ay z * Complex.exp (Percolation.Renewal.phase θ z * Complex.I)) *
          Complex.exp (-(Percolation.Renewal.phase θ x * Complex.I)) := by
    have h := congrArg ((((2 * Real.pi) ^ Fintype.card (Fin (m + 1)) : ℝ) : ℂ)⁻¹ * ·) hfour
    rw [inv_mul_cancel_left₀ h2pi_ne] at h
    simpa only [Fintype.card_fin] using h.symm
  have hfactor : ((Real.exp (∑ i, (T.tLoc sr i - T.t₀ i) * (x i : ℝ)) * H x : ℝ) : ℂ) =
      Complex.exp ((n : ℂ) * T.R (T.β (ofRealVec sr)) - (n : ℂ) * (a : ℂ)) * ay x := by
    have hdot_u : ∑ i, (T.tLoc sr i - T.t₀ i) * (x i : ℝ) =
        ((n : ℝ) * (T.R (T.β (ofRealVec sr))).re - (n : ℝ) * a) + ∑ i, u i * (x i : ℝ) := by
      rw [T.htLoc_def, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Pi.add_apply, Fin.cons_zero, Fin.cons_succ, add_sub_cancel_left, x, u, b₀,
        Int.cast_natCast]
      ring
    have hR_eq : ((T.R (T.β (ofRealVec sr))).re : ℂ) = T.R (T.β (ofRealVec sr)) :=
      Complex.ext rfl (by simp [hβ_real.2.1])
    simp only [ay, hdot_u, Real.exp_add, mul_assoc, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_sub, Complex.ofReal_natCast, hR_eq]
  have hseries_eq : ∀ θ : Fin (m + 1) → ℝ,
      let ζ : Fin (m + 1) → ℂ := fun i => (u i : ℂ) + (θ i : ℂ) * Complex.I
      (∑' z, ay z * Complex.exp (Percolation.Renewal.phase θ z * Complex.I)) =
        T.G ζ / (1 - T.F ζ) := fun θ => by
    intro ζ
    rw [← (hH_lap θ).2, laplaceShift]
    refine tsum_congr fun z => ?_
    simp only [ay, Complex.ofReal_mul, Complex.ofReal_exp]
    rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    congr 2
    rw [Percolation.Renewal.phase, Complex.ofReal_sum, Complex.ofReal_sum, sum_mul,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
    ring
  have hζ_cons : ∀ (θ₀ : ℝ) (θ' : Fin m → ℝ),
      (fun i : Fin (m + 1) => (u i : ℂ) + ((Fin.cons θ₀ θ' : Fin (m + 1) → ℝ) i : ℂ) * Complex.I) =
        Fin.cons ((a : ℂ) + (θ₀ : ℂ) * Complex.I)
          (T.β (ofRealVec sr) + Complex.I • ofRealVec θ') := fun θ₀ θ' => by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [u]
    · intro j
      have hβj : ((b₀ j : ℝ) : ℂ) = T.β (ofRealVec sr) j :=
        Complex.ext rfl (by simp [hβ_real.1 j])
      simp only [u, b₀, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofRealVec, hβj]
      ring
  have hphase_eq : ∀ (θ₀ : ℝ) (θ' : Fin m → ℝ),
      Percolation.Renewal.phase (Fin.cons θ₀ θ') x * Complex.I =
        ((θ₀ : ℂ) * (n : ℂ) + ∑ j, (θ' j : ℂ) * (k j : ℂ)) * Complex.I := fun θ₀ θ' => by
    rw [Percolation.Renewal.phase, Fin.sum_univ_succ, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_intCast, Complex.ofReal_sum]
    simp only [x, Fin.cons_zero, Fin.cons_succ, Int.cast_natCast, Complex.ofReal_mul,
      Complex.ofReal_intCast]
  have hint : IntegrableOn (fun θ : Fin (m + 1) → ℝ =>
      (∑' z, ay z * Complex.exp (Percolation.Renewal.phase θ z * Complex.I)) *
        Complex.exp (-(Percolation.Renewal.phase θ x * Complex.I)))
      (Set.Icc (fun _ : Fin (m + 1) => -Real.pi) (fun _ => Real.pi)) := by
    have hcont_tsum : Continuous fun θ : Fin (m + 1) → ℝ =>
        ∑' z, ay z * Complex.exp (Percolation.Renewal.phase θ z * Complex.I) :=
      continuous_tsum (fun z => by fun_prop) hH_sum fun z θ => by
        rw [Percolation.Renewal.norm_mul_exp_phase]
    exact (hcont_tsum.mul (by fun_prop)).continuousOn.integrableOn_compact isCompact_Icc
  rw [hfactor, hax, setIntegral_cube_succ hint]
  have hpow : (((2 * Real.pi) ^ (m + 1) : ℝ) : ℂ)⁻¹ =
      ((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ * ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    push_cast
    rw [pow_succ, mul_inv]
  rw [hpow, mul_assoc ((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹, mul_left_comm (Complex.exp _)]
  congr 1
  rw [mul_left_comm (Complex.exp _), ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun θ' _ => ?_
  rw [mul_assoc ((2 * Real.pi : ℝ) : ℂ)⁻¹, mul_comm (∫ θ₀ in Set.Icc (-Real.pi) Real.pi, _)]
  congr 1
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun θ₀ _ => ?_
  rw [hseries_eq (Fin.cons θ₀ θ'), hζ_cons θ₀ θ', hphase_eq θ₀ θ']
  have hexp_eq :
      Complex.exp ((n : ℂ) * T.R (T.β (ofRealVec sr)) - (n : ℂ) * (a : ℂ)) *
        (T.G (Fin.cons ((a : ℂ) + (θ₀ : ℂ) * Complex.I)
            (T.β (ofRealVec sr) + Complex.I • ofRealVec θ')) /
          (1 - T.F (Fin.cons ((a : ℂ) + (θ₀ : ℂ) * Complex.I)
            (T.β (ofRealVec sr) + Complex.I • ofRealVec θ'))) *
          Complex.exp (-(((θ₀ : ℂ) * (n : ℂ) + ∑ j, (θ' j : ℂ) * (k j : ℂ)) * Complex.I))) =
      Complex.exp ((n : ℂ) * T.R (T.β (ofRealVec sr)) -
          (∑ j, (θ' j : ℂ) * (k j : ℂ)) * Complex.I) *
        (T.G (Fin.cons ((a : ℂ) + (θ₀ : ℂ) * Complex.I)
            (T.β (ofRealVec sr) + Complex.I • ofRealVec θ')) /
          (1 - T.F (Fin.cons ((a : ℂ) + (θ₀ : ℂ) * Complex.I)
            (T.β (ofRealVec sr) + Complex.I • ofRealVec θ'))) *
          Complex.exp (-((n : ℂ) * ((a : ℂ) + (θ₀ : ℂ) * Complex.I)))) := by
    rw [mul_left_comm (Complex.exp ((n : ℂ) * T.R _ - _)),
      mul_left_comm (Complex.exp ((n : ℂ) * T.R _ - (∑ j, _) * _))]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  exact hexp_eq

end Percolation.Expansion
