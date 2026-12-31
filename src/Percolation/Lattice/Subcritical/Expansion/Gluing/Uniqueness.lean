/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Gluing.Norm
public import Percolation.Lattice.Subcritical.Expansion.Interface

/-!
# Uniqueness of the local rate and the two logarithmic amplitudes

Outline: `GUIDE.md` §12.14a. Dilating integer rays identifies the rate and both amplitudes.
Continuity extends these identities from rational slopes to the whole overlap.
-/

@[expose] public section

open Finset Filter Metric Set Topology

namespace Percolation.Expansion

open Percolation.Lattice

variable {m : ℕ} {p : unitInterval}

/-- Two continuous functions on an open subset of `ℝ^m` that agree on all rational points
`k / n` (`n ≥ 1`, `k : Fin m → ℤ`) in that set are equal everywhere on it. -/
theorem eq_of_continuousOn_of_rat {m : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    {f g : (Fin m → ℝ) → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hrat : ∀ (n : ℕ), 1 ≤ n → ∀ k : Fin m → ℤ,
      (fun j => (k j : ℝ) / n) ∈ U →
        f (fun j => (k j : ℝ) / n) = g (fun j => (k j : ℝ) / n))
    {s' : Fin m → ℝ} (hs' : s' ∈ U) : f s' = g s' := by
  let u : ℕ → Fin m → ℝ := fun n j => (⌊n * s' j⌋ : ℝ) / n
  have hu_tendsto : Tendsto u atTop (𝓝 s') := by
    simpa only [u, div_eq_inv_mul] using tendsto_inv_mul_floor s'
  have hmem : ∀ᶠ n in atTop, u n ∈ U := hu_tendsto.eventually (hU.mem_nhds hs')
  have heq : ∀ᶠ n in atTop, f (u n) = g (u n) := by
    filter_upwards [hmem, eventually_ge_atTop 1] with n hu hn
    exact hrat n hn (fun j => ⌊n * s' j⌋) hu
  have hfc : Tendsto (fun l => f (u l)) atTop (𝓝 (f s')) :=
    (hf.continuousAt (hU.mem_nhds hs')).tendsto.comp hu_tendsto
  have hgc : Tendsto (fun l => g (u l)) atTop (𝓝 (g s')) :=
    (hg.continuousAt (hU.mem_nhds hs')).tendsto.comp hu_tendsto
  exact tendsto_nhds_unique hfc (hgc.congr' (heq.mono fun _ h => h.symm))

/-- Dilating the denominator along an integer ray tends to infinity. -/
theorem tendsto_cast_mul_nat {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun N : ℕ => ((N * n : ℕ) : ℝ)) atTop atTop := by
  simp only [Nat.cast_mul]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const (by exact_mod_cast hn)

/-- Scaling a rational representative by a positive integer preserves its slope. -/
theorem nsmul_div_cast_mul {n N : ℕ} (hN : 0 < (N : ℝ)) (k : Site m) :
    (fun j => (((N • k) j : ℤ) : ℝ) / ((N * n : ℕ) : ℝ)) = fun j => (k j : ℝ) / n := by
  ext j
  simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  exact mul_div_mul_left _ _ hN.ne'

/-- Two estimates for the same value bound the difference of their first two terms. -/
theorem abs_coefficients_sub_le {z a b a' b' r s n : ℝ}
    (h : |z - a - b / n| ≤ r / n ^ 2) (h' : |z - a' - b' / n| ≤ s / n ^ 2) :
    |(a - a') + (b - b') / n| ≤ (r + s) / n ^ 2 := by
  rw [show (a - a') + (b - b') / n = (z - a' - b' / n) - (z - a - b / n) by ring,
    add_div, add_comm (r / _)]
  exact (abs_sub _ _).trans (add_le_add h' h)

/-- The map `u ↦ Fin.cons 1 u` is continuous from `ℝ^m` to `ℝ^(m+1)`. -/
private theorem continuous_finCons_one {m : ℕ} :
    Continuous (fun u : Fin m → ℝ => (Fin.cons (1 : ℝ) u : Fin (m + 1) → ℝ)) :=
  continuous_pi fun i => Fin.cases continuous_const (fun j => continuous_apply j) i

/-- If `|a + b / (N * n)| ≤ c / (N * n) ^ 2` eventually as `N → ∞` (`n ≥ 1`), then `a = 0` and
`b = 0`. -/
theorem eq_of_eventually_div_sq {a b c : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ᶠ N : ℕ in atTop,
      |a + b / ((N * n : ℕ) : ℝ)| ≤ c / ((N * n : ℕ) : ℝ) ^ 2) :
    a = 0 ∧ b = 0 := by
  have hmul := tendsto_cast_mul_nat hn
  have hinv : Tendsto (fun N : ℕ => ((N * n : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hmul
  have hb0 : Tendsto (fun N : ℕ => b / ((N * n : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul b
  have hc0 : Tendsto (fun N : ℕ => c / ((N * n : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun N : ℕ => (((N * n : ℕ) : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa only [inv_pow, zero_pow two_ne_zero] using hinv.pow 2
    simpa only [div_eq_mul_inv, mul_zero] using hsq.const_mul c
  have ha0 : a = 0 := by
    have hlhs : Tendsto (fun N : ℕ => |a + b / ((N * n : ℕ) : ℝ)|) atTop (𝓝 |a|) := by
      simpa only [add_zero] using (tendsto_const_nhds.add hb0).abs
    have hle : |a| ≤ 0 := le_of_tendsto_of_tendsto hlhs hc0 h
    exact abs_nonpos_iff.1 hle
  refine ⟨ha0, ?_⟩
  have hb_ev : ∀ᶠ N : ℕ in atTop, |b| ≤ c / ((N * n : ℕ) : ℝ) := by
    filter_upwards [h, Filter.eventually_ge_atTop 1] with N hN hN1
    have hNn : (0 : ℝ) < ((N * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hN1 hn
    rw [ha0, zero_add, abs_div, abs_of_pos hNn] at hN
    have hmul' := mul_le_mul_of_nonneg_right hN hNn.le
    rw [div_mul_cancel₀ _ hNn.ne'] at hmul'
    refine hmul'.trans_eq ?_
    field_simp [hNn.ne']
  have hc1 : Tendsto (fun N : ℕ => c / ((N * n : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul c
  exact abs_nonpos_iff.1 (le_of_tendsto_of_tendsto tendsto_const_nhds hc1 hb_ev)

/-- For a rational slope `s' = k / n` (`n ≥ 1`), the site `Fin.cons (N * n) (N • k)` equals
`N • Fin.cons n k`, and its slope is `s'`. -/
private theorem finCons_mul_nsmul {m : ℕ} {n N : ℕ} (k : Fin m → ℤ) :
    (Fin.cons ((N * n : ℕ) : ℤ) (N • k) : Site (m + 1)) = N • Fin.cons (n : ℤ) k := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Nat.cast_mul]
  · simp

/-- Scaling identity for the inner product of `t` with `Fin.cons (N * n) (N • k)`. -/
private theorem sum_mul_finCons_rat {m : ℕ} {n N : ℕ} (hn : 1 ≤ n) (t : Fin (m + 1) → ℝ)
    (k : Fin m → ℤ) :
    ∑ i : Fin (m + 1), t i * (((Fin.cons ((N * n : ℕ) : ℤ) (N • k) : Site (m + 1)) i : ℤ) : ℝ) =
      ((N * n : ℕ) : ℝ) * ∑ i : Fin (m + 1),
        t i * (Fin.cons (1 : ℝ) (fun j => (k j : ℝ) / n) : Fin (m + 1) → ℝ) i := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [mul_comm]
  · rw [Fin.cons_succ, Fin.cons_succ, Pi.smul_apply, nsmul_eq_mul]
    push_cast
    field_simp [hn0]

/-- The map `u ↦ Fin.cons 1 u` is real analytic. -/
private theorem contDiff_finCons_one {m : ℕ} :
    ContDiff ℝ ⊤ (fun u : Fin m → ℝ => (Fin.cons (1 : ℝ) u : Fin (m + 1) → ℝ)) :=
  contDiff_pi.2 fun i => Fin.cases contDiff_const
    (fun j => by simpa only [Fin.cons_succ] using contDiff_apply ℝ (fun _ : Fin m => ℝ) j) i

/-- On any local patch, the local rate function `u ↦ tLoc u · (1, u)` is real analytic. -/
theorem LocalPatch.rate_contDiffOn {m : ℕ} {p : unitInterval} {s₀ : Fin m → ℝ}
    (P : LocalPatch m p s₀) :
    ContDiffOn ℝ ⊤ (fun u : Fin m → ℝ =>
      ∑ i : Fin (m + 1), P.tLoc u i * (Fin.cons (1 : ℝ) u : Fin (m + 1) → ℝ) i) (ball s₀ P.r) := by
  refine ContDiffOn.sum fun i _ => ?_
  have h1 : ContDiffOn ℝ ⊤ (fun u => P.tLoc u i) (ball s₀ P.r) :=
    (contDiff_apply ℝ (fun _ : Fin (m + 1) => ℝ) i).comp_contDiffOn P.tLoc_smooth
  have h2 : ContDiffOn ℝ ⊤ (fun u : Fin m → ℝ => (Fin.cons (1 : ℝ) u : Fin (m + 1) → ℝ) i)
      (ball s₀ P.r) :=
    ((contDiff_apply ℝ (fun _ : Fin (m + 1) => ℝ) i).comp contDiff_finCons_one).contDiffOn
  exact h1.mul h2

/-- On any local patch, `s' ↦ tLoc s' · (1, s')` coincides with `s' ↦ decayNorm p (1, s')`. -/
theorem LocalPatch.rate_eq_decayNorm {s₀ : Fin m → ℝ}
    (P : LocalPatch m p s₀) {s' : Fin m → ℝ} (hs' : s' ∈ ball s₀ P.r) :
    ∑ i : Fin (m + 1), P.tLoc s' i * (Fin.cons (1 : ℝ) s' : Fin (m + 1) → ℝ) i =
      decayNorm p (Fin.cons 1 s') := by
  let f : (Fin m → ℝ) → ℝ := fun u =>
    ∑ i : Fin (m + 1), P.tLoc u i * (Fin.cons (1 : ℝ) u : Fin (m + 1) → ℝ) i
  let g : (Fin m → ℝ) → ℝ := fun u => decayNorm p (Fin.cons 1 u)
  have hf : ContinuousOn f (ball s₀ P.r) := P.rate_contDiffOn.continuousOn
  have hg : ContinuousOn g (ball s₀ P.r) :=
    ((continuous_decayNorm p).comp continuous_finCons_one).continuousOn
  refine eq_of_continuousOn_of_rat isOpen_ball hf hg (fun n hn k hkn => ?_) hs'
  set q : Fin m → ℝ := fun j => (k j : ℝ) / n
  set x : Site (m + 1) := Fin.cons (n : ℤ) k
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hdecay_eq : decayRate p x / n = decayNorm p (Fin.cons 1 q) := by
    have hx : (fun i => (x i : ℝ)) = (n : ℝ) • (Fin.cons (1 : ℝ) q : Fin (m + 1) → ℝ) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [x]
      · simp only [x, q, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
        field_simp [hn0.ne']
    rw [← decayNorm_intCast p x, hx, map_smul_eq_mul, Real.norm_of_nonneg hn0.le,
      mul_div_cancel_left₀ _ hn0.ne']
  have hmul := tendsto_cast_mul_nat hn
  have hinv : Tendsto (fun N : ℕ => ((N * n : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hmul
  have hterm1 : Tendsto (fun N : ℕ => Real.log (twoPoint p 0 (N • x)) / ((N * n : ℕ) : ℝ))
      atTop (𝓝 (-decayNorm p (Fin.cons 1 q))) := by
    have h1 := ((tendsto_decayRate p x).div_const (n : ℝ)).neg
    rw [hdecay_eq] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N _
    simp only [Nat.cast_mul]
    ring
  have hterm2 : Tendsto (fun N : ℕ =>
      ((m : ℝ) / 2) * (Real.log ((N * n : ℕ) : ℝ) / ((N * n : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hmul).const_mul ((m : ℝ) / 2)
  have hterm3 : Tendsto (fun N : ℕ => P.b₀Loc q / ((N * n : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul (P.b₀Loc q)
  have hterm4 : Tendsto (fun N : ℕ => P.b₁Loc q / ((N * n : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun N : ℕ => (((N * n : ℕ) : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa only [inv_pow, zero_pow two_ne_zero] using hinv.pow 2
    simpa only [div_eq_mul_inv, mul_zero] using hsq.const_mul (P.b₁Loc q)
  have hbound : Tendsto (fun N : ℕ => patchScale m p / ((N * n : ℕ) : ℝ) ^ 3) atTop (𝓝 0) := by
    have hcu : Tendsto (fun N : ℕ => (((N * n : ℕ) : ℝ) ^ 3)⁻¹) atTop (𝓝 0) := by
      simpa only [inv_pow, zero_pow (by norm_num : 3 ≠ 0)] using hinv.pow 3
    simpa only [div_eq_mul_inv, mul_zero] using hcu.const_mul (patchScale m p)
  have hdiff_lim : Tendsto (fun N : ℕ =>
      |Real.log (twoPoint p 0 (N • x)) / ((N * n : ℕ) : ℝ) + f q +
        ((m : ℝ) / 2) * (Real.log ((N * n : ℕ) : ℝ) / ((N * n : ℕ) : ℝ)) -
        P.b₀Loc q / ((N * n : ℕ) : ℝ) - P.b₁Loc q / ((N * n : ℕ) : ℝ) ^ 2|)
      atTop (𝓝 |-decayNorm p (Fin.cons 1 q) + f q|) := by
    simpa only [add_zero, sub_zero] using (((hterm1.add tendsto_const_nhds).add hterm2).sub
      hterm3 |>.sub hterm4).abs
  have hev : ∀ᶠ N : ℕ in atTop,
      |Real.log (twoPoint p 0 (N • x)) / ((N * n : ℕ) : ℝ) + f q +
        ((m : ℝ) / 2) * (Real.log ((N * n : ℕ) : ℝ) / ((N * n : ℕ) : ℝ)) -
        P.b₀Loc q / ((N * n : ℕ) : ℝ) - P.b₁Loc q / ((N * n : ℕ) : ℝ) ^ 2| ≤
        patchScale m p / ((N * n : ℕ) : ℝ) ^ 3 := by
    filter_upwards [(tendsto_cast_mul_nat hn).eventually
      (eventually_ge_atTop (patchScale m p)), eventually_ge_atTop 1] with N hNscale hN1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have hslope := nsmul_div_cast_mul (n := n) hN0 k
    have hNn : (0 : ℝ) < ((N * n : ℕ) : ℝ) := (patchScale_pos m p).trans_le hNscale
    have hexp := P.log_expansion (N * n) hNscale (N • k) (by rwa [hslope])
    rw [hslope, sum_mul_finCons_rat hn, finCons_mul_nsmul] at hexp
    have hdiv := div_le_div_of_nonneg_right hexp hNn.le
    have hdiv_lhs :
        |Real.log (twoPoint p 0 (N • x)) / ((N * n : ℕ) : ℝ) + f q +
          ((m : ℝ) / 2) * (Real.log ((N * n : ℕ) : ℝ) / ((N * n : ℕ) : ℝ)) -
          P.b₀Loc q / ((N * n : ℕ) : ℝ) - P.b₁Loc q / ((N * n : ℕ) : ℝ) ^ 2| =
        |Real.log (twoPoint p 0 (N • x)) + ((N * n : ℕ) : ℝ) * f q +
          ((m : ℝ) / 2) * Real.log ((N * n : ℕ) : ℝ) -
          P.b₀Loc q - P.b₁Loc q / ((N * n : ℕ) : ℝ)| / ((N * n : ℕ) : ℝ) := by
      rw [← abs_of_pos hNn, ← abs_div, abs_of_pos hNn]
      congr 1
      field_simp [hNn.ne']
    have hdiv_rhs :
        patchScale m p / ((N * n : ℕ) : ℝ) ^ 2 / ((N * n : ℕ) : ℝ) =
        patchScale m p / ((N * n : ℕ) : ℝ) ^ 3 := by
      field_simp [hNn.ne']
    exact hdiv_lhs.le.trans (hdiv.trans hdiv_rhs.le)
  have hle : |-decayNorm p (Fin.cons 1 q) + f q| ≤ 0 :=
    le_of_tendsto_of_tendsto hdiff_lim hbound hev
  linarith [abs_nonpos_iff.1 hle]

/-- On the overlap of two local patches, `b₀Loc` and `b₁Loc` agree identically. -/
theorem LocalPatch.b₀_b₁_eq_of_mem_inter {s₁ s₂ : Fin m → ℝ}
    (P₁ : LocalPatch m p s₁) (P₂ : LocalPatch m p s₂) {s' : Fin m → ℝ}
    (hs₁ : s' ∈ ball s₁ P₁.r) (hs₂ : s' ∈ ball s₂ P₂.r) :
    P₁.b₀Loc s' = P₂.b₀Loc s' ∧ P₁.b₁Loc s' = P₂.b₁Loc s' := by
  let U : Set (Fin m → ℝ) := ball s₁ P₁.r ∩ ball s₂ P₂.r
  have hU : IsOpen U := isOpen_ball.inter isOpen_ball
  have hrat : ∀ (n : ℕ), 1 ≤ n → ∀ k : Fin m → ℤ,
      (fun j => (k j : ℝ) / n) ∈ U →
        P₁.b₀Loc (fun j => (k j : ℝ) / n) = P₂.b₀Loc (fun j => (k j : ℝ) / n) ∧
        P₁.b₁Loc (fun j => (k j : ℝ) / n) = P₂.b₁Loc (fun j => (k j : ℝ) / n) := by
    intro n hn k hkn
    set q : Fin m → ℝ := fun j => (k j : ℝ) / n
    have hrate1 : ∑ i : Fin (m + 1), P₁.tLoc q i * (Fin.cons (1 : ℝ) q : Fin (m + 1) → ℝ) i =
        decayNorm p (Fin.cons 1 q) := P₁.rate_eq_decayNorm hkn.1
    have hrate2 : ∑ i : Fin (m + 1), P₂.tLoc q i * (Fin.cons (1 : ℝ) q : Fin (m + 1) → ℝ) i =
        decayNorm p (Fin.cons 1 q) := P₂.rate_eq_decayNorm hkn.2
    have hev : ∀ᶠ N : ℕ in atTop,
        |(P₁.b₀Loc q - P₂.b₀Loc q) + (P₁.b₁Loc q - P₂.b₁Loc q) / ((N * n : ℕ) : ℝ)| ≤
          (2 * patchScale m p) / ((N * n : ℕ) : ℝ) ^ 2 := by
      filter_upwards [(tendsto_cast_mul_nat hn).eventually
        (eventually_ge_atTop (patchScale m p)), eventually_ge_atTop 1] with N hNscale hN1
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
      have hslope := nsmul_div_cast_mul (n := n) hN0 k
      have h1 := P₁.log_expansion (N * n) hNscale (N • k) (by rw [hslope]; exact hkn.1)
      have h2 := P₂.log_expansion (N * n) hNscale (N • k) (by rw [hslope]; exact hkn.2)
      rw [hslope, sum_mul_finCons_rat hn, hrate1] at h1
      rw [hslope, sum_mul_finCons_rat hn, hrate2] at h2
      rw [two_mul]
      exact abs_coefficients_sub_le h1 h2
    obtain ⟨h0, h1⟩ := eq_of_eventually_div_sq hn hev
    exact ⟨sub_eq_zero.1 h0, sub_eq_zero.1 h1⟩
  refine ⟨eq_of_continuousOn_of_rat hU (P₁.b₀Loc_smooth.continuousOn.mono inter_subset_left)
      (P₂.b₀Loc_smooth.continuousOn.mono inter_subset_right)
      (fun n hn k hkn => (hrat n hn k hkn).1) ⟨hs₁, hs₂⟩,
    eq_of_continuousOn_of_rat hU (P₁.b₁Loc_smooth.continuousOn.mono inter_subset_left)
      (P₂.b₁Loc_smooth.continuousOn.mono inter_subset_right)
      (fun n hn k hkn => (hrat n hn k hkn).2) ⟨hs₁, hs₂⟩⟩

end Percolation.Expansion
