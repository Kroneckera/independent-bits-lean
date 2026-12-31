/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.FixedBias.Packed.Rigidity.Directions
public import Percolation.Undecidability.Lattice.FixedBias.Packed.Rigidity.Steps

/-!
# Rigidity of accepted stations

Combine the subsequence, coordinate and calibration results. A contradiction argument
then gives finite tolerances sufficient to force the exact station offsets.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Percolation.Lattice.Packed

variable {d : ℕ} {K : Site d → ℝ}

/-- Every sequence of accepted station tests with increasing precision has a subsequence
which, after a common signed permutation and translation, has axial directions, exact
zero offsets at the bases of the steps and bounded offsets along the other station axes. -/
theorem exists_rigid_subseq (hd : 2 ≤ d) (E : KernelExpansion d K)
    {r : ℕ} (hr : 2 ≤ r) (hrd : r ≤ d) (hcase : r = d ∨ r = 2) {C : ℕ} (hC : 1 ≤ C)
    {param : ℕ → PackedParam} {x : ℕ → ℕ → Site d}
    (hprec : Tendsto (fun n => ((param n).prec : ℝ)) atTop atTop)
    (hC_eq : ∀ n, (param n).crossScale = C)
    (hρ_pos : ∀ n, 0 < (param n).rhoDen)
    (hρ_lo : r < d → Tendsto (fun n => ((param n).rhoNumLo : ℝ) / (param n).rhoDen) atTop
      (𝓝 (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) /
        E.norm (Pi.single (axis₀ hd) 1))))
    (hρ_hi : r < d → Tendsto (fun n => ((param n).rhoNumHi : ℝ) / (param n).rhoDen) atTop
      (𝓝 (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) /
        E.norm (Pi.single (axis₀ hd) 1))))
    (hunit : Tendsto (fun n => ((param n).unitApprox : ℝ)) atTop (𝓝 (K (step (axis₀ hd)))))
    (hratio : Tendsto (fun n => ((param n).ratioApprox : ℝ)) atTop
      (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
          ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] /
        (2 * iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
          ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]))))
    (hdiag : Tendsto (fun n => ((param n).diagWApprox : ℝ)) atTop
      (𝓝 (Real.exp (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2))))
    (hacc : ∀ n, Accepts (group1Tests (param n) r ++ group2Tests (param n) r ++
      (if r < d then (group3Tests (param n) d r).take 2 else [])) (pairReadingK K (x n))) :
    ∃ (φ : ℕ → ℕ) (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ),
      StrictMono φ ∧
      let x' : ℕ → ℕ → Site d := fun n u => Lattice.signedPerm σ ε (x (φ n) u - x (φ n) 0)
      let t : ℕ → ℝ := fun n => -Real.log (K (x' n (yLabel 0))) / E.norm (Pi.single (axis₀ hd) 1)
      let c0 : ℝ := iteratedFDeriv ℝ 2 E.norm
        (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
        ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]
      (∀ n (i : Fin r), x' n (zLabel r i.val) - x' n (yLabel (basePerm r i.val)) =
        step (i.castLE hrd)) ∧
      (r = 3 → ∀ n, x' n (zStarLabel r) - x' n (yLabel 0) = step (axis₁ hd)) ∧
      Tendsto t atTop atTop ∧
      (∀ i : Fin r, Tendsto (fun n => (t n)⁻¹ • (fun j => (x' n (yLabel i.val) j : ℝ)))
        atTop (𝓝 (Pi.single (i.castLE hrd) 1))) ∧
      Tendsto (fun n => t n * (sForm r).eval (pairReadingK K (x' n))) atTop (𝓝 c0) ∧
      (∀ᶠ n in atTop, ∀ i : Fin r,
        x' n (yLabel (basePerm r i.val)) (i.castLE hrd) = 0) ∧
      (r = 3 → ∀ᶠ n in atTop, x' n (yLabel 0) (axis₁ hd) = 0) ∧
      (∀ᶠ n in atTop, ∀ i j : Fin r, j.val ≠ i.val → j.val ≠ basePerm r i.val →
        |(x' n (yLabel j.val) (i.castLE hrd) : ℝ)| ≤ 40 * E.scale * (C : ℝ) * c0 + 1) := by
  obtain ⟨φ, σ, ε, hφ_mono, hstep', hstepStar', ht_top, hy_lim⟩ :=
    exists_subseq_axial_directions hd E hr hrd hcase hC hprec hC_eq hρ_pos hρ_lo hρ_hi
      hunit hdiag hacc
  let x' : ℕ → ℕ → Site d := fun n u => Lattice.signedPerm σ ε (x (φ n) u - x (φ n) 0)
  have hacc' : ∀ n, Accepts (group1Tests (param (φ n)) r ++ group2Tests (param (φ n)) r)
      (pairReadingK K (x' n)) := fun n => by
    rw [pairReadingK_translate_signedPerm E σ ε (x (φ n))]; exact (hacc (φ n)).left
  have hz0 : ∀ n, x' n (zLabel r 0) - x' n (yLabel 1) = step (axis₀ hd) := fun n => by
    have hbp0 : basePerm r 0 = 1 := basePerm_zero r
    have h := hstep' n (axis₀ hr)
    rw [axis₀_val, hbp0] at h
    exact h
  have hJ : ∀ n, x' n (jLabel r) - x' n (yLabel 0) = step (axis₁ hd) := fun n => by
    unfold jLabel; split_ifs with h3
    · exact hstepStar' h3 n
    · have hbp1 : basePerm r 1 = 0 := by simp [basePerm, h3]
      have h := hstep' n (axis₁ hr)
      rw [axis₁_val, hbp1] at h
      exact h
  have hs_lim := tendsto_scaled_calibration hd E hr (x := x') ht_top
    (hy_lim (axis₀ hr)) (hy_lim (axis₁ hr)) hz0 hJ
  obtain ⟨hzero_all, hzero_star, hoff_all⟩ := eventually_station_offsets hd E hr hrd hC
    (x' := x') (fun n => by simp [x']) (hprec.comp hφ_mono.tendsto_atTop) (fun n => hC_eq (φ n))
    (hratio.comp hφ_mono.tendsto_atTop) hacc' hstep' hstepStar' ht_top hy_lim hs_lim
  exact ⟨φ, σ, ε, hφ_mono, hstep', hstepStar', ht_top, hy_lim, hs_lim, hzero_all, hzero_star,
    hoff_all⟩

/-- At fixed cross scale there are uniform tolerances and a precision threshold such that
accepted stations have exact coordinate steps after translation and signed permutation.
The base of each step has zero offset in its direction. Off-axis offsets along the other
station directions are uniformly bounded. Rank three also has an extra calibration step. -/
theorem exists_station_rigidity (hd : 2 ≤ d) (E : KernelExpansion d K)
    {r : ℕ} (hr : 2 ≤ r) (hrd : r ≤ d) (hcase : r = d ∨ r = 2) {C : ℕ} (hC : 1 ≤ C) :
    ∃ (δ0 : ℝ) (M0 Boff : ℝ), 0 < δ0 ∧ 1 ≤ M0 ∧ 1 ≤ Boff ∧
      ∀ (param : PackedParam), M0 ≤ param.prec → param.crossScale = C →
        0 < param.rhoDen →
        (r < d →
          let lam := E.norm (Pi.single (axis₀ hd) 1)
          let rho := E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / lam
          1 < (param.rhoNumLo : ℝ) / param.rhoDen ∧
          (param.rhoNumLo : ℝ) / param.rhoDen < rho ∧
          rho - δ0 < (param.rhoNumLo : ℝ) / param.rhoDen ∧
          rho < (param.rhoNumHi : ℝ) / param.rhoDen ∧
          (param.rhoNumHi : ℝ) / param.rhoDen < rho + δ0 ∧
          (param.rhoNumHi : ℝ) / param.rhoDen < 2) →
        |(param.unitApprox : ℝ) - K (step (axis₀ hd))| ≤ δ0 →
        |(param.ratioApprox : ℝ) -
          iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
            ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] /
          (2 * iteratedFDeriv ℝ 2 E.norm
            (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
            ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1])| ≤ δ0 →
        |(param.diagWApprox : ℝ) -
          Real.exp (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2)| ≤ δ0 →
        ∀ (x : ℕ → Site d),
          Accepts (group1Tests param r ++ group2Tests param r ++
            (if r < d then (group3Tests param d r).take 2 else [])) (pairReadingK K x) →
          ∃ (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ),
            let x' : ℕ → Site d := fun k => Lattice.signedPerm σ ε (x k - x 0)
            (∀ i : Fin r, x' (zLabel r i.val) - x' (yLabel (basePerm r i.val)) =
              step (i.castLE hrd)) ∧
            (∀ i : Fin r, x' (yLabel (basePerm r i.val)) (i.castLE hrd) = 0) ∧
            (r = 3 → x' (zStarLabel r) - x' (yLabel 0) = step (axis₁ hd) ∧
              x' (yLabel 0) (axis₁ hd) = 0) ∧
            (∀ i j : Fin r, j.val ≠ i.val → j.val ≠ basePerm r i.val →
              |(x' (yLabel j.val) (i.castLE hrd) : ℝ)| ≤ Boff) := by
  set c0 : ℝ := iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
    ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]
  have ⟨_, _, _, _, hc0_pos⟩ := calibration_bounds hd E
  set Boff : ℝ := 40 * E.scale * (C : ℝ) * c0 + 1
  have hBoff1 : 1 ≤ Boff := by
    have hsc := E.scale_pos
    have hCp : (0 : ℝ) < C := Nat.cast_pos.2 (by omega)
    have hpos : 0 < 40 * E.scale * (C : ℝ) * c0 := by positivity
    dsimp only [Boff]; linarith
  by_contra hno
  push Not at hno
  have hbad : ∀ n : ℕ, ∃ (param : PackedParam) (x : ℕ → Site d),
      ((n : ℝ) + 1 ≤ param.prec) ∧ param.crossScale = C ∧ 0 < param.rhoDen ∧
      (r < d →
        let lam := E.norm (Pi.single (axis₀ hd) 1)
        let rho := E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / lam
        1 < (param.rhoNumLo : ℝ) / param.rhoDen ∧
        (param.rhoNumLo : ℝ) / param.rhoDen < rho ∧
        rho - 1 / ((n : ℝ) + 1) < (param.rhoNumLo : ℝ) / param.rhoDen ∧
        rho < (param.rhoNumHi : ℝ) / param.rhoDen ∧
        (param.rhoNumHi : ℝ) / param.rhoDen < rho + 1 / ((n : ℝ) + 1) ∧
        (param.rhoNumHi : ℝ) / param.rhoDen < 2) ∧
      |(param.unitApprox : ℝ) - K (step (axis₀ hd))| ≤ 1 / ((n : ℝ) + 1) ∧
      |(param.ratioApprox : ℝ) -
        iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
          ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] / (2 * c0)| ≤ 1 / ((n : ℝ) + 1) ∧
      |(param.diagWApprox : ℝ) -
        Real.exp (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2)| ≤
        1 / ((n : ℝ) + 1) ∧
      Accepts (group1Tests param r ++ group2Tests param r ++
        (if r < d then (group3Tests param d r).take 2 else [])) (pairReadingK K x) ∧
      ¬∃ (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ),
        let x' : ℕ → Site d := fun k => Lattice.signedPerm σ ε (x k - x 0)
        (∀ i : Fin r, x' (zLabel r i.val) - x' (yLabel (basePerm r i.val)) =
          step (i.castLE hrd)) ∧
        (∀ i : Fin r, x' (yLabel (basePerm r i.val)) (i.castLE hrd) = 0) ∧
        (r = 3 → x' (zStarLabel r) - x' (yLabel 0) = step (axis₁ hd) ∧
          x' (yLabel 0) (axis₁ hd) = 0) ∧
        (∀ i j : Fin r, j.val ≠ i.val → j.val ≠ basePerm r i.val →
          |(x' (yLabel j.val) (i.castLE hrd) : ℝ)| ≤ Boff) := fun n => by
    obtain ⟨param, h1, h2, h3, h4, h5, h6, h7, x, h8, h9⟩ :=
      hno (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) Boff (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) hBoff1
    exact ⟨param, x, h1, h2, h3, h4, h5, h6, h7, h8, fun ⟨σ, ε, h⟩ => h9 σ ε h⟩
  choose param x hp_prec hp_C hp_ρ hp_br hp_u hp_r hp_d hp_acc hp_fail using hbad
  have hinv0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hclose : ∀ {f : ℕ → ℝ} {L : ℝ},
      (∀ n, |f n - L| ≤ 1 / ((n : ℝ) + 1)) → Tendsto f atTop (𝓝 L) := fun {f L} h => by
    rw [← tendsto_sub_nhds_zero_iff]
    exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact h n) hinv0
  have hprec : Tendsto (fun n => ((param n).prec : ℝ)) atTop atTop :=
    tendsto_atTop_mono hp_prec (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨φ, σ, ε, _, hstep', hstepStar', _, _, _, hzero_all, hzero_star, hoff_all⟩ :=
    exists_rigid_subseq hd E hr hrd hcase hC hprec hp_C hp_ρ
      (fun hlt => hclose fun n => by
        obtain ⟨_, h2, h3, _, _, _⟩ := hp_br n hlt
        exact abs_le.2
          ⟨by linarith, by linarith [one_div_nonneg.2 (by positivity : (0 : ℝ) ≤ n + 1)]⟩)
      (fun hlt => hclose fun n => by
        obtain ⟨_, _, _, h4, h5, _⟩ := hp_br n hlt
        exact abs_le.2
          ⟨by linarith [one_div_nonneg.2 (by positivity : (0 : ℝ) ≤ n + 1)], by linarith⟩)
      (hclose hp_u) (hclose hp_r) (hclose hp_d) hp_acc
  have hstar_ev : ∀ᶠ n in atTop, r = 3 →
      Lattice.signedPerm σ ε (x (φ n) (yLabel 0) - x (φ n) 0) (axis₁ hd) = 0 := by
    by_cases h3 : r = 3
    · filter_upwards [hzero_star h3] with n hn _; exact hn
    · exact Eventually.of_forall fun _ h => absurd h h3
  obtain ⟨n, hz, hs, ho⟩ := (hzero_all.and (hstar_ev.and hoff_all)).exists
  exact hp_fail (φ n) ⟨σ, ε, hstep' n, hz, fun h3 => ⟨hstepStar' h3 n, hs h3⟩, ho⟩

end Percolation.Lattice.Packed
