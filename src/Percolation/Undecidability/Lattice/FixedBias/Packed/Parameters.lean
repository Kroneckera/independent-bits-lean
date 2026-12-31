/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.FixedBias.Packed.Witness.Main

/-!
# Rational certificates of increasing precision

Choose the box size and the sign and cross-response constants. Approximate the remaining
real data by rational numbers while preserving completeness for every input polynomial.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open Filter Finset PosetLaws
open scoped Topology

namespace Percolation.Lattice.Packed

variable {d : ℕ} {K : Site d → ℝ}

/-- Off-diagonal Hessian slack bound for `exists_packedParam_seq`. -/
private lemma packed_off_slack (E : KernelExpansion d K) {r C : ℕ} (hr : 2 ≤ r) (hrd : r ≤ d)
    {c0 : ℝ} (hc0 : 0 < c0) (hC_gt : E.scale * (32 * (r : ℝ) * r + 32) / (2 * c0) < (C : ℝ)) :
    ∀ i j : Fin r, j.val ≠ i.val → j.val ≠ basePerm r i.val →
      |iteratedFDeriv ℝ 2 E.norm
          (Pi.single ⟨basePerm r i.val, (basePerm_lt hr i.isLt).trans_le hrd⟩ 1 -
            Pi.single (j.castLE hrd) 1)
          ![Pi.single (i.castLE hrd) 1, Pi.single (i.castLE hrd) 1]| /
        (2 * (C : ℝ) * c0) < 1 / (32 * r * r + 32) := by
  intro i j _ hjb
  have hC_pos : (0 : ℝ) < C :=
    lt_of_le_of_lt (by have := E.scale_pos; positivity) hC_gt
  set a : Fin d := ⟨basePerm r i.val, (basePerm_lt hr i.isLt).trans_le hrd⟩
  set b' : Fin d := (j.castLE hrd)
  set k' : Fin d := (i.castLE hrd)
  have hab : a ≠ b' := fun h => hjb (congrArg Fin.val h).symm
  have hH_le : |iteratedFDeriv ℝ 2 E.norm (Pi.single a 1 - Pi.single b' 1)
      ![Pi.single k' 1, Pi.single k' 1]| ≤ E.scale := by
    simpa only [Real.norm_eq_abs, norm_sub_axes hab, div_one, Pi.norm_single, norm_one, mul_one]
      using norm_iteratedFDeriv_two_apply_le (E.norm_hessian_le (single_sub_single_ne_zero hab))
        (Pi.single k' 1) (Pi.single k' 1)
  have hmul : E.scale * (32 * (r : ℝ) * r + 32) < 2 * (C : ℝ) * c0 := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * c0)).1 hC_gt; linarith only [this]
  refine (div_le_div_of_nonneg_right hH_le (by positivity)).trans_lt ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hmul]

/-- Rational approximation existence at precision `m + 1` for `exists_packedParam_seq`. -/
private lemma exists_packedParam_approx (hd : 2 ≤ d) (K : Site d → ℝ) (r C l L m : ℕ)
    {lam rho kap c0 : ℝ} (hrho_gt : 1 < rho) (hrho_lt : rho < 2) :
    ∃ p : PackedParam,
      p.prec = m + 1 ∧ p.crossScale = C ∧ p.signExp = l ∧ p.boxL = L ∧ 0 < p.rhoDen ∧
      1 < (p.rhoNumLo : ℝ) / p.rhoDen ∧ (p.rhoNumLo : ℝ) / p.rhoDen < rho ∧
      rho - 1 / ((m : ℝ) + 1) < (p.rhoNumLo : ℝ) / p.rhoDen ∧
      rho < (p.rhoNumHi : ℝ) / p.rhoDen ∧ (p.rhoNumHi : ℝ) / p.rhoDen < 2 ∧
      (p.rhoNumHi : ℝ) / p.rhoDen < rho + 1 / ((m : ℝ) + 1) ∧
      |(p.unitApprox : ℝ) - K (step (axis₀ hd))| < 1 / (2 * ((m : ℝ) + 1) * (32 * r + 32)) ∧
      |(p.ratioApprox : ℝ) - kap / (2 * c0)| < 1 / (2 * ((m : ℝ) + 1) * (32 * r + 32)) ∧
      |(p.diagWApprox : ℝ) - Real.exp (rho * lam / 2)| <
        1 / (2 * ((m : ℝ) + 1) * (32 * r + 32)) ∧
      |(p.boxApprox : ℝ) - K (L • step (axis₀ hd) + L • step (axis₁ hd))| <
        1 / (2 * ((m : ℝ) + 1) * (32 * r + 32)) := by
  set δ : ℝ := 1 / (2 * ((m : ℝ) + 1) * (32 * r + 32))
  have hδ : 0 < δ := by positivity
  have hinv_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := one_div_pos.2 (by positivity)
  obtain ⟨qLo, hqLo1, hqLo2⟩ := exists_rat_btwn
    (max_lt hrho_gt (by linarith only [hinv_pos] : rho - 1 / ((m : ℝ) + 1) < rho))
  obtain ⟨qHi, hqHi1, hqHi2⟩ := exists_rat_btwn
    (lt_min hrho_lt (by linarith only [hinv_pos] : rho < rho + 1 / ((m : ℝ) + 1)))
  have hqLo_pos : (0 : ℚ) < qLo :=
    Rat.cast_pos (K := ℝ).1 ((lt_of_le_of_lt (le_max_left _ _) hqLo1).trans' zero_lt_one)
  have hqHi_pos : (0 : ℚ) < qHi :=
    Rat.cast_pos (K := ℝ).1 (hqHi1.trans' (zero_lt_one.trans hrho_gt))
  obtain ⟨uA, huA1, huA2⟩ := exists_rat_btwn
    (show K (step (axis₀ hd)) - δ < K (step (axis₀ hd)) + δ by linarith only [hδ])
  obtain ⟨rA, hrA1, hrA2⟩ := exists_rat_btwn
    (show kap / (2 * c0) - δ < kap / (2 * c0) + δ by linarith only [hδ])
  obtain ⟨dA, hdA1, hdA2⟩ := exists_rat_btwn
    (show Real.exp (rho * lam / 2) - δ < Real.exp (rho * lam / 2) + δ by linarith only [hδ])
  obtain ⟨bA, hbA1, hbA2⟩ := exists_rat_btwn
    (show K (L • step (axis₀ hd) + L • step (axis₁ hd)) - δ <
      K (L • step (axis₀ hd) + L • step (axis₁ hd)) + δ by linarith only [hδ])
  let p : PackedParam :=
    ⟨m + 1, C, l, L, qLo.num.toNat * qHi.den, qHi.num.toNat * qLo.den, qLo.den * qHi.den,
      uA, rA, dA, bA⟩
  have hlo_eq : (p.rhoNumLo : ℝ) / p.rhoDen = (qLo : ℝ) := by
    have hnum : (qLo.num.toNat : ℝ) = (qLo.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.2 hqLo_pos).le
    have hden1 : (qLo.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 qLo.den_pos.ne'
    have hden2 : (qHi.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 qHi.den_pos.ne'
    simp only [p, Nat.cast_mul, hnum, Rat.cast_def]
    field_simp [hden1, hden2]
  have hhi_eq : (p.rhoNumHi : ℝ) / p.rhoDen = (qHi : ℝ) := by
    have hnum : (qHi.num.toNat : ℝ) = (qHi.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.2 hqHi_pos).le
    have hden1 : (qLo.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 qLo.den_pos.ne'
    have hden2 : (qHi.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 qHi.den_pos.ne'
    simp only [p, Nat.cast_mul, hnum, Rat.cast_def]
    field_simp [hden1, hden2]
  refine ⟨p, rfl, rfl, rfl, rfl, mul_pos qLo.den_pos qHi.den_pos,
    by rw [hlo_eq]; exact (le_max_left _ _).trans_lt hqLo1,
    by rw [hlo_eq]; exact hqLo2,
    by rw [hlo_eq]; exact (le_max_right _ _).trans_lt hqLo1,
    by rw [hhi_eq]; exact hqHi1,
    by rw [hhi_eq]; exact hqHi2.trans_le (min_le_left _ _),
    by rw [hhi_eq]; exact hqHi2.trans_le (min_le_right _ _),
    abs_lt.2 ⟨by linarith only [huA1], by linarith only [huA2]⟩,
    abs_lt.2 ⟨by linarith only [hrA1], by linarith only [hrA2]⟩,
    abs_lt.2 ⟨by linarith only [hdA1], by linarith only [hdA2]⟩,
    abs_lt.2 ⟨by linarith only [hbA1], by linarith only [hbA2]⟩⟩

/-- Build a sequence `param : ℕ → PackedParam` with fixed `C, l, L` and `prec = m + 1`
that satisfies witness completeness for every `m` and converges to the exact kernel constants. -/
theorem exists_packedParam_seq (hd : 2 ≤ d) (E : KernelExpansion d K)
    {r b g : ℕ} (hr : 2 ≤ r) (hrd : r ≤ d) (hcase : r = d ∨ r = 2) (hb : 1 ≤ b) :
    ∃ (C l L : ℕ) (param : ℕ → PackedParam),
      1 ≤ C ∧ 1 ≤ l ∧ 1 ≤ L ∧
      640 * E.scale ^ 3 * (d + 20 * E.scale) ≤ (L : ℝ) ∧
      (∀ m, (param m).prec = m + 1 ∧ (param m).crossScale = C ∧ (param m).signExp = l ∧
        (param m).boxL = L ∧ 0 < (param m).rhoDen) ∧
      (r < d → Tendsto (fun m => ((param m).rhoNumLo : ℝ) / (param m).rhoDen) atTop
        (𝓝 (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) /
          E.norm (Pi.single (axis₀ hd) 1)))) ∧
      (r < d → Tendsto (fun m => ((param m).rhoNumHi : ℝ) / (param m).rhoDen) atTop
        (𝓝 (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) /
          E.norm (Pi.single (axis₀ hd) 1)))) ∧
      Tendsto (fun m => ((param m).unitApprox : ℝ)) atTop (𝓝 (K (step (axis₀ hd)))) ∧
      Tendsto (fun m => ((param m).ratioApprox : ℝ)) atTop
        (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
            ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] /
          (2 * iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
            ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]))) ∧
      Tendsto (fun m => ((param m).diagWApprox : ℝ)) atTop
        (𝓝 (Real.exp (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2))) ∧
      (r < d → Tendsto (fun m => ((param m).boxApprox : ℝ)) atTop
        (𝓝 (K (L • step (axis₀ hd) + L • step (axis₁ hd))))) ∧
      (∀ m (P : PolyList ℕ), P.UsesOnly {i | i < b} → P.degree ≤ g → P.HasPosRoot →
        ∃ x : ℕ → Site d, Accepts (packedTests (param m) d r b g P) (pairReadingK K x)) := by
  obtain ⟨hlam, hrho_gt, hrho_lt, _, hc0⟩ := calibration_bounds hd E
  obtain ⟨L0, hL0⟩ := exists_nat_gt (max 1 (640 * E.scale ^ 3 * (d + 20 * E.scale)))
  have hL0_ge1 : 1 ≤ L0 := by exact_mod_cast ((le_max_left _ _).trans hL0.le)
  have hmono := (le_max_right _ _).trans hL0.le
  let e0 : Fin d → ℝ := Pi.single (axis₀ hd) 1
  let e1 : Fin d → ℝ := Pi.single (axis₁ hd) 1
  let lam : ℝ := E.norm e0
  let rho : ℝ := E.norm (e0 - e1) / lam
  let kap : ℝ := iteratedFDeriv ℝ 2 E.norm e1 ![e0, e0]
  let c0 : ℝ := iteratedFDeriv ℝ 2 E.norm (e0 - e1) ![e0, e1]
  set C : ℕ := Nat.ceil (E.scale * (32 * (r : ℝ) * r + 32) / (2 * c0)) + 1
  set l : ℕ := Nat.ceil (20 * Real.sqrt b / lam) + 1
  set L : ℕ := L0
  have hC1 : 1 ≤ C := Nat.le_add_left 1 _
  have hl1 : 1 ≤ l := Nat.le_add_left 1 _
  have hsign_slack : 2 * Real.exp (-(l : ℝ) * lam) < 1 / (10 * Real.sqrt b) := by
    have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
    have hl_gt : 20 * Real.sqrt b / lam < (l : ℝ) := by
      have hceil := Nat.le_ceil (20 * Real.sqrt b / lam)
      have heq : (l : ℝ) = (Nat.ceil (20 * Real.sqrt b / lam) : ℝ) + 1 := by simp [l]
      linarith only [hceil, heq]
    have hmul : 20 * Real.sqrt b < (l : ℝ) * lam := (div_lt_iff₀ hlam).1 hl_gt
    have hexp : 20 * Real.sqrt b < Real.exp ((l : ℝ) * lam) := by
      linarith only [hmul, Real.add_one_le_exp ((l : ℝ) * lam)]
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith only [hexp]
  have hC_gt : E.scale * (32 * (r : ℝ) * r + 32) / (2 * c0) < (C : ℝ) := by
    have hceil := Nat.le_ceil (E.scale * (32 * (r : ℝ) * r + 32) / (2 * c0))
    have heq : (C : ℝ) = (Nat.ceil (E.scale * (32 * (r : ℝ) * r + 32) / (2 * c0)) : ℝ) + 1 := by
      simp [C]
    linarith only [hceil, heq]
  have hoff_slack := packed_off_slack E hr hrd hc0 hC_gt
  choose param hp_prec hp_C hp_l hp_L hp_den hp_lo1 hp_lo2 hp_lo3 hp_hi1 hp_hi2 hp_hi3
    hp_u hp_r hp_d hp_b using
    fun m => exists_packedParam_approx hd K r C l L m (lam := lam) (kap := kap) (c0 := c0)
      hrho_gt hrho_lt
  have hinv0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hclose : ∀ {f : ℕ → ℝ} {v : ℝ},
      (∀ m, |f m - v| ≤ 1 / ((m : ℝ) + 1)) → Tendsto f atTop (𝓝 v) := fun {f v} h => by
    rw [← tendsto_sub_nhds_zero_iff]
    exact squeeze_zero_norm (fun m => by rw [Real.norm_eq_abs]; exact h m) hinv0
  have hδ_le : ∀ m : ℕ, 1 / (2 * ((m : ℝ) + 1) * (32 * r + 32)) ≤ 1 / ((m : ℝ) + 1) := fun m => by
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    nlinarith only [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) m]
  have hdiag_eq : Real.exp (rho * lam / 2) =
      Real.exp (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2) := by
    dsimp only [rho, lam]; rw [div_mul_cancel₀ _ hlam.ne']
  refine ⟨C, l, L, param, hC1, hl1, hL0_ge1, hmono,
    fun m => ⟨hp_prec m, hp_C m, hp_l m, hp_L m, hp_den m⟩,
    fun _ => hclose fun m => abs_le.2 ⟨by linarith only [hp_lo3 m],
      by linarith only [hp_lo2 m, one_div_nonneg.2 (by positivity : (0 : ℝ) ≤ m + 1)]⟩,
    fun _ => hclose fun m => abs_le.2 ⟨by
      linarith only [hp_hi1 m, one_div_nonneg.2 (by positivity : (0 : ℝ) ≤ m + 1)],
      by linarith only [hp_hi3 m]⟩,
    hclose fun m => (hp_u m).le.trans (hδ_le m),
    hclose fun m => (hp_r m).le.trans (hδ_le m),
    hclose fun m => by rw [← hdiag_eq]; exact (hp_d m).le.trans (hδ_le m),
    fun _ => hclose fun m => (hp_b m).le.trans (hδ_le m),
    fun m P hP hgP hsol => ?_⟩
  have hmul_bd : ∀ {v : ℝ},
      |v| < 1 / (2 * ((m : ℝ) + 1) * (32 * r + 32)) →
      ((param m).prec : ℝ) * |v| < 1 / (32 * r + 32) := fun {v} hv => by
    rw [hp_prec m, Nat.cast_add, Nat.cast_one]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    calc ((m : ℝ) + 1) * |v| < ((m : ℝ) + 1) * (1 / (2 * ((m : ℝ) + 1) * (32 * r + 32))) :=
          mul_lt_mul_of_pos_left hv hm1
      _ = 1 / (2 * (32 * r + 32)) := by field_simp [hm1.ne']
      _ < 1 / (32 * r + 32) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith only [Nat.cast_nonneg (α := ℝ) r]
  exact exists_accepts_packedTests_witness hd E hr hrd hcase hb (param m)
    (by rw [hp_C m]; exact hC1) (hp_den m)
    (by rw [hp_l m]; exact hsign_slack)
    (fun _ => ⟨hp_lo1 m, hp_lo2 m, hp_hi1 m, hp_hi2 m⟩)
    ⟨hmul_bd (hp_u m), hmul_bd (hp_r m), hmul_bd (hp_d m),
      fun _ => by rw [hp_L m]; exact hmul_bd (hp_b m),
      fun i j hji hjb => by rw [hp_C m]; exact hoff_slack i j hji hjb⟩
    hP hgP hsol

end Percolation.Lattice.Packed
