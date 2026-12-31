/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.LayerComparison

/-!
# Normalization of the first two break layers

Compare the reference records with the true masses and use the lower bound on the
anchor mass to turn the additive errors into relative errors.

See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

variable {C : SerialChain (Fin 6)} {μ : Setoid (Fin 8) → ℝ} {h ρ K : ℝ}

private noncomputable def atomWeight (C : SerialChain (Fin 6)) (π : Setoid (Bool ⊕ Fin 6))
    (M : (Fin C.len → StageOutcome (Fin 6)) → ℝ) : ℝ :=
  ∑ r, if StageOutcome.projectChain r = π then M r else 0

private theorem atomWeight_le (hh : 0 < h) (hh1 : h ≤ 1) (π : Setoid (Bool ⊕ Fin 6))
    (M : (Fin C.len → StageOutcome (Fin 6)) → ℝ) :
    |atomWeight C π M| ≤ chainHNorm C h M := by
  classical
  have h' := abs_sum_le_pow_mul_chainHNorm C hh hh1 M {r | StageOutcome.projectChain r = π}
    0 (fun _ _ => Nat.zero_le _)
  simpa only [pow_zero, one_mul, Set.mem_ofPred_eq, atomWeight] using h'

private theorem first_atom_error (B : LayerBounds C h ρ K) (hh : 0 < h) (hh1 : h ≤ 1)
    (π : Setoid (Bool ⊕ Fin 6)) {k : ℕ} (hk : k ≤ C.len)
    (hzero : ∑ l ∈ range k, atomWeight C π (C.trueLayer l) = 0) :
    |atomWeight C π (C.compLayer k) - C.chainLaw π| ≤
      chainHNorm C h (C.trueLayer k - C.compLayer k) + K * ρ ^ (k + 1) := by
  have he : C.chainLaw π = atomWeight C π (C.trueLayer k) +
      ∑ l ∈ Ico (k + 1) (C.len + 1), atomWeight C π (C.trueLayer l) := by
    rw [C.chainLaw_eq_sum_trueLayer]
    change ∑ l ∈ range (C.len + 1), atomWeight C π (C.trueLayer l) = _
    rw [← sum_range_add_sum_Ico _ (Nat.succ_le_succ hk), sum_range_succ, hzero, zero_add]
  have hd : atomWeight C π (C.trueLayer k) - atomWeight C π (C.compLayer k) =
      atomWeight C π (C.trueLayer k - C.compLayer k) := by
    unfold atomWeight; rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by simp only [Pi.sub_apply]; split <;> simp
  rw [abs_sub_comm, he, add_sub_right_comm, hd]
  refine (abs_add_le _ _).trans (add_le_add (atomWeight_le hh hh1 _ _) ?_)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun l _ => ?_) (B.tail (k + 1)))
  exact (atomWeight_le hh hh1 _ _).trans (le_add_of_nonneg_right (chainHNorm_nonneg C hh _))

private theorem reference_errors (hC : chainLawEight C = μ)
    (B : LayerBounds C (scaleH μ) (ratioRho μ) K) (hk : 0 < K)
    (hr : 0 < ratioRho μ) (hr1 : ratioRho μ ≤ 1) :
    |C.aStar - massA μ| ≤ 2 * K * ratioRho μ ∧
    |C.aStar * C.sigma - massO μ| ≤ 2 * K * ratioRho μ ^ (7 / 4 : ℝ) := by
  have hh : 0 < scaleH μ := pow_pos hr 4
  have hh1 : scaleH μ ≤ 1 := pow_le_one₀ hr.le hr1
  constructor
  · have h0 := first_atom_error B hh hh1 (serialAnchorBlock _) (Nat.zero_le C.len) (by simp)
    rw [atomWeight, sum_compLayer_zero_anchorBlock, ← massA_eq_chainLaw hC, pow_one] at h0
    exact h0.trans ((add_le_add B.zero le_rfl).trans_eq (by ring))
  · have hz : ∑ l ∈ range 1, atomWeight C ⊥ (C.trueLayer l) = 0 := by
      rw [sum_range_one]; exact sum_trueLayer_zero_bot C
    have h1 := first_atom_error B hh hh1 ⊥ C.len_pos hz
    rw [atomWeight, sum_compLayer_one_bot, ← massO_eq_chainLaw hC] at h1
    have h2 : ratioRho μ ^ 2 ≤ ratioRho μ ^ (7 / 4 : ℝ) := by
      rw [← Real.rpow_natCast _ 2]; exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)
    exact h1.trans ((add_le_add B.one (mul_le_mul_of_nonneg_left h2 hk.le)).trans_eq (by ring))

private theorem relative_errors {a : ℝ} (H : StageHyp μ a) (hr1 : ratioRho μ ≤ 1) (hk : 0 < K)
    (ha : |C.aStar - massA μ| ≤ K * ratioRho μ)
    (ho : |C.aStar * C.sigma - massO μ| ≤ K * ratioRho μ ^ (7 / 4 : ℝ)) :
    |C.aStar * C.sigma / massO μ - 1| ≤ K * ratioRho μ ^ (2 / 3 : ℝ) ∧
    |C.aStar / massA μ - 1| ≤ K * ratioRho μ ^ (2 / 3 : ℝ) := by
  let ρ := ratioRho μ
  have hr := H.rho_pos
  have hA := H.massA_pos
  have hO := H.massO_pos
  have hroot : ρ ^ (1 / 100 : ℝ) ≤ massA μ := by
    refine (Real.rpow_le_rpow hr.le H.rho_le_pow (by norm_num : (0 : ℝ) ≤ 1 / 100)).trans_eq ?_
    rw [← Real.rpow_natCast_mul hA.le, show (100 : ℕ) * (1 / 100 : ℝ) = 1 by norm_num,
      Real.rpow_one]
  have hscale : ρ ^ (3 / 4 : ℝ) ≤ ρ ^ (2 / 3 : ℝ) * massA μ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hr.le _))
    rw [← Real.rpow_add hr]; exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hscale hk.le
  rw [← mul_assoc] at hm
  constructor
  · rw [div_sub_one hO.ne', abs_div, abs_of_pos hO, div_le_iff₀ hO]
    have he : massO μ = massA μ * ρ := (mul_div_cancel₀ _ hA.ne').symm
    have hp : ρ ^ (7 / 4 : ℝ) = ρ ^ (3 / 4 : ℝ) * ρ := by
      rw [show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num, Real.rpow_add hr, Real.rpow_one]
    refine ho.trans ?_
    change K * ρ ^ (7 / 4 : ℝ) ≤ K * ρ ^ (2 / 3 : ℝ) * massO μ
    rw [he, hp, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm hr.le
  · rw [div_sub_one hA.ne', abs_div, abs_of_pos hA, div_le_iff₀ hA]
    refine ha.trans (le_trans (mul_le_mul_of_nonneg_left ?_ hk.le) hm)
    conv_lhs => rw [← Real.rpow_one (ratioRho μ)]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)

private theorem normalized_square {u v ε : ℝ} (hu : |u - 1| ≤ ε) (hv : |v - 1| ≤ ε)
    (he : ε ≤ 1 / 2) : 0 < u ∧ |u ^ 2 / v - 1| ≤ 7 * ε := by
  have hu0 : 0 < u := by linarith only [(abs_le.mp hu).1, he]
  have hv0 : 1 / 2 ≤ v := by linarith only [(abs_le.mp hv).1, he]
  have hvp : 0 < v := lt_of_lt_of_le (by norm_num) hv0
  have he0 := (abs_nonneg _).trans hu
  have hu1 : |u + 1| ≤ 5 / 2 := by
    rw [abs_of_pos (by positivity)]; linarith only [(abs_le.mp hu).2, he]
  refine ⟨hu0, ?_⟩
  rw [div_sub_one hvp.ne', abs_div, abs_of_pos hvp, div_le_iff₀ hvp,
    show u ^ 2 - v = (u - 1) * (u + 1) - (v - 1) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (mul_le_mul hu hu1 (abs_nonneg _) he0) hv).trans
    (by linarith only [mul_le_mul_of_nonneg_left hv0 he0])

private theorem ratio_bounds {a : ℝ} (H : StageHyp μ a) (hr1 : ratioRho μ ≤ 1) (hk : 0 < K)
    (hsmall : ratioRho μ ≤ (1 / (2 * K)) ^ 2)
    (ha : |C.aStar - massA μ| ≤ K * ratioRho μ)
    (ho : |C.aStar * C.sigma - massO μ| ≤ K * ratioRho μ ^ (7 / 4 : ℝ)) :
    0 < C.sigma ∧ |C.aStar * C.sigma / massO μ - 1| ≤ K * ratioRho μ ^ (2 / 3 : ℝ) ∧
      |C.aStar * C.sigma ^ 2 / (massO μ * ratioRho μ) - 1| ≤
        7 * K * ratioRho μ ^ (2 / 3 : ℝ) := by
  obtain ⟨hu, hv⟩ := relative_errors H hr1 hk ha ho
  have hr := H.rho_pos
  have he : K * ratioRho μ ^ (2 / 3 : ℝ) ≤ 1 / 2 := by
    have h1 : ratioRho μ ^ (2 / 3 : ℝ) ≤ ratioRho μ ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have h2 := h1.trans ((Real.sqrt_le_iff).mpr ⟨by positivity, hsmall⟩)
    exact (mul_le_mul_of_nonneg_left h2 hk.le).trans_eq (by field_simp)
  obtain ⟨hpos, hs⟩ := normalized_square hu hv he
  have hO := H.massO_pos
  have hA := H.massA_pos
  have ha' := C.aStar_pos
  refine ⟨pos_of_mul_pos_right ((div_pos_iff_of_pos_right hO).mp hpos) ha'.le, hu, ?_⟩
  rw [show C.aStar * C.sigma ^ 2 / (massO μ * ratioRho μ) =
      (C.aStar * C.sigma / massO μ) ^ 2 / (C.aStar / massA μ) by
        rw [ratioRho]; field_simp, mul_assoc 7]
  exact hs

/-- Uniform comparison of the first three layers, both tails and the one- and two-break
normalizations, with constants independent of the length and realization of the chain. -/
theorem stage_layers :
    ∃ (ρ₀ C₃ : ℝ), 0 < ρ₀ ∧ 0 < C₃ ∧
      ∀ {C : SerialChain (Fin 6)} {μ : Setoid (Fin 8) → ℝ},
        chainLawEight C = μ → StageHyp μ ρ₀ →
        chainHNorm C (scaleH μ) (C.trueLayer 0 - C.compLayer 0) ≤ C₃ * ratioRho μ ∧
        chainHNorm C (scaleH μ) (C.trueLayer 1 - C.compLayer 1) ≤
          C₃ * (ratioRho μ) ^ (7 / 4 : ℝ) ∧
        chainHNorm C (scaleH μ) (C.trueLayer 2 - C.compLayer 2) ≤
          C₃ * (ratioRho μ) ^ (11 / 4 : ℝ) ∧
        (∀ k ≤ 3,
          ∑ l ∈ Finset.Ico k (C.len + 1),
            (chainHNorm C (scaleH μ) (C.trueLayer l) +
              chainHNorm C (scaleH μ) (C.compLayer l)) ≤
            C₃ * (ratioRho μ) ^ k) ∧
        |C.aStar - massA μ| ≤ C₃ * ratioRho μ ∧
        |C.aStar * C.sigma - massO μ| ≤ C₃ * (ratioRho μ) ^ (7 / 4 : ℝ) ∧
        0 < C.sigma ∧
        |C.aStar * C.sigma / massO μ - 1| ≤ C₃ * (ratioRho μ) ^ (2 / 3 : ℝ) ∧
        |C.aStar * C.sigma ^ 2 / (massO μ * ratioRho μ) - 1| ≤
          C₃ * (ratioRho μ) ^ (2 / 3 : ℝ) := by
  obtain ⟨a, K, ha, hk, hs⟩ := sum_stageHNorm_bounds
  let L := 2 * (K * Real.exp (2 * K)) * (1 + K)
  have hl : 0 < L := by unfold L; positivity
  refine ⟨min (min a 1) ((1 / (2 * (2 * L))) ^ 2), 7 * (2 * L),
    lt_min (lt_min ha one_pos) (by positivity), by positivity, ?_⟩
  intro C μ hC H
  have hcut := H.rho_le.trans (min_le_left _ _)
  have hr1 := hcut.trans (min_le_right _ _)
  have hr := H.rho_pos
  have B : LayerBounds C (scaleH μ) (ratioRho μ) L :=
    (hs hC (H.mono ((min_le_left _ _).trans (min_le_left _ _)))).layers H.scale_pos hr hr1 hk
  obtain ⟨hA, hO⟩ := reference_errors hC B hl hr hr1
  obtain ⟨hσ, h₁, h₂⟩ := ratio_bounds H hr1 (by positivity : 0 < 2 * L)
    (H.rho_le.trans (min_le_right _ _)) hA hO
  have hL : L ≤ 7 * (2 * L) := by linarith only [hl]
  have h2L : 2 * L ≤ 7 * (2 * L) := by linarith only [hl]
  exact ⟨B.zero.trans (mul_le_mul_of_nonneg_right hL hr.le),
    B.one.trans (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hr.le _)),
    B.two.trans (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hr.le _)),
    fun k _ => (B.tail k).trans (mul_le_mul_of_nonneg_right hL (pow_nonneg hr.le k)),
    hA.trans (mul_le_mul_of_nonneg_right h2L hr.le),
    hO.trans (mul_le_mul_of_nonneg_right h2L (Real.rpow_nonneg hr.le _)), hσ,
    h₁.trans (mul_le_mul_of_nonneg_right h2L (Real.rpow_nonneg hr.le _)), h₂⟩

end Percolation.BondChain
