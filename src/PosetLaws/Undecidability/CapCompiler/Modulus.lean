/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.TotalVariation
public import PosetLaws.Tools.Analysis.PowEstimates
public import PosetLaws.Undecidability.CapCompiler.Defs
public import PosetLaws.Undecidability.CapCompiler.Thinning

/-!
# The capped maximum and its modulus

For an objective `F` on the laws of `U(B_m)` (`m ≥ 1`), the capped maximum
`A_F(δ) = capMax F δ` over the laws with top mass at most `δ`, and the supremum `capSup F δ` over
the finite image laws alone. For `F` continuous on `U(B_m)` the maximum is attained, bounds every
feasible value and is monotone in the cap. For `F` Lipschitz in total variation with constant
`B`, thinning a coordinate of small mean (`CapCompiler/Thinning.lean`) gives
`capSup F δ = capMax F δ` at every cap `δ ≥ 0` and the modulus
`0 ≤ A_F(δ) - A_F(σ) ≤ B (1 - σ/δ) δ^(1/m)` for `0 ≤ σ ≤ δ`, `δ > 0` (`capMax_mono`,
`capMax_sub_capMax_le`).

Outline: GUIDE.md §11.7.
-/

@[expose] public section

namespace PosetLaws.Undecidability

/-! ### The capped maximum: basic API -/

open Set PosetLaws.Laws PosetLaws.Tools

variable {m : ℕ} {F : (Cube m → ℝ) → ℝ} {δ σ : ℝ}

/-- The point mass at the bottom word lies in `F(B_m)` and has top mass `0` when `m ≥ 1`. -/
theorem exists_mem_finiteImageLaws_top_eq_zero (hm : 1 ≤ m) :
    ∃ μ ∈ finiteImageLaws (Cube m), μ ⊤ = 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨Pi.single (⊥ : Cube m) 1, pi_single_mem_finiteImageLaws _, ?_⟩
  simp [top_ne_bot]

/-- The laws of `U(B_m)` with top mass at most `δ` form a compact set. -/
theorem isCompact_capSet (m : ℕ) (δ : ℝ) :
    IsCompact {μ : Cube m → ℝ | μ ∈ closure (finiteImageLaws (Cube m)) ∧ μ ⊤ ≤ δ} := by
  have hcl : IsClosed {μ : Cube m → ℝ | μ ⊤ ≤ δ} :=
    isClosed_le (continuous_apply ⊤) continuous_const
  exact (isCompact_closure_finiteImageLaws (Cube m)).inter_right hcl

/-- For `m ≥ 1` and `δ ≥ 0` some finite image law has top mass at most `δ`. -/
theorem capSet_nonempty (hm : 1 ≤ m) (hδ : 0 ≤ δ) :
    {μ : Cube m → ℝ | μ ∈ finiteImageLaws (Cube m) ∧ μ ⊤ ≤ δ}.Nonempty := by
  obtain ⟨μ, hμ, h0⟩ := exists_mem_finiteImageLaws_top_eq_zero hm
  exact ⟨μ, hμ, by rw [h0]; exact hδ⟩

/-- For `F` continuous on `U(B_m)`, `m ≥ 1` and `δ ≥ 0`, the maximum `A_F(δ)` is attained. -/
theorem isGreatest_capMax (hF : ContinuousOn F (closure (finiteImageLaws (Cube m))))
    (hm : 1 ≤ m) (hδ : 0 ≤ δ) :
    IsGreatest (F '' {μ | μ ∈ closure (finiteImageLaws (Cube m)) ∧ μ ⊤ ≤ δ}) (capMax F δ) := by
  have hsub : {μ : Cube m → ℝ | μ ∈ closure (finiteImageLaws (Cube m)) ∧ μ ⊤ ≤ δ} ⊆
      closure (finiteImageLaws (Cube m)) := fun μ h => h.1
  have hKF := (isCompact_capSet m δ).image_of_continuousOn (hF.mono hsub)
  have hne : (F '' {μ : Cube m → ℝ |
      μ ∈ closure (finiteImageLaws (Cube m)) ∧ μ ⊤ ≤ δ}).Nonempty := by
    obtain ⟨μ, hμ, hμδ⟩ := capSet_nonempty hm hδ
    exact ⟨F μ, μ, ⟨subset_closure hμ, hμδ⟩, rfl⟩
  unfold capMax
  exact hKF.isGreatest_sSup hne

/-- Every feasible value is at most the capped maximum. -/
theorem le_capMax (hF : ContinuousOn F (closure (finiteImageLaws (Cube m))))
    {μ : Cube m → ℝ} (hμ : μ ∈ closure (finiteImageLaws (Cube m))) (hμδ : μ ⊤ ≤ δ) :
    F μ ≤ capMax F δ := by
  have hsub : {μ : Cube m → ℝ | μ ∈ closure (finiteImageLaws (Cube m)) ∧ μ ⊤ ≤ δ} ⊆
      closure (finiteImageLaws (Cube m)) := fun ν h => h.1
  have hKF := (isCompact_capSet m δ).image_of_continuousOn (hF.mono hsub)
  unfold capMax
  exact le_csSup hKF.bddAbove ⟨μ, ⟨hμ, hμδ⟩, rfl⟩

/-- A bound on every feasible value bounds the capped maximum. -/
theorem capMax_le (hm : 1 ≤ m) (hδ : 0 ≤ δ) {b : ℝ}
    (h : ∀ μ ∈ closure (finiteImageLaws (Cube m)), μ ⊤ ≤ δ → F μ ≤ b) : capMax F δ ≤ b := by
  unfold capMax
  apply csSup_le
  · obtain ⟨μ, hμ, hμδ⟩ := capSet_nonempty hm hδ
    exact ⟨F μ, μ, ⟨subset_closure hμ, hμδ⟩, rfl⟩
  · rintro _ ⟨μ, ⟨hμ, hμδ⟩, rfl⟩
    exact h μ hμ hμδ

/-- The capped maximum is monotone in the cap. -/
theorem capMax_mono (hF : ContinuousOn F (closure (finiteImageLaws (Cube m)))) (hm : 1 ≤ m)
    (hσ : 0 ≤ σ) (hσδ : σ ≤ δ) : capMax F σ ≤ capMax F δ := by
  have hgreat := isGreatest_capMax hF hm hσ
  obtain ⟨μ, ⟨hμ, hμσ⟩, hFμ⟩ := hgreat.1
  rw [← hFμ]
  exact le_capMax hF hμ (hμσ.trans hσδ)

/-- The supremum over `F(B_m)` is at most the maximum over `U(B_m)`. -/
theorem capSup_le_capMax (hF : ContinuousOn F (closure (finiteImageLaws (Cube m))))
    (hm : 1 ≤ m) (hδ : 0 ≤ δ) : capSup F δ ≤ capMax F δ := by
  unfold capSup
  apply csSup_le
  · exact Set.Nonempty.image F (capSet_nonempty hm hδ)
  · rintro _ ⟨μ, ⟨hμ, hμδ⟩, rfl⟩
    exact le_capMax hF (subset_closure hμ) hμδ

/-- Every value at a finite image law below the cap is at most the supremum over `F(B_m)`. -/
theorem le_capSup (hF : ContinuousOn F (closure (finiteImageLaws (Cube m))))
    {μ : Cube m → ℝ} (hμ : μ ∈ finiteImageLaws (Cube m)) (hμδ : μ ⊤ ≤ δ) :
    F μ ≤ capSup F δ := by
  have hb : BddAbove (F '' {ν | ν ∈ finiteImageLaws (Cube m) ∧ ν ⊤ ≤ δ}) := by
    refine ⟨capMax F δ, ?_⟩
    rintro _ ⟨ν, ⟨hν, hνδ⟩, rfl⟩
    exact le_capMax hF (subset_closure hν) hνδ
  unfold capSup
  exact le_csSup hb ⟨μ, ⟨hμ, hμδ⟩, rfl⟩

/-! ### The modulus -/

/-- Thinning a law of `U(B_m)` (resp. `F(B_m)`) with top mass `u > σ ≥ 0` to the top mass `σ`
costs at most `(1 - σ/u) u^(1/m)` in total variation. -/
theorem exists_thin_top_eq (hm : 1 ≤ m) {μ : Cube m → ℝ}
    (hμ : μ ∈ closure (finiteImageLaws (Cube m))) (hσ : 0 ≤ σ) (hσμ : σ < μ ⊤) :
    ∃ ν, (μ ∈ finiteImageLaws (Cube m) → ν ∈ finiteImageLaws (Cube m)) ∧
      ν ∈ closure (finiteImageLaws (Cube m)) ∧ ν ⊤ = σ ∧
      tvDist ν μ ≤ (1 - σ / μ ⊤) * μ ⊤ ^ ((m : ℝ)⁻¹) := by
  obtain ⟨i, hi⟩ := exists_coordMean_le_rpow hm hμ
  have hu : 0 < μ ⊤ := lt_of_le_of_lt hσ hσμ
  have hr0 : 0 ≤ σ / μ ⊤ := div_nonneg hσ hu.le
  have hr1 : σ / μ ⊤ ≤ 1 := (div_le_one hu).2 hσμ.le
  refine ⟨thinLaw i (σ / μ ⊤) μ, fun h => thinLaw_mem_finiteImageLaws i hr0 hr1 h,
    thinLaw_mem_closure i hr0 hr1 hμ, ?_, ?_⟩
  · rw [thinLaw_top, div_mul_cancel₀ σ hu.ne']
  · exact (tvDist_thinLaw_le i hr1 fun y => nonneg_of_mem_closure hμ y).trans
      (mul_le_mul_of_nonneg_left hi (sub_nonneg.2 hr1))

/-- An objective Lipschitz in total variation on `U(B_m)`, `m ≥ 1`, has a nonnegative
constant. -/
theorem nonneg_of_tvLipschitz (hm : 1 ≤ m) {B : ℝ}
    (hF : ∀ μ ∈ closure (finiteImageLaws (Cube m)), ∀ ν ∈ closure (finiteImageLaws (Cube m)),
      |F μ - F ν| ≤ B * tvDist μ ν) : 0 ≤ B := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  -- the point masses at `⊤` and `⊥` are at positive distance
  have hpos : 0 < tvDist (Pi.single (⊤ : Cube m) (1 : ℝ)) (Pi.single ⊥ 1) := by
    have h := abs_sub_le_two_mul_tvDist (Pi.single (⊤ : Cube m) (1 : ℝ)) (Pi.single ⊥ 1) ⊤
    rw [Pi.single_eq_same, Pi.single_eq_of_ne top_ne_bot, sub_zero, abs_one] at h
    linarith
  have h := hF _ (subset_closure (pi_single_mem_finiteImageLaws ⊤)) _
    (subset_closure (pi_single_mem_finiteImageLaws ⊥))
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) hpos

/-- An objective Lipschitz in total variation is continuous on `U(B_m)`. -/
theorem continuousOn_of_tvLipschitz {B : ℝ}
    (hF : ∀ μ ∈ closure (finiteImageLaws (Cube m)), ∀ ν ∈ closure (finiteImageLaws (Cube m)),
      |F μ - F ν| ≤ B * tvDist μ ν) : ContinuousOn F (closure (finiteImageLaws (Cube m))) := by
  refine (LipschitzOnWith.of_dist_le' (K := |B| * Fintype.card (Cube m) / 2)
    fun μ hμ ν hν => ?_).continuousOn
  have htv : 0 ≤ tvDist μ ν := div_nonneg (Finset.sum_nonneg fun a _ => abs_nonneg _) zero_le_two
  rw [Real.dist_eq]
  calc |F μ - F ν| ≤ B * tvDist μ ν := hF μ hμ ν hν
    _ ≤ |B| * tvDist μ ν := mul_le_mul_of_nonneg_right (le_abs_self B) htv
    _ ≤ |B| * (Fintype.card (Cube m) * dist μ ν / 2) :=
        mul_le_mul_of_nonneg_left (tvDist_le_card_mul_dist μ ν) (abs_nonneg B)
    _ = |B| * Fintype.card (Cube m) / 2 * dist μ ν := by ring

/-- The modulus: `A_F(δ) - A_F(σ) ≤ B (1 - σ/δ) δ^(1/m)`. -/
theorem capMax_sub_capMax_le (hm : 1 ≤ m) {B : ℝ}
    (hF : ∀ μ ∈ closure (finiteImageLaws (Cube m)), ∀ ν ∈ closure (finiteImageLaws (Cube m)),
      |F μ - F ν| ≤ B * tvDist μ ν) (hσ : 0 ≤ σ) (hσδ : σ ≤ δ) (hδ : 0 < δ) :
    capMax F δ - capMax F σ ≤ B * (1 - σ / δ) * δ ^ ((m : ℝ)⁻¹) := by
  have hcont := continuousOn_of_tvLipschitz hF
  have hB : 0 ≤ B := nonneg_of_tvLipschitz hm hF
  have hc : 0 ≤ 1 - σ / δ := by
    have : σ / δ ≤ 1 := (div_le_one hδ).2 hσδ
    linarith
  have hR : 0 ≤ B * (1 - σ / δ) * δ ^ ((m : ℝ)⁻¹) :=
    mul_nonneg (mul_nonneg hB hc) (Real.rpow_nonneg hδ.le _)
  obtain ⟨μ, ⟨hμ, hμδ⟩, hFμ⟩ := (isGreatest_capMax hcont hm hδ.le).1
  rw [← hFμ]
  by_cases hu : μ ⊤ ≤ σ
  · have := le_capMax hcont hμ hu
    linarith
  · push Not at hu
    obtain ⟨ν, _, hνcl, hνtop, htv⟩ := exists_thin_top_eq hm hμ hσ hu
    have hFν : F ν ≤ capMax F σ := le_capMax hcont hνcl (le_of_eq hνtop)
    have hlip := hF μ hμ ν hνcl
    have hu0 : 0 < μ ⊤ := lt_of_le_of_lt hσ hu
    have hmono := one_sub_div_mul_rpow_le (p := (m : ℝ)⁻¹) (by positivity) hσ hu.le hμδ hu0
    calc F μ - capMax F σ ≤ F μ - F ν := by linarith
      _ ≤ |F μ - F ν| := le_abs_self _
      _ ≤ B * tvDist μ ν := hlip
      _ = B * tvDist ν μ := by rw [tvDist_comm]
      _ ≤ B * ((1 - σ / μ ⊤) * μ ⊤ ^ ((m : ℝ)⁻¹)) := mul_le_mul_of_nonneg_left htv hB
      _ ≤ B * ((1 - σ / δ) * δ ^ ((m : ℝ)⁻¹)) := mul_le_mul_of_nonneg_left hmono hB
      _ = B * (1 - σ / δ) * δ ^ ((m : ℝ)⁻¹) := by ring

/-- A law of `F(B_m)` within `κ` of a law of `U(B_m)`, in total variation and in top mass. -/
theorem exists_mem_finiteImageLaws_near {μ : Cube m → ℝ}
    (hμ : μ ∈ closure (finiteImageLaws (Cube m))) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ν ∈ finiteImageLaws (Cube m), tvDist ν μ < κ ∧ |ν ⊤ - μ ⊤| < κ := by
  have hN : (0 : ℝ) ≤ Fintype.card (Cube m) := Nat.cast_nonneg _
  have hκ' : 0 < κ / ((Fintype.card (Cube m) : ℝ) + 1) := div_pos hκ (by linarith)
  obtain ⟨ν, hν, hd⟩ := Metric.mem_closure_iff.1 hμ _ hκ'
  have hd' : dist ν μ < κ / ((Fintype.card (Cube m) : ℝ) + 1) := by
    rw [dist_comm]; exact hd
  refine ⟨ν, hν, ?_, ?_⟩
  · have htv := tvDist_le_card_mul_dist ν μ
    have hmul : (Fintype.card (Cube m) : ℝ) * dist ν μ ≤
        (Fintype.card (Cube m) : ℝ) * (κ / ((Fintype.card (Cube m) : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hd'.le hN
    have hlt : (Fintype.card (Cube m) : ℝ) * (κ / ((Fintype.card (Cube m) : ℝ) + 1)) < κ := by
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
      nlinarith
    have hnn : 0 ≤ (Fintype.card (Cube m) : ℝ) * dist ν μ := mul_nonneg hN dist_nonneg
    linarith
  · have h1 := dist_le_pi_dist ν μ ⊤
    rw [Real.dist_eq] at h1
    have hle : κ / ((Fintype.card (Cube m) : ℝ) + 1) ≤ κ :=
      div_le_self hκ.le (by linarith)
    linarith

/-- Every law of `U(B_m)` below the cap `δ ≥ 0` is a limit, in total variation, of laws of
`F(B_m)` below the cap. -/
theorem exists_mem_finiteImageLaws_capped_near (hm : 1 ≤ m) {μ : Cube m → ℝ}
    (hμ : μ ∈ closure (finiteImageLaws (Cube m))) (hδ : 0 ≤ δ) (hμδ : μ ⊤ ≤ δ) {η : ℝ}
    (hη : 0 < η) : ∃ ν ∈ finiteImageLaws (Cube m), ν ⊤ ≤ δ ∧ tvDist ν μ ≤ η := by
  have hpow_pos : 0 < (η / 2) ^ m := pow_pos (half_pos hη) m
  have hmin_pos : 0 < min (η / 2) ((η / 2) ^ m) := lt_min (half_pos hη) hpow_pos
  have hκrpow : (min (η / 2) ((η / 2) ^ m)) ^ ((m : ℝ)⁻¹) ≤ η / 2 :=
    calc (min (η / 2) ((η / 2) ^ m)) ^ ((m : ℝ)⁻¹)
        ≤ ((η / 2) ^ m) ^ ((m : ℝ)⁻¹) :=
          Real.rpow_le_rpow hmin_pos.le (min_le_right _ _) (by positivity)
      _ = η / 2 := Real.pow_rpow_inv_natCast (half_pos hη).le (by omega)
  obtain ⟨κ, hκpos, hκle, hκrpow'⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ η / 2 ∧ κ ^ ((m : ℝ)⁻¹) ≤ η / 2 :=
    ⟨_, hmin_pos, min_le_left _ _, hκrpow⟩
  obtain ⟨ν, hνF, hνd, hνt⟩ := exists_mem_finiteImageLaws_near hμ hκpos
  by_cases hνδ : ν ⊤ ≤ δ
  · exact ⟨ν, hνF, hνδ, by linarith⟩
  · push Not at hνδ
    obtain ⟨ν', himp, hcl, htop, htv⟩ := exists_thin_top_eq hm (subset_closure hνF) hδ hνδ
    have hνδ' : 0 ≤ ν ⊤ - δ := by linarith
    have hlt : ν ⊤ - δ ≤ κ := by
      have := (abs_lt.1 hνt).2
      linarith
    have hpowle : (ν ⊤ - δ) ^ ((m : ℝ)⁻¹) ≤ κ ^ ((m : ℝ)⁻¹) :=
      Real.rpow_le_rpow hνδ' hlt (by positivity)
    have hthin := one_sub_div_mul_rpow_le_rpow_sub (p := (m : ℝ)⁻¹)
      (inv_le_one_of_one_le₀ (by exact_mod_cast hm)) hδ hνδ
    have htri := tvDist_triangle ν' ν μ
    refine ⟨ν', himp hνF, le_of_eq htop, ?_⟩
    linarith

/-- The supremum over `F(B_m)` equals the maximum over `U(B_m)` at every cap `δ ≥ 0`. -/
theorem capSup_eq_capMax (hm : 1 ≤ m) {B : ℝ}
    (hF : ∀ μ ∈ closure (finiteImageLaws (Cube m)), ∀ ν ∈ closure (finiteImageLaws (Cube m)),
      |F μ - F ν| ≤ B * tvDist μ ν) (hδ : 0 ≤ δ) : capSup F δ = capMax F δ := by
  have hcont := continuousOn_of_tvLipschitz hF
  have hB : 0 ≤ B := nonneg_of_tvLipschitz hm hF
  obtain ⟨μs, ⟨hμs, hμsδ⟩, hFμs⟩ := (isGreatest_capMax hcont hm hδ).1
  refine le_antisymm (capSup_le_capMax hcont hm hδ) (le_of_forall_pos_le_add fun ε hε => ?_)
  have hBpos : (0 : ℝ) < B + 1 := by linarith
  have hBε : B * (ε / (B + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hBpos]
    nlinarith
  obtain ⟨ν, hνF, hνδ, hνd⟩ :=
    exists_mem_finiteImageLaws_capped_near hm hμs hδ hμsδ (div_pos hε hBpos)
  have hlip := hF μs hμs ν (subset_closure hνF)
  have hd2 : tvDist μs ν ≤ ε / (B + 1) := by
    rw [tvDist_comm]; exact hνd
  have hBd : B * tvDist μs ν ≤ B * (ε / (B + 1)) := mul_le_mul_of_nonneg_left hd2 hB
  have hFν := le_capSup hcont hνF hνδ
  have h1 := le_abs_self (F μs - F ν)
  linarith

end PosetLaws.Undecidability
