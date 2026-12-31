/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.ColourWord.Defs

/-!
# An integer register on the eight-terminal face

See `GUIDE.md` §10. The mixed midpoint moments, ordered increments and contrasts test a
mesh `s`. Below the stability threshold the extracted profiles determine an integer near
`1 / s`; above it the rounding bound suffices. Four identical midpoint grids give witnesses
both at a prescribed reciprocal and at the observed screen ratio.
-/

@[expose] public section

open Filter Finset
open scoped Percolation.Partitions Topology

namespace Percolation

open BondChain

/-- The midpoint test together with the weak losses, empty screen rows and contrasts. -/
noncomputable def exactFaceResiduals (μ : Setoid (Fin 8) → ℝ) (s : ℝ) : List ℝ :=
  midpointResiduals μ s ++
  (univ.toList.map fun j => weakLoss μ j - targetD 1 s) ++
  (univ.toList.map fun j => screenRow μ j ∅ ∅ - targetD 1 s) ++
  ((univ.product (univ.product univ) : Finset (Fin 4 × Fin 4 × Fin 4)).filter
    (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 < t.2.2)).toList.map
    (fun t => contrastRow μ t.1 t.2.1 t.2.2)

/-- Checking every residual amounts to testing the six families of readings separately. -/
theorem forall_mem_exactFaceResiduals_iff {μ : Setoid (Fin 8) → ℝ} {s : ℝ} {P : ℝ → Prop} :
    (∀ e ∈ exactFaceResiduals μ s, P e) ↔
      (∀ e ∈ baseResidualList μ, P e) ∧
      (∀ B : Finset (Fin 4), B.Nonempty → P (leftRow μ B - midpointMoment B.card s)) ∧
      (∀ i j l : Fin 4, i < j → j < l → P (middleRow μ {i, j, l} - targetD 3 s)) ∧
      (∀ i, P (weakLoss μ i - targetD 1 s)) ∧ (∀ i, P (screenRow μ i ∅ ∅ - targetD 1 s)) ∧
      (∀ j i l, j ≠ i → j ≠ l → i < l → P (contrastRow μ j i l)) := by
  have ht (t : Fin 4 × Fin 4 × Fin 4) : t ∈ univ.product (univ.product univ) :=
    mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩
  simp only [exactFaceResiduals, midpointResiduals, List.forall_mem_append, List.forall_mem_map]
  simp only [mem_toList, mem_filter, ht, mem_univ, true_and, Prod.forall, and_imp, forall_const,
    and_assoc]

private theorem contrast_bound {μ : Setoid (Fin 8) → ℝ} {b : ℝ}
    (h : ∀ j i l, j ≠ i → j ≠ l → i < l → |contrastRow μ j i l| ≤ b)
    {j i l : Fin 4} (hji : j ≠ i) (hjl : j ≠ l) (hil : i ≠ l) :
    |contrastRow μ j i l| ≤ b := by
  rcases lt_or_gt_of_ne hil with hlt | hgt
  · exact h j i l hji hjl hlt
  · have hsymm : contrastRow μ j i l = contrastRow μ j l i := by
      unfold contrastRow
      rw [add_comm, sub_right_comm]
    rw [hsymm]
    exact h j l i hjl hji hgt

-- If the tolerance is too large for stability, the claimed error already covers rounding.
private theorem dist_int_of_stability {s y A c C : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hA : 0 < A) (hc : 0 < c) (hC : 0 < C)
    (hstable : (A * Real.sqrt y) ^ (1 / 6 : ℝ) ≤ c * s ^ 8 →
      ∃ k : ℕ, |1 / s - (k : ℝ)| ≤ C * (A * Real.sqrt y) ^ (1 / 6 : ℝ) / s ^ 3) :
    let B := A ^ (1 / 6 : ℝ)
    let D := max (C * B) (min 1 (c / B))⁻¹
    ∃ k : ℤ, |1 / s - (k : ℝ)| ≤
      D * (y ^ (1 / 36 : ℝ) * s ^ (-3 : ℤ) + y ^ (1 / 18 : ℝ) * s ^ (-5 : ℤ)) := by
  intro B D
  let u := y ^ (1 / 36 : ℝ)
  let d := min 1 (c / B)
  have hs0 := hs.1
  have hy0 := hy.1
  have hB : 0 < B := by positivity
  have hd : 0 < d := by positivity
  have hu : 0 < u := by positivity
  have hD : 0 < D := (mul_pos hC hB).trans_le (le_max_left _ _)
  have hpow : (A * Real.sqrt y) ^ (1 / 6 : ℝ) = B * u ^ 3 := by
    rw [Real.mul_rpow hA.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hy0.le, show u ^ 3 = y ^ ((1 / 36 : ℝ) * (3 : ℕ)) from
        (Real.rpow_mul_natCast hy0.le _ 3).symm]
    congr 2
    norm_num
  have hbound : D * (u / s ^ 3) ≤
      D * (u * s ^ (-3 : ℤ) + y ^ (1 / 18 : ℝ) * s ^ (-5 : ℤ)) := by
    rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hD.le
  by_cases hsmall : u ≤ d * s ^ 3
  · have hcub : u ^ 3 ≤ d * s ^ 8 := by
      refine (pow_le_pow_left₀ hu.le hsmall 3).trans ?_
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul (pow_le_of_le_one hd.le (min_le_left _ _) (by decide))
        (pow_le_pow_of_le_one hs0.le hs.2 (by decide)) (by positivity) hd.le
    have hBd : B * d ≤ c := by
      rw [mul_comm]
      exact (le_div_iff₀ hB).1 (min_le_right _ _)
    obtain ⟨k, hk⟩ := hstable (by
      rw [hpow]
      exact (mul_le_mul_of_nonneg_left hcub hB.le).trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hBd (by positivity)))
    refine ⟨k, ?_⟩
    rw [Int.cast_natCast]
    have hu1 : u ≤ 1 := Real.rpow_le_one hy0.le hy.2 (by norm_num)
    rw [hpow, ← mul_assoc, mul_div_assoc] at hk
    exact hk.trans ((mul_le_mul (le_max_left _ _)
      (div_le_div_of_nonneg_right (pow_le_of_le_one hu.le hu1 (by decide)) (by positivity))
      (by positivity) hD.le).trans hbound)
  · refine ⟨round (1 / s), (abs_sub_round _).trans ?_⟩
    have hdu : d ≤ u / s ^ 3 := (le_div_iff₀ (by positivity)).2 (le_of_not_ge hsmall)
    calc (1 : ℝ) / 2 ≤ 1 := by norm_num
      _ = d⁻¹ * d := (inv_mul_cancel₀ hd.ne').symm
      _ ≤ D * (u / s ^ 3) := mul_le_mul (le_max_right _ _) hdu hd.le hD.le
      _ ≤ _ := hbound

/-- For small `y`, errors at most `y²` force `1 / s` close to an integer, uniformly over
finite bond laws on the anchor-forbidden face with positive reference masses. -/
theorem exactFace_register_sound :
    ∃ (y₀ C : ℝ), 0 < y₀ ∧ 0 < C ∧
      ∀ {μ : Setoid (Fin 8) → ℝ} {s y : ℝ},
        μ ∈ bondLaws (Fin 8) → 0 < massO μ → 0 < massA μ → massZ μ = 0 →
        s ∈ Set.Ioc (0 : ℝ) 1 → 0 < y → y ≤ y₀ →
        (∀ e ∈ exactFaceResiduals μ s, |e| ≤ y ^ 2) →
        ∃ k : ℤ, |1 / s - (k : ℝ)| ≤
          C * (y ^ (1 / 36 : ℝ) * s ^ (-3 : ℤ) + y ^ (1 / 18 : ℝ) * s ^ (-5 : ℤ)) := by
  obtain ⟨y₁, K, hy₁, hK, hextract⟩ := extract_weighted_increments
  obtain ⟨c, C, hc, hC, hstable⟩ := midpoint_four_stability
  let A := K + 1
  let B := A ^ (1 / 6 : ℝ)
  have hA : 0 < A := by positivity
  refine ⟨min y₁ (min 1 (A⁻¹ ^ 2)), max (C * B) (min 1 (c / B))⁻¹,
    by positivity, by positivity, ?_⟩
  intro μ s y hμ hO ha hZ hs hy hsmall hres
  obtain ⟨hy₁', hy1, hyA⟩ := (le_min_iff.trans (and_congr_right fun _ => le_min_iff)).1 hsmall
  apply dist_int_of_stability hs ⟨hy, hy1⟩ hA hc hC
  intro hscale
  obtain ⟨hb, hH, hM, hL, -, hT⟩ := forall_mem_exactFaceResiduals_iff.mp hres
  obtain ⟨x, hx, hxH, hxL, hxM, hxT, -⟩ := hextract hμ hO ha hZ hy hy₁' hb
  have hsqrt : Real.sqrt y ≤ A⁻¹ := (Real.sqrt_le_iff).2 ⟨by positivity, hyA⟩
  have hε : A * Real.sqrt y ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by positivity, (mul_le_mul_of_nonneg_left hsqrt hA.le).trans_eq (mul_inv_cancel₀ hA.ne')⟩
  have hsq : y ^ 2 ≤ y := pow_le_of_le_one hy.le hy1 (by decide)
  have herr : K * Real.sqrt y + y ^ 2 ≤ A * Real.sqrt y := by
    rw [show A = K + 1 from rfl, add_mul, one_mul]
    exact add_le_add_right (hsq.trans ((Real.le_sqrt hy.le hy.le).2 hsq)) _
  have htri {a b t : ℝ} (hab : |a - b| ≤ K * Real.sqrt y) (hat : |a - t| ≤ y ^ 2) :
      |b - t| ≤ A * Real.sqrt y := by
    rw [abs_sub_comm] at hab
    exact (abs_sub_le b a t).trans ((add_le_add hab hat).trans herr)
  have hprod (B : Finset (Fin 4)) (hB : B.Nonempty) := htri (hxH B hB) (hH B hB)
  have hfirst (i : Fin 4) : orderedInc1 (x i) ≤ targetD 1 s + A * Real.sqrt y := by
    linarith only [hxL i, (abs_le.mp (hL i)).2, herr]
  have hcubic (i j l : Fin 4) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
      orderedInc3 (x i) (x j) (x l) ≤ targetD 3 s + A * Real.sqrt y := by
    obtain ⟨a, b, c, hab, hbc, heq⟩ := exists_sorted_triple hij hil hjl
    have hm := hM a b c hab hbc
    rw [← heq] at hm
    exact (sub_le_iff_le_add'.mp (abs_le.mp (htri (hxM i j l hij hil hjl) hm)).2)
  have hcontrast (i j l : Fin 4) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
      primitiveContrast (x j) (fun t => x i t - x l t) ≤ A * Real.sqrt y := by
    have hrow := contrast_bound hT hij.symm hjl hil
    linarith only [(abs_le.mp (hxT j i l hij.symm hjl hil)).1, (abs_le.mp hrow).2, herr]
  obtain ⟨k, -, hk⟩ := hstable x hx s hs _ hε hscale hprod hfirst hcubic hcontrast
  exact ⟨k, (le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _)).trans (hk 0)⟩

-- A single neighbourhood controls the change of every target when the mesh is read back.
private theorem exists_target_tolerance (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s : ℝ, |s - s₀| < δ →
      (∀ d ≤ 4, |midpointMoment d s₀ - midpointMoment d s| < ε) ∧
      |targetD 1 s₀ - targetD 1 s| < ε ∧ |targetD 3 s₀ - targetD 3 s| < ε := by
  have near (f : ℝ → ℝ) (hf : Continuous f) : ∀ᶠ s in 𝓝 s₀, |f s₀ - f s| < ε := by
    have h : ContinuousAt (fun s => |f s₀ - f s|) s₀ := (continuous_const.sub hf).abs.continuousAt
    exact h.eventually (eventually_lt_nhds (by simpa only [sub_self, abs_zero] using hε))
  have hm : ∀ᶠ s in 𝓝 s₀, ∀ d ∈ range 5, |midpointMoment d s₀ - midpointMoment d s| < ε := by
    refine (eventually_all_finset _).2 fun d _ => near (midpointMoment d) ?_
    unfold midpointMoment
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_id.pow _)
  have hd₁ := near (targetD 1) (by change Continuous (fun s : ℝ => (1 - s ^ 2) / 6); fun_prop)
  have hd₃ := near (targetD 3) (by
    change Continuous (fun s : ℝ => (3 - 5 * s ^ 2 + 2 * s ^ 4) / 60)
    fun_prop)
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp (hm.and (hd₁.and hd₃))
  refine ⟨δ, hδ, fun s hs => ?_⟩
  obtain ⟨hM, hD⟩ := h (show s ∈ Metric.ball s₀ δ by rwa [Metric.mem_ball, Real.dist_eq])
  exact ⟨fun d hd => hM d (mem_range.mpr (Nat.lt_succ_of_le hd)), hD⟩

/-- Every positive integer admits finite witnesses on the face, simultaneously at the true
reciprocal mesh and at the mesh given by the screen ratio. -/
theorem exactFace_register_witness {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ∈ bondLaws (Fin 8),
      0 < massO μ ∧ 0 < massA μ ∧ massZ μ = 0 ∧
      |auxV μ - (k : ℝ)⁻¹| < ε ∧
      (∀ e ∈ exactFaceResiduals μ (auxV μ), |e| < ε) ∧
      (∀ e ∈ exactFaceResiduals μ (k : ℝ)⁻¹, |e| < ε) := by
  let s₀ := (k : ℝ)⁻¹
  let p : Fin k → ℝ := ColourWord.center
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hp (z : Fin k) : p z ∈ Set.Icc (0 : ℝ) 1 := ColourWord.center_mem z
  have hmono : Monotone p := fun _ _ h => div_le_div_of_nonneg_right
    (add_le_add_left (Nat.cast_le.mpr h) _) hk'.le
  have hmean : (∑ z, p z) / k = 1 / 2 := by
    simpa only [p, ColourWord.center, pow_one, midpointMoment_one] using
      mean_midpoint_pow hk (d := 1) (by decide)
  have hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hk)⟩
  obtain ⟨δ, hδ, hnear⟩ := exists_target_tolerance s₀ (half_pos hε)
  obtain ⟨μ, hμ, hO, hA, hZ, hb, hH, hM, hL, hT, hR, -, hv⟩ :=
    exists_spokePath_witness hk (fun _ => p) (fun _ => hp) (fun _ => hmono) (fun _ => hmean)
      (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) s₀ hs₀ (lt_min hδ (half_pos hε))
  have hle : min δ (ε / 2) ≤ ε := (min_le_right _ _).trans (half_le_self hε.le)
  have hclose {a b c : ℝ} (hab : |a - b| < min δ (ε / 2)) (hbc : |b - c| < ε / 2) :
      |a - c| < ε := (abs_sub_le a b c).trans_lt
    ((add_lt_add (lt_min_iff.mp hab).2 hbc).trans_eq (add_halves ε))
  have hfirst : (∑ i, ∑ j, if i < j then p j - p i else 0) / (k : ℝ) ^ 2 = targetD 1 s₀ := by
    simpa only [p, ColourWord.center, pow_zero, mul_one, ColourWord.midpointWeightedInc_zero,
      one_div (k : ℝ), s₀] using sum_ord_midpoint_weighted hk (d := 0) (by decide)
  have hcubic : (∑ i, ∑ j, if i < j then (p j - p i) * (p j - p i) * (p j - p i) else 0) /
      (k : ℝ) ^ 2 = targetD 3 s₀ := by
    simpa only [p, ColourWord.center, pow_succ, pow_zero, one_mul, one_div (k : ℝ)] using
      sum_ord_midpoint_cube hk
  have hres (s : ℝ) (hs : |s - s₀| < δ) : ∀ e ∈ exactFaceResiduals μ s, |e| < ε := by
    obtain ⟨hm, hd₁, hd₃⟩ := hnear s hs
    refine forall_mem_exactFaceResiduals_iff.mpr
      ⟨fun e he => (hb e he).trans_le hle, ?_, ?_, ?_, ?_, ?_⟩
    · intro B hB
      have hcard := (card_le_univ B).trans_eq (Fintype.card_fin 4)
      apply hclose _ (hm B.card hcard)
      have hpow := mean_midpoint_pow hk (hcard.trans (by decide : 4 ≤ 5))
      rw [one_div (k : ℝ)] at hpow
      simpa only [prod_const, p, ColourWord.center, hpow, s₀] using hH B hB
    · intro i j l hij hjl
      apply hclose _ hd₃
      simpa only [hcubic] using hM i j l hij.ne (hij.trans hjl).ne hjl.ne
    · intro i
      apply hclose _ hd₁
      simpa only [hfirst] using hL i
    · intro i
      apply hclose _ hd₁
      simpa only [prod_empty, mul_one, hfirst] using hR i ∅ (notMem_empty i)
    · intro j i l hji hjl hil
      have h := (hT j i l hji hjl hil.ne).trans_le hle
      simpa only [sub_self, zero_mul, ite_self, sum_const_zero, neg_zero, zero_div, sub_zero]
        using h
  exact ⟨μ, hμ, hO, hA, hZ, hv.trans_le hle, hres _ (lt_min_iff.mp hv).1,
    hres s₀ (by rwa [sub_self, abs_zero])⟩

end Percolation
