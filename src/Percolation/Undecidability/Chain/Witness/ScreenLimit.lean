/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.ArmLimit
public import Percolation.Undecidability.Chain.Witness.ForwardLimit
public import Percolation.Undecidability.Chain.Witness.ProbeLimits

/-!
# Cancellation of the forward triangle

Inclusion-exclusion over the two screens cancels the forward triangle. The reverse
triangle then differs from the neutral increment by at most twice the screen scale.
See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

private theorem screen_inclusion_exclusion (a : Fin 2 → ℝ) :
    ∑ T : Finset (Fin 2), (-1 : ℝ) ^ T.card * ∏ sc ∈ T, a sc = (1 - a 0) * (1 - a 1) := by
  have h := prod_sub (fun _ => (1 : ℝ)) a univ
  simpa only [prod_const_one, mul_one, powerset_univ, Fin.prod_univ_two] using h.symm

private theorem prod_witnessScreenMiss_ratio {k : ℕ} {q vStar : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hv : vStar ∈ Set.Icc (0 : ℝ) 1) (sc : Fin 2) (z t : Fin k) :
    (∏ w : Fin (k + 1), witnessScreenMiss (k := k) q vStar sc w) *
      (∏ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => z.val < w.val),
        witnessScreenMiss (k := k) q vStar sc w)⁻¹ *
      (∏ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ t.val),
        witnessScreenMiss (k := k) q vStar sc w)⁻¹ =
      if t < z then q ^ (z.val - t.val)
      else if z = t then 1
      else (q ^ (t.val - z.val))⁻¹ := by
  have hpos (w : Fin (k + 1)) : 0 < witnessScreenMiss (k := k) q vStar sc w :=
    lt_of_lt_of_le (sq_pos_of_pos hq0) (witnessScreenMiss_bounds hq0 hq1 hv sc w).1
  have hne (w : Fin (k + 1)) : witnessScreenMiss (k := k) q vStar sc w ≠ 0 := (hpos w).ne'
  have hgt_q (a : Fin k) (w : Fin (k + 1)) (hw : a.val < w.val) :
      witnessScreenMiss (k := k) q vStar sc w = q := by
    have h0 : w.val ≠ 0 := by omega
    simp [witnessScreenMiss, h0]
  have hsplit_full (a : Fin k) :
      (∏ w : Fin (k + 1), witnessScreenMiss (k := k) q vStar sc w) =
        (∏ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ a.val),
          witnessScreenMiss (k := k) q vStar sc w) *
        (∏ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => a.val < w.val),
          witnessScreenMiss (k := k) q vStar sc w) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun w : Fin (k + 1) => w.val ≤ a.val)]
    congr 1; refine Finset.prod_congr ?_ fun _ _ => rfl
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  have hcard_gt (a : Fin k) :
      (Finset.univ.filter (fun w : Fin (k + 1) => a.val < w.val)).card = k - a.val := by
    have heq : (Finset.univ.filter (fun w : Fin (k + 1) => a.val < w.val)) =
        (Finset.Ioc a.val k).attach.map
          ⟨fun x => ⟨x.val, by have := Finset.mem_Ioc.1 x.property; omega⟩, fun x y h =>
            Subtype.ext (congrArg Fin.val h)⟩ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
        true_and, Subtype.exists, Finset.mem_Ioc]
      constructor
      · intro hw; exact ⟨w.val, ⟨hw, by omega⟩, Fin.eta w _⟩
      · rintro ⟨n, ⟨hn1, _⟩, rfl⟩; exact hn1
    rw [heq, Finset.card_map, Finset.card_attach, Nat.card_Ioc]
  have hprod_gt (a : Fin k) :
      (∏ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => a.val < w.val),
        witnessScreenMiss (k := k) q vStar sc w) = q ^ (k - a.val) := by
    rw [Finset.prod_congr rfl fun w hw => hgt_q a w (Finset.mem_filter.1 hw).2, Finset.prod_const,
      hcard_gt a]
  rw [hsplit_full t, hprod_gt t, hprod_gt z]
  have hL_ne : (∏ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ t.val),
      witnessScreenMiss (k := k) q vStar sc w) ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => hne w
  have hcancel : (∏ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ t.val),
        witnessScreenMiss (k := k) q vStar sc w) * q ^ (k - t.val) * (q ^ (k - z.val))⁻¹ *
      (∏ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ t.val),
        witnessScreenMiss (k := k) q vStar sc w)⁻¹ = q ^ (k - t.val) * (q ^ (k - z.val))⁻¹ := by
    field_simp [hL_ne, hq0.ne']
  rw [hcancel]
  split_ifs with hlt heq
  · have hsub : k - t.val = (k - z.val) + (z.val - t.val) := by omega
    rw [hsub, pow_add]; field_simp [hq0.ne']
  · subst heq; exact mul_inv_cancel₀ (pow_ne_zero _ hq0.ne')
  · have hgt : z.val < t.val := by
      rcases lt_trichotomy z t with h1 | h2 | h3
      · exact h1
      · exact absurd h2 heq
      · exact absurd h3 hlt
    have hsub : k - z.val = (k - t.val) + (t.val - z.val) := by omega
    rw [hsub, pow_add]; field_simp [hq0.ne']

/-- After cancellation the empty screen row has a bounded ordered-increment kernel. -/
theorem screenRow_empty_tendsto {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) (j : Fin 4) :
    Tendsto (fun r => screenRow (spokePathLaw r q cfg) j ∅ ∅) (𝓝[>] 0)
      (𝓝 ((∑ s : Fin k, ∑ t : Fin k,
        if s < t then (cfg.prof j t - cfg.prof j s) * (1 - q ^ (t.val - s.val)) ^ 2 else 0) /
        (k : ℝ) ^ 2)) := by
  have hW := screenForward_empty_tendsto hq0 hq1 cfg j
  have hh_zero : Tendsto (fun r => scaleH (spokePathLaw r q cfg)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [scaleH, zero_pow (by decide : 4 ≠ 0)] using (ratio_tendsto_zero hq0 hq1 cfg).pow 4
  have hpj_div_h : Tendsto (fun r => (1 - probeMissProb (spokePathLaw r q cfg) (weakProbe j)) /
      scaleH (spokePathLaw r q cfg)) (𝓝[>] 0) (𝓝 1) := by
    have h := (auxU_first4_tendsto hq0 hq1 cfg j).1.add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [probeMissProb, sub_sub_cancel, sub_add_cancel, zero_add] using h
  have hqj_one : Tendsto (fun r => probeMissProb (spokePathLaw r q cfg) (weakProbe j))
      (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hpj_div_h.mul hh_zero)
    rw [one_mul, sub_zero] at h
    refine h.congr' ?_
    obtain ⟨-, hpos, -⟩ := spokePath_scale_tendsto hq0 hq1 cfg
    filter_upwards [hpos] with r ⟨ha, ho⟩
    rw [div_mul_cancel₀ _ (scaleH_pos ha ho).ne', sub_sub_cancel]
  let cR (T : Finset (Fin 2)) (z : Fin k) : ℝ := ∏ sc ∈ T,
    (∏ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => z.val < w.val),
      witnessScreenMiss (k := k) q cfg.v sc w)⁻¹
  let cL (T : Finset (Fin 2)) (t : Fin k) : ℝ := ∏ sc ∈ T,
    (∏ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ t.val),
      witnessScreenMiss (k := k) q cfg.v sc w)⁻¹
  have hT_lim (T : Finset (Fin 2)) :
      Tendsto (fun r => (-1 : ℝ) ^ T.card *
        (∏ sc ∈ T, probeMissProb (spokePathLaw r q cfg) (screenProbe sc)) *
        screenBilin (scaleH (spokePathLaw r q cfg))
          (probeMissProb (spokePathLaw r q cfg) (weakProbe j))
          (screenArmLeft (spokePathLaw r q cfg) ∅ T)
          (screenArmLeftPrime (spokePathLaw r q cfg) j ∅ T)
          (screenArmRight (spokePathLaw r q cfg) ∅ T)
          (screenArmRightPrime (spokePathLaw r q cfg) j ∅ T)) (𝓝[>] 0)
        (𝓝 ((-1 : ℝ) ^ T.card * (∏ sc ∈ T, witnessScreenMissProd k q cfg.v sc) *
          ((∑ z : Fin k, ∑ t : Fin k, (cfg.prof j z - cfg.prof j t)
              * (cR T z * cL T t)) / (k : ℝ) ^ 2))) :=
            by
    have hU := arm_limit cfg hq0 hq1 true T none
    have hU' := arm_limit cfg hq0 hq1 true T (some j)
    have hV := arm_limit cfg hq0 hq1 false T none
    have hV' := arm_limit cfg hq0 hq1 false T (some j)
    simp only [armEvent_eq, Bool.false_eq_true, ↓reduceIte, armWeight, armZone, armFactor,
      mul_one, one_mul] at hU hU' hV hV'
    have hQsc : Tendsto (fun r =>
        ∏ sc ∈ T, probeMissProb (spokePathLaw r q cfg) (screenProbe sc))
        (𝓝[>] 0) (𝓝 (∏ sc ∈ T, witnessScreenMissProd k q cfg.v sc)) :=
      tendsto_finsetProd T fun sc _ =>
        probeMissProb_screen_tendsto hq0 hq1 cfg sc
    have hbilin : Tendsto (fun r => screenBilin (scaleH (spokePathLaw r q cfg))
        (probeMissProb (spokePathLaw r q cfg) (weakProbe j))
        (screenArmLeft (spokePathLaw r q cfg) ∅ T)
        (screenArmLeftPrime (spokePathLaw r q cfg) j ∅ T)
        (screenArmRight (spokePathLaw r q cfg) ∅ T)
        (screenArmRightPrime (spokePathLaw r q cfg) j ∅ T)) (𝓝[>] 0)
        (𝓝 (((∑ z : Fin k, ∑ t : Fin k, (cfg.prof j z - cfg.prof j t) * (cR T z * cL T t)) /
            (k : ℝ) ^ 2))) := by
      unfold screenBilin
      have h1 := ((hpj_div_h.mul hU).mul hV).sub
        (hqj_one.mul (((hU'.mul hV).add (hU.mul hV')).add ((hh_zero.mul hU').mul hV')))
      have hlim_eq : 1 * ((∑ z : Fin k, cR T z) / (k : ℝ)) * ((∑ t : Fin k, cL T t) / (k : ℝ)) -
          1 * (((∑ z : Fin k, (1 - cfg.prof j z) * cR T z) / (k : ℝ)) *
              ((∑ t : Fin k, cL T t) / (k : ℝ)) +
            ((∑ z : Fin k, cR T z) / (k : ℝ)) * ((∑ t : Fin k, cfg.prof j t * cL T t) / (k : ℝ)) +
            0 * ((∑ z : Fin k, (1 - cfg.prof j z) * cR T z) / (k : ℝ)) *
              ((∑ t : Fin k, cfg.prof j t * cL T t) / (k : ℝ))) =
          (∑ z : Fin k, ∑ t : Fin k, (cfg.prof j z - cfg.prof j t)
              * (cR T z * cL T t)) / (k : ℝ) ^ 2 := by
        have hkne : (k : ℝ) ≠ 0 := (Nat.cast_pos.2 cfg.hk).ne'
        have hexp : ∑ z : Fin k, ∑ t : Fin k, (cfg.prof j z - cfg.prof j t) * (cR T z * cL T t) =
            (∑ z : Fin k, cR T z) * (∑ t : Fin k, cL T t) -
            (∑ z : Fin k, (1 - cfg.prof j z) * cR T z) * (∑ t : Fin k, cL T t) -
            (∑ z : Fin k, cR T z) * (∑ t : Fin k, cfg.prof j t * cL T t) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => by ring
        rw [hexp]; field_simp [hkne]; ring
      simp only [screenArmLeft, screenArmLeftPrime, screenArmRight, screenArmRightPrime,
        card_empty, pow_zero, zero_add, pow_one, mul_one]
      rw [← hlim_eq]
      exact h1
    exact (hQsc.const_mul ((-1 : ℝ) ^ T.card)).mul hbilin
  have hsumT := tendsto_finsetSum (Finset.univ : Finset (Finset (Fin 2))) fun T _ => hT_lim T
  have htot := hW.add hsumT
  have hlim_tot : (∑ z₁ : Fin k, ∑ z₂ : Fin k,
        if z₁ < z₂ then (cfg.prof j z₂ - cfg.prof j z₁) * ((q ^ (z₂.val - z₁.val))⁻¹ - 1) ^ 2
            else 0) /
        (k : ℝ) ^ 2 +
      ∑ T : Finset (Fin 2), (-1 : ℝ) ^ T.card * (∏ sc ∈ T, witnessScreenMissProd k q cfg.v sc) *
        ((∑ z : Fin k, ∑ t : Fin k, (cfg.prof j z - cfg.prof j t)
            * (cR T z * cL T t)) / (k : ℝ) ^ 2) =
      (∑ s : Fin k, ∑ t : Fin k,
        if s < t then (cfg.prof j t - cfg.prof j s) * (1 - q ^ (t.val - s.val)) ^ 2 else 0) /
        (k : ℝ) ^ 2 := by
    have hsumT_eq : ∑ T : Finset (Fin 2), (-1 : ℝ) ^ T.card *
          (∏ sc ∈ T, witnessScreenMissProd k q cfg.v sc) *
          ((∑ z : Fin k, ∑ t : Fin k, (cfg.prof j z - cfg.prof j t)
              * (cR T z * cL T t)) / (k : ℝ) ^ 2) =
        (∑ z : Fin k, ∑ t : Fin k, (cfg.prof j z - cfg.prof j t) *
          (if t < z then (1 - q ^ (z.val - t.val)) ^ 2
            else if z = t then 0 else (1 - (q ^ (t.val - z.val))⁻¹) ^ 2)) / (k : ℝ) ^ 2 := by
      simp_rw [← mul_div_assoc, ← Finset.sum_div]
      congr 1
      have hswap : ∀ T : Finset (Fin 2),
          (-1 : ℝ) ^ T.card * (∏ sc ∈ T, witnessScreenMissProd k q cfg.v sc) *
            ∑ z : Fin k, ∑ t : Fin k, (cfg.prof j z - cfg.prof j t) * (cR T z * cL T t) =
          ∑ z : Fin k, ∑ t : Fin k, (cfg.prof j z - cfg.prof j t) *
            ((-1 : ℝ) ^ T.card * ∏ sc ∈ T, (witnessScreenMissProd k q cfg.v sc *
              (∏ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => z.val < w.val),
                witnessScreenMiss (k := k) q cfg.v sc w)⁻¹ *
              (∏ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ t.val),
                witnessScreenMiss (k := k) q cfg.v sc w)⁻¹)) := fun T => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [cR, cL]
        simp_rw [Finset.prod_mul_distrib]; ring
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_sum, screen_inclusion_exclusion]
      congr 1
      simp_rw [witnessScreenMissProd]
      rw [prod_witnessScreenMiss_ratio hq0 (by linarith only [hq1]) cfg.hv 0 z t,
        prod_witnessScreenMiss_ratio hq0 (by linarith only [hq1]) cfg.hv 1 z t]
      split_ifs <;> ring
    rw [hsumT_eq, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    have hcombine : (∑ z : Fin k, ((∑ t : Fin k,
          if z < t then (cfg.prof j t - cfg.prof j z) * ((q ^ (t.val - z.val))⁻¹ - 1) ^ 2 else 0) +
        ∑ t : Fin k, (cfg.prof j z - cfg.prof j t) *
          (if t < z then (1 - q ^ (z.val - t.val)) ^ 2
            else if z = t then 0 else (1 - (q ^ (t.val - z.val))⁻¹) ^ 2))) =
        ∑ z : Fin k, ∑ t : Fin k,
          if t < z then (cfg.prof j z - cfg.prof j t) * (1 - q ^ (z.val - t.val)) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rcases lt_trichotomy z t with hlt | rfl | hgt
      · have hnot : ¬t < z := not_lt.2 hlt.le
        have hne : z ≠ t := hlt.ne
        simp only [hlt, hnot, hne, ↓reduceIte]; ring
      · simp
      · have hnot : ¬z < t := not_lt.2 hgt.le
        simp only [hgt, hnot, ↓reduceIte]; ring
    rw [hcombine, Finset.sum_comm]
  rwa [hlim_tot] at htot

/-- The empty screen kernel loses at most `2q` in the ordered mean increment. -/
theorem weakLoss_sub_screenRow_limit_bound {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) (j : Fin 4) :
    |(∑ s : Fin k, ∑ t : Fin k, if s < t then cfg.prof j t - cfg.prof j s else 0) / (k : ℝ) ^ 2 -
      (∑ s : Fin k, ∑ t : Fin k,
        if s < t then (cfg.prof j t - cfg.prof j s) * (1 - q ^ (t.val - s.val)) ^ 2 else 0) /
        (k : ℝ) ^ 2| ≤ 2 * q := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hkpos), div_le_iff₀ (sq_pos_of_pos hkpos)]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _s : Fin k, (2 * q * (k : ℝ)) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _t : Fin k, (2 * q) := by
              refine Finset.sum_le_sum fun t _ => ?_
              by_cases hlt : s < t
              · simp only [hlt, ↓reduceIte]
                have hdiff0 : 0 ≤ cfg.prof j t - cfg.prof j s := sub_nonneg.2 (cfg.mono j hlt.le)
                have hdiff1 : cfg.prof j t - cfg.prof j s ≤ 1 := by
                    linarith only [(cfg.range j t).2, (cfg.range j s).1]
                have hpow0 : 0 ≤ q ^ (t.val - s.val) := pow_nonneg hq0.le _
                have hpow1 : q ^ (t.val - s.val) ≤ q := by
                  have hge1 : 1 ≤ t.val - s.val := by have : s.val < t.val := hlt; omega
                  simpa only [pow_one]
                      using pow_le_pow_of_le_one hq0.le (by linarith only [hq1]) hge1
                have heq : cfg.prof j t - cfg.prof j s - (cfg.prof j t - cfg.prof j s) *
                  (1 - q ^ (t.val - s.val)) ^ 2 =
                    (cfg.prof j t - cfg.prof j s)
                        * (q ^ (t.val - s.val) * (2 - q ^ (t.val - s.val))) := by
                      ring
                have hq_fac0 : 0 ≤ q ^ (t.val - s.val) * (2 - q ^ (t.val - s.val)) :=
                  mul_nonneg hpow0 (by linarith only [hpow1, hq1])
                have hq_fac1 : q ^ (t.val - s.val) * (2 - q ^ (t.val - s.val)) ≤ 2 * q := by
                  nlinarith only [hpow0, hpow1, hq1]
                rw [heq, abs_of_nonneg (mul_nonneg hdiff0 hq_fac0)]
                exact (mul_le_mul_of_nonneg_right hdiff1 hq_fac0).trans (by linarith only [hq_fac1])
              · simp [hlt]; linarith only [hq0]
          _ = 2 * q * (k : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = 2 * q * (k : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Percolation.BondChain.Spokes
