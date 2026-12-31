/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.MassLimits
public import PosetLaws.Tools.Algebra.ProductEstimates

/-!
# Products of normalized weak hit probabilities

Estimate hits confined to an interval and control the product error uniformly over
the two disjoint sets of weak probes. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

private theorem abs_one_sub_div_sub_le {h0 pS bm : ℝ} (hh0 : 0 < h0)
    (hbm0 : 0 ≤ bm) (hbm2 : bm ≤ 2) (hpS_ge : 1 / 2 ≤ pS) (hpS_le : pS ≤ 1)
    (hprodS : |(1 - pS) - h0 * bm| ≤ (h0 * bm) ^ 2) (h1pS : 1 - pS ≤ h0 * bm) :
    |(1 - pS) / (h0 * pS) - bm| ≤ 20 * h0 := by
  have hpS_pos : 0 < pS := by linarith only [hpS_ge]
  have hdiff : (1 - pS) / (h0 * pS) - bm =
      (((1 - pS) - h0 * bm) + h0 * bm * (1 - pS)) / (h0 * pS) := by
    field_simp [hh0.ne', hpS_pos.ne']; ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hh0 hpS_pos)]
  have hsq : (h0 * bm) ^ 2 ≤ 4 * h0 ^ 2 := by
    have : h0 * bm ≤ 2 * h0 := by nlinarith only [hh0, hbm2]
    have hnn : 0 ≤ h0 * bm := mul_nonneg hh0.le hbm0
    calc _ ≤ (2 * h0) ^ 2 := pow_le_pow_left₀ hnn this 2
      _ = 4 * h0 ^ 2 := by ring
  have ht2 : |h0 * bm * (1 - pS)| ≤ 4 * h0 ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hh0.le hbm0) (by linarith only [hpS_le]))]
    have : h0 * bm * (1 - pS) ≤ (h0 * bm) ^ 2 := by nlinarith only [h1pS, mul_nonneg hh0.le hbm0]
    linarith only [hsq, this]
  have hnum : |((1 - pS) - h0 * bm) + h0 * bm * (1 - pS)| ≤ 8 * h0 ^ 2 :=
    (abs_add_le _ _).trans (add_le_add (hprodS.trans hsq) ht2 |>.trans (by linarith only []))
  calc _ ≤ (8 * h0 ^ 2) / (h0 * (1 / 2 : ℝ)) :=
        div_le_div₀ (by positivity) hnum (by positivity) (mul_le_mul_of_nonneg_left hpS_ge hh0.le)
    _ = 16 * h0 := by field_simp [hh0.ne']; ring
    _ ≤ 20 * h0 := by linarith only [hh0]

/-- The normalized hit confined to a vertex set approximates its total shifted weight. -/
theorem bernProb_weak_hit_only_subset_approx {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k)
    (i : Fin 4) (S : Finset (Fin (k + 1))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
          {sp | (∃ w ∈ S, sp w = true) ∧ ∀ w ∉ S, sp w = false} /
          (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i) -
        (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
          ∑ w ∈ S, witnessSpokeWeight k
            (witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r)) (cfg.prof i) w| ≤
        20 * ((k : ℝ) * r) ^ 4 := by
  filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg]
    with r ⟨hr, hd1, hd2, h4, hp⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  have hkr_pos : 0 < (k : ℝ) * r := mul_pos hkpos hr.1
  have hh0_pos : 0 < ((k : ℝ) * r) ^ 4 := pow_pos hkr_pos 4
  let bi : ℝ := 1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)
  let etai : ℝ := witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r)
  let ms : ℝ := ∑ w ∈ S, witnessSpokeWeight k etai (cfg.prof i) w
  have hbi_pos : 0 < bi := by
      linarith only [witnessShiftD_nonneg (u := cfg.u ⟨i.val, by omega⟩) hkr_pos.le]
  have hbi_le2 : bi ≤ 2 := by linarith only [hd1 i]
  have hmw_nn : ∀ w, 0 ≤ witnessSpokeWeight k etai (cfg.prof i) w :=
    witnessSpokeWeight_nonneg cfg.hk (witnessShiftD_nonneg hkr_pos.le) (hd2 i) (cfg.range i)
      (cfg.mono i)
  have hms_nn : 0 ≤ ms := Finset.sum_nonneg fun w _ => hmw_nn w
  have hms_le1 : ms ≤ 1 := by
    calc ms ≤ ∑ w : Fin (k + 1), witnessSpokeWeight k etai (cfg.prof i) w :=
          Finset.sum_le_univ_sum_of_nonneg hmw_nn
      _ = 1 := sum_witnessSpokeWeight cfg.hk etai (cfg.prof i)
  rw [hit_only_prob]
  have hsumS : ∑ w ∈ S, spokeOnlyBias r q cfg (weakProbe i, w) =
      ((k : ℝ) * r) ^ 4 * (bi * ms) := by
    simp_rw [spokeOnlyBias_weak_eq]
    rw [← Finset.mul_sum]; ring
  have hprodS := abs_one_sub_prod_sub_sum_le S
    (x := fun w => spokeOnlyBias r q cfg (weakProbe i, w))
    (fun w _ => (hp (weakProbe i) w).1) (fun w _ => (hp (weakProbe i) w).2.le)
  rw [hsumS] at hprodS
  have h1pS := spoke_union_bound S
    (x := fun w => spokeOnlyBias r q cfg (weakProbe i, w))
    (fun w _ => (hp (weakProbe i) w).1) (fun w _ => (hp (weakProbe i) w).2.le)
  rw [hsumS] at h1pS
  have hQ_split : witnessWeakMissProd r q cfg i =
      (∏ w ∈ S, (1 - spokeOnlyBias r q cfg (weakProbe i, w))) *
      (∏ w ∈ Sᶜ, (1 - spokeOnlyBias r q cfg (weakProbe i, w))) :=
    (Finset.prod_mul_prod_compl S
      (fun w => 1 - spokeOnlyBias r q cfg (weakProbe i, w))).symm
  have hpS_pos : 0 < ∏ w ∈ S, (1 - spokeOnlyBias r q cfg (weakProbe i, w)) :=
    Finset.prod_pos fun w _ => sub_pos.2 (hp (weakProbe i) w).2
  have hpSc_pos : 0 < ∏ w ∈ Sᶜ, (1 - spokeOnlyBias r q cfg (weakProbe i, w)) :=
    Finset.prod_pos fun w _ => sub_pos.2 (hp (weakProbe i) w).2
  have hpS_le1 : ∏ w ∈ S, (1 - spokeOnlyBias r q cfg (weakProbe i, w)) ≤ 1 :=
    Finset.prod_le_one₀ (fun w _ => sub_nonneg.2 (hp (weakProbe i) w).2.le)
      (fun w _ => by linarith only [(hp (weakProbe i) w).1])
  have hbm_le2 : bi * ms ≤ 2 := (mul_le_of_le_one_right hbi_pos.le hms_le1).trans hbi_le2
  have hpS_ge : 1 / 2 ≤ ∏ w ∈ S, (1 - spokeOnlyBias r q cfg (weakProbe i, w)) := by
    have : ((k : ℝ) * r) ^ 4 * (bi * ms) ≤ 1 / 2 :=
      (mul_le_mul h4 hbm_le2 (mul_nonneg hbi_pos.le hms_nn) (by norm_num)).trans (by norm_num)
    linarith only [h1pS, this]
  have hratio_eq :
      ((1 - ∏ w ∈ S, (1 - spokeOnlyBias r q cfg (weakProbe i, w))) *
        ∏ w ∈ Sᶜ, (1 - spokeOnlyBias r q cfg (weakProbe i, w))) /
        (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i) =
      (1 - ∏ w ∈ S, (1 - spokeOnlyBias r q cfg (weakProbe i, w))) /
        (((k : ℝ) * r) ^ 4 *
            ∏ w ∈ S, (1 - spokeOnlyBias r q cfg (weakProbe i, w))) := by
    rw [hQ_split]; field_simp [hh0_pos.ne', hpS_pos.ne', hpSc_pos.ne']
  rw [hratio_eq]
  exact abs_one_sub_div_sub_le hh0_pos (mul_nonneg hbi_pos.le hms_nn) hbm_le2 hpS_ge hpS_le1
    hprodS h1pS

private theorem orientedRow_combine_alg {k : ℕ} (hkpos : (0 : ℝ) < (k : ℝ))
    {r massO_v scaleH_v h0 Q_all Tail S_act S_tgt : ℝ} {d : ℕ}
    (hO_pos : 0 < massO_v) (hh_pos : 0 < scaleH_v) :
    let facO := ((k : ℝ) * r * (1 - r) ^ (k - 1) * Q_all) / massO_v
    let facH := (h0 / scaleH_v) ^ d
    ((1 - r) ^ (k - 1) * r * Q_all * h0 ^ d * S_act + Tail) / (massO_v * scaleH_v ^ d) -
      S_tgt / (k : ℝ) =
      Tail / (massO_v * scaleH_v ^ d) + (facO - 1) * facH * (S_tgt / (k : ℝ)) +
      (facH - 1) * (S_tgt / (k : ℝ)) + facO * facH * ((S_act - S_tgt) / (k : ℝ)) := by
  intro facO facH
  dsimp only [facO, facH]
  rw [div_pow]
  have hhd : scaleH_v ^ d ≠ 0 := pow_ne_zero d hh_pos.ne'
  field_simp [hO_pos.ne', hhd, hkpos.ne']
  ring

private theorem orientedRow_combine_bound {k : ℕ} (hkpos : (0 : ℝ) < (k : ℝ))
    {r massO_v scaleH_v h0 Q_all Tail S_act S_tgt C_tail C_O C_h : ℝ} {d : ℕ}
    (hr : 0 < r) (hr1 : r < 1) (hO_pos : 0 < massO_v) (hh_pos : 0 < scaleH_v)
    (hQ_nn : 0 ≤ Q_all) (hTail_nn : 0 ≤ Tail)
    (hC_O : 0 ≤ C_O) (hC_h : 0 ≤ C_h)
    (hO_lo : (k : ℝ) * r * (1 - r) ^ (k - 1) * Q_all ≤ massO_v)
    (hO_diff : (massO_v - (k : ℝ) * r * (1 - r) ^ (k - 1) * Q_all) / massO_v ≤ C_O * r)
    (hTail_div : Tail / (massO_v * scaleH_v ^ d) ≤ C_tail * r)
    (hfacH_err : |(h0 / scaleH_v) ^ d - 1| ≤ C_h * r)
    (hfacH_le16 : |(h0 / scaleH_v) ^ d| ≤ 16)
    (hStgt_le : |S_tgt / (k : ℝ)| ≤ 16)
    (hSdiff : |(S_act - S_tgt) / (k : ℝ)| ≤ 4 * 3 ^ 4 * 20 * r) :
    |((1 - r) ^ (k - 1) * r * Q_all * h0 ^ d * S_act + Tail) / (massO_v * scaleH_v ^ d) -
        S_tgt / (k : ℝ)| ≤
      (C_tail + 16 * (C_O + 1) * 16 + 16 * C_h + 16 * (4 * 3 ^ 4 * 20)) * r := by
  let facO := ((k : ℝ) * r * (1 - r) ^ (k - 1) * Q_all) / massO_v
  let facH := (h0 / scaleH_v) ^ d
  have hfacO_nn : 0 ≤ facO := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hkpos.le hr.le)
    (pow_nonneg (sub_nonneg.2 hr1.le) _)) hQ_nn) hO_pos.le
  have hfacO_le1 : facO ≤ 1 := (div_le_one hO_pos).2 hO_lo
  have h1_sub : 1 - facO = (massO_v - (k : ℝ) * r * (1 - r) ^ (k - 1) * Q_all) / massO_v := by
    dsimp only [facO]; field_simp [hO_pos.ne']
  have hfacO_err : |facO - 1| ≤ C_O * r := by
    rw [abs_le]; exact ⟨by linarith only [hO_diff, h1_sub],
        by linarith only [hfacO_le1, mul_nonneg hC_O hr.le]⟩
  rw [orientedRow_combine_alg hkpos hO_pos hh_pos]
  have hT1 : |Tail / (massO_v * scaleH_v ^ d)| ≤ C_tail * r := by
    rw [abs_of_nonneg (div_nonneg hTail_nn (mul_pos hO_pos (pow_pos hh_pos d)).le)]
    exact hTail_div
  have hT2 : |(facO - 1) * facH * (S_tgt / (k : ℝ))| ≤ 16 * (C_O + 1) * 16 * r := by
    rw [abs_mul, abs_mul]
    have h1 : |facO - 1| * |facH| ≤ (C_O * r) * 16 :=
      mul_le_mul hfacO_err hfacH_le16 (abs_nonneg _) (mul_nonneg hC_O hr.le)
    have h2 : |facO - 1| * |facH| * |S_tgt / (k : ℝ)| ≤ ((C_O * r) * 16) * 16 :=
      mul_le_mul h1 hStgt_le (abs_nonneg _) (mul_nonneg (mul_nonneg hC_O hr.le) (by norm_num))
    linarith only [h2, mul_nonneg (by norm_num : (0 : ℝ) ≤ 256) hr.le]
  have hT3 : |(facH - 1) * (S_tgt / (k : ℝ))| ≤ 16 * C_h * r := by
    rw [abs_mul]
    linarith only [mul_le_mul hfacH_err hStgt_le (abs_nonneg _) (mul_nonneg hC_h hr.le)]
  have hT4 : |facO * facH * ((S_act - S_tgt) / (k : ℝ))| ≤ 16 * (4 * 3 ^ 4 * 20) * r := by
    rw [abs_mul, abs_mul, abs_of_nonneg hfacO_nn]
    have h1 : facO * |facH| ≤ 16 :=
      (mul_le_mul hfacO_le1 hfacH_le16 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith only [mul_le_mul h1 hSdiff (abs_nonneg _) (by norm_num)]
  have htri1 := abs_add_le
    (Tail / (massO_v * scaleH_v ^ d) + (facO - 1) * facH * (S_tgt / (k : ℝ)) +
      (facH - 1) * (S_tgt / (k : ℝ)))
    (facO * facH * ((S_act - S_tgt) / (k : ℝ)))
  have htri2 := abs_add_le
    (Tail / (massO_v * scaleH_v ^ d) + (facO - 1) * facH * (S_tgt / (k : ℝ)))
    ((facH - 1) * (S_tgt / (k : ℝ)))
  have htri3 := abs_add_le
    (Tail / (massO_v * scaleH_v ^ d))
    ((facO - 1) * facH * (S_tgt / (k : ℝ)))
  linarith only [hT1, hT2, hT3, hT4, htri1, htri2, htri3]

/-- A uniform bound and perturbation estimate for products of oriented weak rates. -/
theorem orientedRow_sum_bounds {k : ℕ} (hkpos : (0 : ℝ) < (k : ℝ))
    {r h0 : ℝ} (h20 : 20 * h0 ≤ 1) (hk4 : h0 ≤ r) (hh0_nn : 0 ≤ h0)
    {L R : Finset (Fin 4)} (hdisj : Disjoint L R)
    {aL aR bL bR : Fin 4 → Fin k → ℝ}
    (hbL : ∀ i z, |bL i z| ≤ 2) (hbR : ∀ j z, |bR j z| ≤ 2)
    (hdL : ∀ i z, |aL i z - bL i z| ≤ 20 * h0) (hdR : ∀ j z, |aR j z - bR j z| ≤ 20 * h0) :
    |(∑ z : Fin k, (∏ i ∈ L, bL i z) * (∏ j ∈ R, bR j z)) / (k : ℝ)| ≤ 16 ∧
    |((∑ z : Fin k, (∏ i ∈ L, aL i z) * (∏ j ∈ R, aR j z)) -
      (∑ z : Fin k, (∏ i ∈ L, bL i z) * (∏ j ∈ R, bR j z))) / (k : ℝ)| ≤ 4 * 3 ^ 4 * 20 * r := by
  have hd_le4 : L.card + R.card ≤ 4 := by
    have := Finset.card_union_of_disjoint hdisj
    have hle : (L ∪ R).card ≤ Fintype.card (Fin 4) := Finset.card_le_univ _
    simp only [Fintype.card_fin] at hle; omega
  constructor
  · rw [abs_div, abs_of_pos hkpos, div_le_iff₀ hkpos]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _z : Fin k, (16 : ℝ) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
          have hL_b : ∏ i ∈ L, |bL i z| ≤ 2 ^ L.card := by
            calc _ ≤ ∏ _i ∈ L, (2 : ℝ) := by gcongr with i _; exact hbL i z
              _ = 2 ^ L.card := Finset.prod_const _
          have hR_b : ∏ j ∈ R, |bR j z| ≤ 2 ^ R.card := by
            calc _ ≤ ∏ _j ∈ R, (2 : ℝ) := by gcongr with j _; exact hbR j z
              _ = 2 ^ R.card := Finset.prod_const _
          calc _ ≤ 2 ^ L.card * 2 ^ R.card :=
                mul_le_mul hL_b hR_b (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
            _ = 2 ^ (L.card + R.card) := by rw [← pow_add]
            _ ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hd_le4
            _ = 16 := by norm_num
      _ = 16 * (k : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · rw [abs_div, abs_of_pos hkpos, div_le_iff₀ hkpos, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _z : Fin k, (4 * 3 ^ 4 * 20 * r) := by
          refine Finset.sum_le_sum fun z _ => ?_
          let a : Fin 4 → ℝ := fun i => if i ∈ L then aL i z else aR i z
          let b : Fin 4 → ℝ := fun i => if i ∈ L then bL i z else bR i z
          have hpa : (∏ i ∈ L ∪ R, a i) = (∏ i ∈ L, aL i z) * (∏ j ∈ R, aR j z) := by
            rw [Finset.prod_union hdisj]
            congr 1
            · exact Finset.prod_congr rfl fun i hi => by simp [a, hi]
            · exact Finset.prod_congr rfl fun j hj => by simp [a, Finset.disjoint_right.1 hdisj hj]
          have hpb : (∏ i ∈ L ∪ R, b i) = (∏ i ∈ L, bL i z) * (∏ j ∈ R, bR j z) := by
            rw [Finset.prod_union hdisj]
            congr 1
            · exact Finset.prod_congr rfl fun i hi => by simp [b, hi]
            · exact Finset.prod_congr rfl fun j hj => by simp [b, Finset.disjoint_right.1 hdisj hj]
          rw [← hpa, ← hpb]
          have hdiff : ∀ i ∈ L ∪ R, |a i - b i| ≤ 20 * h0 := fun i _ => by
            dsimp only [a, b]; split_ifs
            · exact hdL i z
            · exact hdR i z
          have hb2 : ∀ i ∈ L ∪ R, |b i| ≤ 2 := fun i _ => by
            dsimp only [b]; split_ifs
            · exact hbL i z
            · exact hbR i z
          have ha3 : ∀ i ∈ L ∪ R, |a i| ≤ 3 := fun i hi => by
            have htri : |a i| ≤ |a i - b i| + |b i| := by
              simpa only [sub_add_cancel] using abs_add_le (a i - b i) (b i)
            linarith only [htri, (hdiff i hi).trans h20, hb2 i hi]
          have hP := Finset.abs_prod_sub_prod_le_of_abs_sub_le (L ∪ R) (B := 3)
            (δ := 20 * h0) ha3 (fun i hi => (hb2 i hi).trans (by norm_num)) hdiff
          rw [Finset.card_union_of_disjoint hdisj] at hP
          have h1 : ((L.card + R.card : ℕ) : ℝ) * 3 ^ (L.card + R.card - 1) ≤ 4 * 3 ^ 4 :=
            mul_le_mul (by exact_mod_cast hd_le4)
                (pow_le_pow_right₀ (by norm_num) ((Nat.sub_le _ 1).trans hd_le4))
              (by positivity) (by norm_num)
          have h2 : ((L.card + R.card : ℕ) : ℝ) * 3 ^ (L.card + R.card - 1) * (20 * h0) ≤
              4 * 3 ^ 4 * (20 * r) :=
            mul_le_mul h1 (by linarith only [hk4]) (by positivity) (by norm_num)
          linarith only [hP, h2]
      _ = 4 * 3 ^ 4 * 20 * r * (k : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private theorem abs_inv_div_pow_sub_one_le {r scaleH_v h0 C_rho : ℝ} {d : ℕ}
    (hr : 0 < r) (hh_pos : 0 < scaleH_v) (hh0_pos : 0 < h0)
    (hd_le4 : d ≤ 4) (hCr : |C_rho| * r ≤ 1 / 4) (hh_ap : |scaleH_v / h0 - 1| ≤ C_rho * r) :
    |(h0 / scaleH_v) ^ d - 1| ≤ ((d : ℝ) * 2 ^ d * 4 * |C_rho|) * r ∧
    |(h0 / scaleH_v) ^ d| ≤ 16 := by
  let R_h := scaleH_v / h0
  have hRh_err : |R_h - 1| ≤ |C_rho| * r :=
    hh_ap.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hr.le)
  have hRh_ge : 3 / 4 ≤ R_h := by linarith only [(abs_le.1 (hRh_err.trans hCr)).1]
  have hRh_pos : 0 < R_h := by linarith only [hRh_ge]
  have hinv_eq : h0 / scaleH_v = R_h⁻¹ := by dsimp only [R_h]; rw [inv_div]
  have hinv_err : |R_h⁻¹ - 1| ≤ 4 * |C_rho| * r := by
    have heq : R_h⁻¹ - 1 = (1 - R_h) / R_h := by field_simp [hRh_pos.ne']
    rw [heq, abs_div, abs_of_pos hRh_pos, abs_sub_comm]
    calc |R_h - 1| / R_h ≤ (|C_rho| * r) / (3 / 4 : ℝ) :=
          div_le_div₀ (by positivity) hRh_err (by norm_num) hRh_ge
      _ = (4 / 3 : ℝ) * (|C_rho| * r) := by ring
      _ ≤ 4 * |C_rho| * r := by
          have : (4 / 3 : ℝ) * (|C_rho| * r) ≤ 4 * (|C_rho| * r) :=
            mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (abs_nonneg _) hr.le)
          linarith only [this]
  have hinv_le2 : |R_h⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.2 hRh_pos)]
    exact (inv_le_comm₀ hRh_pos zero_lt_two).2 (by linarith only [hRh_ge, hRh_pos])
  have hP := Finset.abs_prod_sub_prod_le_of_abs_sub_le (Finset.range d)
    (f := fun _ => R_h⁻¹) (g := fun _ => (1 : ℝ)) (B := 2) (δ := 4 * |C_rho| * r)
    (fun _ _ => hinv_le2) (fun _ _ => by norm_num) (fun _ _ => hinv_err)
  simp only [Finset.prod_const, Finset.card_range, one_pow] at hP
  have hpow : (2 : ℝ) ^ (d - 1) ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  refine ⟨by
    rw [hinv_eq]
    exact hP.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg d)) (by positivity)).trans_eq (by ring)), ?_⟩
  have hh_ge : (3 / 4 : ℝ) * h0 ≤ scaleH_v := (le_div_iff₀ hh0_pos).1 hRh_ge
  have h1 : h0 / scaleH_v ≤ 4 / 3 := by rw [div_le_iff₀ hh_pos]; linarith only [hh_ge]
  have h0' : 0 ≤ h0 / scaleH_v := by positivity
  rw [abs_of_nonneg (pow_nonneg h0' d)]
  calc _ ≤ (4 / 3 : ℝ) ^ d := pow_le_pow_left₀ h0' h1 d
    _ ≤ (4 / 3 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hd_le4
    _ ≤ 16 := by norm_num

/-- Combine the scaling and higher-layer errors for one oriented reading. -/
theorem orientedRow_scale_combine {k : ℕ} (hkpos : (0 : ℝ) < (k : ℝ))
    {r massO_v scaleH_v h0 Q_all A0 Tail S_act S_tgt C_rho : ℝ} {d : ℕ}
    (hr : 0 < r) (hr2 : r ≤ 1 / 2) (hA0 : 0 < A0) (hO_pos : 0 < massO_v)
    (hh_pos : 0 < scaleH_v) (hh0_pos : 0 < h0) (hQ_ge : A0 / 2 ≤ Q_all) (hTail_nn : 0 ≤ Tail)
    (hd_le4 : d ≤ 4) (hCr : |C_rho| * r ≤ 1 / 4)
    (hO_lo : (k : ℝ) * r * (1 - r) ^ (k - 1) * Q_all ≤ massO_v)
    (hO_hi : massO_v ≤ (k : ℝ) * r * (1 - r) ^ (k - 1) * Q_all + (2 ^ k : ℝ) * r ^ 2)
    (hTail_le : Tail ≤ (2 ^ k : ℝ) * r ^ 2 * (2 * h0) ^ d)
    (hh_ap : |scaleH_v / h0 - 1| ≤ C_rho * r)
    (hStgt_le : |S_tgt / (k : ℝ)| ≤ 16)
    (hSdiff : |(S_act - S_tgt) / (k : ℝ)| ≤ 4 * 3 ^ 4 * 20 * r) :
    let C_tail : ℝ :=
      (2 ^ k : ℝ) * 2 ^ d / (((k : ℝ) * (1 / 2 : ℝ) ^ (k - 1) * (A0 / 2)) * (3 / 4 : ℝ) ^ d)
    let C_O : ℝ := (2 ^ k : ℝ) / ((k : ℝ) * (1 / 2 : ℝ) ^ (k - 1) * (A0 / 2))
    let C_h : ℝ := (d : ℝ) * 2 ^ d * 4 * |C_rho|
    |((1 - r) ^ (k - 1) * r * Q_all * h0 ^ d * S_act + Tail) / (massO_v * scaleH_v ^ d) -
        S_tgt / (k : ℝ)| ≤
      (C_tail + 16 * (C_O + 1) * 16 + 16 * C_h + 16 * (4 * 3 ^ 4 * 20)) * r := by
  intro C_tail C_O C_h
  have hr1 : r < 1 := by linarith only [hr2]
  have hkr_pos : 0 < (k : ℝ) * r := mul_pos hkpos hr
  have hQ_pos : 0 < Q_all := lt_of_lt_of_le (half_pos hA0) hQ_ge
  have h1r_ge : 1 / 2 ≤ 1 - r := by linarith only [hr2]
  have h1r_pos : 0 < 1 - r := by linarith only [hr2]
  have hO_ge : (k : ℝ) * r * (1 / 2 : ℝ) ^ (k - 1) * (A0 / 2) ≤ massO_v := by
    have h1 : (1 / 2 : ℝ) ^ (k - 1) ≤ (1 - r) ^ (k - 1) := pow_le_pow_left₀ (by norm_num) h1r_ge _
    have h2 : (1 / 2 : ℝ) ^ (k - 1) * (A0 / 2) ≤ (1 - r) ^ (k - 1) * Q_all :=
      mul_le_mul h1 hQ_ge (half_pos hA0).le (pow_nonneg h1r_pos.le _)
    have h3 := mul_le_mul_of_nonneg_left h2 hkr_pos.le
    linarith only [hO_lo, h3]
  have hh_ge : (3 / 4 : ℝ) * h0 ≤ scaleH_v := by
    have hCr' : |scaleH_v / h0 - 1| ≤ 1 / 4 :=
      hh_ap.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hr.le).trans hCr)
    exact (le_div_iff₀ hh0_pos).1 (by linarith only [(abs_le.1 hCr').1])
  have hTail_div : Tail / (massO_v * scaleH_v ^ d) ≤ C_tail * r := by
    have hden_ge : ((k : ℝ) * r * (1 / 2 : ℝ) ^ (k - 1) * (A0 / 2)) * ((3 / 4 : ℝ) * h0) ^ d ≤
        massO_v * scaleH_v ^ d :=
      mul_le_mul hO_ge (pow_le_pow_left₀ (by positivity) hh_ge d) (by positivity) hO_pos.le
    have hden_pos : 0 < ((k : ℝ) * r * (1 / 2 : ℝ) ^ (k - 1) * (A0 / 2)) * ((3 / 4 : ℝ) * h0) ^ d :=
      by
      positivity
    calc Tail / (massO_v * scaleH_v ^ d)
        ≤ ((2 ^ k : ℝ) * r ^ 2 * (2 * h0) ^ d) /
            (((k : ℝ) * r * (1 / 2 : ℝ) ^ (k - 1) * (A0 / 2)) * ((3 / 4 : ℝ) * h0) ^ d) :=
          div_le_div₀ (by positivity) hTail_le hden_pos hden_ge
      _ = C_tail * r := by
          dsimp only [C_tail]
          rw [mul_pow (2 : ℝ), mul_pow (3 / 4 : ℝ)]
          have hh0d : h0 ^ d ≠ 0 := pow_ne_zero d hh0_pos.ne'
          have h12 : (1 / 2 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
          have h34 : (3 / 4 : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
          field_simp [hkpos.ne', hr.ne', hh0d, h12, h34, hA0.ne']
  have hO_diff : (massO_v - (k : ℝ) * r * (1 - r) ^ (k - 1) * Q_all) / massO_v ≤ C_O * r := by
    calc _ ≤ ((2 ^ k : ℝ) * r ^ 2) / ((k : ℝ) * r * (1 / 2 : ℝ) ^ (k - 1) * (A0 / 2)) :=
          div_le_div₀ (by positivity) (by linarith only [hO_hi]) (by positivity) hO_ge
      _ = C_O * r := by
          dsimp only [C_O]
          have h12 : (1 / 2 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
          field_simp [hkpos.ne', hr.ne', h12, hA0.ne']
  obtain ⟨hfacH_err, hfacH_le16⟩ := abs_inv_div_pow_sub_one_le hr hh_pos hh0_pos hd_le4 hCr hh_ap
  exact orientedRow_combine_bound hkpos hr hr1 hO_pos hh_pos hQ_pos.le hTail_nn
    (by positivity) (by positivity) hO_lo hO_diff hTail_div hfacH_err hfacH_le16 hStgt_le hSdiff

end Percolation.BondChain.Spokes
