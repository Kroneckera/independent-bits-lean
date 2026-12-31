/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.MassLimits

/-!
# Probe activity and the screen ratio

The all-open term controls probe activation up to first order in the break rate.
It also determines the limiting ratio of the two screen miss probabilities. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

/-- In the intact-spine limit the screen is isolated exactly when all its spokes miss. -/
theorem probeMissProb_screen_tendsto {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) (sc : Fin 2) :
    Tendsto (fun r => probeMissProb (spokePathLaw r q cfg) (screenProbe sc))
      (𝓝[>] 0) (𝓝 (witnessScreenMissProd k q cfg.v sc)) := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hmain : Tendsto (fun r : ℝ => (1 - r) ^ k * witnessScreenMissProd k q cfg.v sc)
      (𝓝[>] 0) (𝓝 (witnessScreenMissProd k q cfg.v sc)) := by
    have h1 : Tendsto (fun r : ℝ => (1 - r) ^ k) (𝓝[>] 0) (𝓝 1) := by
      simpa only [sub_zero, one_pow] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hid).pow k
    simpa only [one_mul] using h1.mul_const (witnessScreenMissProd k q cfg.v sc)
  have herr : Tendsto (fun r =>
      probeMissProb (spokePathLaw r q cfg) (screenProbe sc) -
      (1 - r) ^ k * witnessScreenMissProd k q cfg.v sc) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hid.const_mul (2 ^ (k + 1) : ℝ))
    filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg]
      with r ⟨hr, _, _, _, hp⟩
    have hbias : IsBias (spokeOnlyBias r q cfg) :=
      fun pw => ⟨(hp pw.1 pw.2).1, (hp pw.1 pw.2).2.le⟩
    have hcompl : probeMissProb (spokePathLaw r q cfg) (screenProbe sc) =
        lawProb (spokePathLaw r q cfg) (probeHitEvent (screenProbe sc))ᶜ := by
      rw [probeMissProb, probeHitProb, spokePathLaw, lawProb_termLaw, lawProb_termLaw,
        ← bernProb_compl]
      rfl
    rw [hcompl, lawProb_spokePathLaw_eq_sum_spine, Real.norm_eq_abs]
    have hsplit : (Finset.univ : Finset (Fin k → Bool)) =
        {spineAllOpen k} ∪ Finset.univ.filter (fun b : Fin k → Bool => 1 ≤ numBreaks b) := by
      ext b
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        true_and, true_iff]
      by_cases h0 : numBreaks b = 0
      · exact Or.inl ((spokePath_numBreaks_eq_zero_iff b).1 h0)
      · exact Or.inr (by omega)
    have hdisj : Disjoint ({spineAllOpen k} : Finset (Fin k → Bool))
        (Finset.univ.filter fun b : Fin k → Bool => 1 ≤ numBreaks b) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_filter]
      simp [numBreaks_spineAllOpen]
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton, bernWeight_spine_eq,
      numBreaks_spineAllOpen, Nat.sub_zero, pow_zero, mul_one]
    have h0_eq : bernProb (spokeOnlyBias r q cfg)
        {s | spokePathPart k (spineAllOpen k) (fun p w => s (p, w)) ∈
          (probeHitEvent (screenProbe sc))ᶜ} = witnessScreenMissProd k q cfg.v sc := by
      let P : Fin 6 → (Fin (k + 1) → Bool) → Prop := fun p sp =>
        if p = screenProbe sc then ∀ w : Fin (k + 1), sp w = false else True
      have hset : {s : Fin 6 × Fin (k + 1) → Bool |
          spokePathPart k (spineAllOpen k) (fun p w => s (p, w)) ∈
            (probeHitEvent (screenProbe sc))ᶜ} =
          {s | ∀ p : Fin 6, P p (fun w => s (p, w))} := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, spokePath_allOpen_probeHit_iff, P]
        constructor
        · intro h p; split_ifs with hp'
          subst hp'; intro w; by_contra hf
          exact h ⟨w, Bool.eq_true_of_not_eq_false hf⟩
        · rintro hall ⟨w, hw⟩
          have := hall (screenProbe sc); simp only [↓reduceIte] at this
          rw [this w] at hw; exact Bool.false_ne_true hw
      rw [hset, spoke_block_prob]
      rw [Finset.prod_eq_single (screenProbe sc)]
      · have hs : {sp : Fin (k + 1) → Bool | P (screenProbe sc) sp} =
            {sp | ∀ w ∈ (Finset.univ : Finset (Fin (k + 1))), sp w = false} := by
          ext sp; simp only [Set.mem_ofPred_eq, Finset.mem_univ, true_imp_iff, P, ↓reduceIte]
        rw [hs, bernProb_forall_mem_false, witnessScreenMissProd]
        exact Finset.prod_congr rfl fun w _ => spokeOnlyBias_screen_eq r q cfg sc w
      · intro p _ hne
        have hs : {sp : Fin (k + 1) → Bool | P p sp} = Set.univ := by ext; simp [P, hne]
        rw [hs, bernProb_univ]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0_eq, add_sub_cancel_left]
    have hnn : 0 ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => 1 ≤ numBreaks b),
        bernWeight (fun _ : Fin k => 1 - r) b *
          bernProb (spokeOnlyBias r q cfg)
            {s | spokePathPart k b (fun p w => s (p, w)) ∈ (probeHitEvent (screenProbe sc))ᶜ} :=
      Finset.sum_nonneg fun b _ => mul_nonneg
        (bernWeight_nonneg (fun _ => ⟨sub_nonneg.mpr hr.2.le, sub_le_self _ hr.1.le⟩) b)
        (bernProb_nonneg hbias _)
    rw [abs_of_nonneg hnn]
    have hle := sum_spine_tail_le hr.1.le hr.2.le 1
      (fun b => bernProb (spokeOnlyBias r q cfg)
        {s | spokePathPart k b (fun p w => s (p, w)) ∈ (probeHitEvent (screenProbe sc))ᶜ})
      (fun b _ => bernProb_le_one hbias _) zero_le_one
    rw [pow_one, mul_one] at hle
    have h2 : (2 ^ k : ℝ) ≤ (2 ^ (k + 1) : ℝ) := by
      rw [pow_succ]; linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
    exact hle.trans (mul_le_mul_of_nonneg_right h2 hr.1.le)
  simpa only [sub_add_cancel, zero_add] using herr.add hmain

/-- The limiting ratio of screen misses is a regularization of the ninth target. -/
theorem auxV_spokePathLaw_tendsto {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) :
    Tendsto (fun r => auxV (spokePathLaw r q cfg))
      (𝓝[>] 0) (𝓝 ((cfg.v + (1 - cfg.v) * q) / (1 + q))) := by
  have hc := probeMissProb_screen_tendsto hq0 hq1 cfg 0
  have hd := probeMissProb_screen_tendsto hq0 hq1 cfg 1
  have hsum_pos : 0 < witnessScreenMissProd k q cfg.v 0 + witnessScreenMissProd k q cfg.v 1 :=
    add_pos (witnessScreenMissProd_pos hq0 (by linarith only [hq1]) cfg.hv 0)
      (witnessScreenMissProd_pos hq0 (by linarith only [hq1]) cfg.hv 1)
  have hdiv := hc.div (hc.add hd) hsum_pos.ne'
  have hval : witnessScreenMissProd k q cfg.v 0 /
      (witnessScreenMissProd k q cfg.v 0 + witnessScreenMissProd k q cfg.v 1) =
      (cfg.v + (1 - cfg.v) * q) / (1 + q) := by
    have hsplit (sc : Fin 2) : witnessScreenMissProd k q cfg.v sc =
        witnessScreenMiss q cfg.v sc 0 *
          ∏ w ∈ (Finset.univ : Finset (Fin (k + 1))).erase 0, witnessScreenMiss q cfg.v sc w :=
      (Finset.mul_prod_erase Finset.univ (witnessScreenMiss q cfg.v sc) (Finset.mem_univ 0)).symm
    have hrest (sc : Fin 2) :
        ∏ w ∈ (Finset.univ : Finset (Fin (k + 1))).erase 0, witnessScreenMiss q cfg.v sc w =
          q ^ k := by
      have hcongr :
          ∏ w ∈ (Finset.univ : Finset (Fin (k + 1))).erase 0, witnessScreenMiss q cfg.v sc w =
          ∏ w ∈ (Finset.univ : Finset (Fin (k + 1))).erase 0, q :=
        Finset.prod_congr rfl fun w hw => by
          have hne : w.val ≠ 0 := fun h => (Finset.mem_erase.1 hw).1 (Fin.ext h)
          simp [witnessScreenMiss, hne]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    rw [hsplit 0, hsplit 1, hrest 0, hrest 1]
    have h0 : witnessScreenMiss (k := k) q cfg.v 0 0 = q * (cfg.v + (1 - cfg.v) * q) := by
      simp [witnessScreenMiss]
    have h1 : witnessScreenMiss (k := k) q cfg.v 1 0 = q * (1 - cfg.v + cfg.v * q) := by
      simp [witnessScreenMiss]
    rw [h0, h1]
    have hqne : q ≠ 0 := hq0.ne'
    have hqk : q ^ k ≠ 0 := pow_ne_zero k hqne
    have hden_eq : q * (cfg.v + (1 - cfg.v) * q) * q ^ k + q * (1 - cfg.v + cfg.v * q) * q ^ k =
        (1 + q) * (q * q ^ k) := by ring
    have hnum_eq : q * (cfg.v + (1 - cfg.v) * q) * q ^ k =
        (cfg.v + (1 - cfg.v) * q) * (q * q ^ k) := by ring
    rw [hden_eq, hnum_eq]
    exact mul_div_mul_right _ _ (mul_ne_zero hqne hqk)
  rw [hval] at hdiv
  exact hdiv

private theorem probeHitProb_allOpen_eq {k : ℕ} {r q : ℝ}
    (cfg : SpokeParams k) (i : Fin 4) :
    bernProb (spokeOnlyBias r q cfg)
        {s | spokePathPart k (spineAllOpen k) (fun p w => s (p, w)) ∈
          probeHitEvent (weakProbe i)} =
      1 - witnessWeakMissProd r q cfg i := by
  let P : Fin 6 → (Fin (k + 1) → Bool) → Prop := fun p sp =>
    if p = weakProbe i then ∃ w : Fin (k + 1), sp w = true else True
  have hset : {s : Fin 6 × Fin (k + 1) → Bool |
      spokePathPart k (spineAllOpen k) (fun p w => s (p, w)) ∈ probeHitEvent (weakProbe i)} =
      {s | ∀ p : Fin 6, P p (fun w => s (p, w))} := by
    ext s; simp only [Set.mem_ofPred_eq, spokePath_allOpen_probeHit_iff, P]
    exact ⟨fun h p => by split_ifs with hp'; subst hp'; exact h,
      fun hall => by simpa [P] using hall (weakProbe i)⟩
  rw [hset, spoke_block_prob, Finset.prod_eq_single (weakProbe i)]
  · have hs : {sp : Fin (k + 1) → Bool | P (weakProbe i) sp} =
        {sp | ∃ w ∈ (Finset.univ : Finset (Fin (k + 1))), sp w = true} := by ext; simp [P]
    rw [hs, hit_prob, witnessWeakMissProd]
  · intro p _ hne
    have hs : {sp : Fin (k + 1) → Bool | P p sp} = Set.univ := by ext; simp [P, hne]
    rw [hs, bernProb_univ]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem probeHitProb_div_h0_approx {k : ℕ} {r q : ℝ}
    (cfg : SpokeParams k) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hk4 : ((k : ℝ) * r) ^ 4 ≤ r)
    (hd1 : ∀ i : Fin 4, witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r) ≤ 1)
    (hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1) (i : Fin 4)
    (hQw1 : |1 - witnessWeakMissProd r q cfg i -
      ((k : ℝ) * r) ^ 4 * (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r))| ≤
      4 * ((k : ℝ) * r) ^ 8) :
    |probeHitProb (spokePathLaw r q cfg) (weakProbe i) / ((k : ℝ) * r) ^ 4 -
      (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r))| ≤
      (2 * (k : ℝ) + 4 + 2 ^ (k + 1)) * r := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  have hbias : IsBias (spokeOnlyBias r q cfg) :=
    fun pw => ⟨(hp pw.1 pw.2).1, (hp pw.1 pw.2).2.le⟩
  have hkr_pos : 0 < (k : ℝ) * r := mul_pos hkpos hr.1
  have hh0_pos : 0 < ((k : ℝ) * r) ^ 4 := pow_pos hkr_pos 4
  set bi : ℝ := 1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)
  have hbi_ge1 : 1 ≤ bi := by
      linarith only [witnessShiftD_nonneg (u := cfg.u ⟨i.val, by omega⟩) hkr_pos.le]
  have hbi_le2 : bi ≤ 2 := by linarith only [hd1 i]
  rw [probeHitProb, lawProb_spokePathLaw_eq_sum_spine]
  have hsplit : (Finset.univ : Finset (Fin k → Bool)) =
      {spineAllOpen k} ∪ Finset.univ.filter (fun b : Fin k → Bool => 1 ≤ numBreaks b) := by
    ext b
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      true_and, true_iff]
    by_cases h0 : numBreaks b = 0
    · exact Or.inl ((spokePath_numBreaks_eq_zero_iff b).1 h0)
    · exact Or.inr (by omega)
  have hdisj : Disjoint ({spineAllOpen k} : Finset (Fin k → Bool))
      (Finset.univ.filter fun b : Fin k → Bool => 1 ≤ numBreaks b) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_filter]; simp [numBreaks_spineAllOpen]
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton, bernWeight_spine_eq,
    numBreaks_spineAllOpen, Nat.sub_zero, pow_zero, mul_one,
    probeHitProb_allOpen_eq cfg i]
  set T := ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => 1 ≤ numBreaks b),
      bernWeight (fun _ : Fin k => 1 - r) b *
        bernProb (spokeOnlyBias r q cfg)
          {s | spokePathPart k b (fun p w => s (p, w)) ∈ probeHitEvent (weakProbe i)}
  have htail_nn : 0 ≤ T := Finset.sum_nonneg fun b _ => mul_nonneg
    (bernWeight_nonneg (fun _ => ⟨sub_nonneg.mpr hr.2.le, sub_le_self _ hr.1.le⟩) b)
    (bernProb_nonneg hbias _)
  have htail_le : T ≤ (2 ^ k : ℝ) * r * (((k : ℝ) * r) ^ 4 * bi) := by
    have h := sum_spine_tail_le hr.1.le hr.2.le 1
      (fun b => bernProb (spokeOnlyBias r q cfg)
        {s | spokePathPart k b (fun p w => s (p, w)) ∈ probeHitEvent (weakProbe i)})
      (fun b _ => by
        have hreq := required_spokes_le hbias b (probeHitEvent (weakProbe i)) {weakProbe i}
          (fun π hπ p hp' => by rw [Finset.mem_singleton.1 hp']; exact hπ)
        rw [Finset.prod_singleton] at hreq
        have hsum : ∑ w : Fin (k + 1), spokeOnlyBias r q cfg (weakProbe i, w) =
            ((k : ℝ) * r) ^ 4 * bi := by
          simp_rw [spokeOnlyBias_weak_eq]
          rw [← Finset.mul_sum, sum_witnessSpokeWeight cfg.hk, mul_one]
        rwa [hsum] at hreq) (by positivity)
    rwa [pow_one] at h
  have h1r_err : |((1 - r) ^ k - 1)| ≤ (k : ℝ) * r := by
    have hber : 1 - (k : ℝ) * r ≤ (1 - r) ^ k := by
      have h1 := one_add_mul_le_pow (a := -r) (by linarith only [hr.2] : (-2 : ℝ) ≤ -r) k
      have h2 : (1 + -r) ^ k = (1 - r) ^ k := by ring
      linarith only [h1, h2]
    have hle1 : (1 - r) ^ k ≤ 1 := pow_le_one₀ (by linarith only [hr.2]) (by linarith only [hr.1])
    rw [abs_le]; exact ⟨by linarith only [hber],
        by linarith only [hle1, mul_nonneg (Nat.cast_nonneg k) hr.1.le]⟩
  have hsplit_eq : ((1 - r) ^ k * (1 - witnessWeakMissProd r q cfg i) + T) /
      ((k : ℝ) * r) ^ 4 - bi =
      (1 - r) ^ k * ((1 - witnessWeakMissProd r q cfg i - ((k : ℝ) * r) ^ 4 * bi) /
        ((k : ℝ) * r) ^ 4) + ((1 - r) ^ k - 1) * bi + T / ((k : ℝ) * r) ^ 4 := by
    have halg : ∀ a b c d e : ℝ, d ≠ 0 →
        (a * b + c) / d - e = a * ((b - d * e) / d) + (a - 1) * e + c / d := fun a b c d e hd => by
      field_simp [hd]; ring
    exact halg _ _ _ _ _ hh0_pos.ne'
  rw [hsplit_eq]
  have h1 : |(1 - r) ^ k * ((1 - witnessWeakMissProd r q cfg i -
      ((k : ℝ) * r) ^ 4 * bi) / ((k : ℝ) * r) ^ 4)| ≤ 4 * r := by
    rw [abs_mul, abs_div, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hr.2.le) k), abs_of_pos hh0_pos]
    have h1r1 : (1 - r) ^ k ≤ 1 := pow_le_one₀ (by linarith only [hr.2]) (by linarith only [hr.1])
    have hdiv : |1 - witnessWeakMissProd r q cfg i - ((k : ℝ) * r) ^ 4 * bi| /
        ((k : ℝ) * r) ^ 4 ≤ 4 * ((k : ℝ) * r) ^ 4 := by
      calc _ ≤ (4 * ((k : ℝ) * r) ^ 8) / ((k : ℝ) * r) ^ 4 :=
            div_le_div_of_nonneg_right hQw1 hh0_pos.le
        _ = 4 * ((k : ℝ) * r) ^ 4 := by
            have : ((k : ℝ) * r) ^ 8 = ((k : ℝ) * r) ^ 4 * ((k : ℝ) * r) ^ 4 := by ring
            rw [this]; field_simp [hh0_pos.ne']
    calc _ ≤ 1 * (4 * ((k : ℝ) * r) ^ 4) :=
          mul_le_mul h1r1 hdiv (div_nonneg (abs_nonneg _) hh0_pos.le) zero_le_one
      _ ≤ 4 * r := by linarith only [hk4]
  have h2 : |((1 - r) ^ k - 1) * bi| ≤ 2 * (k : ℝ) * r := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hbi_ge1] : 0 ≤ bi)]
    calc _ ≤ ((k : ℝ) * r) * 2 :=
          mul_le_mul h1r_err hbi_le2 (by linarith only [hbi_ge1]) (by positivity)
      _ = 2 * (k : ℝ) * r := by ring
  have h3 : |T / ((k : ℝ) * r) ^ 4| ≤ 2 ^ (k + 1) * r := by
    rw [abs_of_nonneg (div_nonneg htail_nn hh0_pos.le)]
    calc T / ((k : ℝ) * r) ^ 4 ≤ ((2 ^ k : ℝ) * r * (((k : ℝ) * r) ^ 4 * bi)) / ((k : ℝ) * r) ^ 4 :=
          div_le_div_of_nonneg_right htail_le hh0_pos.le
      _ = (2 ^ k : ℝ) * r * bi := by field_simp [hh0_pos.ne']
      _ ≤ (2 ^ k : ℝ) * r * 2 :=
          mul_le_mul_of_nonneg_left hbi_le2 (mul_nonneg (pow_nonneg (by norm_num) k) hr.1.le)
      _ = (2 ^ (k + 1) : ℝ) * r := by rw [pow_succ]; ring
  calc _ ≤ |(1 - r) ^ k * ((1 - witnessWeakMissProd r q cfg i -
          ((k : ℝ) * r) ^ 4 * bi) / ((k : ℝ) * r) ^ 4) + ((1 - r) ^ k - 1) * bi| +
          |T / ((k : ℝ) * r) ^ 4| := abs_add_le _ _
    _ ≤ |(1 - r) ^ k * ((1 - witnessWeakMissProd r q cfg i -
          ((k : ℝ) * r) ^ 4 * bi) / ((k : ℝ) * r) ^ 4)| + |((1 - r) ^ k - 1) * bi| +
          |T / ((k : ℝ) * r) ^ 4| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 4 * r + 2 * (k : ℝ) * r + 2 ^ (k + 1) * r := by linarith only [h1, h2, h3]
    _ = (2 * (k : ℝ) + 4 + 2 ^ (k + 1)) * r := by ring

/-- The normalized weak activity follows its calibrated shift up to linear error. -/
theorem probeHitProb_weak_approx {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) (i : Fin 4) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |probeHitProb (spokePathLaw r q cfg) (weakProbe i) /
          scaleH (spokePathLaw r q cfg) -
        (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r))| ≤ C * r := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  obtain ⟨_, hpos, _, C_rho, hrho⟩ :=
    ratioRho_and_scaleH_spokePathLaw_approx hq0 hq1 cfg
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hr_small : ∀ᶠ r in 𝓝[>] (0 : ℝ), C_rho * r ≤ 1 / 2 := by
    have ht : Tendsto (fun r : ℝ => C_rho * r) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hid.const_mul C_rho
    exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hr_k4 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ((k : ℝ) * r) ^ 4 ≤ r := by
    have ht : Tendsto (fun r : ℝ => (k : ℝ) ^ 4 * r ^ 3) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_pow (by norm_num : 3 ≠ 0),
          mul_zero] using (hid.pow 3).const_mul ((k : ℝ) ^ 4)
    filter_upwards [self_mem_nhdsWithin, ht.eventually (Iic_mem_nhds zero_lt_one)] with r hr0 h3
    have hr0' : 0 < r := hr0
    have : ((k : ℝ) * r) ^ 4 = ((k : ℝ) ^ 4 * r ^ 3) * r := by ring
    rw [this]; exact mul_le_of_le_one_left hr0'.le h3
  refine ⟨4 * (2 * (k : ℝ) + 4 + 2 ^ (k + 1) + 4 * |C_rho|), ?_⟩
  filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg,
    witnessWeakMissProd_approx hq0 hq1 cfg i,
    hpos, hrho, hr_small,
      hr_k4] with r ⟨hr, hd1, _, _, hp⟩ ⟨hQw1, _⟩ ⟨hA_pos, hO_pos⟩ ⟨_, hh_ap⟩ hCr hk4
  have hkr_pos : 0 < (k : ℝ) * r := mul_pos hkpos hr.1
  have hh0_pos : 0 < ((k : ℝ) * r) ^ 4 := pow_pos hkr_pos 4
  have hh_pos : 0 < scaleH (spokePathLaw r q cfg) := scaleH_pos hA_pos hO_pos
  set bi : ℝ := 1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)
  have hbi_ge1 : 1 ≤ bi := by
      linarith only [witnessShiftD_nonneg (u := cfg.u ⟨i.val, by omega⟩) hkr_pos.le]
  have hbi_le2 : bi ≤ 2 := by linarith only [hd1 i]
  have hp_h0 := probeHitProb_div_h0_approx cfg hr hk4 hd1 hp i hQw1
  set P := probeHitProb (spokePathLaw r q cfg) (weakProbe i)
  set R_h := scaleH (spokePathLaw r q cfg) / ((k : ℝ) * r) ^ 4
  have hRh_ge : (1 / 2 : ℝ) ≤ R_h := by linarith only [(abs_le.1 (hh_ap.trans hCr)).1]
  have hRh_pos : 0 < R_h := by linarith only [hRh_ge]
  have hrew : P / scaleH (spokePathLaw r q cfg) - bi =
      ((P / ((k : ℝ) * r) ^ 4 - bi) - bi * (R_h - 1)) / R_h := by
    have halg : ∀ x h h0 b : ℝ, h ≠ 0 → h0 ≠ 0 →
        x / h - b = ((x / h0 - b) - b * (h / h0 - 1)) / (h / h0) := fun x h h0 b hh hh0 => by
      field_simp [hh, hh0]; ring
    exact halg P _ _ bi hh_pos.ne' hh0_pos.ne'
  rw [hrew, abs_div, abs_of_pos hRh_pos]
  have hnum : |(P / ((k : ℝ) * r) ^ 4 - bi) - bi * (R_h - 1)| ≤
      (2 * (k : ℝ) + 4 + 2 ^ (k + 1) + 2 * |C_rho|) * r := by
    have hab : |(P / ((k : ℝ) * r) ^ 4 - bi) - bi * (R_h - 1)| ≤
        |P / ((k : ℝ) * r) ^ 4 - bi| + |bi * (R_h - 1)| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (P / ((k : ℝ) * r) ^ 4 - bi) 0 (bi * (R_h - 1))
    have hmul : |bi * (R_h - 1)| ≤ 2 * (|C_rho| * r) := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hbi_ge1])]
      have hCr' : |R_h - 1| ≤ |C_rho| * r :=
        hh_ap.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hr.1.le)
      exact mul_le_mul hbi_le2 hCr' (abs_nonneg _) zero_le_two
    linarith only [hp_h0, hab, hmul]
  have hr_pos' : 0 < r := hr.1
  calc _ ≤ ((2 * (k : ℝ) + 4 + 2 ^ (k + 1) + 2 * |C_rho|) * r) / (1 / 2 : ℝ) :=
        div_le_div₀ (by positivity) hnum (by norm_num) hRh_ge
    _ = (2 * (2 * (k : ℝ) + 4 + 2 ^ (k + 1) + 2 * |C_rho|)) * r := by ring
    _ ≤ 4 * (2 * (k : ℝ) + 4 + 2 ^ (k + 1) + 4 * |C_rho|) * r := by
        have h1 : 2 * (2 * (k : ℝ) + 4 + 2 ^ (k + 1) + 2 * |C_rho|) ≤
            4 * (2 * (k : ℝ) + 4 + 2 ^ (k + 1) + 4 * |C_rho|) := by
          have : (0 : ℝ) ≤ (2 ^ (k + 1) : ℝ) := by positivity
          linarith only [hkpos, this, abs_nonneg C_rho]
        exact mul_le_mul_of_nonneg_right h1 hr.1.le

/-- Activity calibration realizes the first four auxiliary readings. -/
theorem auxU_first4_tendsto {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) (i : Fin 4) :
    Tendsto (fun r => probeHitProb (spokePathLaw r q cfg) (weakProbe i) /
        scaleH (spokePathLaw r q cfg) - 1) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r => auxU (spokePathLaw r q cfg) ⟨i.val, by omega⟩)
      (𝓝[>] 0) (𝓝 (cfg.u ⟨i.val, by omega⟩)) := by
  obtain ⟨_, _, _, C_rho, hrho⟩ :=
    ratioRho_and_scaleH_spokePathLaw_approx hq0 hq1 cfg
  obtain ⟨C_p, hp_ap⟩ := probeHitProb_weak_approx hq0 hq1 cfg i
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hrho_lim : Tendsto (fun r => ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r))
      (𝓝[>] 0) (𝓝 1) := by
    have hdiff :
        Tendsto (fun r => ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r) - 1)
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hid.const_mul C_rho)
      filter_upwards [hrho] with r ⟨h1, _⟩; exact h1
    simpa only [sub_add_cancel, zero_add] using hdiff.add (tendsto_const_nhds (x := (1 : ℝ)))
  have h1 : Tendsto (fun r => probeHitProb (spokePathLaw r q cfg) (weakProbe i) /
      scaleH (spokePathLaw r q cfg) - 1) (𝓝[>] 0) (𝓝 0) := by
    have hD := witnessShiftD_tendsto_zero (k := k) (u := cfg.u ⟨i.val, by omega⟩)
    have herr :
        Tendsto (fun r => (probeHitProb (spokePathLaw r q cfg) (weakProbe i) /
        scaleH (spokePathLaw r q cfg) - 1) -
        witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hid.const_mul C_p)
      filter_upwards [hp_ap] with r hr'
      rw [Real.norm_eq_abs]; convert hr' using 2; ring
    simpa only [sub_add_cancel, zero_add] using herr.add hD
  refine ⟨h1, ?_⟩
  have hratio := witnessShiftD_ratio_tendsto cfg.hk (cfg.hu ⟨i.val, by omega⟩) zero_lt_one
    (f := fun r => probeHitProb (spokePathLaw r q cfg) (weakProbe i) /
      scaleH (spokePathLaw r q cfg) - 1) hrho_lim
    ⟨fun _ => 1, tendsto_const_nhds, C_p, by
      filter_upwards [hp_ap] with r hr'
      simp only [one_mul]
      convert hr' using 2; ring⟩
  refine hratio.congr fun r => ?_
  simp only [auxU, i.isLt, ↓reduceDIte, one_pow, one_mul]

end Percolation.BondChain.Spokes
