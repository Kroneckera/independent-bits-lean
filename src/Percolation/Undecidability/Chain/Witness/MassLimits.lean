/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.BreakCases
public import Percolation.Undecidability.Chain.Witness.Weights

/-!
# Reference masses and weak normalization

The anchor mass is the all-open spine term with no spokes. The discrete mass starts
at one break, so the normalized ratio is asymptotic to the total break rate. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

/-- Probability of missing every junction at one screen. -/
noncomputable def witnessScreenMissProd (k : ℕ) (q vStar : ℝ) (sc : Fin 2) : ℝ :=
  ∏ w : Fin (k + 1), witnessScreenMiss q vStar sc w

/-- Probability of closing every spoke at one weak probe. -/
noncomputable def witnessWeakMissProd {k : ℕ} (r q : ℝ) (cfg : SpokeParams k) (i : Fin 4) : ℝ :=
  ∏ w : Fin (k + 1), (1 - spokeOnlyBias r q cfg (weakProbe i, w))

/-- Probability of closing every spoke of the path. -/
noncomputable def witnessAllMissProd {k : ℕ} (r q : ℝ) (cfg : SpokeParams k) : ℝ :=
  ∏ p : Fin 6, ∏ w : Fin (k + 1), (1 - spokeOnlyBias r q cfg (p, w))

/-- Factor a product over all probes into weak and screen factors. -/
theorem prod_fin6_split (f : Fin 6 → ℝ) :
    ∏ p : Fin 6, f p = (∏ i : Fin 4, f (weakProbe i)) * (∏ sc : Fin 2, f (screenProbe sc)) := by
  rw [Fin.prod_univ_add (a := 4) (b := 2) f]
  congr 1

/-- Split the reference product into weak misses and the two screen misses. -/
theorem witnessAllMissProd_eq {k : ℕ} (r q : ℝ) (cfg : SpokeParams k) :
    witnessAllMissProd r q cfg =
      (∏ i : Fin 4, witnessWeakMissProd r q cfg i) *
        (witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1) := by
  rw [witnessAllMissProd, prod_fin6_split, Fin.prod_univ_two]
  congr 1
  congr 1
  · exact Finset.prod_congr rfl fun w _ => spokeOnlyBias_screen_eq r q cfg 0 w
  · exact Finset.prod_congr rfl fun w _ => spokeOnlyBias_screen_eq r q cfg 1 w

/-- A positive screen scale gives positive probability of missing every junction. -/
theorem witnessScreenMissProd_pos {k : ℕ} {q vStar : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hv : vStar ∈ Set.Icc (0 : ℝ) 1) (sc : Fin 2) :
    0 < witnessScreenMissProd k q vStar sc :=
  Finset.prod_pos fun w _ =>
    lt_of_lt_of_le (sq_pos_of_pos hq0) (witnessScreenMiss_bounds hq0 hq1 hv sc w).1

/-- First-order expansion of a weak probe's miss probability, with a quadratic error. -/
theorem witnessWeakMissProd_approx {k : ℕ} {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1 / 2) (cfg : SpokeParams k)
    (i : Fin 4) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |1 - witnessWeakMissProd r q cfg i -
        ((k : ℝ) * r) ^ 4 * (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r))| ≤
        4 * ((k : ℝ) * r) ^ 8 ∧
      |witnessWeakMissProd r q cfg i - 1| ≤ 4 * ((k : ℝ) * r) ^ 4 := by
  filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg]
    with r ⟨hr, hd1, _, h4, hp⟩
  have hkr0 : 0 ≤ (k : ℝ) * r := mul_nonneg (Nat.cast_nonneg k) hr.1.le
  have hd0 : 0 ≤ witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r) :=
    witnessShiftD_nonneg hkr0
  have hsum : ∑ w : Fin (k + 1), spokeOnlyBias r q cfg (weakProbe i, w) =
      ((k : ℝ) * r) ^ 4 * (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) := by
    simp_rw [spokeOnlyBias_weak_eq]
    rw [← Finset.mul_sum, sum_witnessSpokeWeight cfg.hk, mul_one]
  have hprod := abs_one_sub_prod_sub_sum_le (Finset.univ : Finset (Fin (k + 1)))
    (x := fun w : Fin (k + 1) => spokeOnlyBias r q cfg (weakProbe i, w))
    (fun w _ => (hp (weakProbe i) w).1) (fun w _ => (hp (weakProbe i) w).2.le)
  rw [hsum] at hprod
  have hbi_le : 1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r) ≤ 2 := by
    linarith only [hd1 i]
  have hsq : (((k : ℝ) * r) ^ 4 * (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r))) ^ 2 ≤
      4 * ((k : ℝ) * r) ^ 8 := by
    rw [mul_pow]
    have hpow8 : (((k : ℝ) * r) ^ 4) ^ 2 = ((k : ℝ) * r) ^ 8 := by ring
    rw [hpow8]
    have hb2 : (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) ^ 2 ≤ 4 := by
      have : (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) ^ 2 ≤ (2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hd0]) hbi_le 2
      linarith only [this]
    calc ((k : ℝ) * r) ^ 8 * (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) ^ 2
        ≤ ((k : ℝ) * r) ^ 8 * 4 := mul_le_mul_of_nonneg_left hb2 (pow_nonneg hkr0 8)
      _ = 4 * ((k : ℝ) * r) ^ 8 := by ring
  have h1 : |1 - witnessWeakMissProd r q cfg i -
      ((k : ℝ) * r) ^ 4 * (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r))| ≤
      4 * ((k : ℝ) * r) ^ 8 := hprod.trans hsq
  refine ⟨h1, ?_⟩
  have habs := abs_le.1 h1
  have hkr4_nn : 0 ≤ ((k : ℝ) * r) ^ 4 := pow_nonneg hkr0 4
  have hpow8_le : ((k : ℝ) * r) ^ 8 ≤ (1 / 4 : ℝ) * ((k : ℝ) * r) ^ 4 := by
    have : ((k : ℝ) * r) ^ 8 = ((k : ℝ) * r) ^ 4 * ((k : ℝ) * r) ^ 4 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h4 hkr4_nn
  have hterm_nn :
      0 ≤ ((k : ℝ) * r) ^ 4 * (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) :=
    mul_nonneg hkr4_nn (by linarith only [hd0])
  have hterm_le : ((k : ℝ) * r) ^ 4 * (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) ≤
      2 * ((k : ℝ) * r) ^ 4 := by
    calc _ ≤ ((k : ℝ) * r) ^ 4 * 2 := mul_le_mul_of_nonneg_left hbi_le hkr4_nn
      _ = 2 * ((k : ℝ) * r) ^ 4 := by ring
  rw [abs_le]
  constructor <;> linarith only [habs, hkr4_nn, hpow8_le, hterm_le, hterm_nn]

private theorem massA_spokePathLaw_eq {k : ℕ} (r q : ℝ) (cfg : SpokeParams k) :
    massA (spokePathLaw r q cfg) =
      (1 - r) ^ k * witnessAllMissProd r q cfg := by
  have hsing : massA (spokePathLaw r q cfg) =
      lawProb (spokePathLaw r q cfg) {anchorPairPart} := by
    rw [massA, lawProb_singleton]
  rw [hsing, lawProb_spokePathLaw_eq_sum_spine, Finset.sum_eq_single (spineAllOpen k)]
  · rw [bernWeight_spine_eq, numBreaks_spineAllOpen, Nat.sub_zero, pow_zero, mul_one]
    congr 1
    have hset : {s : Fin 6 × Fin (k + 1) → Bool |
        spokePathPart k (spineAllOpen k) (fun p w => s (p, w)) ∈ ({anchorPairPart} : Set _)} =
        {s | ∀ p : Fin 6, ∀ w : Fin (k + 1), s (p, w) = false} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, spokePath_anchorPair_iff, true_and]
    rw [hset, spoke_block_prob (P := fun _ sp => ∀ w : Fin (k + 1), sp w = false)]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hset_univ : {sp : Fin (k + 1) → Bool | ∀ w : Fin (k + 1), sp w = false} =
        {sp | ∀ w ∈ (Finset.univ : Finset (Fin (k + 1))), sp w = false} := by ext; simp
    rw [hset_univ, bernProb_forall_mem_false]
  · intro b _ hb
    have hempty : {s : Fin 6 × Fin (k + 1) → Bool |
        spokePathPart k b (fun p w => s (p, w)) ∈ ({anchorPairPart} : Set _)} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        spokePath_anchorPair_iff]
      rintro ⟨h1, _⟩; exact hb h1
    rw [hempty, bernProb_empty, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The single-break contribution bounds the discrete mass up to a quadratic remainder. -/
theorem massO_spokePathLaw_bounds {k : ℕ} {r q : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (cfg : SpokeParams k)
    (hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1) :
    (k : ℝ) * r * (1 - r) ^ (k - 1) * witnessAllMissProd r q cfg ≤
      massO (spokePathLaw r q cfg) ∧
    massO (spokePathLaw r q cfg) ≤
      (k : ℝ) * r * (1 - r) ^ (k - 1) * witnessAllMissProd r q cfg +
        (2 ^ k : ℝ) * r ^ 2 := by
  have hsing : massO (spokePathLaw r q cfg) =
      lawProb (spokePathLaw r q cfg) {(⊥ : Setoid (Fin 8))} := by
    rw [massO, lawProb_singleton]
  rw [hsing, lawProb_spokePathLaw_eq_sum_spine]
  rw [sum_univ_split_0_1_2]
  have h0 : ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => numBreaks b = 0),
      bernWeight (fun _ : Fin k => 1 - r) b *
        bernProb (spokeOnlyBias r q cfg)
          {s | spokePathPart k b (fun p w => s (p, w)) ∈ ({⊥} : Set _)} = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    have hba : b = spineAllOpen k :=
      (spokePath_numBreaks_eq_zero_iff b).1 (Finset.mem_filter.1 hb).2
    subst hba
    have hempty : {s : Fin 6 × Fin (k + 1) → Bool |
        spokePathPart k (spineAllOpen k) (fun p w => s (p, w)) ∈ ({⊥} : Set _)} = ∅ := by
      ext s; simp [spokePath_not_bot_of_allOpen]
    rw [hempty, bernProb_empty, mul_zero]
  have h1 : ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => numBreaks b = 1),
      bernWeight (fun _ : Fin k => 1 - r) b *
        bernProb (spokeOnlyBias r q cfg)
          {s | spokePathPart k b (fun p w => s (p, w)) ∈ ({⊥} : Set _)} =
      (k : ℝ) * r * (1 - r) ^ (k - 1) * witnessAllMissProd r q cfg := by
    rw [sum_spine_numBreaks_eq_one]
    have hterm : ∀ z : Fin k,
        bernWeight (fun _ : Fin k => 1 - r) (spineOneBreak z) *
          bernProb (spokeOnlyBias r q cfg)
            {s | spokePathPart k (spineOneBreak z) (fun p w => s (p, w)) ∈ ({⊥} : Set _)} =
        r * (1 - r) ^ (k - 1) * witnessAllMissProd r q cfg := fun z => by
      rw [bernWeight_spine_eq, numBreaks_spineOneBreak, pow_one]
      have hset : {s : Fin 6 × Fin (k + 1) → Bool |
          spokePathPart k (spineOneBreak z) (fun p w => s (p, w)) ∈ ({⊥} : Set _)} =
          {s | ∀ p : Fin 6, ∀ w : Fin (k + 1), s (p, w) = false} := by
        ext s; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, spokePath_bot_iff_of_oneBreak]
      rw [hset, spoke_block_prob (P := fun _ sp => ∀ w : Fin (k + 1), sp w = false)]
      have hprod : ∏ p : Fin 6, bernProb (fun w => spokeOnlyBias r q cfg (p, w))
          {sp | ∀ w : Fin (k + 1), sp w = false} = witnessAllMissProd r q cfg := by
        refine Finset.prod_congr rfl fun p _ => ?_
        have hset_univ : {sp : Fin (k + 1) → Bool | ∀ w : Fin (k + 1), sp w = false} =
            {sp | ∀ w ∈ (Finset.univ : Finset (Fin (k + 1))), sp w = false} := by ext; simp
        rw [hset_univ, bernProb_forall_mem_false]
      rw [hprod]; ring
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hbias : IsBias (spokeOnlyBias r q cfg) :=
    fun pw => ⟨(hp pw.1 pw.2).1, (hp pw.1 pw.2).2.le⟩
  have h2_nn : 0 ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => 2 ≤ numBreaks b),
      bernWeight (fun _ : Fin k => 1 - r) b *
        bernProb (spokeOnlyBias r q cfg)
          {s | spokePathPart k b (fun p w => s (p, w)) ∈ ({⊥} : Set _)} :=
    Finset.sum_nonneg fun b _ => mul_nonneg
      (bernWeight_nonneg (fun _ => ⟨sub_nonneg.mpr hr.2.le, sub_le_self _ hr.1.le⟩) b)
      (bernProb_nonneg hbias _)
  have h2_le : ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => 2 ≤ numBreaks b),
      bernWeight (fun _ : Fin k => 1 - r) b *
        bernProb (spokeOnlyBias r q cfg)
          {s | spokePathPart k b (fun p w => s (p, w)) ∈ ({⊥} : Set _)} ≤ (2 ^ k : ℝ) * r ^ 2 := by
    have h := sum_spine_tail_le hr.1.le hr.2.le 2
      (fun b => bernProb (spokeOnlyBias r q cfg)
        {s | spokePathPart k b (fun p w => s (p, w)) ∈ ({⊥} : Set _)})
      (fun b _ => bernProb_le_one hbias _) zero_le_one
    simpa only [mul_one] using h
  rw [h0, zero_add, h1]
  exact ⟨by linarith only [h2_nn], by linarith only [h2_le]⟩

private theorem abs_one_add_pow4_sub_one_le {x b : ℝ} (hb : 0 ≤ b) (hx : |x| ≤ b)
    (hx2 : |x| ≤ 1 / 2) : |(1 + x) ^ 4 - 1| ≤ 16 * b := by
  have hpoly : (1 + x) ^ 4 - 1 = x * (4 + 6 * x + 4 * x ^ 2 + x ^ 3) := by ring
  rw [hpoly, abs_mul]
  have hxb := abs_le.1 hx2
  have hx2b : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ 1 / 4 := ⟨sq_nonneg x, by nlinarith only [hxb]⟩
  have hx3b : -1 / 8 ≤ x ^ 3 ∧ x ^ 3 ≤ 1 / 8 :=
      ⟨by nlinarith only [hx2b, hxb], by nlinarith only [hx2b, hxb]⟩
  have hfac : |4 + 6 * x + 4 * x ^ 2 + x ^ 3| ≤ 16 := by
    rw [abs_le]; constructor <;> linarith only [hxb, hx2b, hx3b]
  calc |x| * |4 + 6 * x + 4 * x ^ 2 + x ^ 3|
      ≤ b * 16 := mul_le_mul hx hfac (abs_nonneg _) hb
    _ = 16 * b := by ring

private theorem massA_and_massO_spokePathLaw_pos {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) :
    let A0 := witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1
    0 < A0 ∧
    Tendsto (fun r => witnessAllMissProd r q cfg) (𝓝[>] 0) (𝓝 A0) ∧
    Tendsto (fun r => massA (spokePathLaw r q cfg)) (𝓝[>] 0) (𝓝 A0) ∧
    (∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < massA (spokePathLaw r q cfg) ∧
      0 < massO (spokePathLaw r q cfg)) := by
  intro A0
  have hA0 : 0 < A0 := mul_pos (witnessScreenMissProd_pos hq0 (by linarith only [hq1]) cfg.hv 0)
    (witnessScreenMissProd_pos hq0 (by linarith only [hq1]) cfg.hv 1)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hQw_tendsto : ∀ i : Fin 4,
      Tendsto (fun r => witnessWeakMissProd r q cfg i) (𝓝[>] 0) (𝓝 1) := fun i => by
    have hkr4 : Tendsto (fun r : ℝ => 4 * ((k : ℝ) * r) ^ 4) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, zero_pow (by norm_num : 4 ≠ 0)] using
        ((hid.const_mul (k : ℝ)).pow 4).const_mul 4
    have hdiff :
        Tendsto (fun r => witnessWeakMissProd r q cfg i - 1) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hkr4
      filter_upwards [witnessWeakMissProd_approx hq0 hq1 cfg i]
        with r ⟨_, h2⟩
      exact h2
    simpa only [sub_add_cancel, zero_add] using hdiff.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hQall_tendsto :
      Tendsto (fun r => witnessAllMissProd r q cfg) (𝓝[>] 0) (𝓝 A0) := by
    simp_rw [witnessAllMissProd_eq]
    have hprod : Tendsto (fun r => ∏ i : Fin 4, witnessWeakMissProd r q cfg i)
        (𝓝[>] 0) (𝓝 1) := by
      simp_rw [Fin.prod_univ_four]
      simpa only [mul_one] using
        (((hQw_tendsto 0).mul (hQw_tendsto 1)).mul (hQw_tendsto 2)).mul (hQw_tendsto 3)
    simpa only [one_mul] using hprod.mul_const A0
  have hmassA_tendsto :
      Tendsto (fun r => massA (spokePathLaw r q cfg)) (𝓝[>] 0) (𝓝 A0) := by
    simp_rw [massA_spokePathLaw_eq]
    have h1r : Tendsto (fun r : ℝ => (1 - r) ^ k) (𝓝[>] 0) (𝓝 1) := by
      simpa only [sub_zero, one_pow] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hid).pow k
    simpa only [one_mul] using h1r.mul hQall_tendsto
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < massA (spokePathLaw r q cfg) ∧
      0 < massO (spokePathLaw r q cfg) := by
    filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg,
      hQall_tendsto.eventually (Ioi_mem_nhds (half_lt_self hA0))] with r ⟨hr, _, _, _, hp⟩ hQ
    have hA : 0 < massA (spokePathLaw r q cfg) := by
      rw [massA_spokePathLaw_eq]
      exact mul_pos (pow_pos (sub_pos.2 hr.2) k) (lt_trans (half_pos hA0) hQ)
    have hO : 0 < massO (spokePathLaw r q cfg) := by
      have hlb := (massO_spokePathLaw_bounds hr cfg hp).1
      have hlb_pos :
          0 < (k : ℝ) * r * (1 - r) ^ (k - 1) * witnessAllMissProd r q cfg :=
        mul_pos (mul_pos (mul_pos hkpos hr.1) (pow_pos (sub_pos.2 hr.2) (k - 1)))
          (lt_trans (half_pos hA0) hQ)
      exact lt_of_lt_of_le hlb_pos hlb
    exact ⟨hA, hO⟩
  exact ⟨hA0, hQall_tendsto, hmassA_tendsto, hpos⟩

private theorem ratioRho_spokePathLaw_hi_le {k : ℕ} {r q A0 : ℝ}
    (cfg : SpokeParams k)
    (hA0 : 0 < A0) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hr2 : r ≤ 1 / 2)
    (hQ : A0 / 2 < witnessAllMissProd r q cfg)
    (hA_eq : massA (spokePathLaw r q cfg) =
      (1 - r) ^ k * witnessAllMissProd r q cfg)
    (hA_pos : 0 < massA (spokePathLaw r q cfg))
    (hO_hi : massO (spokePathLaw r q cfg) ≤
      (k : ℝ) * r * (1 - r) ^ (k - 1) * witnessAllMissProd r q cfg +
        (2 ^ k : ℝ) * r ^ 2)
    (hmain_div : ((k : ℝ) * r * (1 - r) ^ (k - 1) * witnessAllMissProd r q cfg) /
      (massA (spokePathLaw r q cfg) * ((k : ℝ) * r)) = (1 - r)⁻¹) :
    ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r) ≤
      (1 - r)⁻¹ + ((2 ^ k : ℝ) / ((k : ℝ) * (A0 / 2) * (1 / 2) ^ k)) * r := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  have h1r : 1 / 2 ≤ 1 - r := by linarith only [hr2]
  have h1r_pos : 0 < 1 - r := by linarith only [hr2]
  have hkr_pos : 0 < (k : ℝ) * r := mul_pos hkpos hr.1
  have hA_ge : (1 / 2 : ℝ) ^ k * (A0 / 2) ≤ massA (spokePathLaw r q cfg) := by
    rw [hA_eq]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) h1r k) hQ.le (half_pos hA0).le
      (pow_nonneg h1r_pos.le k)
  have hden_pos : 0 < ((1 / 2 : ℝ) ^ k * (A0 / 2)) * ((k : ℝ) * r) :=
    mul_pos (mul_pos (pow_pos (by norm_num) k) (half_pos hA0)) hkr_pos
  have hrem : ((2 ^ k : ℝ) * r ^ 2) /
      (massA (spokePathLaw r q cfg) * ((k : ℝ) * r)) ≤
      ((2 ^ k : ℝ) / ((k : ℝ) * (A0 / 2) * (1 / 2) ^ k)) * r := by
    calc ((2 ^ k : ℝ) * r ^ 2) / (massA (spokePathLaw r q cfg) * ((k : ℝ) * r))
        ≤ ((2 ^ k : ℝ) * r ^ 2) / (((1 / 2 : ℝ) ^ k * (A0 / 2)) * ((k : ℝ) * r)) :=
          div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg (by norm_num) k) (sq_nonneg r))
            hden_pos (mul_le_mul_of_nonneg_right hA_ge hkr_pos.le)
      _ = ((2 ^ k : ℝ) / ((k : ℝ) * (A0 / 2) * (1 / 2) ^ k)) * r := by
          field_simp [hkpos.ne', hr.1.ne', (half_pos hA0).ne',
            (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k).ne']
  rw [ratioRho, div_div]
  calc massO (spokePathLaw r q cfg) /
        (massA (spokePathLaw r q cfg) * ((k : ℝ) * r))
      ≤ ((k : ℝ) * r * (1 - r) ^ (k - 1) * witnessAllMissProd r q cfg +
          (2 ^ k : ℝ) * r ^ 2) /
          (massA (spokePathLaw r q cfg) * ((k : ℝ) * r)) :=
        div_le_div_of_nonneg_right hO_hi (mul_pos hA_pos hkr_pos).le
    _ = (1 - r)⁻¹ + ((2 ^ k : ℝ) * r ^ 2) /
          (massA (spokePathLaw r q cfg) * ((k : ℝ) * r)) := by
        rw [add_div, hmain_div]
    _ ≤ (1 - r)⁻¹ + ((2 ^ k : ℝ) / ((k : ℝ) * (A0 / 2) * (1 / 2) ^ k)) * r :=
        add_le_add_right hrem _

private theorem ratioRho_spokePathLaw_abs_le {k : ℕ} {r q A0 : ℝ}
    (cfg : SpokeParams k)
    (hA0 : 0 < A0) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hr2 : r ≤ 1 / 2)
    (hQ : A0 / 2 < witnessAllMissProd r q cfg)
    (hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1) :
    |ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r) - 1| ≤
      (2 + (2 ^ k : ℝ) / ((k : ℝ) * (A0 / 2) * (1 / 2) ^ k)) * r := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  have h1r_pos : 0 < 1 - r := by linarith only [hr2]
  have hQ_pos : 0 < witnessAllMissProd r q cfg := lt_trans (half_pos hA0) hQ
  have hA_eq := massA_spokePathLaw_eq r q cfg
  have hA_pos : 0 < massA (spokePathLaw r q cfg) := by
    rw [hA_eq]; exact mul_pos (pow_pos h1r_pos k) hQ_pos
  obtain ⟨hO_lo, hO_hi⟩ := massO_spokePathLaw_bounds hr cfg hp
  have hpow_split : (1 - r) ^ k = (1 - r) * (1 - r) ^ (k - 1) := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel cfg.hk).symm
    conv_lhs => rw [hk1, pow_succ']
  have hmain_div : ((k : ℝ) * r * (1 - r) ^ (k - 1) * witnessAllMissProd r q cfg) /
      (massA (spokePathLaw r q cfg) * ((k : ℝ) * r)) = (1 - r)⁻¹ := by
    rw [hA_eq, hpow_split]
    field_simp [h1r_pos.ne', (pow_pos h1r_pos (k - 1)).ne', hQ_pos.ne', hkpos.ne', hr.1.ne']
  have hrho_lo : (1 - r)⁻¹ ≤ ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r) := by
    rw [ratioRho, div_div, ← hmain_div]
    exact div_le_div_of_nonneg_right hO_lo (mul_pos hA_pos (mul_pos hkpos hr.1)).le
  have hrho_hi :=
    ratioRho_spokePathLaw_hi_le cfg hA0 hr hr2 hQ hA_eq hA_pos hO_hi hmain_div
  have hinv_ge : 1 ≤ (1 - r)⁻¹ := (one_le_inv₀ h1r_pos).2 (by linarith only [hr.1])
  have hinv_le : (1 - r)⁻¹ ≤ 1 + 2 * r := by
    rw [inv_le_iff_one_le_mul₀ h1r_pos]
    have hdiff : (1 - r) * (1 + 2 * r) - 1 = r * (1 - 2 * r) := by ring
    have hnn : 0 ≤ r * (1 - 2 * r) := mul_nonneg hr.1.le (by linarith only [hr2])
    linarith only [hnn]
  have hC1_pos : 0 ≤ 2 + (2 ^ k : ℝ) / ((k : ℝ) * (A0 / 2) * (1 / 2) ^ k) := by positivity
  rw [abs_le]
  refine ⟨by linarith only [hrho_lo, hinv_ge, mul_nonneg hC1_pos hr.1.le], ?_⟩
  have hsum : (1 - r)⁻¹ + ((2 ^ k : ℝ) / ((k : ℝ) * (A0 / 2) * (1 / 2) ^ k)) * r - 1 ≤
      (2 + (2 ^ k : ℝ) / ((k : ℝ) * (A0 / 2) * (1 / 2) ^ k)) * r := by linarith only [hinv_le]
  linarith only [hrho_hi, hinv_le]

/-- Both normalized scales have a relative error at most linear in the break rate. -/
theorem ratioRho_and_scaleH_spokePathLaw_approx {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) :
    let A0 := witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1
    0 < A0 ∧
    (∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < massA (spokePathLaw r q cfg) ∧
      0 < massO (spokePathLaw r q cfg)) ∧
    Tendsto (fun r => massA (spokePathLaw r q cfg)) (𝓝[>] 0) (𝓝 A0) ∧
    (∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r) - 1| ≤ C * r ∧
      |scaleH (spokePathLaw r q cfg) / ((k : ℝ) * r) ^ 4 - 1| ≤ C * r) := by
  intro A0
  obtain ⟨hA0, hQall_tendsto, hmassA_tendsto, hpos⟩ :=
    massA_and_massO_spokePathLaw_pos hq0 hq1 cfg
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine ⟨hA0, hpos, hmassA_tendsto, ?_⟩
  let C1 : ℝ := 2 + (2 ^ k : ℝ) / ((k : ℝ) * (A0 / 2) * (1 / 2) ^ k)
  refine ⟨16 * (C1 + 1), ?_⟩
  have hr_half : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 / 2 :=
    hid.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hr_C1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), C1 * r ≤ 1 / 2 := by
    have ht : Tendsto (fun r : ℝ => C1 * r) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hid.const_mul C1
    exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg,
    hQall_tendsto.eventually (Ioi_mem_nhds (half_lt_self hA0)), hr_half, hr_C1]
    with r ⟨hr, _, _, _, hp⟩ hQ hr2 hC1r
  have hC1_pos : 0 ≤ C1 := by positivity
  have hrho_abs : |ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r) - 1| ≤ C1 * r :=
    ratioRho_spokePathLaw_abs_le cfg hA0 hr hr2 hQ hp
  refine ⟨hrho_abs.trans (mul_le_mul_of_nonneg_right (by linarith only [hC1_pos]) hr.1.le), ?_⟩
  set x : ℝ := ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r) - 1
  have hx_eq : scaleH (spokePathLaw r q cfg) / ((k : ℝ) * r) ^ 4 - 1 =
      (1 + x) ^ 4 - 1 := by
    rw [scaleH, ← div_pow]; ring
  rw [hx_eq]
  have h16 := abs_one_add_pow4_sub_one_le (mul_nonneg hC1_pos hr.1.le) hrho_abs
    (hrho_abs.trans hC1r)
  have h1 : 16 * (C1 * r) ≤ 16 * (C1 + 1) * r := by
    have : 16 * (C1 * r) = (16 * C1) * r := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (by linarith only [zero_le_one (α := ℝ)]) hr.1.le
  exact h16.trans h1

/-- The discrete mass and the weak normalization have their predicted leading terms. -/
theorem spokePath_scale_tendsto {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) :
    let A0 := witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1
    0 < A0 ∧
    (∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < massA (spokePathLaw r q cfg) ∧
      0 < massO (spokePathLaw r q cfg)) ∧
    Tendsto (fun r => ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r))
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun r => scaleH (spokePathLaw r q cfg) / ((k : ℝ) * r) ^ 4)
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun r => massO (spokePathLaw r q cfg) / ((k : ℝ) * r))
      (𝓝[>] 0) (𝓝 A0) ∧
    Tendsto (fun r => witnessAllMissProd r q cfg) (𝓝[>] 0) (𝓝 A0) := by
  intro A0
  obtain ⟨hA0, hpos, hmassA, C_rho, hrho⟩ :=
    ratioRho_and_scaleH_spokePathLaw_approx hq0 hq1 cfg
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hrho_lim : Tendsto (fun r => ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r))
      (𝓝[>] 0) (𝓝 1) := by
    have hd : Tendsto (fun r => ratioRho (spokePathLaw r q cfg) / ((k : ℝ) * r) - 1)
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hid.const_mul |C_rho|)
      filter_upwards [self_mem_nhdsWithin, hrho] with r hr0 ⟨h1, _⟩
      have hr0' : 0 < r := hr0
      exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hr0'.le)
    simpa only [sub_add_cancel, zero_add] using hd.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hh_lim : Tendsto (fun r => scaleH (spokePathLaw r q cfg) / ((k : ℝ) * r) ^ 4)
      (𝓝[>] 0) (𝓝 1) := by
    have hd : Tendsto (fun r =>
        scaleH (spokePathLaw r q cfg) / ((k : ℝ) * r) ^ 4 - 1)
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hid.const_mul |C_rho|)
      filter_upwards [self_mem_nhdsWithin, hrho] with r hr0 ⟨_, h2⟩
      have hr0' : 0 < r := hr0
      exact h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hr0'.le)
    simpa only [sub_add_cancel, zero_add] using hd.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hmassO_lim : Tendsto (fun r => massO (spokePathLaw r q cfg) / ((k : ℝ) * r))
      (𝓝[>] 0) (𝓝 A0) := by
    have hmul := hrho_lim.mul hmassA
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hpos] with r ⟨hA_pos, _⟩
    rw [ratioRho, div_div, mul_comm (massA _), ← div_div, div_mul_cancel₀ _ hA_pos.ne']
  have hQall_lim : Tendsto (fun r => witnessAllMissProd r q cfg) (𝓝[>] 0) (𝓝 A0) :=
    by
    have h1 : Tendsto (fun r : ℝ => (1 - r) ^ k) (𝓝[>] 0) (𝓝 1) := by
      simpa only [sub_zero, one_pow] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hid).pow k
    have hdiv := hmassA.div h1 one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg]
      with r ⟨hr, _, _, _, _⟩
    change massA (spokePathLaw r q cfg) / (1 - r) ^ k = _
    rw [massA_spokePathLaw_eq, mul_div_cancel_left₀ _ (pow_ne_zero k (sub_pos.2 hr.2).ne')]
  exact ⟨hA0, hpos, hrho_lim, hh_lim, hmassO_lim, hQall_lim⟩

/-- The ratio of the two reference masses vanishes as breaks become rare. -/
theorem ratio_tendsto_zero {k : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) :
    Tendsto (fun r => ratioRho (spokePathLaw r q cfg)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨-, -, hρ, -⟩ := spokePath_scale_tendsto hq0 hq1 cfg
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := hρ.mul (hid.const_mul (k : ℝ))
  rw [mul_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact div_mul_cancel₀ _ (mul_pos (Nat.cast_pos.mpr cfg.hk) (show 0 < r from hr)).ne'

end Percolation.BondChain.Spokes
