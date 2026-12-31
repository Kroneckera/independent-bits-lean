/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.LossSplit

/-!
# Remainders in the neutral loss

Bound the difference between global and local miss probabilities and the cost of
multiple incidences at a single weak probe. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

/-- At loss scale the global miss and the complete row miss are asymptotically equal. -/
theorem probeMiss_sub_weakMiss_div_tendsto {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) (i : Fin 4) :
    Tendsto (fun r =>
      (probeMissProb (spokePathLaw r q cfg) (weakProbe i) -
        witnessWeakMissProd r q cfg i) /
      (ratioRho (spokePathLaw r q cfg) *
        scaleH (spokePathLaw r q cfg))) (𝓝[>] 0) (𝓝 0) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  obtain ⟨_, hpos, hrho_lim, hh_lim, _, _⟩ :=
    spokePath_scale_tendsto hq0 hq1 cfg
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  let C_dQ : ℝ := (2 ^ k : ℝ) * 2 / ((1 / 2) * (1 / 2) * (k : ℝ))
  refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using hid.const_mul C_dQ)
  · filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg,
      hpos] with r ⟨hr, _, _, _, hp⟩ ⟨hA_pos, hO_pos⟩
    have hbias : IsBias (spokeOnlyBias r q cfg) :=
      fun pw => ⟨(hp pw.1 pw.2).1, (hp pw.1 pw.2).2.le⟩
    have hnum : witnessWeakMissProd r q cfg i ≤
        probeMissProb (spokePathLaw r q cfg) (weakProbe i) := by
      have hcompl : probeMissProb (spokePathLaw r q cfg) (weakProbe i) =
          lawProb (spokePathLaw r q cfg) (probeHitEvent (weakProbe i))ᶜ := by
        rw [probeMissProb, probeHitProb, spokePathLaw, lawProb_termLaw, lawProb_termLaw,
            ← bernProb_compl]; rfl
      rw [hcompl, lawProb_spokePathLaw_eq_sum_spine]
      have h1sum : ∑ b : Fin k → Bool, bernWeight (fun _ : Fin k => 1 - r) b = 1 :=
        sum_bernWeight (fun _ : Fin k => 1 - r)
      calc witnessWeakMissProd r q cfg i
          = ∑ b : Fin k → Bool, bernWeight (fun _ : Fin k => 1 - r) b *
              witnessWeakMissProd r q cfg i := by
                rw [← Finset.sum_mul, h1sum, one_mul]
        _ ≤ _ := by
            refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_
              (bernWeight_nonneg (fun _ => ⟨sub_nonneg.mpr hr.2.le, sub_le_self _ hr.1.le⟩) b)
            have hsub : {s : Fin 6 × Fin (k + 1) → Bool | ∀ w, s (weakProbe i, w) = false} ⊆
                {s | spokePathPart k b (fun p w => s (p, w)) ∈ (probeHitEvent (weakProbe i))ᶜ} :=
              fun s hs => by
                simpa [probeHitEvent] using spokePath_probe_singleton_of_all_false b
                  (fun p w => s (p, w)) (weakProbe i) hs
            refine le_trans ?_ (bernProb_mono hbias hsub)
            let P : Fin 6 → (Fin (k + 1) → Bool) → Prop := fun p sp =>
              if p = weakProbe i then ∀ w, sp w = false else True
            have hset : {s : Fin 6 × Fin (k + 1) → Bool | ∀ w, s (weakProbe i, w) = false} =
                {s | ∀ p : Fin 6, P p (fun w => s (p, w))} := by
              ext s; simp only [Set.mem_ofPred_eq, P]
              exact ⟨fun h p => by split_ifs with hp'; · subst hp'; exact h,
                fun h => by simpa [P] using h (weakProbe i)⟩
            rw [hset, spoke_block_prob, Finset.prod_eq_single (weakProbe i)]
            · have hs : {sp : Fin (k + 1) → Bool | P (weakProbe i) sp} =
                  {sp | ∀ w ∈ (Finset.univ : Finset (Fin (k + 1))), sp w = false} := by
                    ext; simp [P]
              rw [hs, bernProb_forall_mem_false, witnessWeakMissProd]
            · intro p _ hne
              have hs : {sp : Fin (k + 1) → Bool | P p sp} = Set.univ := by ext; simp [P, hne]
              rw [hs, bernProb_univ]
            · intro h; exact absurd (Finset.mem_univ _) h
    exact div_nonneg (sub_nonneg.2 hnum)
      (mul_pos (ratioRho_pos hA_pos hO_pos) (scaleH_pos hA_pos hO_pos)).le
  · filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg,
      hpos, hrho_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hh_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with r ⟨hr, hd1, _, _, hp⟩ ⟨hA_pos, hO_pos⟩ hrho_gt hh_gt
    have hbias : IsBias (spokeOnlyBias r q cfg) :=
      fun pw => ⟨(hp pw.1 pw.2).1, (hp pw.1 pw.2).2.le⟩
    have hkr_pos : 0 < (k : ℝ) * r := mul_pos hkpos hr.1
    have hh0_pos : 0 < ((k : ℝ) * r) ^ 4 := pow_pos hkr_pos 4
    have hcompl : probeMissProb (spokePathLaw r q cfg) (weakProbe i) =
        lawProb (spokePathLaw r q cfg) (probeHitEvent (weakProbe i))ᶜ := by
      rw [probeMissProb, probeHitProb, spokePathLaw, lawProb_termLaw, lawProb_termLaw,
          ← bernProb_compl]; rfl
    have h1sum : ∑ b : Fin k → Bool, bernWeight (fun _ : Fin k => 1 - r) b = 1 :=
      sum_bernWeight (fun _ : Fin k => 1 - r)
    have hdiff_eq : probeMissProb (spokePathLaw r q cfg) (weakProbe i) -
        witnessWeakMissProd r q cfg i =
        ∑ b : Fin k → Bool, bernWeight (fun _ : Fin k => 1 - r) b *
          (bernProb (spokeOnlyBias r q cfg)
            {s | spokePathPart k b (fun p w => s (p, w)) ∈ (probeHitEvent (weakProbe i))ᶜ} -
           witnessWeakMissProd r q cfg i) := by
      rw [hcompl, lawProb_spokePathLaw_eq_sum_spine]
      have hmul1 : witnessWeakMissProd r q cfg i =
          ∑ b : Fin k → Bool, bernWeight (fun _ : Fin k => 1 - r) b *
            witnessWeakMissProd r q cfg i := by
        rw [← Finset.sum_mul, h1sum, one_mul]
      nth_rw 1 [hmul1]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    have hdiff_le : probeMissProb (spokePathLaw r q cfg) (weakProbe i) -
        witnessWeakMissProd r q cfg i ≤
        (2 ^ k : ℝ) * r ^ 2 * (2 * ((k : ℝ) * r) ^ 4) := by
      rw [hdiff_eq]
      have hsplit : (Finset.univ : Finset (Fin k → Bool)) =
          Finset.univ.filter (fun b => numBreaks b ≤ 1) ∪
          Finset.univ.filter (fun b => 2 ≤ numBreaks b) := by
        ext b; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff];
        omega
      have hd : Disjoint (Finset.univ.filter fun b : Fin k → Bool => numBreaks b ≤ 1)
          (Finset.univ.filter fun b : Fin k → Bool => 2 ≤ numBreaks b) := by
        rw [Finset.disjoint_left]; intro b h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      rw [hsplit, Finset.sum_union hd]
      have hle1_zero : ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => numBreaks b ≤ 1),
          bernWeight (fun _ : Fin k => 1 - r) b *
            (bernProb (spokeOnlyBias r q cfg)
              {s | spokePathPart k b (fun p w => s (p, w)) ∈ (probeHitEvent (weakProbe i))ᶜ} -
             witnessWeakMissProd r q cfg i) = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        have hnb : numBreaks b ≤ 1 := (Finset.mem_filter.1 hb).2
        have hiff : ∀ s : Fin 6 × Fin (k + 1) → Bool,
            spokePathPart k b (fun p w => s (p, w)) ∈ (probeHitEvent (weakProbe i))ᶜ ↔
              ∀ w : Fin (k + 1), s (weakProbe i, w) = false := fun s => by
          refine ⟨fun hsing w => ?_, fun hall => by
            simpa [probeHitEvent] using spokePath_probe_singleton_of_all_false b
              (fun p w => s (p, w)) (weakProbe i) hall⟩
          by_contra hsf
          have hst : s (weakProbe i, w) = true := Bool.eq_true_of_not_eq_false hsf
          simp only [Set.mem_compl_iff, probeHitEvent, Set.mem_ofPred_eq, not_not] at hsing
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hnb with h0 | h1
          · rw [(spokePath_numBreaks_eq_zero_iff b).1 h0] at hsing
            have hhit : spokePathPart k (spineAllOpen k) (fun p w => s (p, w)) ∈
                probeHitEvent (weakProbe i) := (spokePath_allOpen_probeHit_iff _ _).2 ⟨w, hst⟩
            exact hhit hsing
          · obtain ⟨z, rfl⟩ := (spokePath_numBreaks_eq_one_iff b).1 h1
            have hpw := spokePath_conn_spoke (spineOneBreak z) (fun p w => s (p, w)) hst
            rcases le_or_gt w.val z.val with hle | hgt
            · have hrel :
                spokePathPart k (spineOneBreak z) (fun p w => s (p, w)) (weakIdx i) anchorA := by
                change (spokePathNetwork k).conn _ (spokePathTerm k (probeIdx (weakProbe i)))
                  (spokePathTerm k anchorA)
                rw [spokePathTerm_probeIdx, spokePathTerm_anchorA]
                exact Relation.EqvGen.trans _ _ _ hpw
                  (Relation.EqvGen.symm _ _ (spokePath_spineOneBreak_conn_left z (fun p w =>
                      s (p, w)) hle))
              exact probeIdx_ne_anchorA (weakProbe i) (hsing anchorA hrel).symm
            · have hrel :
                spokePathPart k (spineOneBreak z) (fun p w => s (p, w)) (weakIdx i) anchorB := by
                change (spokePathNetwork k).conn _ (spokePathTerm k (probeIdx (weakProbe i)))
                  (spokePathTerm k anchorB)
                rw [spokePathTerm_probeIdx, spokePathTerm_anchorB]
                exact Relation.EqvGen.trans _ _ _ hpw
                  (spokePath_spineOneBreak_conn_right z (fun p w => s (p, w)) hgt)
              exact probeIdx_ne_anchorB (weakProbe i) (hsing anchorB hrel).symm
        let P : Fin 6 → (Fin (k + 1) → Bool) → Prop := fun p sp =>
          if p = weakProbe i then ∀ w, sp w = false else True
        have hset : {s : Fin 6 × Fin (k + 1) → Bool |
            spokePathPart k b (fun p w => s (p, w)) ∈ (probeHitEvent (weakProbe i))ᶜ} =
            {s | ∀ p : Fin 6, P p (fun w => s (p, w))} := by
          ext s; rw [Set.mem_ofPred_eq, hiff s]
          exact ⟨fun h p => by dsimp only [P]; split_ifs with hp'; subst hp'; exact h,
            fun h => by simpa [P] using h (weakProbe i)⟩
        rw [hset, spoke_block_prob, Finset.prod_eq_single (weakProbe i)]
        · have hs : {sp : Fin (k + 1) → Bool | P (weakProbe i) sp} =
              {sp | ∀ w ∈ (Finset.univ : Finset (Fin (k + 1))), sp w = false} := by ext; simp [P]
          rw [hs, bernProb_forall_mem_false, witnessWeakMissProd, sub_self, mul_zero]
        · intro p _ hne
          have hs : {sp : Fin (k + 1) → Bool | P p sp} = Set.univ := by ext; simp [P, hne]
          rw [hs, bernProb_univ]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hle1_zero, zero_add]
      refine sum_spine_tail_le hr.1.le hr.2.le 2 _ (fun b _ => ?_) (by positivity)
      have h1 : bernProb (spokeOnlyBias r q cfg)
          {s | spokePathPart k b (fun p w => s (p, w)) ∈ (probeHitEvent (weakProbe i))ᶜ} ≤ 1 :=
        bernProb_le_one hbias _
      have h2 : 1 - witnessWeakMissProd r q cfg i ≤ 2 * ((k : ℝ) * r) ^ 4 := by
        have hsum := spoke_union_bound (Finset.univ : Finset (Fin (k + 1)))
          (fun w _ => (hp (weakProbe i) w).1) (fun w _ => (hp (weakProbe i) w).2.le)
        have heq : ∑ w : Fin (k + 1), spokeOnlyBias r q cfg (weakProbe i, w) =
            ((k : ℝ) * r) ^ 4 * (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) := by
          simp_rw [spokeOnlyBias_weak_eq]
          rw [← Finset.mul_sum, sum_witnessSpokeWeight cfg.hk, mul_one]
        rw [heq] at hsum
        have hbi2 : 1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r) ≤ 2 := by
          linarith only [hd1 i]
        unfold witnessWeakMissProd
        exact hsum.trans ((mul_le_mul_of_nonneg_left hbi2 hh0_pos.le).trans_eq (by ring))
      linarith only [h1, h2]
    have hrho_ge : (1 / 2 : ℝ) * ((k : ℝ) * r) ≤ ratioRho (spokePathLaw r q cfg) :=
      (lt_div_iff₀ hkr_pos).1 hrho_gt |>.le
    have hh_ge : (1 / 2 : ℝ) * ((k : ℝ) * r) ^ 4 ≤ scaleH (spokePathLaw r q cfg) :=
      (lt_div_iff₀ hh0_pos).1 hh_gt |>.le
    have hden_ge : ((1 / 2 : ℝ) * ((k : ℝ) * r)) * ((1 / 2 : ℝ) * ((k : ℝ) * r) ^ 4) ≤
        ratioRho (spokePathLaw r q cfg) *
        scaleH (spokePathLaw r q cfg) :=
      mul_le_mul hrho_ge hh_ge (by positivity) (ratioRho_pos hA_pos hO_pos).le
    have hden_pos : 0 < ((1 / 2 : ℝ) * ((k : ℝ) * r)) * ((1 / 2 : ℝ) * ((k : ℝ) * r) ^ 4) := by
      positivity
    have hr0' : 0 < r := hr.1
    calc _ ≤ ((2 ^ k : ℝ) * r ^ 2 * (2 * ((k : ℝ) * r) ^ 4)) /
          (((1 / 2 : ℝ) * ((k : ℝ) * r)) * ((1 / 2 : ℝ) * ((k : ℝ) * r) ^ 4)) :=
        div_le_div₀ (by positivity) hdiff_le hden_pos hden_ge
      _ = C_dQ * r := by
        dsimp only [C_dQ]
        field_simp [hkpos.ne', hr.1.ne', hh0_pos.ne']

open scoped Classical in
/-- Evaluate the leading two-break correction for a distinguished probe. -/
theorem weakLoss_alpha_twoBreaks_eq {k : ℕ} {r q : ℝ}
    (cfg : SpokeParams k)
    (hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1) (i : Fin 4) :
    let q_i := fun w : Fin (k + 1) => spokeOnlyBias r q cfg (weakProbe i, w)
    let q_rest := fun pw : {p : Fin 6 // p ≠ weakProbe i} × Fin (k + 1) =>
      spokeOnlyBias r q cfg (pw.1.val, pw.2)
    let α_b (b : Fin k → Bool) : ℝ :=
      ∑ sr ∈ Finset.univ.filter (fun sr =>
          spokePathPart k b (combineSpoke (weakProbe i) (fun _ => false) sr) ∈
            sepOtherEvent (weakProbe i)),
        bernWeight q_rest sr *
          bernProb q_i {si | (∃ w, si w = true) ∧
            spokePathPart k b (combineSpoke (weakProbe i) si sr) = ⊥}
    ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => numBreaks b = 2),
        bernWeight (fun _ : Fin k => 1 - r) b * α_b b =
      (1 - r) ^ (k - 2) * r ^ 2 * witnessAllMissProd r q cfg *
        ∑ z₁ : Fin k, ∑ z₂ : Fin k,
          if z₁ < z₂ then
            bernProb q_i {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
                z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = true) ∧
              ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) =>
                z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = false} /
              witnessWeakMissProd r q cfg i
          else 0 := by
  intro q_i q_rest α_b
  have hQw_pos : 0 < witnessWeakMissProd r q cfg i :=
    Finset.prod_pos fun w _ => sub_pos.2 (hp (weakProbe i) w).2
  have hwt0 : bernWeight q_rest (fun _ => false) =
      witnessAllMissProd r q cfg / witnessWeakMissProd r q cfg i := by
    rw [eq_div_iff hQw_pos.ne', bernWeight]
    simp only [Bool.false_eq_true, ↓reduceIte, q_rest]
    have hprod : ∏ x : {p : Fin 6 // p ≠ weakProbe i} × Fin (k + 1),
        (1 - spokeOnlyBias r q cfg (x.1.val, x.2)) =
        ∏ p ∈ (Finset.univ : Finset (Fin 6)).erase (weakProbe i),
          ∏ w : Fin (k + 1), (1 - spokeOnlyBias r q cfg (p, w)) := by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_bij (fun p _ => p.val)
        (fun p _ => Finset.mem_erase.2 ⟨p.property, Finset.mem_univ _⟩)
        (fun p₁ _ p₂ _ h => Subtype.ext h)
        (fun p hp' => ⟨⟨p, (Finset.mem_erase.1 hp').1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hprod, witnessAllMissProd, mul_comm,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (weakProbe i))]
    rfl
  let f2 (z₁ z₂ : Fin k) : ℝ :=
    bernProb q_i {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
        z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = true) ∧
      ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) =>
        z₁.val < w.val ∧ w.val ≤ z₂.val), sp w = false} /
      witnessWeakMissProd r q cfg i
  have hsum_f : ∑ z₁ : Fin k, ∑ z₂ : Fin k, (if z₁ < z₂ then f2 z₁ z₂ else 0) =
      ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2), f2 p.1 p.2 := by
    rw [← Finset.sum_product', Finset.univ_product_univ]
    symm
    calc ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2), f2 p.1 p.2
        = ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2),
            if p.1 < p.2 then f2 p.1 p.2 else 0 :=
          Finset.sum_congr rfl fun p hp' => by simp only [(Finset.mem_filter.1 hp').2, ↓reduceIte]
      _ = _ := Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp' => by
            have hnot : ¬p.1 < p.2 := fun h => hp' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
            exact ite_eq_right_iff.2 fun h => absurd h hnot
  change _ = (1 - r) ^ (k - 2) * r ^ 2 * witnessAllMissProd r q cfg *
    ∑ z₁ : Fin k, ∑ z₂ : Fin k, (if z₁ < z₂ then f2 z₁ z₂ else 0)
  rw [sum_spine_numBreaks_eq_two, hsum_f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp' => ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp').2
  rw [bernWeight_spine_eq, numBreaks_spineTwoBreaks hlt]
  dsimp only [α_b]
  rw [Finset.sum_eq_single (fun _ => false)]
  · have hset0 : {si | (∃ w, si w = true) ∧
        spokePathPart k (spineTwoBreaks p.1 p.2)
          (combineSpoke (weakProbe i) si (fun _ => false)) = ⊥} =
        {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) =>
            p.1.val < w.val ∧ w.val ≤ p.2.val), sp w = true) ∧
          ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) =>
            p.1.val < w.val ∧ w.val ≤ p.2.val), sp w = false} := by
      ext si
      rw [Set.mem_ofPred_eq, spokePath_sepOther_false_iff_twoBreaks hlt i si (fun _ => false)]
      simp only [true_and, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ]
      exact ⟨fun ⟨⟨w, h1, h2, hw⟩, hall⟩ => ⟨⟨w, ⟨h1, h2⟩, hw⟩, hall⟩,
        fun ⟨⟨w, ⟨h1, h2⟩, hw⟩, hall⟩ => ⟨⟨w, h1, h2, hw⟩, hall⟩⟩
    rw [hwt0, hset0]; dsimp only [f2]; ring
  · intro sr _ hne
    have hempty : {si | (∃ w, si w = true) ∧
        spokePathPart k (spineTwoBreaks p.1 p.2) (combineSpoke (weakProbe i) si sr) = ⊥} = ∅ := by
      ext si; rw [Set.mem_ofPred_eq, spokePath_sepOther_false_iff_twoBreaks hlt i si sr]; simp [hne]
    rw [hempty, bernProb_empty, mul_zero]
  · intro hnot; exfalso; apply hnot
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rw [spokePath_bot_of_all_false_twoBreaks _ fun p' w => by simp [combineSpoke]]
    exact sepOtherEvent_bot (weakProbe i)

open scoped Classical in
/-- Bound the correction from multiple open spokes of the distinguished probe. -/
theorem weakLoss_beta_le {k : ℕ} {r q : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (cfg : SpokeParams k)
    (hd1 : ∀ i : Fin 4, witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r) ≤ 1)
    (hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1) (i : Fin 4) :
    let q_i := fun w : Fin (k + 1) => spokeOnlyBias r q cfg (weakProbe i, w)
    let q_rest := fun pw : {p : Fin 6 // p ≠ weakProbe i} × Fin (k + 1) =>
      spokeOnlyBias r q cfg (pw.1.val, pw.2)
    let β_b (b : Fin k → Bool) : ℝ :=
      ∑ sr ∈ Finset.univ.filter (fun sr =>
          spokePathPart k b (combineSpoke (weakProbe i) (fun _ => false) sr) ∈
            sepOtherEvent (weakProbe i)),
        bernWeight q_rest sr * (witnessWeakMissProd r q cfg i *
          bernProb q_i {si | (∃ w, si w = true) ∧
            spokePathPart k b (combineSpoke (weakProbe i) si sr) ∉ sepOtherEvent (weakProbe i)})
    ∑ b : Fin k → Bool, bernWeight (fun _ : Fin k => 1 - r) b * β_b b ≤
      (2 ^ k : ℝ) * r * (4 * (((k : ℝ) * r) ^ 4) ^ 2) := by
  intro q_i q_rest β_b
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  have hh0_pos : 0 < ((k : ℝ) * r) ^ 4 := pow_pos (mul_pos hkpos hr.1) 4
  have hbias : IsBias (spokeOnlyBias r q cfg) :=
    fun pw => ⟨(hp pw.1 pw.2).1, (hp pw.1 pw.2).2.le⟩
  have hq_rest_bias : IsBias q_rest := fun pw => hbias (pw.1.val, pw.2)
  have hq_i_bias : IsBias q_i := fun w => hbias (weakProbe i, w)
  have hQw_le1 : witnessWeakMissProd r q cfg i ≤ 1 :=
    Finset.prod_le_one₀ (fun w _ => sub_nonneg.2 (hp (weakProbe i) w).2.le)
      (fun w _ => by linarith only [(hp (weakProbe i) w).1])
  have hsum_rest_one : ∑ sr : ({p : Fin 6 // p ≠ weakProbe i} × Fin (k + 1)) → Bool,
      bernWeight q_rest sr = 1 := sum_bernWeight q_rest
  have hsum_qi : ∑ w : Fin (k + 1), q_i w ≤ 2 * ((k : ℝ) * r) ^ 4 := by
    simp_rw [q_i, spokeOnlyBias_weak_eq]
    rw [← Finset.mul_sum, sum_witnessSpokeWeight cfg.hk, mul_one]
    have hbi2 : 1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r) ≤ 2 := by
        linarith only [hd1 i]
    exact (mul_le_mul_of_nonneg_left hbi2 hh0_pos.le).trans_eq (by ring)
  have hsplit2 : (Finset.univ : Finset (Fin k → Bool)) =
      Finset.univ.filter (fun b => numBreaks b = 0) ∪
      Finset.univ.filter (fun b => 1 ≤ numBreaks b) := by
    ext b; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hd : Disjoint (Finset.univ.filter fun b : Fin k → Bool => numBreaks b = 0)
      (Finset.univ.filter fun b : Fin k → Bool => 1 ≤ numBreaks b) := by
    rw [Finset.disjoint_left]; intro b h0 h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1; omega
  rw [hsplit2, Finset.sum_union hd]
  have h0 : ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => numBreaks b = 0),
      bernWeight (fun _ : Fin k => 1 - r) b * β_b b = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    have hba := (spokePath_numBreaks_eq_zero_iff b).1 (Finset.mem_filter.1 hb).2
    subst hba
    have hβ0 : β_b (spineAllOpen k) = 0 := Finset.sum_eq_zero fun sr hsr => by
      have hE := (Finset.mem_filter.1 hsr).2
      have hrel : spokePathPart k (spineAllOpen k)
          (combineSpoke (weakProbe i) (fun _ => false) sr) anchorA anchorB := by
        change (spokePathNetwork k).conn _ (spokePathTerm k anchorA) (spokePathTerm k anchorB)
        rw [spokePathTerm_anchorA, spokePathTerm_anchorB]
        exact spokePath_spineAllOpen_conn_anchorA
          (combineSpoke (weakProbe i) (fun _ => false) sr) (Fin.last k)
      exact absurd (hE anchorA anchorB (probeIdx_ne_anchorA _).symm
        (probeIdx_ne_anchorB _).symm hrel) (by decide)
    rw [hβ0, mul_zero]
  rw [h0, zero_add]
  simpa only [pow_one] using sum_spine_tail_le hr.1.le hr.2.le 1 _ (fun b _ => by
    calc β_b b ≤ ∑ sr ∈ Finset.univ.filter (fun sr =>
            spokePathPart k b (combineSpoke (weakProbe i) (fun _ => false) sr) ∈
              sepOtherEvent (weakProbe i)),
          bernWeight q_rest sr * (4 * (((k : ℝ) * r) ^ 4) ^ 2) := by
          refine Finset.sum_le_sum fun sr hsr => mul_le_mul_of_nonneg_left ?_
            (bernWeight_nonneg hq_rest_bias sr)
          have hEf := (Finset.mem_filter.1 hsr).2
          have hsub : {si | (∃ w, si w = true) ∧
              spokePathPart k b (combineSpoke (weakProbe i) si sr) ∉
                sepOtherEvent (weakProbe i)} ⊆
              {si | ∃ w₁ w₂ : Fin (k + 1), w₁ ≠ w₂ ∧ si w₁ = true ∧ si w₂ = true} := by
            intro si ⟨_, hnot⟩
            by_contra hno
            simp only [Set.mem_ofPred_eq, not_exists, not_and] at hno
            have hle1 : ∀ w₁ w₂, si w₁ = true → si w₂ = true → w₁ = w₂ := fun w₁ w₂ h1 h2 => by
              by_contra hne; exact (hno w₁ w₂ hne h1) h2
            exact hnot (spokePath_sepOther_of_atMostOne b i si sr hEf hle1)
          have h2 := (bernProb_mono hq_i_bias hsub).trans (bernProb_two_true_le_sq hq_i_bias)
          have h0' : 0 ≤ ∑ w : Fin (k + 1), q_i w := Finset.sum_nonneg fun w _ => (hq_i_bias w).1
          have hsq : (∑ w : Fin (k + 1), q_i w) ^ 2 ≤ 4 * (((k : ℝ) * r) ^ 4) ^ 2 :=
            (pow_le_pow_left₀ h0' hsum_qi 2).trans_eq (by ring)
          exact (mul_le_of_le_one_left (bernProb_nonneg hq_i_bias _) hQw_le1).trans (h2.trans hsq)
      _ ≤ ∑ sr : ({p : Fin 6 // p ≠ weakProbe i} × Fin (k + 1)) → Bool,
            bernWeight q_rest sr * (4 * (((k : ℝ) * r) ^ 4) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun sr _ _ =>
            mul_nonneg (bernWeight_nonneg hq_rest_bias sr) (by positivity)
      _ = 4 * (((k : ℝ) * r) ^ 4) ^ 2 := by rw [← Finset.sum_mul, hsum_rest_one, one_mul])
    (by positivity)

end Percolation.BondChain.Spokes
