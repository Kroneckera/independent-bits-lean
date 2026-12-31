/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.LossEvent
public import Percolation.Undecidability.Chain.Witness.MassLimits

/-!
# Cancellation in the loss numerator

The leading discrepancy after removing an isolated probe comes from a hit in the
middle of two breaks. Other contributions require two spokes or more breaks. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

open scoped Classical in
/-- Split the difference of the discrete and conditional miss masses by probe row. -/
theorem spokePath_bot_sub_Q_sepOther_eq {k : ℕ} (b : Fin k → Bool) (i : Fin 4)
    (q : Fin 6 × Fin (k + 1) → ℝ) :
    let Q_i := ∏ w : Fin (k + 1), (1 - q (weakProbe i, w))
    let q_i := fun w : Fin (k + 1) => q (weakProbe i, w)
    let q_rest := fun pw : {p : Fin 6 // p ≠ weakProbe i} × Fin (k + 1) => q (pw.1.val, pw.2)
    bernProb q {s : Fin 6 × Fin (k + 1) → Bool | spokePathPart k b (fun p w => s (p, w)) = ⊥} -
      Q_i * bernProb q {s : Fin 6 × Fin (k + 1) → Bool |
        spokePathPart k b (fun p w => s (p, w)) ∈ sepOtherEvent (weakProbe i)} =
      ∑ sr ∈ Finset.univ.filter (fun sr =>
          spokePathPart k b (combineSpoke (weakProbe i) (fun _ => false) sr) ∈
            sepOtherEvent (weakProbe i)),
        bernWeight q_rest sr *
          (bernProb q_i {si | (∃ w, si w = true) ∧
              spokePathPart k b (combineSpoke (weakProbe i) si sr) = ⊥} +
           Q_i * bernProb q_i {si | (∃ w, si w = true) ∧
              spokePathPart k b (combineSpoke (weakProbe i) si sr) ∉ sepOtherEvent
                (weakProbe i)}) := by
  intro Q_i q_i q_rest
  rw [bernProb_spoke_split_one (weakProbe i) q (fun s => spokePathPart k b s = ⊥),
    bernProb_spoke_split_one (weakProbe i) q (fun s =>
        spokePathPart k b s ∈ sepOtherEvent (weakProbe i)),
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun sr _ => ?_
  by_cases hEf : spokePathPart k b (combineSpoke (weakProbe i) (fun _ => false) sr) ∈
      sepOtherEvent (weakProbe i)
  · simp only [hEf, ↓reduceIte]
    have hbot_f : spokePathPart k b (combineSpoke (weakProbe i) (fun _ => false) sr) = ⊥ := by
      have hsing : IsSingleton (spokePathPart k b (combineSpoke (weakProbe i) (fun _ => false) sr))
          (weakIdx i) :=
        spokePath_probe_singleton_of_all_false b _ (weakProbe i) (fun w => by simp [combineSpoke])
      have hmem : spokePathPart k b (combineSpoke (weakProbe i) (fun _ => false) sr) ∈
          (probeHitEvent (weakProbe i))ᶜ ∩ sepOtherEvent (weakProbe i) :=
            ⟨by simpa [probeHitEvent] using hsing, hEf⟩
      rwa [probeHitEvent_compl_inter_sepOtherEvent, Set.mem_singleton_iff] at hmem
    have hbot_split : bernProb q_i {si | spokePathPart k b (combineSpoke (weakProbe i) si sr) = ⊥} =
        Q_i + bernProb q_i {si | (∃ w, si w = true) ∧
          spokePathPart k b (combineSpoke (weakProbe i) si sr) = ⊥} := by
      have hdisj : Disjoint {si : Fin (k + 1) → Bool | ∀ w, si w = false}
          {si | (∃ w, si w = true) ∧ spokePathPart k b (combineSpoke (weakProbe i) si sr) = ⊥} :=
        Set.disjoint_left.2 fun si h1 h2 => by rcases h2.1 with ⟨w, hw⟩; simp [h1 w] at hw
      have hunion : {si : Fin (k + 1) → Bool | ∀ w, si w = false} ∪
          {si | (∃ w, si w = true) ∧ spokePathPart k b (combineSpoke (weakProbe i) si sr) = ⊥} =
          {si | spokePathPart k b (combineSpoke (weakProbe i) si sr) = ⊥} := by
        ext si; simp only [Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (h0 | ⟨_, hb⟩)
          · have : si = fun _ => false := funext h0; rwa [this]
          · exact hb
        · intro hb
          by_cases hex : ∃ w, si w = true
          · exact Or.inr ⟨hex, hb⟩
          · push Not at hex; exact Or.inl fun w => Bool.eq_false_iff.2 (hex w)
      have hall : bernProb q_i {si : Fin (k + 1) → Bool | ∀ w, si w = false} = Q_i := by
        have hs : {si : Fin (k + 1) → Bool | ∀ w, si w = false} =
            {si | ∀ w ∈ (Finset.univ : Finset (Fin (k + 1))), si w = false} := by ext; simp
        rw [hs, bernProb_forall_mem_false]
      rw [← hunion, bernProb, Set.indicator_union_of_disjoint hdisj, bernExp_add]
      change bernProb q_i _ + bernProb q_i _ = _
      rw [hall]
    have hE_split : bernProb q_i {si | spokePathPart k b (combineSpoke (weakProbe i) si sr) ∈
          sepOtherEvent (weakProbe i)} =
        1 - bernProb q_i {si | (∃ w, si w = true) ∧
          spokePathPart k b (combineSpoke (weakProbe i) si sr) ∉ sepOtherEvent (weakProbe i)} := by
      have hcompl : {si | spokePathPart k b (combineSpoke (weakProbe i) si sr) ∉
            sepOtherEvent (weakProbe i)} =
          {si | (∃ w, si w = true) ∧
            spokePathPart k b (combineSpoke (weakProbe i) si sr) ∉ sepOtherEvent (weakProbe i)} :=
              by
        ext si; simp only [Set.mem_ofPred_eq]
        refine ⟨fun hnot => ⟨?_, hnot⟩, And.right⟩
        by_contra hno; push Not at hno
        have hsi : si = fun _ => false := funext fun w => Bool.eq_false_iff.2 (hno w)
        rw [hsi] at hnot; exact hnot hEf
      have hc := bernProb_compl q_i
        {si | spokePathPart k b (combineSpoke (weakProbe i) si sr) ∈ sepOtherEvent (weakProbe i)}
      have hcs : ({si | spokePathPart k b (combineSpoke (weakProbe i) si sr) ∈
          sepOtherEvent (weakProbe i)})ᶜ =
          {si | spokePathPart k b (combineSpoke (weakProbe i) si sr) ∉ sepOtherEvent
            (weakProbe i)} := rfl
      rw [hcs, hcompl] at hc; linarith only [hc]
    rw [hbot_split, hE_split]; ring
  · simp only [hEf, ↓reduceIte]
    have hE0 : {si | spokePathPart k b (combineSpoke (weakProbe i) si sr) ∈
        sepOtherEvent (weakProbe i)} = ∅ := by
      ext si; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hEf (spokePath_sepOther_mono_false b i si sr h)
    have hB0 : {si | spokePathPart k b (combineSpoke (weakProbe i) si sr) = ⊥} = ∅ := by
      ext si; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hb
      have hmem :
          spokePathPart k b (combineSpoke (weakProbe i) si sr) ∈ sepOtherEvent (weakProbe i) := by
        rw [hb]; exact sepOtherEvent_bot (weakProbe i)
      exact hEf (spokePath_sepOther_mono_false b i si sr hmem)
    rw [hE0, hB0, bernProb_empty]; ring

/-- With the distinguished row closed, separation allows at most one middle probe. -/
theorem spokePath_sepOther_false_iff_twoBreaks {k : ℕ} {z₁ z₂ : Fin k} (hlt : z₁ < z₂)
    (i : Fin 4) (si : Fin (k + 1) → Bool)
    (sr : ({p : Fin 6 // p ≠ weakProbe i} × Fin (k + 1)) → Bool) :
    ((∃ w, si w = true) ∧
        spokePathPart k (spineTwoBreaks z₁ z₂) (combineSpoke (weakProbe i) si sr) = ⊥) ↔
      (sr = fun _ => false) ∧
      (∃ w : Fin (k + 1), z₁.val < w.val ∧ w.val ≤ z₂.val ∧ si w = true) ∧
      (∀ w : Fin (k + 1), ¬(z₁.val < w.val ∧ w.val ≤ z₂.val) → si w = false) := by
  let b := spineTwoBreaks z₁ z₂
  let s := combineSpoke (weakProbe i) si sr
  let ω := Sum.elim b fun pw : Fin 6 × Fin (k + 1) => s pw.1 pw.2
  have h12 : z₁.val < z₂.val := hlt
  constructor
  · rintro ⟨⟨w₀, hw₀⟩, hbot⟩
    have hnoOut (p : Fin 6) (w : Fin (k + 1)) (hw : ¬(z₁.val < w.val ∧ w.val ≤ z₂.val)) :
        s p w = false := by
      by_contra hsf
      have hst : s p w = true := by cases h : s p w <;> simp_all
      have hpw := spokePath_conn_spoke b s hst
      rcases le_or_gt w.val z₁.val with hle | hgt
      · have hrel : spokePathPart k b s (probeIdx p) anchorA := by
          change (spokePathNetwork k).conn ω (spokePathTerm k (probeIdx p))
            (spokePathTerm k anchorA)
          rw [spokePathTerm_probeIdx, spokePathTerm_anchorA]
          exact Relation.EqvGen.trans _ _ _ hpw
            (Relation.EqvGen.symm _ _ (spokePath_spineTwoBreaks_conn_left hlt s hle))
        rw [hbot] at hrel; exact probeIdx_ne_anchorA p hrel
      · have hgt2 : z₂.val < w.val := by omega
        have hrel : spokePathPart k b s (probeIdx p) anchorB := by
          change (spokePathNetwork k).conn ω (spokePathTerm k (probeIdx p))
            (spokePathTerm k anchorB)
          rw [spokePathTerm_probeIdx, spokePathTerm_anchorB]
          exact Relation.EqvGen.trans _ _ _ hpw (spokePath_spineTwoBreaks_conn_right hlt s hgt2)
        rw [hbot] at hrel; exact probeIdx_ne_anchorB p hrel
    have hsi_noOut : ∀ w : Fin (k + 1), ¬(z₁.val < w.val ∧ w.val ≤ z₂.val) → si w = false :=
      fun w hw => by simpa [s, combineSpoke] using hnoOut (weakProbe i) w hw
    have hw₀_mid : z₁.val < w₀.val ∧ w₀.val ≤ z₂.val := by
      by_contra hn; simp [hsi_noOut w₀ hn] at hw₀
    have hsr0 : sr = fun _ => false := by
      funext ⟨⟨p, hp⟩, w⟩
      by_contra hsf
      have hst : sr (⟨p, hp⟩, w) = true := by cases h : sr (⟨p, hp⟩, w) <;> simp_all
      have hsp : s p w = true := by simp [s, combineSpoke, hp, hst]
      have hw_mid : z₁.val < w.val ∧ w.val ≤ z₂.val := by
        by_contra hn; simp [hnoOut p w hn] at hsp
      have hsiw₀ : s (weakProbe i) w₀ = true := by simp [s, combineSpoke, hw₀]
      have hrel : spokePathPart k b s (probeIdx p) (weakIdx i) := by
        change (spokePathNetwork k).conn ω (spokePathTerm k (probeIdx p))
          (spokePathTerm k (probeIdx (weakProbe i)))
        rw [spokePathTerm_probeIdx, spokePathTerm_probeIdx]
        exact Relation.EqvGen.trans _ _ _ (spokePath_conn_spoke b s hsp)
          (Relation.EqvGen.trans _ _ _ (spokePath_spineTwoBreaks_conn_mid s hw_mid hw₀_mid)
            (Relation.EqvGen.symm _ _ (spokePath_conn_spoke b s hsiw₀)))
      rw [hbot] at hrel; exact hp (probeIdx_injective hrel)
    exact ⟨hsr0, ⟨w₀, hw₀_mid.1, hw₀_mid.2, hw₀⟩, hsi_noOut⟩
  · rintro ⟨rfl, ⟨w₀, _, _, hw₀⟩, hsi_noOut⟩
    refine ⟨⟨w₀, hw₀⟩, ?_⟩
    have hnoL : ∀ p : Fin 6, ∀ w : Fin (k + 1), w.val ≤ z₁.val → s p w = false := fun p w hw => by
      dsimp only [s, combineSpoke]; split_ifs
      · exact hsi_noOut w (by omega)
      · rfl
    have hnoR : ∀ p : Fin 6, ∀ w : Fin (k + 1), z₂.val < w.val → s p w = false := fun p w hw => by
      dsimp only [s, combineSpoke]; split_ifs
      · exact hsi_noOut w (by omega)
      · rfl
    have hcutL : ∀ {x y : Fin (k + 1) ⊕ Fin 6}, (spokePathNetwork k).conn ω x y →
        ((match x with
          | .inl w => w.val ≤ z₁.val
          | .inr p => ∃ w, w.val ≤ z₁.val ∧ s p w = true) ↔
         (match y with
          | .inl w => w.val ≤ z₁.val
          | .inr p => ∃ w, w.val ≤ z₁.val ∧ s p w = true)) :=
      fun hxy => spokePath_cut_invariant b s {w : Fin (k + 1) | w.val ≤ z₁.val}
        (fun z' hz' => by
          have hne : z' ≠ z₁ ∧ z' ≠ z₂ := by simpa [b, spineTwoBreaks] using hz'
          have hval : z'.val ≠ z₁.val := fun h => hne.1 (Fin.ext h)
          simp only [Set.mem_ofPred_eq, Fin.val_castSucc, Fin.val_succ]; omega)
        (fun p w₁ w₂ h1 h2 => by
          have : ¬w₁.val ≤ z₁.val := fun h => by simp [hnoL p w₁ h] at h1
          have : ¬w₂.val ≤ z₁.val := fun h => by simp [hnoL p w₂ h] at h2
          tauto) hxy
    have hcutR : ∀ {x y : Fin (k + 1) ⊕ Fin 6}, (spokePathNetwork k).conn ω x y →
        ((match x with
          | .inl w => z₂.val < w.val
          | .inr p => ∃ w, z₂.val < w.val ∧ s p w = true) ↔
         (match y with
          | .inl w => z₂.val < w.val
          | .inr p => ∃ w, z₂.val < w.val ∧ s p w = true)) :=
      fun hxy => spokePath_cut_invariant b s {w : Fin (k + 1) | z₂.val < w.val}
        (fun z' hz' => by
          have hne : z' ≠ z₁ ∧ z' ≠ z₂ := by simpa [b, spineTwoBreaks] using hz'
          have hval : z'.val ≠ z₂.val := fun h => hne.2 (Fin.ext h)
          simp only [Set.mem_ofPred_eq, Fin.val_castSucc, Fin.val_succ]; omega)
        (fun p w₁ w₂ h1 h2 => by
          have : ¬z₂.val < w₁.val := fun h => by simp [hnoR p w₁ h] at h1
          have : ¬z₂.val < w₂.val := fun h => by simp [hnoR p w₂ h] at h2
          tauto) hxy
    have hsingA : IsSingleton (spokePathPart k b s) anchorA := fun y hy => by
      change (spokePathNetwork k).conn ω (spokePathTerm k anchorA) (spokePathTerm k y) at hy
      rw [spokePathTerm_anchorA] at hy
      have hL := (hcutL hy).1 (Nat.zero_le z₁.val)
      rcases fin8_cases_term y with rfl | rfl | ⟨q, rfl⟩ | ⟨sc, rfl⟩
      · rfl
      · rw [spokePathTerm_anchorB] at hL; simp only [Fin.val_last] at hL; omega
      · change ∃ w, w.val ≤ z₁.val ∧ s (weakProbe q) w = true at hL
        rcases hL with ⟨w, hw, hsw⟩; simp [hnoL _ w hw] at hsw
      · change ∃ w, w.val ≤ z₁.val ∧ s (screenProbe sc) w = true at hL
        rcases hL with ⟨w, hw, hsw⟩; simp [hnoL _ w hw] at hsw
    have hsingB : IsSingleton (spokePathPart k b s) anchorB := fun y hy => by
      change (spokePathNetwork k).conn ω (spokePathTerm k anchorB) (spokePathTerm k y) at hy
      rw [spokePathTerm_anchorB] at hy
      have hR := (hcutR hy).1 (by simp only [Fin.val_last]; omega)
      rcases fin8_cases_term y with rfl | rfl | ⟨q, rfl⟩ | ⟨sc, rfl⟩
      · rw [spokePathTerm_anchorA] at hR; simp at hR
      · rfl
      · change ∃ w, z₂.val < w.val ∧ s (weakProbe q) w = true at hR
        rcases hR with ⟨w, hw, hsw⟩; simp [hnoR _ w hw] at hsw
      · change ∃ w, z₂.val < w.val ∧ s (screenProbe sc) w = true at hR
        rcases hR with ⟨w, hw, hsw⟩; simp [hnoR _ w hw] at hsw
    have hsingOther (p : Fin 6) (hp : p ≠ weakProbe i) :
        IsSingleton (spokePathPart k b s) (probeIdx p) :=
      spokePath_probe_singleton_of_all_false b s p fun w => by simp [s, combineSpoke, hp]
    ext x y
    change spokePathPart k b s x y ↔ x = y
    refine ⟨fun hxy => ?_, fun h => h ▸ (spokePathPart k b s).refl _⟩
    rcases fin8_cases_term x with rfl | rfl | ⟨q, rfl⟩ | ⟨sc, rfl⟩
    · exact (hsingA y hxy).symm
    · exact (hsingB y hxy).symm
    · by_cases hqi : q = i
      · subst hqi
        rcases fin8_cases_term y with rfl | rfl | ⟨q', rfl⟩ | ⟨sc', rfl⟩
        · exact hsingA _ ((spokePathPart k b s).symm hxy)
        · exact hsingB _ ((spokePathPart k b s).symm hxy)
        · by_cases hq' : q' = q
          · subst hq'; rfl
          · have hne : weakProbe q' ≠ weakProbe q := fun h => hq' (Fin.ext (by
              have := congrArg Fin.val h; simpa [weakProbe] using this))
            exact hsingOther (weakProbe q') hne _ ((spokePathPart k b s).symm hxy)
        · have hne : screenProbe sc' ≠ weakProbe q := fun h => by
            have := congrArg Fin.val h; simp [screenProbe, weakProbe] at this; omega
          exact hsingOther (screenProbe sc') hne _ ((spokePathPart k b s).symm hxy)
      · have hne : weakProbe q ≠ weakProbe i := fun h => hqi (Fin.ext (by
          have := congrArg Fin.val h; simpa [weakProbe] using this))
        exact (hsingOther (weakProbe q) hne y hxy).symm
    · have hne : screenProbe sc ≠ weakProbe i := fun h => by
        have := congrArg Fin.val h; simp [screenProbe, weakProbe] at this; omega
      exact (hsingOther (screenProbe sc) hne y hxy).symm

/-- Separation of the other terminals has the same leading mass as the discrete partition. -/
theorem sepOtherProb_div_kr_tendsto {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) (i : Fin 4) :
    Tendsto (fun r => sepOtherProb (spokePathLaw r q cfg) i / ((k : ℝ) * r))
      (𝓝[>] 0) (𝓝 (witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  let A0 := witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1
  obtain ⟨_, _, _, _, hmassO_lim, hQall_lim⟩ :=
    spokePath_scale_tendsto hq0 hq1 cfg
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hQw_lim : Tendsto (fun r => witnessWeakMissProd r q cfg i) (𝓝[>] 0) (𝓝 1) :=
    by
    have hdiff :
        Tendsto (fun r => witnessWeakMissProd r q cfg i - 1) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa only [mul_zero, zero_pow (by norm_num : 4 ≠ 0)] using
          ((hid.const_mul (k : ℝ)).pow 4).const_mul 4)
      filter_upwards [witnessWeakMissProd_approx hq0 hq1 cfg i]
        with r ⟨_, h2⟩; exact h2
    simpa only [sub_add_cancel, zero_add] using hdiff.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hhi : Tendsto (fun r => (1 - r) ^ (k - 1) *
      (witnessAllMissProd r q cfg / witnessWeakMissProd r q cfg i) +
      (2 ^ k : ℝ) * r / (k : ℝ)) (𝓝[>] 0) (𝓝 A0) := by
    have h1 : Tendsto (fun r : ℝ => (1 - r) ^ (k - 1)) (𝓝[>] 0) (𝓝 1) := by
      simpa only [sub_zero, one_pow] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hid).pow (k - 1)
    have h2 := hQall_lim.div hQw_lim one_ne_zero
    rw [div_one] at h2
    have h3 : Tendsto (fun r : ℝ => (2 ^ k : ℝ) * r / (k : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, zero_div] using (hid.const_mul (2 ^ k : ℝ)).div_const (k : ℝ)
    have htot := (h1.mul h2).add h3
    rw [one_mul, add_zero] at htot
    exact htot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmassO_lim hhi ?_ ?_
  · filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg]
      with r ⟨hr, _, _, _, hp⟩
    have hnn : ∀ π, 0 ≤ spokePathLaw r q cfg π := fun π => by
      rw [spokePathLaw, Network.termLaw]
      exact bernProb_nonneg (spokePathBias_isBias hr hp) _
    exact div_le_div_of_nonneg_right (massO_le_sepOtherProb hnn i) (mul_pos hkpos hr.1).le
  · filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg]
      with r ⟨hr, _, _, _, hp⟩
    have hbias : IsBias (spokeOnlyBias r q cfg) :=
      fun pw => ⟨(hp pw.1 pw.2).1, (hp pw.1 pw.2).2.le⟩
    have hQw_pos : 0 < witnessWeakMissProd r q cfg i :=
      Finset.prod_pos fun w _ => sub_pos.2 (hp (weakProbe i) w).2
    rw [sepOtherProb, lawProb_spokePathLaw_eq_sum_spine]
    rw [sum_univ_split_0_1_2]
    have h0 : ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => numBreaks b = 0),
        bernWeight (fun _ : Fin k => 1 - r) b *
          bernProb (spokeOnlyBias r q cfg)
            {s | spokePathPart k b (fun p w => s (p, w)) ∈ sepOtherEvent (weakProbe i)} = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have hba := (spokePath_numBreaks_eq_zero_iff b).1 (Finset.mem_filter.1 hb).2
      subst hba
      have hempty : {s : Fin 6 × Fin (k + 1) → Bool |
          spokePathPart k (spineAllOpen k) (fun p w => s (p, w)) ∈ sepOtherEvent (weakProbe i)} =
            ∅ := by
        ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hE
        have hrel : spokePathPart k (spineAllOpen k) (fun p w => s (p, w)) anchorA anchorB := by
          change (spokePathNetwork k).conn _ (spokePathTerm k anchorA) (spokePathTerm k anchorB)
          rw [spokePathTerm_anchorA, spokePathTerm_anchorB]
          exact spokePath_spineAllOpen_conn_anchorA (fun p w => s (p, w)) (Fin.last k)
        have hAB := hE anchorA anchorB (probeIdx_ne_anchorA (weakProbe i)).symm
          (probeIdx_ne_anchorB (weakProbe i)).symm hrel
        exact absurd hAB (by decide)
      rw [hempty, bernProb_empty, mul_zero]
    have h1_le : ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => numBreaks b = 1),
        bernWeight (fun _ : Fin k => 1 - r) b *
          bernProb (spokeOnlyBias r q cfg)
            {s | spokePathPart k b (fun p w => s (p, w)) ∈ sepOtherEvent (weakProbe i)} ≤
        (k : ℝ) * r * (1 - r) ^ (k - 1) *
          (witnessAllMissProd r q cfg /
              witnessWeakMissProd r q cfg i) := by
      rw [sum_spine_numBreaks_eq_one]
      calc _ ≤ ∑ _z : Fin k, (1 - r) ^ (k - 1) * r *
            (witnessAllMissProd r q cfg /
                witnessWeakMissProd r q cfg i) := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [bernWeight_spine_eq, numBreaks_spineOneBreak, pow_one]
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (pow_nonneg (sub_nonneg.mpr hr.2.le) _) hr.1.le)
            have hsub : {s : Fin 6 × Fin (k + 1) → Bool |
                spokePathPart k (spineOneBreak z) (fun p w =>
                    s (p, w)) ∈ sepOtherEvent (weakProbe i)} ⊆
                {s | ∀ p : Fin 6, p ≠ weakProbe i → ∀ w : Fin (k + 1), s (p, w) = false} := by
              intro s hE p hp w
              by_contra hsf
              have hst : s (p, w) = true := Bool.eq_true_of_not_eq_false hsf
              have hpw := spokePath_conn_spoke (spineOneBreak z) (fun p w => s (p, w)) hst
              rcases le_or_gt w.val z.val with hle | hgt
              · have hrel :
                  spokePathPart k (spineOneBreak z) (fun p w => s (p, w)) (probeIdx p) anchorA := by
                  change (spokePathNetwork k).conn _ (spokePathTerm k (probeIdx p))
                    (spokePathTerm k anchorA)
                  rw [spokePathTerm_probeIdx, spokePathTerm_anchorA]
                  exact Relation.EqvGen.trans _ _ _ hpw
                    (Relation.EqvGen.symm _ _ (spokePath_spineOneBreak_conn_left z (fun p w =>
                        s (p, w)) hle))
                exact probeIdx_ne_anchorA p (hE (probeIdx p) anchorA
                  (fun h => hp (probeIdx_injective h)) (probeIdx_ne_anchorA _).symm hrel)
              · have hrel :
                  spokePathPart k (spineOneBreak z) (fun p w => s (p, w)) (probeIdx p) anchorB := by
                  change (spokePathNetwork k).conn _ (spokePathTerm k (probeIdx p))
                    (spokePathTerm k anchorB)
                  rw [spokePathTerm_probeIdx, spokePathTerm_anchorB]
                  exact Relation.EqvGen.trans _ _ _ hpw
                    (spokePath_spineOneBreak_conn_right z (fun p w => s (p, w)) hgt)
                exact probeIdx_ne_anchorB p (hE (probeIdx p) anchorB
                  (fun h => hp (probeIdx_injective h)) (probeIdx_ne_anchorB _).symm hrel)
            refine (bernProb_mono hbias hsub).trans ?_
            rw [spoke_block_prob (P := fun p sp => p ≠ weakProbe i → ∀ w, sp w = false)]
            have hprod_eq : ∏ p :
                Fin 6, bernProb (fun w => spokeOnlyBias r q cfg (p, w))
                {sp | p ≠ weakProbe i → ∀ w, sp w = false} =
                witnessAllMissProd r q cfg /
                  witnessWeakMissProd r q cfg i := by
              rw [eq_div_iff hQw_pos.ne', witnessAllMissProd,
                ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (weakProbe i)),
                ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (weakProbe i))]
              have hwi_one :
                  bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
                  {sp | weakProbe i ≠ weakProbe i → ∀ w, sp w = false} = 1 := by
                have hset_univ : {sp : Fin (k + 1) → Bool | weakProbe i ≠ weakProbe i →
                    ∀ w, sp w = false} =
                    Set.univ := by ext; simp
                rw [hset_univ, bernProb_univ]
              rw [hwi_one, one_mul, mul_comm _ (witnessWeakMissProd _ _ _ _)]
              congr 1
              refine Finset.prod_congr rfl fun p hp' => ?_
              have hne : p ≠ weakProbe i := (Finset.mem_erase.1 hp').1
              have hs : {sp : Fin (k + 1) → Bool | p ≠ weakProbe i → ∀ w, sp w = false} =
                  {sp | ∀ w ∈ (Finset.univ : Finset (Fin (k + 1))), sp w = false} := by
                    ext; simp [hne]
              rw [hs, bernProb_forall_mem_false]
            exact hprod_eq.le
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h2_le : ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => 2 ≤ numBreaks b),
        bernWeight (fun _ : Fin k => 1 - r) b *
          bernProb (spokeOnlyBias r q cfg)
            {s | spokePathPart k b (fun p w => s (p, w)) ∈ sepOtherEvent (weakProbe i)} ≤
        (2 ^ k : ℝ) * r ^ 2 := by
      simpa only [mul_one] using sum_spine_tail_le hr.1.le hr.2.le 2 _
        (fun b _ => bernProb_le_one hbias _) zero_le_one
    rw [h0, zero_add]
    have hkr_pos : 0 < (k : ℝ) * r := mul_pos hkpos hr.1
    calc _ ≤ ((k : ℝ) * r * (1 - r) ^ (k - 1) *
          (witnessAllMissProd r q cfg /
              witnessWeakMissProd r q cfg i) +
          (2 ^ k : ℝ) * r ^ 2) / ((k : ℝ) * r) :=
        div_le_div_of_nonneg_right (by linarith only [h1_le, h2_le]) hkr_pos.le
      _ = _ := by field_simp [hkpos.ne', hr.1.ne']

end Percolation.BondChain.Spokes
