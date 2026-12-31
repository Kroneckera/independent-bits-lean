/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.RowProducts

/-!
# The two-break middle interval

A free pair in the middle block must hit the middle interval and miss its complement.
The corresponding jump is the difference of the cumulative profile values. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

private theorem sum_witnessSpokeWeight_mid {k : ℕ} (hk : 0 < k) (η : ℝ) (p : Fin k → ℝ)
    {z₁ z₂ : Fin k} (hlt : z₁ < z₂) :
    (∑ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => z₁.val < w.val ∧ w.val ≤ z₂.val),
      witnessSpokeWeight k η p w) =
      ((1 - 2 * η) * p z₂ + 2 * η) - ((1 - 2 * η) * p z₁ + 2 * η) := by
  have hsplit : Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ z₂.val) =
      Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ z₁.val) ∪
      Finset.univ.filter (fun w : Fin (k + 1) => z₁.val < w.val ∧ w.val ≤ z₂.val) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have : z₁.val < z₂.val := hlt; omega
  have hdisj : Disjoint (Finset.univ.filter fun w : Fin (k + 1) => w.val ≤ z₁.val)
      (Finset.univ.filter fun w : Fin (k + 1) => z₁.val < w.val ∧ w.val ≤ z₂.val) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have h1 := sum_witnessSpokeWeight_le hk η p z₁
  have h2 := sum_witnessSpokeWeight_le hk η p z₂
  rw [← Finset.sum_filter] at h1 h2
  rw [hsplit, Finset.sum_union hdisj] at h2
  linarith only [h1, h2]

/-- A weak hit confined between two cuts contributes the profile increment. -/
theorem bernProb_weak_hit_only_mid_tendsto {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k)
    (i : Fin 4) {z₁ z₂ : Fin k} (hlt : z₁ < z₂) :
    Tendsto (fun r =>
      bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
        {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => z₁.val < w.val ∧ w.val ≤ z₂.val),
            sp w = true) ∧
          ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => z₁.val < w.val ∧ w.val ≤ z₂.val),
            sp w = false} /
        (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i))
      (𝓝[>] 0) (𝓝 (cfg.prof i z₂ - cfg.prof i z₁)) := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hη := witnessShiftD_tendsto_zero (k := k) (u := cfg.u ⟨i.val + 4, by omega⟩)
  have hb : Tendsto (fun r => 1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r))
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (witnessShiftD_tendsto_zero (k := k))
  have hdiff : Tendsto (fun r => (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
      (((1 - 2 * witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r)) * cfg.prof i z₂ +
        2 * witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r)) -
       ((1 - 2 * witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r)) * cfg.prof i z₁ +
        2 * witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r))))
      (𝓝[>] 0) (𝓝 (cfg.prof i z₂ - cfg.prof i z₁)) := by
    have hxt (z : Fin k) : Tendsto (fun r =>
        (1 - 2 * witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r)) * cfg.prof i z +
          2 * witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r))
        (𝓝[>] 0) (𝓝 (cfg.prof i z)) := by
      have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hη.const_mul 2)).mul_const
        (cfg.prof i z)).add (hη.const_mul 2)
      simpa only [mul_zero, sub_zero, one_mul, add_zero] using h1
    simpa only [one_mul] using hb.mul ((hxt z₂).sub (hxt z₁))
  have herr : Tendsto (fun r =>
      bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
        {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => z₁.val < w.val ∧ w.val ≤ z₂.val),
            sp w = true) ∧
          ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => z₁.val < w.val ∧ w.val ≤ z₂.val),
            sp w = false} /
        (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i) -
      (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
        (((1 - 2 * witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r)) * cfg.prof i z₂ +
          2 * witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r)) -
         ((1 - 2 * witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r)) * cfg.prof i z₁ +
          2 * witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r)))) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa only [mul_zero, zero_pow (by norm_num : 4 ≠ 0)] using
        ((hid.const_mul (k : ℝ)).pow 4).const_mul 20)
    filter_upwards [bernProb_weak_hit_only_subset_approx hq0 hq1 cfg i
        (Finset.univ.filter fun w : Fin (k + 1) => z₁.val < w.val ∧ w.val ≤ z₂.val)]
      with r hr'
    rw [sum_witnessSpokeWeight_mid cfg.hk _ _ hlt] at hr'
    exact hr'
  simpa only [sub_add_cancel, zero_add] using herr.add hdiff

private theorem spokePath_middleEvent_pair_twoBreaks_mp {k : ℕ} {z₁ z₂ : Fin k} (hlt : z₁ < z₂)
    (s : Fin 6 → Fin (k + 1) → Bool) {i j : Fin 4} (hij : i ≠ j)
    (hmem : spokePathPart k (spineTwoBreaks z₁ z₂) s ∈ middleEvent {i, j}) :
    ∀ p : Fin 6,
      if p = weakProbe i ∨ p = weakProbe j then
        (∃ w : Fin (k + 1), z₁.val < w.val ∧ w.val ≤ z₂.val ∧ s p w = true) ∧
        ∀ w : Fin (k + 1), ¬(z₁.val < w.val ∧ w.val ≤ z₂.val) → s p w = false
      else ∀ w : Fin (k + 1), s p w = false := by
  let b := spineTwoBreaks z₁ z₂
  let ω := Sum.elim b fun pw : Fin 6 × Fin (k + 1) => s pw.1 pw.2
  have himg : ({i, j} : Finset (Fin 4)).image weakIdx = {weakIdx i, weakIdx j} := by
    simp [Finset.image_insert]
  have h12 : z₁.val < z₂.val := hlt
  rcases hmem with ⟨hex, hsing⟩
  rw [himg] at hex hsing
  have hnotA (q : Fin 4) (hq : q = i ∨ q = j) : ¬spokePathPart k b s (weakIdx q) anchorA :=
    fun h => by
      have hm := hex.2 (weakIdx q) (by rcases hq with rfl | rfl <;> simp) anchorA h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2
      · exact probeIdx_ne_anchorA (weakProbe i) h1.symm
      · exact probeIdx_ne_anchorA (weakProbe j) h2.symm
  have hnotB (q : Fin 4) (hq : q = i ∨ q = j) : ¬spokePathPart k b s (weakIdx q) anchorB :=
    fun h => by
      have hm := hex.2 (weakIdx q) (by rcases hq with rfl | rfl <;> simp) anchorB h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2
      · exact probeIdx_ne_anchorB (weakProbe i) h1.symm
      · exact probeIdx_ne_anchorB (weakProbe j) h2.symm
  have hq_mid (q : Fin 4) (hq : q = i ∨ q = j) :
      (∃ w : Fin (k + 1), z₁.val < w.val ∧ w.val ≤ z₂.val ∧ s (weakProbe q) w = true) ∧
      ∀ w : Fin (k + 1), ¬(z₁.val < w.val ∧ w.val ≤ z₂.val) → s (weakProbe q) w = false := by
    have hnoOut : ∀ w : Fin (k + 1), ¬(z₁.val < w.val ∧ w.val ≤ z₂.val) →
        s (weakProbe q) w = false := fun w hw => by
      by_contra hsf
      have hst : s (weakProbe q) w = true := by cases h : s (weakProbe q) w <;> simp_all
      have hpw := spokePath_conn_spoke b s hst
      rcases le_or_gt w.val z₁.val with hle | hgt
      · exact hnotA q hq (by
          change (spokePathNetwork k).conn ω (spokePathTerm k (probeIdx (weakProbe q)))
            (spokePathTerm k anchorA)
          rw [spokePathTerm_probeIdx, spokePathTerm_anchorA]
          exact Relation.EqvGen.trans _ _ _ hpw
            (Relation.EqvGen.symm _ _ (spokePath_spineTwoBreaks_conn_left hlt s hle)))
      · have hgt2 : z₂.val < w.val := by omega
        exact hnotB q hq (by
          change (spokePathNetwork k).conn ω (spokePathTerm k (probeIdx (weakProbe q)))
            (spokePathTerm k anchorB)
          rw [spokePathTerm_probeIdx, spokePathTerm_anchorB]
          exact Relation.EqvGen.trans _ _ _ hpw (spokePath_spineTwoBreaks_conn_right hlt s hgt2))
    have hexW : ∃ w : Fin (k + 1), s (weakProbe q) w = true := by
      rcases hq with rfl | rfl
      · have hrel : spokePathPart k b s (weakIdx q) (weakIdx j) := hex.1 _ (by simp) _ (by simp)
        change (spokePathNetwork k).conn ω (spokePathTerm k (probeIdx (weakProbe q)))
          (spokePathTerm k (probeIdx (weakProbe j))) at hrel
        rw [spokePathTerm_probeIdx, spokePathTerm_probeIdx] at hrel
        exact spokePath_exists_spoke_of_conn_probe b s hrel
          (fun h => hij (Fin.ext
            (by have := congrArg Fin.val (Sum.inr.inj h); simpa [weakProbe] using this.symm)))
      · have hrel : spokePathPart k b s (weakIdx q) (weakIdx i) := hex.1 _ (by simp) _ (by simp)
        change (spokePathNetwork k).conn ω (spokePathTerm k (probeIdx (weakProbe q)))
          (spokePathTerm k (probeIdx (weakProbe i))) at hrel
        rw [spokePathTerm_probeIdx, spokePathTerm_probeIdx] at hrel
        exact spokePath_exists_spoke_of_conn_probe b s hrel
          (fun h => hij (Fin.ext
            (by have := congrArg Fin.val (Sum.inr.inj h); simpa [weakProbe] using this)))
    rcases hexW with ⟨w, hw⟩
    refine ⟨⟨w, ?_, ?_, hw⟩, hnoOut⟩
    · by_contra hle; simp [hnoOut w (by omega)] at hw
    · by_contra hgt; simp [hnoOut w (by omega)] at hw
  intro p
  split_ifs with hp
  · rcases hp with rfl | rfl
    · exact hq_mid i (Or.inl rfl)
    · exact hq_mid j (Or.inr rfl)
  · push Not at hp
    intro w; by_contra hsf
    have hst : s p w = true := by cases h : s p w <;> simp_all
    have hnotMem : probeIdx p ∉ ({weakIdx i, weakIdx j} : Finset (Fin 8)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hp.1 (probeIdx_injective h), fun h => hp.2 (probeIdx_injective h)⟩
    have hsp := hsing (probeIdx p) hnotMem
    have hpw := spokePath_conn_spoke b s hst
    rcases le_or_gt w.val z₁.val with hle | hgt
    · have hrel : spokePathPart k b s (probeIdx p) anchorA := by
        change (spokePathNetwork k).conn ω (spokePathTerm k (probeIdx p)) (spokePathTerm k anchorA)
        rw [spokePathTerm_probeIdx, spokePathTerm_anchorA]
        exact Relation.EqvGen.trans _ _ _ hpw
          (Relation.EqvGen.symm _ _ (spokePath_spineTwoBreaks_conn_left hlt s hle))
      exact probeIdx_ne_anchorA p (hsp anchorA hrel).symm
    · rcases le_or_gt w.val z₂.val with hle2 | hgt2
      · obtain ⟨⟨wi, hwi1, hwi2, hswi⟩, _⟩ := hq_mid i (Or.inl rfl)
        have hrel : spokePathPart k b s (probeIdx p) (weakIdx i) := by
          change (spokePathNetwork k).conn ω (spokePathTerm k (probeIdx p))
            (spokePathTerm k (probeIdx (weakProbe i)))
          rw [spokePathTerm_probeIdx, spokePathTerm_probeIdx]
          exact Relation.EqvGen.trans _ _ _ hpw (Relation.EqvGen.trans _ _ _
            (spokePath_spineTwoBreaks_conn_mid s ⟨hgt, hle2⟩ ⟨hwi1, hwi2⟩)
            (Relation.EqvGen.symm _ _ (spokePath_conn_spoke b s hswi)))
        exact hp.1 (probeIdx_injective (hsp (weakIdx i) hrel).symm)
      · have hrel : spokePathPart k b s (probeIdx p) anchorB := by
          change (spokePathNetwork k).conn ω (spokePathTerm k (probeIdx p))
            (spokePathTerm k anchorB)
          rw [spokePathTerm_probeIdx, spokePathTerm_anchorB]
          exact Relation.EqvGen.trans _ _ _ hpw (spokePath_spineTwoBreaks_conn_right hlt s hgt2)
        exact probeIdx_ne_anchorB p (hsp anchorB hrel).symm

private theorem spokePath_middleEvent_pair_twoBreaks_mpr {k : ℕ} {z₁ z₂ : Fin k} (hlt : z₁ < z₂)
    (s : Fin 6 → Fin (k + 1) → Bool) {i j : Fin 4}
    (hcond : ∀ p : Fin 6,
      if p = weakProbe i ∨ p = weakProbe j then
        (∃ w : Fin (k + 1), z₁.val < w.val ∧ w.val ≤ z₂.val ∧ s p w = true) ∧
        ∀ w : Fin (k + 1), ¬(z₁.val < w.val ∧ w.val ≤ z₂.val) → s p w = false
      else ∀ w : Fin (k + 1), s p w = false) :
    spokePathPart k (spineTwoBreaks z₁ z₂) s ∈ middleEvent {i, j} := by
  let b := spineTwoBreaks z₁ z₂
  let ω := Sum.elim b fun pw : Fin 6 × Fin (k + 1) => s pw.1 pw.2
  have himg : ({i, j} : Finset (Fin 4)).image weakIdx = {weakIdx i, weakIdx j} := by
    simp [Finset.image_insert]
  have h12 : z₁.val < z₂.val := hlt
  have hnoL : ∀ p : Fin 6, ∀ w : Fin (k + 1), w.val ≤ z₁.val → s p w = false := fun p w hw => by
    have hp := hcond p
    split_ifs at hp
    · exact hp.2 w (by omega)
    · exact hp w
  have hnoR : ∀ p : Fin 6, ∀ w : Fin (k + 1), z₂.val < w.val → s p w = false := fun p w hw => by
    have hp := hcond p
    split_ifs at hp
    · exact hp.2 w (by omega)
    · exact hp w
  have hcutL : ∀ {x y : Fin (k + 1) ⊕ Fin 6}, (spokePathNetwork k).conn ω x y →
      ((match x with | .inl w => w.val ≤ z₁.val | .inr p => ∃ w, w.val ≤ z₁.val ∧ s p w = true) ↔
       (match y with | .inl w => w.val ≤ z₁.val | .inr p => ∃ w, w.val ≤ z₁.val ∧ s p w = true)) :=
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
      ((match x with | .inl w => z₂.val < w.val | .inr p => ∃ w, z₂.val < w.val ∧ s p w = true) ↔
       (match y with | .inl w => z₂.val < w.val | .inr p => ∃ w, z₂.val < w.val ∧ s p w = true)) :=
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
  have hsingOther : ∀ x : Fin 8, x ∉ ({weakIdx i, weakIdx j} : Finset (Fin 8)) →
      IsSingleton (spokePathPart k b s) x := fun x hx => by
    rcases fin8_cases_term x with rfl | rfl | ⟨q, rfl⟩ | ⟨sc, rfl⟩
    · exact hsingA
    · exact hsingB
    · have hne : weakProbe q ≠ weakProbe i ∧ weakProbe q ≠ weakProbe j := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        exact ⟨fun h => hx.1 (congrArg probeIdx h), fun h => hx.2 (congrArg probeIdx h)⟩
      have hp := hcond (weakProbe q)
      simp only [hne.1, hne.2, or_self, ↓reduceIte] at hp
      exact spokePath_probe_singleton_of_all_false b s (weakProbe q) hp
    · have hne : screenProbe sc ≠ weakProbe i ∧ screenProbe sc ≠ weakProbe j :=
        ⟨fun h => by have := congrArg Fin.val h; simp [screenProbe, weakProbe] at this; omega,
         fun h => by have := congrArg Fin.val h; simp [screenProbe, weakProbe] at this; omega⟩
      have hp := hcond (screenProbe sc)
      simp only [hne.1, hne.2, or_self, ↓reduceIte] at hp
      exact spokePath_probe_singleton_of_all_false b s (screenProbe sc) hp
  have hconnIJ : spokePathPart k b s (weakIdx i) (weakIdx j) := by
    have hi := hcond (weakProbe i); simp only [true_or, ↓reduceIte] at hi
    have hj := hcond (weakProbe j); simp only [or_true, ↓reduceIte] at hj
    rcases hi.1 with ⟨wi, hwi1, hwi2, hswi⟩
    rcases hj.1 with ⟨wj, hwj1, hwj2, hswj⟩
    change (spokePathNetwork k).conn ω (spokePathTerm k (probeIdx (weakProbe i)))
      (spokePathTerm k (probeIdx (weakProbe j)))
    rw [spokePathTerm_probeIdx, spokePathTerm_probeIdx]
    exact Relation.EqvGen.trans _ _ _ (spokePath_conn_spoke b s hswi)
      (Relation.EqvGen.trans _ _ _
        (spokePath_spineTwoBreaks_conn_mid s ⟨hwi1, hwi2⟩ ⟨hwj1, hwj2⟩)
        (Relation.EqvGen.symm _ _ (spokePath_conn_spoke b s hswj)))
  refine ⟨?_, ?_⟩
  · rw [himg]
    refine ⟨fun x hx y hy => ?_, fun x hx y hxy => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (spokePathPart k b s).refl _
      · exact hconnIJ
      · exact (spokePathPart k b s).symm hconnIJ
      · exact (spokePathPart k b s).refl _
    · by_contra hy
      have hsy := hsingOther y hy x ((spokePathPart k b s).symm hxy)
      exact hy (hsy ▸ hx)
  · rw [himg]; exact hsingOther

/-- A sole middle pair requires exactly its two probes to hit only the middle interval. -/
theorem spokePath_middleEvent_pair_twoBreaks_iff {k : ℕ} {z₁ z₂ : Fin k} (hlt : z₁ < z₂)
    (s : Fin 6 → Fin (k + 1) → Bool) {i j : Fin 4} (hij : i ≠ j) :
    spokePathPart k (spineTwoBreaks z₁ z₂) s ∈ middleEvent {i, j} ↔
      ∀ p : Fin 6,
        if p = weakProbe i ∨ p = weakProbe j then
          (∃ w : Fin (k + 1), z₁.val < w.val ∧ w.val ≤ z₂.val ∧ s p w = true) ∧
          ∀ w : Fin (k + 1), ¬(z₁.val < w.val ∧ w.val ≤ z₂.val) → s p w = false
        else ∀ w : Fin (k + 1), s p w = false :=
  ⟨spokePath_middleEvent_pair_twoBreaks_mp hlt s hij,
   spokePath_middleEvent_pair_twoBreaks_mpr hlt s⟩

end Percolation.BondChain.Spokes
