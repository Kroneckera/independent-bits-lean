/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.MassLimits

/-!
# The exact-pair residual

Two breaks are necessary for a free pair. The screen misses supply a second small
factor after the costs of the required weak hits have been removed. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

private theorem bernProb_hit_univ_le_sum {ι : Type*} [Fintype ι] [LinearOrder ι]
    {p : ι → ℝ} (hp : ∀ w, p w ∈ Set.Ico (0 : ℝ) 1) :
    bernProb p {sp : ι → Bool | ∃ w : ι, sp w = true} ≤ ∑ w : ι, p w := by
  have hs : {sp : ι → Bool | ∃ w : ι, sp w = true} =
      {sp | ∃ w ∈ (Finset.univ : Finset ι), sp w = true} := by ext; simp
  rw [hs, hit_prob]
  exact spoke_union_bound _ (fun w _ => (hp w).1) fun w _ => (hp w).2.le

private theorem prod_fin6_bernProb_le_subset {k : ℕ} {q : Fin 6 × Fin (k + 1) → ℝ}
    (hq : IsBias q) (P : Fin 6 → (Fin (k + 1) → Bool) → Prop) (S : Finset (Fin 6)) :
    ∏ p : Fin 6, bernProb (fun w => q (p, w)) {sp | P p sp} ≤
      ∏ p ∈ S, bernProb (fun w => q (p, w)) {sp | P p sp} := by
  rw [← Finset.prod_mul_prod_compl S]
  have h1 : ∏ p ∈ Sᶜ, bernProb (fun w => q (p, w)) {sp | P p sp} ≤ 1 :=
    Finset.prod_le_one₀ (fun p _ => bernProb_nonneg (fun w => hq (p, w)) _)
      (fun p _ => bernProb_le_one (fun w => hq (p, w)) _)
  have h2 : 0 ≤ ∏ p ∈ S, bernProb (fun w => q (p, w)) {sp | P p sp} :=
    Finset.prod_nonneg fun p _ => bernProb_nonneg (fun w => hq (p, w)) _
  exact mul_le_of_le_one_right h2 h1

private theorem bernProb_exactPair_weak_weak_le {k : ℕ} {r q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd1 : ∀ i : Fin 4, witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r) ≤ 1)
    (hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1)
    {i j : Fin 6} (hij : i ≠ j) (hi : i.val < 4) (hj : j.val < 4) {b : Fin k → Bool} :
    bernProb (spokeOnlyBias r q cfg)
        {s | spokePathPart k b (fun p w => s (p, w)) ∈ exactPairEvent i j} ≤
      q ^ 2 * (2 * ((k : ℝ) * r) ^ 4) ^ (1 + 1) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  have hh0_pos : 0 < ((k : ℝ) * r) ^ 4 := pow_pos (mul_pos hkpos hr.1) 4
  have hbias : IsBias (spokeOnlyBias r q cfg) :=
    fun pw => ⟨(hp pw.1 pw.2).1, (hp pw.1 pw.2).2.le⟩
  have hweak_sum (p : Fin 4) :
      ∑ w : Fin (k + 1), spokeOnlyBias r q cfg (weakProbe p, w) ≤
        2 * ((k : ℝ) * r) ^ 4 := by
    simp_rw [spokeOnlyBias_weak_eq]
    rw [← Finset.mul_sum, sum_witnessSpokeWeight cfg.hk, mul_one]
    have hbi : 1 + witnessShiftD (cfg.u ⟨p.val, by omega⟩) ((k : ℝ) * r) ≤ 2 := by
        linarith only [hd1 p]
    exact (mul_le_mul_of_nonneg_left hbi hh0_pos.le).trans_eq (by ring)
  have hsc_miss (sc : Fin 2) (w : Fin (k + 1)) :
      1 - spokeOnlyBias r q cfg (screenProbe sc, w) ≤ q := by
    rw [spokeOnlyBias_screen_eq]
    exact (witnessScreenMiss_bounds hq0 (by linarith only [hq1]) cfg.hv sc w).2
  have hweak_hit (p : Fin 6) (hp4 : p.val < 4) :
      bernProb (fun w => spokeOnlyBias r q cfg (p, w))
        {sp : Fin (k + 1) → Bool | ∃ w, sp w = true} ≤ 2 * ((k : ℝ) * r) ^ 4 :=
    (bernProb_hit_univ_le_sum (fun w => hp p w)).trans (by
      have hp_eq : p = weakProbe ⟨p.val, hp4⟩ := Fin.ext rfl
      rw [hp_eq]; exact hweak_sum ⟨p.val, hp4⟩)
  have hsub : {s : Fin 6 × Fin (k + 1) → Bool |
      spokePathPart k b (fun p w => s (p, w)) ∈ exactPairEvent i j} ⊆
      ⋃ w ∈ (Finset.univ : Finset (Fin (k + 1))), {s : Fin 6 × Fin (k + 1) → Bool |
        s (i, w) = true ∧ (∃ w', s (j, w') = true) ∧
        s (screenProbeC, w) = false ∧ s (screenProbeD, w) = false} := by
    intro s hs
    obtain ⟨h1, h2⟩ := spokePath_exactPair_spoke_cond b (fun p w => s (p, w)) hij hs
    obtain ⟨⟨w, hw⟩, _, _⟩ := h1 i (Or.inl rfl)
    obtain ⟨⟨w', hw'⟩, _, _⟩ := h1 j (Or.inr rfl)
    refine Set.mem_iUnion₂.2 ⟨w, Finset.mem_univ w, hw, ⟨w', hw'⟩, ?_, ?_⟩
    · exact h2 w hw screenProbeC (fun h => by rw [← h] at hi; exact absurd hi (by decide))
        (fun h => by rw [← h] at hj; exact absurd hj (by decide))
    · exact h2 w hw screenProbeD (fun h => by rw [← h] at hi; exact absurd hi (by decide))
        (fun h => by rw [← h] at hj; exact absurd hj (by decide))
  refine (bernProb_mono hbias hsub).trans ((bernProb_biUnion_le hbias _ _).trans ?_)
  have hterm : ∀ w : Fin (k + 1),
      bernProb (spokeOnlyBias r q cfg)
        {s : Fin 6 × Fin (k + 1) → Bool |
          s (i, w) = true ∧ (∃ w', s (j, w') = true) ∧
          s (screenProbeC, w) = false ∧ s (screenProbeD, w) = false} ≤
      q ^ 2 * spokeOnlyBias r q cfg (i, w) * (2 * ((k : ℝ) * r) ^ 4) := fun w => by
    let P : Fin 6 → (Fin (k + 1) → Bool) → Prop := fun p sp =>
      if p = i then sp w = true
      else if p = j then ∃ w', sp w' = true
      else if p = screenProbeC then sp w = false
      else if p = screenProbeD then sp w = false
      else True
    have hic : i ≠ screenProbeC := fun h => by rw [h] at hi; exact absurd hi (by decide)
    have hid : i ≠ screenProbeD := fun h => by rw [h] at hi; exact absurd hi (by decide)
    have hjc : j ≠ screenProbeC := fun h => by rw [h] at hj; exact absurd hj (by decide)
    have hjd : j ≠ screenProbeD := fun h => by rw [h] at hj; exact absurd hj (by decide)
    have hcd : screenProbeC ≠ screenProbeD := by decide
    have heq : {s : Fin 6 × Fin (k + 1) → Bool |
        s (i, w) = true ∧ (∃ w', s (j, w') = true) ∧
        s (screenProbeC, w) = false ∧ s (screenProbeD, w) = false} =
        {s | ∀ p : Fin 6, P p (fun w' => s (p, w'))} := by
      ext s; simp only [Set.mem_ofPred_eq, P]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩ p
        split_ifs with hpi hpj hpc hpd
        · subst hpi; exact h1
        · subst hpj; exact h2
        · subst hpc; exact h3
        · subst hpd; exact h4
      · intro hall
        refine ⟨by simpa using hall i, ?_, ?_, ?_⟩
        · have := hall j; simpa [hij.symm] using this
        · have := hall screenProbeC; simpa [hic.symm, hjc.symm] using this
        · have := hall screenProbeD; simpa [hid.symm, hjd.symm, hcd.symm] using this
    rw [heq, spoke_block_prob]
    refine (prod_fin6_bernProb_le_subset hbias P {i, j, screenProbeC, screenProbeD}).trans ?_
    have h1 : i ∉ ({j, screenProbeC, screenProbeD} : Finset (Fin 6)) := by simp [hij, hic, hid]
    have h2 : j ∉ ({screenProbeC, screenProbeD} : Finset (Fin 6)) := by simp [hjc, hjd]
    have h3 : screenProbeC ∉ ({screenProbeD} : Finset (Fin 6)) := by simp [hcd]
    rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3, Finset.prod_singleton]
    have hPi : bernProb (fun w' => spokeOnlyBias r q cfg (i, w')) {sp | P i sp} =
        spokeOnlyBias r q cfg (i, w) := by
      have hs : {sp : Fin (k + 1) → Bool | P i sp} =
          {sp | ∃ w' ∈ ({w} : Finset (Fin (k + 1))), sp w' = true} := by ext sp; simp [P]
      rw [hs, hit_prob, Finset.prod_singleton]; ring
    have hPj : bernProb (fun w' => spokeOnlyBias r q cfg (j, w')) {sp | P j sp} ≤
        2 * ((k : ℝ) * r) ^ 4 := by
      have hs : {sp : Fin (k + 1) → Bool | P j sp} = {sp | ∃ w', sp w' = true} := by
        ext sp; simp [P, hij.symm]
      rw [hs]; exact hweak_hit j hj
    have hPc : bernProb (fun w' => spokeOnlyBias r q cfg (screenProbeC, w'))
        {sp | P screenProbeC sp} ≤ q := by
      have hs : {sp : Fin (k + 1) → Bool | P screenProbeC sp} =
          {sp | ∀ w' ∈ ({w} : Finset (Fin (k + 1))), sp w' = false} := by
        ext sp; simp [P, hic.symm, hjc.symm]
      rw [hs, bernProb_forall_mem_false, Finset.prod_singleton]; exact hsc_miss 0 w
    have hPd : bernProb (fun w' => spokeOnlyBias r q cfg (screenProbeD, w'))
        {sp | P screenProbeD sp} ≤ q := by
      have hs : {sp : Fin (k + 1) → Bool | P screenProbeD sp} =
          {sp | ∀ w' ∈ ({w} : Finset (Fin (k + 1))), sp w' = false} := by
        ext sp; simp [P, hid.symm, hjd.symm, hcd.symm]
      rw [hs, bernProb_forall_mem_false, Finset.prod_singleton]; exact hsc_miss 1 w
    rw [hPi]
    have hcd_le : bernProb (fun w' => spokeOnlyBias r q cfg (screenProbeC, w'))
          {sp | P screenProbeC sp} *
        bernProb (fun w' => spokeOnlyBias r q cfg (screenProbeD, w'))
          {sp | P screenProbeD sp} ≤ q ^ 2 := by
      rw [sq]
      exact mul_le_mul hPc hPd (bernProb_nonneg (fun w' => hbias (screenProbeD, w')) _) hq0.le
    have hjcd : bernProb (fun w' => spokeOnlyBias r q cfg (j, w')) {sp | P j sp} *
        (bernProb (fun w' => spokeOnlyBias r q cfg (screenProbeC, w'))
          {sp | P screenProbeC sp} *
         bernProb (fun w' => spokeOnlyBias r q cfg (screenProbeD, w'))
          {sp | P screenProbeD sp}) ≤ (2 * ((k : ℝ) * r) ^ 4) * q ^ 2 :=
      mul_le_mul hPj hcd_le
        (mul_nonneg (bernProb_nonneg (fun w' => hbias (screenProbeC, w')) _)
          (bernProb_nonneg (fun w' => hbias (screenProbeD, w')) _)) (by positivity)
    calc _ ≤ spokeOnlyBias r q cfg (i, w) * ((2 * ((k : ℝ) * r) ^ 4) * q ^ 2) :=
          mul_le_mul_of_nonneg_left hjcd (hp i w).1
      _ = q ^ 2 * spokeOnlyBias r q cfg (i, w) * (2 * ((k : ℝ) * r) ^ 4) := by ring
  refine (Finset.sum_le_sum fun w _ => hterm w).trans ?_
  have hsum_eq : ∑ w : Fin (k + 1),
      q ^ 2 * spokeOnlyBias r q cfg (i, w) * (2 * ((k : ℝ) * r) ^ 4) =
      q ^ 2 * (∑ w : Fin (k + 1), spokeOnlyBias r q cfg (i, w)) *
        (2 * ((k : ℝ) * r) ^ 4) := by rw [Finset.mul_sum, Finset.sum_mul]
  rw [hsum_eq]
  have hi_le : ∑ w : Fin (k + 1), spokeOnlyBias r q cfg (i, w) ≤
      2 * ((k : ℝ) * r) ^ 4 := by
    have hi_eq : i = weakProbe ⟨i.val, hi⟩ := Fin.ext rfl
    rw [hi_eq]; exact hweak_sum ⟨i.val, hi⟩
  calc q ^ 2 * (∑ w : Fin (k + 1), spokeOnlyBias r q cfg (i, w)) *
        (2 * ((k : ℝ) * r) ^ 4)
      ≤ q ^ 2 * (2 * ((k : ℝ) * r) ^ 4) * (2 * ((k : ℝ) * r) ^ 4) := by gcongr
    _ = q ^ 2 * (2 * ((k : ℝ) * r) ^ 4) ^ (1 + 1) := by ring

private theorem bernProb_exactPair_fixed_spine_le {k : ℕ} {r q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd1 : ∀ i : Fin 4, witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r) ≤ 1)
    (hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1)
    {i j : Fin 6} (hij : i ≠ j) {b : Fin k → Bool} (hb2 : 2 ≤ numBreaks b) :
    bernProb (spokeOnlyBias r q cfg)
        {s | spokePathPart k b (fun p w => s (p, w)) ∈ exactPairEvent i j} ≤
      q ^ 2 * (2 * ((k : ℝ) * r) ^ 4) ^ (weakWeight i + weakWeight j) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  have hh0_pos : 0 < ((k : ℝ) * r) ^ 4 := pow_pos (mul_pos hkpos hr.1) 4
  have hbias : IsBias (spokeOnlyBias r q cfg) :=
    fun pw => ⟨(hp pw.1 pw.2).1, (hp pw.1 pw.2).2.le⟩
  have hweak_sum (p : Fin 4) :
      ∑ w : Fin (k + 1), spokeOnlyBias r q cfg (weakProbe p, w) ≤
        2 * ((k : ℝ) * r) ^ 4 := by
    simp_rw [spokeOnlyBias_weak_eq]
    rw [← Finset.mul_sum, sum_witnessSpokeWeight cfg.hk, mul_one]
    have hbi : 1 + witnessShiftD (cfg.u ⟨p.val, by omega⟩) ((k : ℝ) * r) ≤ 2 := by
        linarith only [hd1 p]
    exact (mul_le_mul_of_nonneg_left hbi hh0_pos.le).trans_eq (by ring)
  have hsc_miss (sc : Fin 2) (w : Fin (k + 1)) :
      1 - spokeOnlyBias r q cfg (screenProbe sc, w) ≤ q := by
    rw [spokeOnlyBias_screen_eq]
    exact (witnessScreenMiss_bounds hq0 (by linarith only [hq1]) cfg.hv sc w).2
  have hk2 : 2 ≤ k := by
    have hle : numBreaks b ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    omega
  have h0neL : (0 : Fin (k + 1)) ≠ Fin.last k := fun h => by
    have := congrArg Fin.val h; simp at this; omega
  have hscreen_ends (p : Fin 6) (hp4 : ¬p.val < 4) :
      bernProb (fun w => spokeOnlyBias r q cfg (p, w))
        {sp : Fin (k + 1) → Bool | sp 0 = false ∧ sp (Fin.last k) = false} ≤ q ^ 2 := by
    have hs : {sp : Fin (k + 1) → Bool | sp 0 = false ∧ sp (Fin.last k) = false} =
        {sp | ∀ w ∈ ({0, Fin.last k} : Finset (Fin (k + 1))), sp w = false} := by
      ext sp; simp
    rw [hs, bernProb_forall_mem_false, Finset.prod_pair h0neL]
    have hpsc : ∃ sc : Fin 2, p = screenProbe sc :=
      ⟨⟨p.val - 4, by omega⟩, Fin.ext (by simp [screenProbe]; omega)⟩
    rcases hpsc with ⟨sc, rfl⟩
    rw [sq]
    exact mul_le_mul (hsc_miss sc 0) (hsc_miss sc (Fin.last k))
      (sub_nonneg.2 (hp _ _).2.le) hq0.le
  have hweak_hit (p : Fin 6) (hp4 : p.val < 4) :
      bernProb (fun w => spokeOnlyBias r q cfg (p, w))
        {sp : Fin (k + 1) → Bool | ∃ w, sp w = true} ≤ 2 * ((k : ℝ) * r) ^ 4 :=
    (bernProb_hit_univ_le_sum (fun w => hp p w)).trans (by
      have hp_eq : p = weakProbe ⟨p.val, hp4⟩ := Fin.ext rfl
      rw [hp_eq]; exact hweak_sum ⟨p.val, hp4⟩)
  by_cases hi : i.val < 4
  · by_cases hj : j.val < 4
    · simp only [weakWeight, hi, hj, ↓reduceIte]
      exact bernProb_exactPair_weak_weak_le hq0 hq1 cfg hr hd1 hp hij hi hj
    · have hwi : weakWeight i = 1 := by simp [weakWeight, hi]
      have hwj : weakWeight j = 0 := by simp [weakWeight, hj]
      rw [hwi, hwj, add_zero, pow_one]
      let P : Fin 6 → (Fin (k + 1) → Bool) → Prop := fun p sp =>
        if p = i then ∃ w, sp w = true
        else if p = j then sp 0 = false ∧ sp (Fin.last k) = false else True
      have hsub : {s : Fin 6 × Fin (k + 1) → Bool |
          spokePathPart k b (fun p w => s (p, w)) ∈ exactPairEvent i j} ⊆
          {s | ∀ p : Fin 6, P p (fun w => s (p, w))} := fun s hs p => by
        obtain ⟨h1, _⟩ := spokePath_exactPair_spoke_cond b (fun p w => s (p, w)) hij hs
        dsimp only [P]; split_ifs with hpi hpj
        · subst hpi; exact (h1 p (Or.inl rfl)).1
        · subst hpj; exact (h1 p (Or.inr rfl)).2
      refine (bernProb_mono hbias hsub).trans ?_
      rw [spoke_block_prob]
      refine (prod_fin6_bernProb_le_subset hbias P {i, j}).trans ?_
      rw [Finset.prod_pair hij, mul_comm (q ^ 2)]
      have hPi : bernProb (fun w => spokeOnlyBias r q cfg (i, w)) {sp | P i sp} ≤
          2 * ((k : ℝ) * r) ^ 4 := by
        have hs : {sp : Fin (k + 1) → Bool | P i sp} = {sp | ∃ w, sp w = true} := by ext; simp [P]
        rw [hs]; exact hweak_hit i hi
      have hPj : bernProb (fun w => spokeOnlyBias r q cfg (j, w)) {sp | P j sp} ≤
          q ^ 2 := by
        have hs : {sp : Fin (k + 1) → Bool | P j sp} =
            {sp | sp 0 = false ∧ sp (Fin.last k) = false} := by ext; simp [P, hij.symm]
        rw [hs]; exact hscreen_ends j hj
      exact mul_le_mul hPi hPj (bernProb_nonneg (fun w => hbias (j, w)) _) (by positivity)
  · by_cases hj : j.val < 4
    · have hwi : weakWeight i = 0 := by simp [weakWeight, hi]
      have hwj : weakWeight j = 1 := by simp [weakWeight, hj]
      rw [hwi, hwj, zero_add, pow_one]
      let P : Fin 6 → (Fin (k + 1) → Bool) → Prop := fun p sp =>
        if p = j then ∃ w, sp w = true
        else if p = i then sp 0 = false ∧ sp (Fin.last k) = false else True
      have hsub : {s : Fin 6 × Fin (k + 1) → Bool |
          spokePathPart k b (fun p w => s (p, w)) ∈ exactPairEvent i j} ⊆
          {s | ∀ p : Fin 6, P p (fun w => s (p, w))} := fun s hs p => by
        obtain ⟨h1, _⟩ := spokePath_exactPair_spoke_cond b (fun p w => s (p, w)) hij hs
        dsimp only [P]; split_ifs with hpj hpi
        · subst hpj; exact (h1 p (Or.inr rfl)).1
        · subst hpi; exact (h1 p (Or.inl rfl)).2
      refine (bernProb_mono hbias hsub).trans ?_
      rw [spoke_block_prob]
      refine (prod_fin6_bernProb_le_subset hbias P {i, j}).trans ?_
      rw [Finset.prod_pair hij]
      have hPj : bernProb (fun w => spokeOnlyBias r q cfg (j, w)) {sp | P j sp} ≤
          2 * ((k : ℝ) * r) ^ 4 := by
        have hs : {sp : Fin (k + 1) → Bool | P j sp} = {sp | ∃ w, sp w = true} := by ext; simp [P]
        rw [hs]; exact hweak_hit j hj
      have hPi : bernProb (fun w => spokeOnlyBias r q cfg (i, w)) {sp | P i sp} ≤
          q ^ 2 := by
        have hs : {sp : Fin (k + 1) → Bool | P i sp} =
            {sp | sp 0 = false ∧ sp (Fin.last k) = false} := by ext; simp [P, hij]
        rw [hs]; exact hscreen_ends i hi
      exact mul_le_mul hPi hPj (bernProb_nonneg (fun w => hbias (j, w)) _) (by positivity)
    · have hwi : weakWeight i = 0 := by simp [weakWeight, hi]
      have hwj : weakWeight j = 0 := by simp [weakWeight, hj]
      rw [hwi, hwj, add_zero, pow_zero, mul_one]
      let P : Fin 6 → (Fin (k + 1) → Bool) → Prop := fun p sp =>
        if p = i then sp 0 = false ∧ sp (Fin.last k) = false else True
      have hsub : {s : Fin 6 × Fin (k + 1) → Bool |
          spokePathPart k b (fun p w => s (p, w)) ∈ exactPairEvent i j} ⊆
          {s | ∀ p : Fin 6, P p (fun w => s (p, w))} := fun s hs p => by
        obtain ⟨h1, _⟩ := spokePath_exactPair_spoke_cond b (fun p w => s (p, w)) hij hs
        dsimp only [P]; split_ifs with hpi
        · subst hpi; exact (h1 p (Or.inl rfl)).2
      refine (bernProb_mono hbias hsub).trans ?_
      rw [spoke_block_prob]
      refine (prod_fin6_bernProb_le_subset hbias P {i}).trans ?_
      rw [Finset.prod_singleton]
      have hs : {sp : Fin (k + 1) → Bool | P i sp} =
          {sp | sp 0 = false ∧ sp (Fin.last k) = false} := by ext; simp [P]
      rw [hs]; exact hscreen_ends i hi

private theorem exactPairProb_spokePathLaw_le {k : ℕ} {q r : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd1 : ∀ i : Fin 4, witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r) ≤ 1)
    (hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1)
    {i j : Fin 6} (hij : i ≠ j) :
    0 ≤ exactPairProb (spokePathLaw r q cfg) i j ∧
    exactPairProb (spokePathLaw r q cfg) i j ≤
      (2 ^ k : ℝ) * r ^ 2 * (q ^ 2 * (2 * ((k : ℝ) * r) ^ 4) ^ (weakWeight i + weakWeight j)) := by
  have hbias : IsBias (spokeOnlyBias r q cfg) :=
    fun pw => ⟨(hp pw.1 pw.2).1, (hp pw.1 pw.2).2.le⟩
  refine ⟨?_, ?_⟩
  · rw [exactPairProb, lawProb_spokePathLaw_eq_sum_spine]
    exact Finset.sum_nonneg fun b _ => mul_nonneg
      (bernWeight_nonneg (fun _ => ⟨sub_nonneg.mpr hr.2.le, sub_le_self _ hr.1.le⟩) b)
      (bernProb_nonneg hbias _)
  · rw [exactPairProb, lawProb_spokePathLaw_eq_sum_spine]
    have hzero : ∀ b ∈ Finset.univ.filter (fun b : Fin k → Bool => ¬ 2 ≤ numBreaks b),
        bernWeight (fun _ : Fin k => 1 - r) b *
          bernProb (spokeOnlyBias r q cfg)
            {s | spokePathPart k b (fun p w => s (p, w)) ∈ exactPairEvent i j} = 0 := fun b hb => by
      have hlt : ¬ 2 ≤ numBreaks b := (Finset.mem_filter.1 hb).2
      have hempty : {s : Fin 6 × Fin (k + 1) → Bool |
          spokePathPart k b (fun p w => s (p, w)) ∈ exactPairEvent i j} = ∅ := by
        ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hex; exact hlt (spokePath_exactPair_twoBreaks b _ hij hex)
      rw [hempty, bernProb_empty, mul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin k → Bool =>
        2 ≤ numBreaks b),
      Finset.sum_eq_zero hzero, add_zero]
    exact sum_spine_tail_le hr.1.le hr.2.le 2 _ (fun b hb2 =>
      bernProb_exactPair_fixed_spine_le hq0 hq1 cfg hr hd1 hp hij hb2)
      (mul_nonneg (sq_nonneg q) (pow_nonneg (by positivity) _))

/-- The normalized exact-pair probability is bounded by a constant times `q²`. -/
theorem exactPairProb_spokePathLaw_bound {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k)
    {i j : Fin 6} (hij : i ≠ j) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |exactPairProb (spokePathLaw r q cfg) i j /
        ((ratioRho (spokePathLaw r q cfg)) ^ 2 *
         (scaleH (spokePathLaw r q cfg)) ^ (weakWeight i + weakWeight j))| ≤
        (2 ^ (k + 4) / (k : ℝ) ^ 2) * q ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  obtain ⟨_, hpos, _, C_rho, hrho⟩ :=
    ratioRho_and_scaleH_spokePathLaw_approx hq0 hq1 cfg
  have hr_small : ∀ᶠ r in 𝓝[>] (0 : ℝ), C_rho * r ≤ 1 / 4 := by
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have ht : Tendsto (fun r : ℝ => C_rho * r) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hid.const_mul C_rho
    exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg,
    hpos, hrho, hr_small] with r ⟨hr, hd1, _, _, hp⟩ ⟨hA_pos, hO_pos⟩ ⟨hr_ap, hh_ap⟩ hCr
  have hkr_pos : 0 < (k : ℝ) * r := mul_pos hkpos hr.1
  have hh0_pos : 0 < ((k : ℝ) * r) ^ 4 := pow_pos hkr_pos 4
  have hrho_pos : 0 < ratioRho (spokePathLaw r q cfg) := ratioRho_pos hA_pos hO_pos
  have hh_pos : 0 < scaleH (spokePathLaw r q cfg) := scaleH_pos hA_pos hO_pos
  have hrho_ge : (3 / 4 : ℝ) * ((k : ℝ) * r) ≤ ratioRho (spokePathLaw r q cfg) :=
    (le_div_iff₀ hkr_pos).1 (by linarith only [(abs_le.1 (hr_ap.trans hCr)).1])
  have hh_ge : (3 / 4 : ℝ) * ((k : ℝ) * r) ^ 4 ≤ scaleH (spokePathLaw r q cfg) :=
    (le_div_iff₀ hh0_pos).1 (by linarith only [(abs_le.1 (hh_ap.trans hCr)).1])
  obtain ⟨hU_nn, hU_le⟩ :=
    exactPairProb_spokePathLaw_le hq0 hq1 cfg hr hd1 hp hij
  have hden_pos : 0 < (ratioRho (spokePathLaw r q cfg)) ^ 2 *
      (scaleH (spokePathLaw r q cfg)) ^ (weakWeight i + weakWeight j) :=
    mul_pos (sq_pos_of_pos hrho_pos) (pow_pos hh_pos _)
  rw [abs_of_nonneg (div_nonneg hU_nn hden_pos.le)]
  have hw_le2 : weakWeight i + weakWeight j ≤ 2 := by
    unfold weakWeight; split_ifs <;> omega
  have hden_ge : ((3 / 4 : ℝ) * ((k : ℝ) * r)) ^ 2 *
      ((3 / 4 : ℝ) * ((k : ℝ) * r) ^ 4) ^ (weakWeight i + weakWeight j) ≤
      (ratioRho (spokePathLaw r q cfg)) ^ 2 *
      (scaleH (spokePathLaw r q cfg)) ^ (weakWeight i + weakWeight j) :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) hrho_ge 2)
      (pow_le_pow_left₀ (by positivity) hh_ge _) (by positivity) (by positivity)
  have hden_ge_pos : 0 < ((3 / 4 : ℝ) * ((k : ℝ) * r)) ^ 2 *
      ((3 / 4 : ℝ) * ((k : ℝ) * r) ^ 4) ^ (weakWeight i + weakWeight j) := by positivity
  calc exactPairProb (spokePathLaw r q cfg) i j /
        ((ratioRho (spokePathLaw r q cfg)) ^ 2 *
         (scaleH (spokePathLaw r q cfg)) ^ (weakWeight i + weakWeight j))
      ≤ ((2 ^ k : ℝ) * r ^ 2 * (q ^ 2 * (2 * ((k : ℝ) * r) ^ 4) ^ (weakWeight i + weakWeight j))) /
          (((3 / 4 : ℝ) * ((k : ℝ) * r)) ^ 2 *
           ((3 / 4 : ℝ) * ((k : ℝ) * r) ^ 4) ^ (weakWeight i + weakWeight j)) :=
        div_le_div₀ (by positivity) hU_le hden_ge_pos hden_ge
    _ = ((2 ^ k : ℝ) / (k : ℝ) ^ 2) * q ^ 2 *
          ((1 / (3 / 4 : ℝ) ^ 2) * (2 / (3 / 4 : ℝ)) ^ (weakWeight i + weakWeight j)) := by
        set W := weakWeight i + weakWeight j
        have h1 : (2 * ((k : ℝ) * r) ^ 4) ^ W = 2 ^ W * (((k : ℝ) * r) ^ 4) ^ W := mul_pow _ _ W
        have h2 : ((3 / 4 : ℝ) * ((k : ℝ) * r) ^ 4) ^ W =
            (3 / 4 : ℝ) ^ W * (((k : ℝ) * r) ^ 4) ^ W := mul_pow _ _ W
        rw [h1, h2, div_pow]
        have hhW : (((k : ℝ) * r) ^ 4) ^ W ≠ 0 := pow_ne_zero W hh0_pos.ne'
        field_simp [hkpos.ne', hr.1.ne', hhW]
        rw [← mul_pow, ← mul_pow]; congr 1; ring
    _ ≤ (2 ^ (k + 4) / (k : ℝ) ^ 2) * q ^ 2 := by
        have hpow_le : (2 / (3 / 4 : ℝ)) ^ (weakWeight i + weakWeight j) ≤ (2 / (3 / 4 : ℝ)) ^ 2 :=
          pow_le_pow_right₀ (by norm_num) hw_le2
        have hconst :
            (1 / (3 / 4 : ℝ) ^ 2) * (2 / (3 / 4 : ℝ)) ^ (weakWeight i + weakWeight j) ≤ 16 := by
          have : (1 / (3 / 4 : ℝ) ^ 2) * (2 / (3 / 4 : ℝ)) ^ 2 ≤ 16 := by norm_num
          linarith only [mul_le_mul_of_nonneg_left hpow_le
              (by norm_num : (0 : ℝ) ≤ 1 / (3 / 4 : ℝ) ^ 2)]
        have h2k4 : (2 ^ (k + 4) : ℝ) = (2 ^ k : ℝ) * 16 := by rw [pow_add]; norm_num
        rw [h2k4]
        have hnn : 0 ≤ ((2 ^ k : ℝ) / (k : ℝ) ^ 2) * q ^ 2 := by positivity
        calc _ ≤ ((2 ^ k : ℝ) / (k : ℝ) ^ 2) * q ^ 2 * 16 := mul_le_mul_of_nonneg_left hconst hnn
          _ = ((2 ^ k : ℝ) * 16 / (k : ℝ) ^ 2) * q ^ 2 := by ring

end Percolation.BondChain.Spokes
