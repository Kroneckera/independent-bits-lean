/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteStars.ArmMerger
public import Percolation.Undecidability.Pair.SiteStars.ReadingBound

/-!
# Deleting the arms in sequence

The prefix argument bounds all merger failures simultaneously. Together with tag agreement, this
recovers every reading from one background law close to the original partition law. See
`GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteStars

variable {h lL lR N : ℕ} {T V E : Type*}

open Classical in
/-- Pointwise union bound for sequential arm deletion by backward induction. -/
private lemma seq_del_pw_union [DecidableEq T]
    (sd : StarData h lL lR T) (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate)
    (z : ce.Env) (σ : ce.SiteIdx z → Bool) :
    let extOf (y : PortObs (2 * h) sd.probeL) : Setoid sd.extSet :=
      y.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
    let prefF (k : ℕ) : Finset (Fin h) := univ.filter fun j : Fin h => j.val < k
    let muteP (k : ℕ) (σ : ce.SiteIdx z → Bool) : ce.SiteIdx z → Bool :=
      fun u => if u.fst ∈ armHalfPorts sd (prefF k) then false else σ u
    (if extOf (ce.obs z σ) ≠
        mergedExtConn sd (extOf (ce.obs z (fun _ => false)))
          (fun j => (ce.obs z σ).fst (sd.idxM j) && (ce.obs z σ).fst (sd.idxH j))
      then (1 : ℝ) else 0) ≤
    ∑ k : Fin h,
      if extOf (ce.obs z (muteP k.val σ)) ≠
          mergedExtConn sd (extOf (ce.obs z (fun u =>
            if u.fst = sd.idxM k ∨ u.fst = sd.idxH k then false else muteP k.val σ u)))
            (fun j => decide (j = k ∧ (ce.obs z (muteP k.val σ)).fst (sd.idxM k) = true ∧
              (ce.obs z (muteP k.val σ)).fst (sd.idxH k) = true))
      then (1 : ℝ) else 0 := by
  dsimp only
  set extOf : PortObs (2 * h) sd.probeL → Setoid sd.extSet :=
    fun y => y.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
  let prefF (k : ℕ) : Finset (Fin h) := univ.filter fun j : Fin h => j.val < k
  let muteP (k : ℕ) (τ : ce.SiteIdx z → Bool) : ce.SiteIdx z → Bool :=
    fun u => if u.fst ∈ armHalfPorts sd (prefF k) then false else τ u
  have hmem_armHalf : ∀ (F : Finset (Fin h)) (i : Fin (2 * h)),
      i ∈ armHalfPorts sd F ↔
        (∃ j ∈ F, sd.idxM j = i) ∨ (∃ j ∈ F, sd.idxH j = i) := fun F i => by
    simp [armHalfPorts]
  have hmute0 : muteP 0 σ = σ := funext fun u => by
    have hnot : u.fst ∉ armHalfPorts sd (prefF 0) := by simp [prefF, armHalfPorts]
    simp [muteP, hnot]
  have hmuteH : muteP h σ = fun _ => false := funext fun ⟨i, s⟩ => by
    have hmem : i ∈ armHalfPorts sd (prefF h) := by
      rw [hmem_armHalf]
      by_cases hi : i.val < h
      · left; exact ⟨⟨i.val, hi⟩, by simp [prefF], Fin.ext rfl⟩
      · right; refine ⟨⟨i.val - h, by omega⟩, by simp [prefF], Fin.ext ?_⟩
        dsimp [StarData.idxH]; omega
    simp [muteP, hmem]
  have hmute_succ : ∀ k : Fin h,
      muteP (k.val + 1) σ =
        fun u => if u.fst = sd.idxM k ∨ u.fst = sd.idxH k then false else muteP k.val σ u := by
    intro k; funext u
    have hEq : armHalfPorts sd (prefF (k.val + 1)) =
        insert (sd.idxM k) (insert (sd.idxH k) (armHalfPorts sd (prefF k.val))) := by
      ext i
      simp only [hmem_armHalf, mem_insert, prefF, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · by_cases hjk : j.val = k.val
          · left; exact congrArg sd.idxM (Fin.ext hjk)
          · right; right; left; exact ⟨j, by omega, rfl⟩
        · by_cases hjk : j.val = k.val
          · right; left; exact congrArg sd.idxH (Fin.ext hjk)
          · right; right; right; exact ⟨j, by omega, rfl⟩
      · rintro (rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · left; exact ⟨k, by omega, rfl⟩
        · right; exact ⟨k, by omega, rfl⟩
        · left; exact ⟨j, by omega, rfl⟩
        · right; exact ⟨j, by omega, rfl⟩
    simp only [muteP, hEq, mem_insert]
    by_cases h1 : u.fst = sd.idxM k <;> by_cases h2 : u.fst = sd.idxH k <;> simp [h1, h2]
  have hguard_mute : ∀ k : Fin h,
      (ce.obs z (muteP k.val σ)).fst (sd.idxM k) = (ce.obs z σ).fst (sd.idxM k) ∧
      (ce.obs z (muteP k.val σ)).fst (sd.idxH k) = (ce.obs z σ).fst (sd.idxH k) := by
    intro k
    have hM_not : sd.idxM k ∉ armHalfPorts sd (prefF k.val) := by
      rw [hmem_armHalf]; push Not
      refine ⟨fun j hj hEq => ?_, fun j _ hEq => ?_⟩
      · have h1 := congrArg Fin.val hEq; simp [prefF, StarData.idxM] at hj h1; omega
      · have h1 := congrArg Fin.val hEq; simp [StarData.idxM, StarData.idxH] at h1; omega
    have hH_not : sd.idxH k ∉ armHalfPorts sd (prefF k.val) := by
      rw [hmem_armHalf]; push Not
      refine ⟨fun j _ hEq => ?_, fun j hj hEq => ?_⟩
      · have h1 := congrArg Fin.val hEq; simp [StarData.idxM, StarData.idxH] at h1; omega
      · have h1 := congrArg Fin.val hEq; simp [prefF, StarData.idxH] at hj h1; omega
    exact ⟨by simp [ContactExperiment.obs, muteP, hM_not],
      by simp [ContactExperiment.obs, muteP, hH_not]⟩
  let stepBad (k : Fin h) : ℝ :=
    if extOf (ce.obs z (muteP k.val σ)) ≠
        mergedExtConn sd (extOf (ce.obs z (fun u =>
          if u.fst = sd.idxM k ∨ u.fst = sd.idxH k then false else muteP k.val σ u)))
          (fun j => decide (j = k ∧ (ce.obs z (muteP k.val σ)).fst (sd.idxM k) = true ∧
            (ce.obs z (muteP k.val σ)).fst (sd.idxH k) = true))
    then 1 else 0
  have hnn : ∀ k : Fin h, 0 ≤ stepBad k := fun k => by dsimp [stepBad]; split_ifs <;> norm_num
  by_cases hfull : extOf (ce.obs z σ) ≠
      mergedExtConn sd (extOf (ce.obs z (fun _ => false)))
        (fun j => (ce.obs z σ).fst (sd.idxM j) && (ce.obs z σ).fst (sd.idxH j))
  · rw [ite_eq_left hfull]
    by_contra hlt
    have hall : ∀ k : Fin h,
        extOf (ce.obs z (muteP k.val σ)) =
        mergedExtConn sd (extOf (ce.obs z (muteP (k.val + 1) σ)))
          (fun j => decide (j = k ∧ (ce.obs z σ).fst (sd.idxM k) = true ∧
            (ce.obs z σ).fst (sd.idxH k) = true)) := fun k => by
      by_contra hne
      have h1 : stepBad k = 1 := by
        dsimp [stepBad]
        rw [← hmute_succ k, (hguard_mute k).1, (hguard_mute k).2]
        exact ite_eq_left hne
      have hle : stepBad k ≤ ∑ k' : Fin h, stepBad k' :=
        single_le_sum (fun k' _ => hnn k') (mem_univ k)
      rw [h1] at hle
      exact hlt hle
    have hind : ∀ n ≤ h,
        extOf (ce.obs z (muteP (h - n) σ)) =
          mergedExtConn sd (extOf (ce.obs z (fun _ => false)))
            (fun j => decide (h - n ≤ j.val) && (ce.obs z σ).fst (sd.idxM j) &&
              (ce.obs z σ).fst (sd.idxH j)) := by
      intro n
      induction n with
      | zero =>
        intro _
        simp only [Nat.sub_zero, hmuteH]
        have hmask : (fun j : Fin h => decide (h ≤ j.val) &&
            (ce.obs z σ).fst (sd.idxM j) && (ce.obs z σ).fst (sd.idxH j)) = fun _ => false :=
          funext fun j => by have := j.isLt; simp [show ¬(h ≤ j.val) by omega]
        rw [hmask, mergedExtConn_false]
      | succ n ih =>
        intro hn
        set k : Fin h := ⟨h - (n + 1), by omega⟩
        have hk1 : k.val + 1 = h - n := by dsimp [k]; omega
        have hstep := hall k
        rw [hk1, ih (by omega), mergedExtConn_mergedExtConn] at hstep
        refine hstep.trans (congrArg (mergedExtConn sd _) (funext fun j => ?_))
        dsimp [k]
        by_cases hj1 : h - n ≤ j.val
        · have hj2 : h - (n + 1) ≤ j.val := by omega
          have hne : j ≠ ⟨h - (n + 1), by omega⟩ := fun hEq => by
            have := congrArg Fin.val hEq; dsimp at this; omega
          simp [hj1, hj2, hne]
        · by_cases hj2 : h - (n + 1) ≤ j.val
          · have hEq : j = k := Fin.ext (by dsimp [k]; omega)
            rw [hEq]
            cases (ce.obs z σ).fst (sd.idxM k) <;> cases (ce.obs z σ).fst (sd.idxH k) <;>
              simp [k, show ¬(h - n ≤ h - (n + 1)) by omega]
          · have hne : j ≠ ⟨h - (n + 1), by omega⟩ := fun hEq => by
              have := congrArg Fin.val hEq; dsimp at this; omega
            simp [hj1, hj2, hne]
    have h0 := hind h le_rfl
    simp only [Nat.sub_self, Nat.zero_le, decide_true, Bool.true_and, hmute0] at h0
    exact hfull h0
  · rw [ite_eq_right hfull]; exact sum_nonneg fun k _ => hnn k

open Classical in
/-- **Simultaneous sequential arm deletion**:
iterating `stars_single_arm_merger` over all `h` arms, in `ce` the `sd.extSet` connectivity equals
the all-off connectivity plus precisely the mergers of double-active arms, except on total
probability at most `20 N² ε ^ 4`. -/
theorem stars_sequential_deletion [DecidableEq T]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate)
    (hcond : ContactStarCond sd ce ε) :
    let extOf (y : PortObs (2 * h) sd.probeL) : Setoid sd.extSet :=
      y.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
    ce.envExp (fun z => bernExp (ce.siteBias z) fun σ =>
      if extOf (ce.obs z σ) ≠
          mergedExtConn sd (extOf (ce.obs z (fun _ => false)))
            (fun j => (ce.obs z σ).fst (sd.idxM j) && (ce.obs z σ).fst (sd.idxH j))
      then (1 : ℝ) else 0) ≤ 20 * (N : ℝ) ^ 2 * ε ^ 4 := by
  dsimp only
  set extOf : PortObs (2 * h) sd.probeL → Setoid sd.extSet :=
    fun y => y.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
  let prefF (k : ℕ) : Finset (Fin h) := univ.filter fun j : Fin h => j.val < k
  let muteP (k : ℕ) {z : ce.Env} (σ : ce.SiteIdx z → Bool) : ce.SiteIdx z → Bool :=
    fun u => if u.fst ∈ armHalfPorts sd (prefF k) then false else σ u
  let stepBad (k : Fin h) (z : ce.Env) (σ : ce.SiteIdx z → Bool) : ℝ :=
    if extOf (ce.obs z (muteP k.val σ)) ≠
        mergedExtConn sd (extOf (ce.obs z (fun u =>
          if u.fst = sd.idxM k ∨ u.fst = sd.idxH k then false else muteP k.val σ u)))
          (fun j => decide (j = k ∧ (ce.obs z (muteP k.val σ)).fst (sd.idxM k) = true ∧
            (ce.obs z (muteP k.val σ)).fst (sd.idxH k) = true))
    then 1 else 0
  have hpw_union : ∀ z σ,
      (if extOf (ce.obs z σ) ≠
          mergedExtConn sd (extOf (ce.obs z (fun _ => false)))
            (fun j => (ce.obs z σ).fst (sd.idxM j) && (ce.obs z σ).fst (sd.idxH j))
        then (1 : ℝ) else 0) ≤ ∑ k : Fin h, stepBad k z σ :=
    fun z σ => seq_del_pw_union sd ce z σ
  -- Bound each `stepBad k` using `bernExp_muteSet_factor` and `stars_single_arm_merger`
  have hstep_le : ∀ k : Fin h,
      ce.envExp (fun z => bernExp (ce.siteBias z) (stepBad k z)) ≤ 40 * (N : ℝ) * ε ^ 4 := by
    intro k
    have hnot : k ∉ prefF k.val := by simp [prefF]
    have hsingle := stars_single_arm_merger sd hp ce hcond k (prefF k.val) hnot
    dsimp only at hsingle
    set P_off := ∏ i ∈ armHalfPorts sd (prefF k.val), (1 - sd.halfRate i)
    have hP_ge : 1 / 2 ≤ P_off := hp.prod_one_sub_halfRate_ge_half _
    have hmul_eq : P_off * ce.envExp (fun z => bernExp (ce.siteBias z) (stepBad k z)) =
        ce.envExp (fun z => bernExp (ce.siteBias z) fun σ =>
          if (∀ i ∈ armHalfPorts sd (prefF k.val), (ce.obs z σ).fst i = false) ∧
              extOf (ce.obs z σ) ≠
                mergedExtConn sd (extOf (ce.obs z (fun u =>
                  if u.fst = sd.idxM k ∨ u.fst = sd.idxH k then false else σ u)))
                  (fun j => decide (j = k ∧ (ce.obs z σ).fst (sd.idxM k) = true ∧
                    (ce.obs z σ).fst (sd.idxH k) = true))
          then (1 : ℝ) else 0) := by
      rw [← ce.envExp_const_mul]
      refine congrArg ce.envExp (funext fun z => ?_)
      have hfac := bernExp_muteSet_factor ce z (armHalfPorts sd (prefF k.val))
        (fun σ =>
          if extOf (ce.obs z σ) ≠
              mergedExtConn sd (extOf (ce.obs z (fun u =>
                if u.fst = sd.idxM k ∨ u.fst = sd.idxH k then false else σ u)))
                (fun j => decide (j = k ∧ (ce.obs z σ).fst (sd.idxM k) = true ∧
                  (ce.obs z σ).fst (sd.idxH k) = true))
          then (1 : ℝ) else 0)
      refine hfac.trans (bernExp_congr _ fun σ => ?_)
      by_cases h1 : ∀ i ∈ armHalfPorts sd (prefF k.val), (ce.obs z σ).fst i = false
      · rw [ite_eq_left h1]
        by_cases h2 : extOf (ce.obs z σ) ≠
            mergedExtConn sd (extOf (ce.obs z (fun u =>
              if u.fst = sd.idxM k ∨ u.fst = sd.idxH k then false else σ u)))
              (fun j => decide (j = k ∧ (ce.obs z σ).fst (sd.idxM k) = true ∧
                (ce.obs z σ).fst (sd.idxH k) = true))
        · rw [ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
        · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
    have hnn : 0 ≤ ce.envExp (fun z => bernExp (ce.siteBias z) (stepBad k z)) :=
      ce.envExp_nonneg fun z => bernExp_nonneg (ce.isBias_siteBias z) fun σ => by
        dsimp [stepBad]; split_ifs <;> norm_num
    rw [← hmul_eq] at hsingle
    nlinarith only [hsingle, hP_ge, hnn]
  -- Sum over `k : Fin h`
  have hsum_eq : ce.envExp (fun z => bernExp (ce.siteBias z) fun σ => ∑ k : Fin h, stepBad k z σ) =
      ∑ k : Fin h, ce.envExp (fun z => bernExp (ce.siteBias z) (stepBad k z)) := by
    have h1 : ∀ z, bernExp (ce.siteBias z) (fun σ => ∑ k : Fin h, stepBad k z σ) =
        ∑ k : Fin h, bernExp (ce.siteBias z) (stepBad k z) := fun z => by
      simp only [bernExp, mul_sum]; rw [sum_comm]
    simp_rw [h1, ContactExperiment.envExp_apply, mul_sum]
    rw [sum_comm]
  calc ce.envExp (fun z => bernExp (ce.siteBias z) fun σ =>
          if extOf (ce.obs z σ) ≠
              mergedExtConn sd (extOf (ce.obs z (fun _ => false)))
                (fun j => (ce.obs z σ).fst (sd.idxM j) && (ce.obs z σ).fst (sd.idxH j))
          then (1 : ℝ) else 0)
      ≤ ce.envExp (fun z => bernExp (ce.siteBias z) fun σ => ∑ k : Fin h, stepBad k z σ) :=
        ce.envExp_mono fun z => bernExp_mono (ce.isBias_siteBias z) fun σ => hpw_union z σ
    _ = ∑ k : Fin h, ce.envExp (fun z => bernExp (ce.siteBias z) (stepBad k z)) := hsum_eq
    _ ≤ ∑ _k : Fin h, (40 * (N : ℝ) * ε ^ 4) := sum_le_sum fun k _ => hstep_le k
    _ = (h : ℝ) * (40 * (N : ℝ) * ε ^ 4) := by simp
    _ ≤ 20 * (N : ℝ) ^ 2 * ε ^ 4 := by
        have h9h := hp.nine_h_le_N
        have hN4 : 0 ≤ (N : ℝ) * ε ^ 4 :=
          mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hp.eps_pos.le 4)
        nlinarith only [h9h, hN4]

/-- **Tag agreement, root isolation, and reading `(2)`**:
The contact, deletion and tag estimates give a common background
distribution `bg : Setoid sd.V → ℝ` satisfying both the simultaneous `ε` reading accuracy and the
`4 N² r` total-variation coupling to the original connectivity on `sd.V`. -/
theorem stars_tags_and_reading [Finite T] [DecidableEq T] [Finite V]
    [Fintype E] [DecidableEq E]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G : Network V E) (f : T → V) {p : E → ℝ} (hp_bias : IsBias p)
    (htests : sd.StarPairTests hp.h_pos (G.termLaw f p) ε) :
    ∃ bg : Setoid sd.V → ℝ,
      (∀ π, 0 ≤ bg π) ∧ (∑ π, bg π = 1) ∧
      (∀ a : Fin lL, ∀ b : Fin lR,
        |sd.starReading (G.termLaw f p) a b - ∑ π, bg π * sd.starNoConnProb π a b| ≤ ε) ∧
      (1 / 2 : ℝ) * ∑ π : Setoid sd.V,
        |bernProb p {ω | (G.conn ω).comap (fun v : sd.V => f v.val) = π} - bg π| ≤
          4 * (N : ℝ) ^ 2 * r := by
  classical
  obtain ⟨hleak_half, hleak_tagL, hleak_tagR, ce, hTV, hcond⟩ :=
    stars_contact_experiment sd hp G f hp_bias htests
  have hleak_half' : ∀ i : Fin (2 * h), ∀ v ∈ sd.nonMonSet, v ≠ sd.halfA i → v ≠ sd.halfB i →
      bernProb p {ω | G.conn ω (f (sd.halfB i)) (f v) ∧
        ¬G.conn ω (f (sd.halfB i)) (f (sd.halfA i))} ≤ 4 * ε ^ 60 := fun i v hv hA hB => by
    have h := hleak_half i v hv hA hB
    rw [lawProb_termLaw] at h
    exact h
  have hleak_tagL' : ∀ a : Fin lL, ∀ v ∈ sd.nonMonSet, v ≠ sd.c → v ≠ sd.tagL a →
      bernProb p {ω | G.conn ω (f (sd.tagL a)) (f v) ∧
        ¬G.conn ω (f (sd.tagL a)) (f sd.c)} ≤ 4 * ε ^ 60 := fun a v hv hc ht => by
    have h := hleak_tagL a v hv hc ht
    rw [lawProb_termLaw] at h
    exact h
  have hleak_tagR' : ∀ b : Fin lR, ∀ v ∈ sd.nonMonSet, v ≠ sd.d → v ≠ sd.tagR b →
      bernProb p {ω | G.conn ω (f (sd.tagR b)) (f v) ∧
        ¬G.conn ω (f (sd.tagR b)) (f sd.d)} ≤ 4 * ε ^ 60 := fun b v hv hd ht => by
    have h := hleak_tagR b v hv hd ht
    rw [lawProb_termLaw] at h
    exact h
  have hseq := stars_sequential_deletion sd hp ce hcond
  have hiso := allOff_root_iso_bound sd hp G f hp_bias htests ce hTV
    hleak_half' hleak_tagL' hleak_tagR'
  let projV (y : PortObs (2 * h) sd.probeL) : Setoid sd.V :=
    y.snd.comap fun v : sd.V => .inl ⟨v.val, mem_union_left _ (mem_union_left _ v.property)⟩
  let bg (π : Setoid sd.V) : ℝ :=
    ce.envExp fun z => @ite ℝ (projV (ce.obs z (fun _ => false)) = π)
      (Classical.propDecidable _) 1 0
  refine ⟨bg, fun π => ?_, ?_, fun a b => ?_, ?_⟩
  · exact ce.envExp_nonneg fun z => by split_ifs <;> norm_num
  · simp only [bg, ContactExperiment.envExp_apply, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    calc ∑ z : ce.Env, ∑ π : Setoid sd.V,
            (@ite ℝ (projV (ce.obs z (fun _ => false)) = π)
              (Classical.propDecidable _) (ce.envW z) 0)
        = ∑ z : ce.Env, ce.envW z := sum_congr rfl fun z _ => by
            rw [sum_eq_single (projV (ce.obs z (fun _ => false)))]
            · simp
            · intro π _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (mem_univ _) h
      _ = 1 := ce.sum_envW
  · exact star_reading_pair_bound sd hp G f hp_bias htests ce hTV
      hleak_half' hleak_tagL' hleak_tagR' hseq hiso a b
  · exact star_tv_bg_bound sd hp G f hp_bias ce hTV

/-- **Soundness of two selectable stars**. -/
theorem site_two_stars_sound {h lL lR N : ℕ} {T V E : Type*}
    [Finite T] [DecidableEq T] [Finite V] [Fintype E] [DecidableEq E]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G : Network V E) (f : T → V) {p : E → ℝ} (hp_bias : IsBias p)
    (htests : sd.StarPairTests hp.h_pos (G.termLaw f p) ε) :
    ∃ bg : Setoid sd.V → ℝ,
      (∀ π, 0 ≤ bg π) ∧ (∑ π, bg π = 1) ∧
      (∀ a : Fin lL, ∀ b : Fin lR,
        |sd.starReading (G.termLaw f p) a b - ∑ π, bg π * sd.starNoConnProb π a b| ≤ ε) ∧
      (1 / 2 : ℝ) * ∑ π : Setoid sd.V,
        |bernProb p {ω | (G.conn ω).comap (fun v : sd.V => f v.val) = π} - bg π| ≤
          4 * (N : ℝ) ^ 2 * r :=
  stars_tags_and_reading sd hp G f hp_bias htests

end Percolation.SiteStars
