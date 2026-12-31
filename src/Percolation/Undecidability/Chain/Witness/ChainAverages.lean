/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.Chain
public import Percolation.Undecidability.Chain.Witness.Weights

/-!
# Averages on the alternating chain

Only the bare bonds contribute to the break distribution. They have equal weight,
and the normalized profile at each such bond is the prescribed shifted profile. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

variable {k : ℕ} {r q : ℝ} {cfg : SpokeParams k} {hr : r ∈ Set.Ioo (0 : ℝ) 1}
  {hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1}

private theorem sum_on_bonds (f : Fin (2 * k + 1) → ℝ) :
    ∑ s ∈ univ.filter (fun s : Fin (2 * k + 1) => ¬s.val % 2 = 0), f s =
      ∑ z : Fin k, f ⟨2 * z.val + 1, by omega⟩ := by
  symm
  refine sum_bij (fun z _ => ⟨2 * z.val + 1, by omega⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z _
    simp only [mem_filter, mem_univ, true_and]
    omega
  · intro z _ t _ e
    have h := congrArg Fin.val e
    exact Fin.ext (by dsimp only at h; omega)
  · intro s hs
    have ho := (mem_filter.mp hs).2
    exact ⟨⟨s.val / 2, by omega⟩, mem_univ _, Fin.ext (by dsimp only; omega)⟩

private theorem witnessStage_alpha (s : Fin (2 * k + 1)) :
    (witnessStage r q cfg hr hp s).alpha = if s.val % 2 = 0 then 0 else r := by
  split_ifs with h
  · rw [witnessStage_even h, SerialStage.alpha]
    have hzero (p : Fin 6 → ℝ) (hb : IsBias p) : (junctionStage p hb).breakNoHitsProb = 0 := by
      refine le_antisymm ?_ (bernProb_nonneg (junctionStage p hb).isBias _)
      exact (bernProb_mono (junctionStage p hb).isBias
        (show {ω | ω ∈ (junctionStage p hb).breakEvent ∧ ∀ i, ¬(junctionStage p hb).hitsEnd i ω} ⊆
          (junctionStage p hb).breakEvent from fun _ hω => hω.1)).trans_eq
          (junctionStage_breakProb_eq_zero p hb)
    rw [hzero, zero_div]
  · rw [witnessStage_odd h, spineStage_alpha]

private theorem witnessChain_sigma : (witnessChain r q cfg hr hp).sigma = (k : ℝ) * r := by
  change (∑ s : Fin (2 * k + 1), (witnessStage r q cfg hr hp s).alpha) = _
  simp_rw [witnessStage_alpha]
  rw [sum_ite, sum_const_zero, zero_add, sum_on_bonds, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private theorem witnessChain_stageWeightPi (s : Fin (2 * k + 1)) :
    stageWeightPi (witnessChain r q cfg hr hp) s =
      if s.val % 2 = 0 then 0 else 1 / (k : ℝ) := by
  unfold stageWeightPi
  rw [witnessChain_sigma]
  change (witnessStage r q cfg hr hp s).alpha / (k * r) = _
  rw [witnessStage_alpha, ite_div, zero_div, mul_comm (k : ℝ), ← div_div, div_self hr.1.ne']

private theorem sum_on_junctions (f : Fin (k + 1) → ℝ) :
    (∑ s : Fin (2 * k + 1), if s.val % 2 = 0 then f ⟨s.val / 2, by omega⟩ else 0) =
      ∑ w : Fin (k + 1), f w := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun w _ => ⟨2 * w.val, by omega⟩) ?_ ?_ ?_ ?_
  · intro w _
    simp only [mem_filter, mem_univ, true_and]
    omega
  · intro w _ v _ e
    have h := congrArg Fin.val e
    exact Fin.ext (by dsimp only at h; omega)
  · intro s hs
    have he := (mem_filter.mp hs).2
    exact ⟨⟨s.val / 2, by omega⟩, mem_univ _, Fin.ext (by dsimp only; omega)⟩
  · intro w _
    congr 1
    exact Fin.ext (by dsimp only; omega)

/-- At a possible break the normalized profile is the shifted cumulative mass. -/
theorem witnessChain_normProfile_odd {h : ℝ}
    (hh : 0 < h)
    (i : Fin 4) (z : Fin k) :
    let C := witnessChain r q cfg hr hp
    let etai := witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r)
    normProfile C h i ⟨2 * z.val + 1, by change 2 * z.val + 1 < 2 * k + 1; omega⟩ =
      (1 - 2 * etai) * cfg.prof i z + 2 * etai := by
  intro C etai
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  have hkr : 0 < (k : ℝ) * r := mul_pos hkpos hr.1
  have hbi_pos : 0 < 1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r) := by
    have := witnessShiftD_nonneg (u := cfg.u ⟨i.val, by omega⟩) hkr.le
    linarith only [this]
  have hscale_pos :
      0 < ((k : ℝ) * r) ^ 4 * (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) / h :=
    div_pos (mul_pos (pow_pos hkr 4) hbi_pos) hh
  have hrate : ∀ s : Fin (2 * k + 1),
      stageRateM C h s i =
        if s.val % 2 = 0 then
          (((k : ℝ) * r) ^ 4 * (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) / h) *
            witnessSpokeWeight k etai (cfg.prof i) ⟨s.val / 2, by have := s.isLt; omega⟩
        else 0 := fun s => by
    unfold stageRateM
    by_cases hpar : s.val % 2 = 0
    · simp only [hpar, ↓reduceIte]
      change (witnessStage r q cfg hr hp s).hitProb (weakProbe i) / h = _
      rw [witnessStage_even hpar, junctionStage_hitProb]
      rw [spokeOnlyBias_weak_eq]
      dsimp only [etai]
      ring
    · simp only [hpar, ↓reduceIte]
      change (witnessStage r q cfg hr hp s).hitProb (weakProbe i) / h = 0
      rw [witnessStage_odd hpar, spineStage_hitProb, zero_div]
  have hloc : localLeftRate C h
      ⟨2 * z.val + 1, by change 2 * z.val + 1 < 2 * k + 1; omega⟩ i = 0 := by
    unfold localLeftRate localOrientRate
    have hst := witnessStage_odd (cfg := cfg) (hr := hr) (hp := hp)
        (s := ⟨2 * z.val + 1, by omega⟩) (by dsimp only; omega)
    have hgen : ∀ (st : SerialStage (Fin 6)) (h' : st = spineStage r ⟨hr.1.le, hr.2.le⟩),
        bernProb st.bias {ω | ω ∈ st.breakEvent ∧ (∀ sc : Fin 2, ¬st.hitsEnd (screenProbe sc) ω) ∧
          ω ∈ st.hitEvent false (weakProbe i)} = 0 := by
      rintro _ rfl
      have hempty : {ω | ω ∈ (spineStage r ⟨hr.1.le, hr.2.le⟩).breakEvent ∧
          (∀ sc : Fin 2, ¬(spineStage r ⟨hr.1.le, hr.2.le⟩).hitsEnd (screenProbe sc) ω) ∧
          ω ∈ (spineStage r ⟨hr.1.le, hr.2.le⟩).hitEvent false (weakProbe i)} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ _ hl; exact spineStage_not_hitsEnd _ _ _ _ (Or.inl hl)
      rw [hempty, bernProb_empty]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hgen (C.stages ⟨2 * z.val + 1, by change 2 * z.val + 1 < 2 * k + 1; omega⟩) hst, zero_div]
  have hcumX : cumX C h i ⟨2 * z.val + 1, by change 2 * z.val + 1 < 2 * k + 1; omega⟩ =
      (((k : ℝ) * r) ^ 4 * (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) / h) *
        ((1 - 2 * etai) * cfg.prof i z + 2 * etai) := by
    unfold cumX
    rw [hloc, add_zero]
    change ∑ s ∈ Finset.univ.filter (· < (⟨2 * z.val + 1, by omega⟩ : Fin (2 * k + 1))),
      stageRateM C h s i = _
    simp_rw [hrate]
    rw [sum_filter]
    let f (w : Fin (k + 1)) := ((k * r) ^ 4 *
      (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) (k * r)) / h) *
      witnessSpokeWeight k etai (cfg.prof i) w
    have hsum := sum_on_junctions (fun w => if w.val ≤ z.val then f w else 0)
    refine Eq.trans ?_ (hsum.trans ?_)
    · refine sum_congr rfl fun s _ => ?_
      dsimp only [f]
      simp only [Fin.lt_def]
      split_ifs <;> first | rfl | omega
    · unfold f
      simp_rw [← mul_ite_zero]
      rw [← mul_sum, sum_witnessSpokeWeight_le cfg.hk]
  have hlam : chainLambda C h i =
      ((k * r) ^ 4 * (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) (k * r)) / h) := by
    rw [chainLambda]
    change ∑ s : Fin (2 * k + 1), stageRateM C h s i = _
    simp_rw [hrate]
    rw [sum_on_junctions (fun w => ((k * r) ^ 4 *
      (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) (k * r)) / h) *
        witnessSpokeWeight k etai
            (cfg.prof i) w), ← mul_sum, sum_witnessSpokeWeight cfg.hk, mul_one]
  rw [normProfile, hcumX, hlam]
  exact mul_div_cancel_left₀ _ hscale_pos.ne'

/-- Averaging over possible breaks gives the uniform average on the cuts. -/
theorem witnessChain_avg (f : Fin (2 * k + 1) → ℝ) :
    chainAvg (witnessChain r q cfg hr hp) f =
      (∑ z : Fin k, f ⟨2 * z.val + 1, by omega⟩) / (k : ℝ) := by
  unfold chainAvg
  change ∑ s : Fin (2 * k + 1), stageWeightPi (witnessChain r q cfg hr hp) s * f s = _
  simp_rw [witnessChain_stageWeightPi, ite_mul, zero_mul]
  rw [sum_ite, sum_const_zero, zero_add, ← mul_sum, sum_on_bonds, one_div, inv_mul_eq_div]

/-- Average over two independent uniform cuts, counting the integrand as zero unless the
first cut is strictly before the second. -/
theorem witnessChain_ordAvg (g : Fin (2 * k + 1) → Fin (2 * k + 1) → ℝ) :
    chainOrdAvg (witnessChain r q cfg hr hp) g =
      (∑ s : Fin k, ∑ t : Fin k,
        if s < t then g ⟨2 * s.val + 1, by omega⟩ ⟨2 * t.val + 1, by omega⟩
            else 0) / (k : ℝ) ^ 2 := by
  let C := witnessChain r q cfg hr hp
  have h : chainOrdAvg C g =
      chainAvg C (fun s => chainAvg C (fun t => if s < t then g s t else 0)) := by
    simp only [chainOrdAvg, chainAvg, mul_sum, mul_ite, mul_zero, mul_assoc]
  refine h.trans ((witnessChain_avg (cfg := cfg) (hr := hr) (hp := hp)
    (fun s => chainAvg C (fun t => if s < t then g s t else 0))).trans ?_)
  rw [sq, ← div_div]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun s _ => ?_
  refine (witnessChain_avg (cfg := cfg) (hr := hr) (hp := hp)
    (fun t => if (⟨2 * s.val + 1, by omega⟩ : Fin (2 * k + 1)) < t then
      g ⟨2 * s.val + 1, by omega⟩ t else 0)).trans ?_
  have hlt (s t : Fin k) :
      (⟨2 * s.val + 1, by omega⟩ : Fin (2 * k + 1)) < ⟨2 * t.val + 1, by omega⟩ ↔ s < t := by
    simp only [Fin.lt_def]; omega
  simp only [hlt]

end Percolation.BondChain.Spokes
