/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.Main
public import Percolation.Network.Serial.FreeBlocks

/-!
# Layer support and weak incidences

See `GUIDE.md` §10. The support of a layer excludes incompatible break records. A probe
that is not a singleton in the projected partition has a recorded incidence somewhere.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

/-- Every broken stage in record `r` has disjoint left and right hit sets. -/
def HasDisjBreaks {m : ℕ} (r : Fin m → StageOutcome (Fin 6)) : Prop :=
  ∀ z L R fp, r z = .broken L R fp → Disjoint L R

/-- True records have disjoint hit sets at every break. -/
theorem trueLayer_eq_zero_of_not_hasDisjBreaks (C : SerialChain (Fin 6)) (k : ℕ)
    {r : Fin C.len → StageOutcome (Fin 6)} (hnd : ¬HasDisjBreaks r) :
    C.trueLayer k r = 0 := by
  classical
  unfold HasDisjBreaks at hnd
  push Not at hnd
  obtain ⟨z, L, R, fp, hrz, hndLR⟩ := hnd
  rw [SerialChain.trueLayer]
  split_ifs with hcard
  · refine Finset.prod_eq_zero (Finset.mem_univ z) ?_
    rw [hrz]
    simp only [StageOutcome.isBroken, ↓reduceIte, SerialStage.trueBreakWeight]
    have hempty : {ω | (C.stages z).outcome ω = .broken L R fp} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
      simp only [Set.mem_ofPred_eq, SerialStage.outcome] at hω
      split_ifs at hω with hF hfp
      · injection hω with hL hR _
        apply hndLR
        rw [Finset.disjoint_left]
        intro p hpL hpR
        rw [← hL, Finset.mem_filter] at hpL
        rw [← hR, Finset.mem_filter] at hpR
        exact (C.stages z).not_hit_of_break hF hpL.2 hpR.2
      · injection hω with hL hR _
        apply hndLR
        rw [Finset.disjoint_left]
        intro p hpL hpR
        rw [← hL, Finset.mem_filter] at hpL
        rw [← hR, Finset.mem_filter] at hpR
        exact (C.stages z).not_hit_of_break hF hpL.2 hpR.2
    rw [hempty, bernProb_empty]
  · rfl

/-- A comparison record cannot hit both ends at a break with one probe. -/
theorem compLayer_eq_zero_of_not_hasDisjBreaks (C : SerialChain (Fin 6)) (k : ℕ)
    {r : Fin C.len → StageOutcome (Fin 6)} (hnd : ¬HasDisjBreaks r) :
    C.compLayer k r = 0 := by
  classical
  unfold HasDisjBreaks at hnd
  push Not at hnd
  obtain ⟨z, L, R, fp, hrz, hndLR⟩ := hnd
  rw [SerialChain.compLayer]
  split_ifs with hcard
  · refine Finset.prod_eq_zero (Finset.mem_univ z) ?_
    rw [hrz]
    simp only [StageOutcome.isBroken, ↓reduceIte]
    cases fp with
    | some _ => rfl
    | none =>
      simp only [SerialStage.compBreakWeight]
      have hempty : {ω | ω ∈ (C.stages z).breakEvent ∧
          (Finset.univ.filter fun i => ω ∈ (C.stages z).hitEvent false i) = L ∧
          (Finset.univ.filter fun i => ω ∈ (C.stages z).hitEvent true i) = R} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
        apply hndLR
        rw [Finset.disjoint_left]
        intro p hpL hpR
        rw [← hω.2.1, Finset.mem_filter] at hpL
        rw [← hω.2.2, Finset.mem_filter] at hpR
        exact (C.stages z).not_hit_of_break hω.1 hpL.2 hpR.2
      rw [hempty, bernProb_empty]
  · rfl

/-- The comparison layer gives no weight to records with free pairs. -/
theorem compLayer_eq_zero_of_not_noFreePairs (C : SerialChain (Fin 6)) (k : ℕ)
    {r : Fin C.len → StageOutcome (Fin 6)} (hfp : ¬NoFreePairs r) :
    C.compLayer k r = 0 := by
  unfold NoFreePairs at hfp
  push Not at hfp
  obtain ⟨z, hz⟩ := hfp
  rw [SerialChain.compLayer]
  split_ifs with hcard
  · refine Finset.prod_eq_zero (Finset.mem_univ z) ?_
    cases hrz : r z with
    | intact _ => simp [hrz] at hz
    | broken L R fp =>
      cases fp with
      | none => simp [hrz] at hz
      | some _ => simp [StageOutcome.isBroken, SerialStage.compBreakWeight]
  · rfl

/-- A stage of zero reference mass contributes nothing to the averages. -/
theorem stageWeightPi_eq_zero_of_not_breakNoHitsProb_pos (C : SerialChain (Fin 6))
    {s : Fin C.len} (hs : ¬0 < (C.stages s).breakNoHitsProb) :
    stageWeightPi C s = 0 := by
  have hB0 : (C.stages s).breakNoHitsProb = 0 :=
    le_antisymm (not_lt.1 hs) (bernProb_nonneg (C.stages s).isBias _)
  simp [stageWeightPi, SerialStage.alpha, hB0]

private theorem incidenceCount_weakProbeSet_eq_sum (o : StageOutcome (Fin 6)) :
    o.incidenceCount weakProbeSet = ∑ p ∈ weakProbeSet, o.incidenceCount {p} := by
  have hcard : ∀ A : Finset (Fin 6), (A ∩ weakProbeSet).card =
      ∑ p ∈ weakProbeSet, (A ∩ {p}).card := fun A => by
    have h1 : ∀ p : Fin 6, (A ∩ {p}).card = if p ∈ A then 1 else 0 := fun p => by
      by_cases hp : p ∈ A
      · have heq : A ∩ {p} = {p} := Finset.inter_eq_right.2 (Finset.singleton_subset_iff.2 hp)
        rw [heq, Finset.card_singleton]; simp [hp]
      · have heq : A ∩ {p} = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
            not_and]; rintro hx rfl; exact hp hx
        rw [heq, Finset.card_empty]; simp [hp]
    simp_rw [h1]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext p; simp [and_comm]
  cases o with
  | intact H => exact hcard H
  | broken L R fp => cases fp with
    | none => exact hcard (L ∪ R)
    | some e => exact hcard (L ∪ R ∪ e.toFinset)

/-- The weak degree pays for all incidences of any selected weak probes, including repeated hits. -/
theorem sum_incidenceCount_le_recordWeakCount (C : SerialChain (Fin 6))
    (r : Fin C.len → StageOutcome (Fin 6)) {S : Finset (Fin 6)} (hS : S ⊆ weakProbeSet) :
    (∑ p ∈ S, ∑ z : Fin C.len, (r z).incidenceCount {p}) ≤ recordWeakCount C r := by
  rw [recordWeakCount]
  simp_rw [incidenceCount_weakProbeSet_eq_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_le_sum_of_subset (f := fun p => ∑ z : Fin C.len, (r z).incidenceCount {p}) hS

end Percolation.BondChain.Screens
