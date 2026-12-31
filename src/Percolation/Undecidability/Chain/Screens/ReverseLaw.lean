/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.Reflection

/-!
# Reflection of observables and weighted errors

See `GUIDE.md` §10. The anchor transposition carries a left-arm event to a right-arm
event. Reindexing records transports the true and comparison layers with the same incidence
weight. Thus an arm estimate can be applied in either direction without changing its scale.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

private def τ : Equiv.Perm (Fin 8) := Equiv.swap anchorA anchorB

private theorem τ_anchorA : τ anchorA = anchorB := Equiv.swap_apply_left _ _
private theorem τ_anchorB : τ anchorB = anchorA := Equiv.swap_apply_right _ _

private theorem τ_probe (i : Fin 6) : τ (probeIdx i) = probeIdx i :=
  Equiv.swap_apply_of_ne_of_ne (probeIdx_ne_anchorA i) (probeIdx_ne_anchorB i)

private theorem τ_weak (i : Fin 4) : τ (weakIdx i) = weakIdx i := τ_probe (weakProbe i)

private theorem τ_screen (i : Fin 2) : τ (screenIdx i) = screenIdx i := τ_probe (screenProbe i)

private theorem left_event_map (π : Setoid (Fin 8)) (B : Finset (Fin 4)) (T : Finset (Fin 2))
    (j : Option (Fin 4)) : π.map τ ∈ screenArmLeftEvent B T j ↔
      π ∈ screenArmRightEvent B T j := by
  have hblock (x) : τ x ∈ insert anchorA (B.image weakIdx) ↔
      x ∈ insert anchorB (B.image weakIdx) := by
    simp only [mem_insert, mem_image, ← τ_anchorB, τ.injective.eq_iff]
    refine or_congr_right (exists_congr fun i => and_congr_right fun _ => ?_)
    exact (congrArg (· = τ x) (τ_weak i).symm).to_iff.trans τ.injective.eq_iff
  have hscr (x) : τ x ∈ T.image screenIdx ↔ x ∈ T.image screenIdx := by
    simp only [mem_image]
    refine exists_congr fun i => and_congr_right fun _ => ?_
    exact (congrArg (· = τ x) (τ_screen i).symm).to_iff.trans τ.injective.eq_iff
  have hex : IsExactBlock (π.map τ) (insert anchorA (B.image weakIdx)) ↔
      IsExactBlock π (insert anchorB (B.image weakIdx)) := by
    unfold IsExactBlock
    apply and_congr
    · rw [τ.surjective.forall]
      refine forall_congr' fun x => ?_
      rw [hblock]
      refine imp_congr_right fun _ => ?_
      rw [τ.surjective.forall]
      simp only [hblock, Setoid.map_rel_map_iff π τ.injective]
    · rw [τ.surjective.forall]
      refine forall_congr' fun x => ?_
      rw [hblock]
      refine imp_congr_right fun _ => ?_
      rw [τ.surjective.forall]
      simp only [hblock, Setoid.map_rel_map_iff π τ.injective]
  have hrel (x y) : (π.map τ) (τ x) (τ y) ↔ π x y := Setoid.map_rel_map_iff π τ.injective
  have hs (x) : IsSingleton (π.map τ) (τ x) ↔ IsSingleton π x := by
    unfold IsSingleton
    rw [τ.surjective.forall]
    simp only [hrel, τ.injective.eq_iff]
  simp only [screenArmLeftEvent, screenArmRightEvent, Set.mem_ofPred_eq, hex]
  refine and_congr ?_ (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_)))
  · have e := hrel anchorB anchorA
    rw [τ_anchorA, τ_anchorB] at e
    exact (e.trans ⟨π.symm', π.symm'⟩).not
  · refine forall_congr' fun i => imp_congr_right fun _ => ?_
    simpa only [τ_anchorA, τ_weak] using hrel anchorA (weakIdx i)
  · rw [τ.surjective.forall]
    refine forall_congr' fun x => ?_
    have h := hrel anchorA x
    rw [τ_anchorA] at h
    have he (i) : τ x = weakIdx i ↔ x = weakIdx i := by
      rw [← τ_weak i, τ.injective.eq_iff, τ_weak]
    rw [h, hscr, ← τ_anchorA, τ.injective.eq_iff]
    simp only [he]
  · rw [τ.surjective.forall]
    refine forall_congr' fun x => ?_
    have ha := hrel anchorA x
    have hb := hrel anchorB x
    rw [τ_anchorA] at ha
    rw [τ_anchorB] at hb
    rw [ha, hb, hs]
    exact ⟨fun h a b => h b a, fun h a b => h b a⟩

variable (C : SerialChain (Fin 6))

/-- The left arm of a reversed chain has the original right-arm probability. -/
theorem lawProb_arm_reverse (B : Finset (Fin 4)) (T : Finset (Fin 2)) (j : Option (Fin 4)) :
    lawProb (chainLawEight C.reverse) (screenArmLeftEvent B T j) =
      lawProb (chainLawEight C) (screenArmRightEvent B T j) := by
  have e : terminalEquiv ∘ Sum.map Bool.not (id : Fin 6 → Fin 6) = τ ∘ terminalEquiv := by
    funext x
    rcases x with (_ | _) | i
    · exact τ_anchorA.symm
    · exact τ_anchorB.symm
    · exact (τ_probe i).symm
  unfold chainLawEight
  rw [C.chainLaw_reverse, ← lawMap_comp, e, lawMap_comp, lawProb_lawMap]
  exact congrArg (lawProb _) (Set.ext fun π => left_event_map π B T j)

open scoped Classical in
private theorem outcome_reverse (S : SerialStage (Fin 6)) (ω : Fin S.numEdges → Bool) :
    S.reverse.outcome ω = (S.outcome ω).swap := by
  have hfp : S.reverse.isFreePair = S.isFreePair := by
    funext i j w
    exact propext (S.reverse_isFreePair i j w)
  let pick (P : Fin 6 → Fin 6 → Prop) : Option (Sym2 (Fin 6)) :=
    if h : ∃ i j, P i j then some s(h.choose, h.choose_spec.choose) else none
  have ep : pick (fun i j => S.reverse.isFreePair i j ω) =
      pick (fun i j => S.isFreePair i j ω) := by rw [hfp]
  unfold SerialStage.outcome
  rw [S.reverse_breakEvent]
  simp only [SerialStage.reverse_hitEvent, Bool.not_false, Bool.not_true,
    SerialStage.reverse_hitsEnd]
  split <;> rename_i hw
  · erw [ite_eq_left hw]
    have eq : (∃ i j, S.reverse.isFreePair i j ω) ↔ ∃ i j, S.isFreePair i j ω := by rw [hfp]
    by_cases ha : ∃ i j, S.reverse.isFreePair i j ω
    · have hb := eq.mp ha
      unfold pick at ep
      erw [dite_eq_left ha, dite_eq_left hb] at ep ⊢
      exact congrArg (StageOutcome.broken _ _) ep
    · erw [dite_eq_right ha, dite_eq_right (mt eq.mpr ha)]; rfl
  · erw [ite_eq_right hw]; rfl

private theorem trueLayer_reflect (k : ℕ) (r : Fin C.len → StageOutcome (Fin 6)) :
    C.reverse.trueLayer k (reflectRecord r) = C.trueLayer k r := by
  have hc : (univ.filter fun z => (reflectRecord r z).isBroken = true).card =
      (univ.filter fun z => (r z).isBroken = true).card := by
    refine card_equiv (Fin.revPerm : Equiv.Perm (Fin C.len)) (fun z => ?_)
    simp only [mem_filter, reflectRecord, Fin.revPerm_apply, StageOutcome.isBroken_swap, mem_univ]
  unfold SerialChain.trueLayer
  erw [hc]
  split_ifs
  · refine Fintype.prod_equiv (Fin.revPerm : Equiv.Perm (Fin C.len)) _ _ fun z => ?_
    have he (S : SerialStage (Fin 6)) (o : StageOutcome (Fin 6)) :
        bernProb S.reverse.bias {ω | S.reverse.outcome ω = o.swap} =
          bernProb S.bias {ω | S.outcome ω = o} := by
      apply congrArg (bernProb S.bias)
      ext ω
      change S.reverse.outcome ω = o.swap ↔ S.outcome ω = o
      erw [outcome_reverse S ω]
      exact (show Function.Involutive (@StageOutcome.swap (Fin 6)) from
        StageOutcome.swap_swap).injective.eq_iff
    change (if (r z.rev).swap.isBroken then
      (C.stages z.rev).reverse.trueBreakWeight (r z.rev).swap
      else (C.stages z.rev).reverse.trueIntactWeight (r z.rev).swap) =
        if (r z.rev).isBroken then (C.stages z.rev).trueBreakWeight (r z.rev)
        else (C.stages z.rev).trueIntactWeight (r z.rev)
    simp only [SerialStage.trueBreakWeight, SerialStage.trueIntactWeight,
      StageOutcome.isBroken_swap, he]
  · rfl

private theorem chainHNorm_reverse (h : ℝ) (f : (Fin C.len → StageOutcome (Fin 6)) → ℝ)
    (g : (Fin C.reverse.len → StageOutcome (Fin 6)) → ℝ)
    (he : ∀ r, g (reflectRecord r) = f r) : chainHNorm C.reverse h g = chainHNorm C h f := by
  symm
  unfold chainHNorm
  let e : Equiv.Perm (Fin C.len → StageOutcome (Fin 6)) :=
    ⟨reflectRecord, reflectRecord, reflectRecord_involutive, reflectRecord_involutive⟩
  refine Fintype.sum_equiv e _ _ fun r => ?_
  have hc : recordWeakCount C.reverse (reflectRecord r) = recordWeakCount C r := by
    unfold recordWeakCount
    refine Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin C.len)) _ _ fun z => ?_
    change (r z.rev).swap.incidenceCount weakProbeSet = (r z.rev).incidenceCount weakProbeSet
    rcases r z.rev with H | ⟨L, R, _ | p⟩
    · rfl
    all_goals simp only [StageOutcome.incidenceCount, StageOutcome.swap, union_comm R L]
  exact congrArg₂ (· * ·) (congrArg (fun d : ℕ => h ^ (-(d : ℤ))) hc.symm)
    (congrArg abs (he r).symm)

/-- Reflection preserves the sum of the true and comparison norms at each break count. -/
theorem layerNorm_reverse (h : ℝ) (k : ℕ) :
    chainHNorm C.reverse h (C.reverse.trueLayer k) +
      chainHNorm C.reverse h (C.reverse.compLayer k) =
      chainHNorm C h (C.trueLayer k) + chainHNorm C h (C.compLayer k) :=
  congrArg₂ (· + ·) (chainHNorm_reverse C h _ _ (trueLayer_reflect C k))
    (chainHNorm_reverse C h _ _ (C.compLayer_reverse k))

/-- The one-break error has the same weighted norm after reflection. -/
theorem firstError_reverse (h : ℝ) :
    chainHNorm C.reverse h (C.reverse.trueLayer 1 - C.reverse.compLayer 1) =
      chainHNorm C h (C.trueLayer 1 - C.compLayer 1) :=
  chainHNorm_reverse C h _ _ fun r =>
    congrArg₂ (· - ·) (trueLayer_reflect C 1 r) (C.compLayer_reverse 1 r)

end Percolation.BondChain.Screens
