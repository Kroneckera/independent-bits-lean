/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.AllowanceSums

/-!
# Reflection of the one-break comparison law

See `GUIDE.md` §10. Reversing the order of the stages exchanges the two segments. The
record involution preserves their comparison mass and transports the normalized right arm
to the left arm of the reversed chain.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

variable {m : ℕ}

/-- Read stages from the other end and swap both hit sets at each break. -/
def reflectRecord (r : Fin m → StageOutcome (Fin 6)) (z : Fin m) := (r z.rev).swap

/-- Reflecting a record twice returns the original record. -/
theorem reflectRecord_involutive : Function.Involutive (@reflectRecord m) := by
  intro r
  funext z
  simp only [reflectRecord, Fin.rev_rev, StageOutcome.swap_swap]

private theorem noFreePairs_reflect (r : Fin m → StageOutcome (Fin 6)) :
    NoFreePairs (reflectRecord r) ↔ NoFreePairs r := by
  have go (a : Fin m → StageOutcome (Fin 6)) (h : NoFreePairs a) :
      NoFreePairs (reflectRecord a) := by
    intro z
    have hz := h z.rev
    unfold reflectRecord
    rcases he : a z.rev with H | ⟨L, R, _ | p⟩ <;> rw [he] at hz <;> exact hz
  exact ⟨fun h => reflectRecord_involutive r ▸ go _ h, go _⟩

private theorem leftSegHits_reflect (r : Fin m → StageOutcome (Fin 6)) (s : Fin m) :
    leftSegHits (reflectRecord r) s.rev = rightSegHits r s := by
  classical
  ext i
  simp only [leftSegHits, rightSegHits, mem_filter, mem_univ, true_and, reflectRecord,
    Fin.rev_rev]
  apply or_congr
  · constructor
    · rintro ⟨z, hz, h⟩
      refine ⟨z.rev, (Fin.lt_rev_iff.mp hz), ?_⟩
      cases h₀ : r z.rev <;> rw [h₀] at h <;> exact h
    · rintro ⟨z, hz, h⟩
      refine ⟨z.rev, Fin.rev_lt_rev.mpr hz, ?_⟩
      rw [Fin.rev_rev]
      cases h₀ : r z <;> rw [h₀] at h <;> exact h
  · cases r s <;> rfl

private theorem rightSegHits_reflect (r : Fin m → StageOutcome (Fin 6)) (s : Fin m) :
    rightSegHits (reflectRecord r) s.rev = leftSegHits r s := by
  rw [← leftSegHits_reflect, reflectRecord_involutive r, Fin.rev_rev]

variable (C : SerialChain (Fin 6))

/-- A break and its reflection have the same normalized weight. -/
theorem alpha_reverse (s : Fin C.len) : (C.reverse.stages s.rev).alpha = (C.stages s).alpha := by
  rw [C.reverse_stages, Fin.rev_rev]
  simp only [SerialStage.alpha, SerialStage.reverse_breakNoHitsProb, SerialStage.allMissProd,
    SerialStage.reverse_missProb]

/-- Reversing the chain preserves the all-miss product. -/
theorem aStar_reverse : C.reverse.aStar = C.aStar := by
  refine Fintype.prod_equiv (Fin.revPerm : Equiv.Perm (Fin C.len)) _ _ fun z => ?_
  simp only [Fin.revPerm_apply, C.reverse_stages, SerialStage.allMissProd,
    SerialStage.reverse_missProb]

/-- Reversing the chain preserves the total normalized break weight. -/
theorem sigma_reverse : C.reverse.sigma = C.sigma := by
  symm
  exact Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin C.len)) _ _ fun z =>
    (alpha_reverse C z).symm

private theorem oneBreakNumW_reverse (s : Fin C.len) (T : Finset (Fin 2))
    (L R : Finset (Fin 4)) :
    oneBreakNumW C.reverse s.rev true T L R = oneBreakNumW C s false T R L := by
  classical
  symm
  unfold oneBreakNumW
  refine Fintype.sum_equiv
    (Equiv.mk reflectRecord reflectRecord reflectRecord_involutive reflectRecord_involutive)
    _ _ fun r => ?_
  have hbr : (∀ z, (reflectRecord r z).isBroken = decide (z = s.rev)) ↔
      ∀ z, (r z).isBroken = decide (z = s) := by
    simp only [reflectRecord, StageOutcome.isBroken_swap, ← Fin.rev_eq_iff (j := s)]
    exact (Fin.rev_surjective.forall (p := fun z => (r z).isBroken = decide (z = s))).symm
  have hw : C.reverse.compLayer 1 (reflectRecord r) = C.compLayer 1 r := C.compLayer_reverse 1 r
  change (if _ then _ else _) = (if _ then C.reverse.compLayer 1 (reflectRecord r) else _)
  refine if_congr ?_ hw.symm rfl
  refine and_congr hbr.symm (and_congr (noFreePairs_reflect r).symm ?_)
  erw [show leftSegHits (reflectRecord r) s.rev = _ from leftSegHits_reflect r s,
    show rightSegHits (reflectRecord r) s.rev = _ from rightSegHits_reflect r s]
  exact and_left_comm

/-- Normalized left-arm comparison coefficient `a_s(T)` (`jOpt = none`) or `a'_s(T)` (`some j`). -/
noncomputable def armLComp (C : SerialChain (Fin 6)) (h : ℝ) (s : Fin C.len)
    (B : Finset (Fin 4)) (T : Finset (Fin 2)) (jOpt : Option (Fin 4)) : ℝ :=
  match jOpt with
  | none => oneBreakNumW C s true T B ∅ / (C.aStar * (C.stages s).alpha * h ^ B.card)
  | some j => oneBreakNumW C s true T B {j} / (C.aStar * (C.stages s).alpha * h ^ (B.card + 1))

/-- The right comparison arm is the left arm seen from the opposite end. -/
noncomputable def armRComp (C : SerialChain (Fin 6)) (h : ℝ) (t : Fin C.len)
    (K : Finset (Fin 4)) (T : Finset (Fin 2)) (jOpt : Option (Fin 4)) : ℝ :=
  armLComp C.reverse h t.rev K T jOpt

/-- The reflected coefficient counts the prescribed right hits in the original chain. -/
theorem armRComp_eq (h : ℝ) (t : Fin C.len) (K : Finset (Fin 4)) (T : Finset (Fin 2))
    (jOpt : Option (Fin 4)) :
    armRComp C h t K T jOpt =
      match jOpt with
      | none => oneBreakNumW C t false T ∅ K / (C.aStar * (C.stages t).alpha * h ^ K.card)
      | some j => oneBreakNumW C t false T {j} K /
          (C.aStar * (C.stages t).alpha * h ^ (K.card + 1)) := by
  cases jOpt <;> simp only [armRComp, armLComp, oneBreakNumW_reverse, aStar_reverse, alpha_reverse]

/-- Pair comparison coefficient `P_{s, t}` in the alternating screen sum. -/
noncomputable def screenCompP (C : SerialChain (Fin 6)) (h : ℝ) (j : Fin 4)
    (B K : Finset (Fin 4)) (s t : Fin C.len) : ℝ :=
  ∑ T : Finset (Fin 2), (-1 : ℝ) ^ T.card * C.qHatSet (T.image screenProbe) *
    screenBilin h (C.qHat (weakProbe j))
      (armLComp C h s B T none) (armLComp C h s B T (some j))
      (armRComp C h t K T none) (armRComp C h t K T (some j))

end Percolation.BondChain.Screens
