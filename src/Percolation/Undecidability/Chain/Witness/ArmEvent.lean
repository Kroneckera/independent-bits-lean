/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.BreakCases

/-!
# The arm with either anchor isolated

A side parameter specifies the active anchor. At one break, hits at the opposite
anchor are forbidden and all remaining restrictions are per-probe conditions. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

variable {k : ℕ}

/-- The anchor on the indicated side of a cut. -/
def tip (d : Bool) : Fin 8 := if d then anchorB else anchorA

private theorem probe_ne_tip (p : Fin 6) (d : Bool) : probeIdx p ≠ tip d := by
  cases d
  · exact probeIdx_ne_anchorA _
  · exact probeIdx_ne_anchorB _

/-- Junctions on the side of the cut where hits are permitted. -/
def armZone (d : Bool) (z : Fin k) : Finset (Fin (k + 1)) :=
  if d then univ.filter fun w => z.val < w.val else univ.filter fun w => w.val ≤ z.val

private theorem mem_opposite (d : Bool) (z : Fin k) (w : Fin (k + 1)) :
    w ∈ armZone (!d) z ↔ w ∉ armZone d z := by
  cases d <;> simp [armZone]

/-- The arm with hits permitted at `tip d` and the other anchor isolated. -/
def armEvent (d : Bool) (T : Finset (Fin 2)) (j : Option (Fin 4)) : Set (Setoid (Fin 8)) :=
  {π | IsSingleton π (tip (!d)) ∧ (∀ i, j = some i → π (tip d) (weakIdx i)) ∧
    (∀ x, π (tip d) x → x = tip d ∨ (∃ i, j = some i ∧ x = weakIdx i) ∨ x ∈ T.image screenIdx) ∧
    ∀ p, ¬π (tip d) (probeIdx p) → IsSingleton π (probeIdx p)}

private theorem arm_separate {π : Setoid (Fin 8)} {d : Bool} (hs : IsSingleton π (tip (!d))) :
    ¬π anchorA anchorB := by
  intro h
  cases d
  · exact (show anchorA ≠ anchorB by decide) (hs _ (π.symm h))
  · exact (show anchorB ≠ anchorA by decide) (hs _ h)

private theorem arm_singletons {π : Setoid (Fin 8)} {d : Bool} (hs : IsSingleton π (tip (!d))) :
    (∀ p, ¬π (tip d) (probeIdx p) → IsSingleton π (probeIdx p)) ↔
      ∀ x, ¬π anchorA x → ¬π anchorB x → IsSingleton π x := by
  constructor
  · intro hp x ha hb
    have h : ∀ i, x = probeIdx i → IsSingleton π x := by
      rintro i rfl
      exact hp i (by cases d <;> assumption)
    rcases fin8_cases_term x with rfl | rfl | ⟨i, rfl⟩ | ⟨s, rfl⟩
    · exact (ha (π.refl _)).elim
    · exact (hb (π.refl _)).elim
    · exact h (weakProbe i) rfl
    · exact h (screenProbe s) rfl
  · intro h p hp
    have hn : ¬π (tip (!d)) (probeIdx p) := fun e => probe_ne_tip p _ (hs _ e)
    cases d
    · exact h _ hp hn
    · exact h _ hn hp

private theorem exact_one_iff (π : Setoid (Fin 8)) (a : Fin 8) :
    IsExactBlock π {a} ↔ IsSingleton π a := by
  simp only [IsExactBlock, mem_singleton, forall_eq, IsSingleton, π.refl, true_and]

/-- The two orientations match the observable arm events. -/
theorem armEvent_eq (d : Bool) (T : Finset (Fin 2)) (j : Option (Fin 4)) :
    armEvent d T j = if d then screenArmLeftEvent ∅ T j else screenArmRightEvent ∅ T j := by
  ext π
  have h : π ∈ armEvent d T j ↔ ¬π anchorA anchorB ∧ IsSingleton π (tip (!d)) ∧
      (∀ i, j = some i → π (tip d) (weakIdx i)) ∧
      (∀ x, π (tip d) x → x = tip d ∨ (∃ i, j = some i ∧ x = weakIdx i) ∨ x ∈ T.image screenIdx) ∧
      ∀ x, ¬π anchorA x → ¬π anchorB x → IsSingleton π x := by
    constructor
    · rintro ⟨hs, hj, ha, hp⟩
      exact ⟨arm_separate hs, hs, hj, ha, (arm_singletons hs).mp hp⟩
    · rintro ⟨-, hs, hj, ha, hp⟩
      exact ⟨hs, hj, ha, (arm_singletons hs).mpr hp⟩
  rw [h]
  cases d <;> simp only [Bool.false_eq_true, ↓reduceIte, screenArmLeftEvent,
    screenArmRightEvent, Set.mem_ofPred_eq, image_empty, Finset.insert_empty, exact_one_iff] <;> rfl

/-- An intact spine cannot contribute to an arm. -/
theorem arm_all_open (d : Bool) (s : Fin 6 → Fin (k + 1) → Bool)
    (T : Finset (Fin 2)) (j : Option (Fin 4)) :
    spokePathPart k (spineAllOpen k) s ∉ armEvent d T j :=
  fun h => arm_separate h.1 (spokePath_spineAllOpen_conn_anchorA s (Fin.last k))

private theorem arm_hit (d : Bool) (z : Fin k) (s : Fin 6 → Fin (k + 1) → Bool)
    {p : Fin 6} {w : Fin (k + 1)} (hw : w ∈ armZone d z) (hs : s p w = true) :
    spokePathPart k (spineOneBreak z) s (tip d) (probeIdx p) := by
  change (spokePathNetwork k).conn _ (spokePathTerm k (tip d)) (spokePathTerm k (probeIdx p))
  rw [spokePathTerm_probeIdx]
  refine Relation.EqvGen.trans _ _ _ ?_ (Relation.EqvGen.symm _ _ (spokePath_conn_spoke _ s hs))
  cases d <;> simp only [armZone, Bool.false_eq_true, ↓reduceIte, mem_filter] at hw
  · exact spokePath_spineOneBreak_conn_left z s hw.2
  · exact Relation.EqvGen.symm _ _ (spokePath_spineOneBreak_conn_right z s hw.2)

private theorem arm_quiet (d : Bool) (z : Fin k) (s : Fin 6 → Fin (k + 1) → Bool)
    (hn : ∀ p w, w ∉ armZone d z → s p w = false) :
    IsSingleton (spokePathPart k (spineOneBreak z) s) (tip (!d)) := by
  have hcut := @spokePath_cut_invariant k (spineOneBreak z) s (↑(armZone (!d) z))
    (fun z' hz' => by
      have hne : z'.val ≠ z.val := fun h => (of_decide_eq_true hz') (Fin.ext h)
      cases d <;> simp [armZone] <;> omega)
    (fun p w w' hw hw' => by
      have h (a) (e : s p a = true) : a ∉ armZone (!d) z := fun h' => by
        rw [hn p a ((mem_opposite d z a).mp h')] at e
        contradiction
      exact iff_of_false (h w hw) (h w' hw'))
  intro x hx
  change (spokePathNetwork k).conn _ (spokePathTerm k (tip (!d))) (spokePathTerm k x) at hx
  have h := hcut hx
  have hp (p : Fin 6) (he : x = probeIdx p) : x = tip (!d) := by
    rw [he, spokePathTerm_probeIdx] at h
    have hh : ∃ w ∈ armZone (!d) z, s p w = true := h.mp (by
      cases d <;> simp [tip, spokePathTerm_anchorA, spokePathTerm_anchorB, armZone])
    obtain ⟨w, hw, hw'⟩ := hh
    rw [hn p w ((mem_opposite d z w).mp hw)] at hw'
    contradiction
  rcases fin8_cases_term x with rfl | rfl | ⟨i, e⟩ | ⟨sc, e⟩
  · cases d <;> simp [tip, spokePathTerm_anchorA, spokePathTerm_anchorB, armZone] at h ⊢
  · cases d <;> simp [tip, spokePathTerm_anchorA, spokePathTerm_anchorB, armZone] at h ⊢; omega
  · exact hp (weakProbe i) e
  · exact hp (screenProbe sc) e

/-- Per-probe restrictions for an arm, with a weak probe optionally required. -/
def armSpec (S : Finset (Fin (k + 1))) (T : Finset (Fin 2)) (j : Option (Fin 4))
    (p : Fin 6) (s : Fin (k + 1) → Bool) : Prop :=
  if h : p.val < 4 then
    if j = some ⟨p.val, h⟩ then (∃ w ∈ S, s w = true) ∧ ∀ w ∉ S, s w = false
    else ∀ w, s w = false
  else (∀ w ∉ S, s w = false) ∧ ((⟨p.val - 4, by omega⟩ : Fin 2) ∉ T → ∀ w ∈ S, s w = false)

/-- At weak probes the arm condition differentiates the optional hit from all misses. -/
theorem armSpec_weak (S : Finset (Fin (k + 1))) (T : Finset (Fin 2)) (j : Option (Fin 4))
    (i : Fin 4) (sp : Fin (k + 1) → Bool) :
    armSpec S T j (weakProbe i) sp ↔
      if j = some i then (∃ w ∈ S, sp w = true) ∧ ∀ w ∉ S, sp w = false
      else ∀ w, sp w = false := by
  unfold armSpec
  rw [dite_eq_left (show (weakProbe i).val < 4 from i.isLt)]
  rfl

/-- At one break the entire arm event is a product of per-probe conditions. -/
theorem arm_one_break (d : Bool) (z : Fin k) (s : Fin 6 → Fin (k + 1) → Bool)
    (T : Finset (Fin 2)) (j : Option (Fin 4)) :
    spokePathPart k (spineOneBreak z) s ∈ armEvent d T j ↔
      ∀ p, armSpec (armZone d z) T j p (s p) := by
  let π := spokePathPart k (spineOneBreak z) s
  have hweak (i : Fin 4) : weakIdx i ∉ T.image screenIdx := by
    rintro h
    obtain ⟨sc, -, e⟩ := mem_image.mp h
    exact weakIdx_ne_screenIdx _ _ e.symm
  constructor
  · rintro ⟨hs, hj, hb, -⟩ p
    have hn (w) (hw : w ∉ armZone d z) : s p w = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      exact probe_ne_tip p _ (hs _ (arm_hit (!d) z s ((mem_opposite d z w).mpr hw) e))
    have hit (w) (e : s p w = true) : π (tip d) (probeIdx p) :=
      arm_hit d z s (by by_contra h; simp [hn w h] at e) e
    rcases probe_eq_weak_or_screen p with ⟨i, rfl⟩ | ⟨sc, rfl⟩
    · rw [armSpec_weak]
      split_ifs with e
      · refine ⟨?_, hn⟩
        by_contra h
        have hc := spokePath_probe_singleton_of_all_false (spineOneBreak z) s (weakProbe i)
          fun w => by
            by_cases hw : w ∈ armZone d z
            · exact Bool.eq_false_iff.mpr fun he => h ⟨w, hw, he⟩
            · exact hn w hw
        exact probe_ne_tip (weakProbe i) d (hc _ (π.symm (hj i e))).symm
      · intro w
        apply Bool.eq_false_iff.mpr
        intro hw
        rcases hb _ (hit w hw) with h | ⟨i', hi', he⟩ | h
        · exact probe_ne_tip _ _ h
        · exact e ((weakIdx_injective he).symm ▸ hi')
        · exact hweak i h
    · simp only [armSpec, screenProbe, Nat.not_lt.mpr (Nat.le_add_left _ _), ↓reduceDIte,
        Nat.add_sub_cancel]
      refine ⟨hn, fun hsc w _ => Bool.eq_false_iff.mpr fun hw => ?_⟩
      rcases hb _ (hit w hw) with h | ⟨i, -, h⟩ | h
      · exact probe_ne_tip _ _ h
      · exact weakIdx_ne_screenIdx i sc h.symm
      · obtain ⟨t, ht, e⟩ := mem_image.mp h
        exact hsc (screenIdx_injective e ▸ ht)
  · intro h
    have hw (i : Fin 4) := h (weakProbe i)
    have hc (sc : Fin 2) := h (screenProbe sc)
    simp only [armSpec_weak] at hw
    simp only [armSpec, screenProbe, Nat.not_lt.mpr (Nat.le_add_left _ _), ↓reduceDIte,
      Nat.add_sub_cancel] at hc
    have hn (p w) (he : w ∉ armZone d z) : s p w = false := by
      rcases probe_eq_weak_or_screen p with ⟨i, rfl⟩ | ⟨sc, rfl⟩
      · have hi := hw i
        split_ifs at hi
        · exact hi.2 w he
        · exact hi w
      · exact (hc sc).1 w he
    have hs := arm_quiet d z s hn
    refine ⟨hs, ?_, ?_, ?_⟩
    · intro i hi
      have hwi := hw i
      rw [ite_eq_left hi] at hwi
      obtain ⟨w, hmem, he⟩ := hwi.1
      exact arm_hit d z s hmem he
    · intro x hx
      have hd : x ≠ tip (!d) := by
        rintro rfl
        exact (show tip d ≠ tip (!d) by cases d <;> decide) (hs _ (π.symm hx))
      rcases fin8_cases_term x with rfl | rfl | ⟨i, rfl⟩ | ⟨sc, rfl⟩
      · cases d <;> simp [tip] at hd ⊢
      · cases d <;> simp [tip] at hd ⊢
      · by_cases hi : j = some i
        · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
        · have hwi := hw i
          rw [ite_eq_right hi] at hwi
          exact (probe_ne_tip (weakProbe i) d ((spokePath_probe_singleton_of_all_false
            _ s _ hwi) _ (π.symm hx)).symm).elim
      · by_cases hsc : sc ∈ T
        · exact Or.inr (Or.inr (mem_image_of_mem _ hsc))
        · have he (w) : s (screenProbe sc) w = false :=
            if hw' : w ∈ armZone d z then (hc sc).2 hsc w hw' else hn _ w hw'
          exact (probe_ne_tip (screenProbe sc) d ((spokePath_probe_singleton_of_all_false
            _ s _ he) _ (π.symm hx)).symm).elim
    · intro p hp
      refine spokePath_probe_singleton_of_all_false _ _ _ fun w => ?_
      by_cases he : w ∈ armZone d z
      · exact Bool.eq_false_iff.mpr fun e => hp (arm_hit d z s he e)
      · exact hn _ _ he

end Percolation.BondChain.Spokes
