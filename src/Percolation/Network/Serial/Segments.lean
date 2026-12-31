/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Serial.Outcome

/-!
# Segments determined by breaks

The join of the stage partitions groups the junctions and the probes in each intact run.
The formula allows different runs to have common probes.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

variable {I : Type*} [DecidableEq I] {m : ℕ}

/-- A chain record `r` has no local free pairs. -/
def NoFreePairs (r : Fin m → StageOutcome I) : Prop :=
  ∀ z, match r z with | .broken _ _ (some _) => False | _ => True

open scoped Classical in
/-- The set of probes hitting the left segment (`z ≤ s`) of a single break `s`. -/
noncomputable def leftSegHits [Fintype I] (r : Fin m → StageOutcome I) (s : Fin m) : Finset I :=
  Finset.univ.filter fun i =>
    (∃ z < s, match r z with | .intact H => i ∈ H | _ => False) ∨
    match r s with | .broken L _ _ => i ∈ L | _ => False

open scoped Classical in
/-- The set of probes hitting the right segment (`z ≥ s`) of a single break `s`. -/
noncomputable def rightSegHits [Fintype I] (r : Fin m → StageOutcome I) (s : Fin m) : Finset I :=
  Finset.univ.filter fun i =>
    (∃ z, s < z ∧ match r z with | .intact H => i ∈ H | _ => False) ∨
    match r s with | .broken _ R _ => i ∈ R | _ => False

open scoped Classical in
/-- The set of probes hitting the middle segment (`s ≤ z ≤ t`) of two breaks `s < t`. -/
noncomputable def midSegHits [Fintype I] (r : Fin m → StageOutcome I) (s t : Fin m) : Finset I :=
  Finset.univ.filter fun i =>
    (match r s with | .broken _ R _ => i ∈ R | _ => False) ∨
    (∃ z, s < z ∧ z < t ∧ match r z with | .intact H => i ∈ H | _ => False) ∨
    (match r t with | .broken L _ _ => i ∈ L | _ => False)

/-- Junctions and probes in the initial segment. -/
def leftSegSet (s : Fin m) (L : Finset I) : Set (Fin (m + 1) ⊕ I) :=
  {x | match x with
    | .inl k => k.val ≤ s.val
    | .inr i => i ∈ L}

/-- Junctions and probes between two breaks. -/
def midSegSet (s t : Fin m) (J : Finset I) : Set (Fin (m + 1) ⊕ I) :=
  {x | match x with
    | .inl k => s.val < k.val ∧ k.val ≤ t.val
    | .inr i => i ∈ J}

/-- Junctions and probes in the final segment. -/
def rightSegSet (t : Fin m) (R : Finset I) : Set (Fin (m + 1) ⊕ I) :=
  {x | match x with
    | .inl k => t.val < k.val
    | .inr i => i ∈ R}

/-- Junctions of an intact run belong to a common block. -/
lemma iSup_stagePart_intact_range {r : Fin m → StageOutcome I} {a b : ℕ} (hb : b ≤ m)
    (hint : ∀ z : Fin m, a ≤ z.val → z.val < b → (r z).isBroken = false)
    {k₁ k₂ : Fin (m + 1)} (hk₁ : a ≤ k₁.val ∧ k₁.val ≤ b)
    (hk₂ : a ≤ k₂.val ∧ k₂.val ≤ b) :
    (⨆ z : Fin m, StageOutcome.stagePart z (r z)) (.inl k₁) (.inl k₂) := by
  set P := ⨆ z : Fin m, StageOutcome.stagePart z (r z)
  have hstep : ∀ d : ℕ, ∀ (ha : a + d ≤ b),
      P (.inl ⟨a, by omega⟩) (.inl ⟨a + d, by omega⟩) := by
    intro d
    induction d with
    | zero => intro _; exact P.refl' _
    | succ d ih =>
      intro ha
      have hprev := ih (by omega)
      let z : Fin m := ⟨a + d, by omega⟩
      have hz_nb : (r z).isBroken = false :=
        hint z (show a ≤ a + d by omega) (show a + d < b by omega)
      cases hrz : r z with
      | broken _ _ _ => simp [hrz, StageOutcome.isBroken] at hz_nb
      | intact H =>
        have hjoin : StageOutcome.stagePart z (r z) (.inl z.castSucc) (.inl z.succ) := by
          rw [hrz]
          exact Or.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
        have hPjoin : P (.inl z.castSucc) (.inl z.succ) :=
          (le_iSup (fun z => StageOutcome.stagePart z (r z)) z) hjoin
        have h1 : z.castSucc = ⟨a + d, by omega⟩ := Fin.ext rfl
        have h2 : z.succ = ⟨a + (d + 1), by omega⟩ := Fin.ext (by simp [z]; omega)
        rw [h1, h2] at hPjoin
        exact P.trans' hprev hPjoin
  have h1 : P (.inl ⟨a, by omega⟩) (.inl k₁) := by
    have := hstep (k₁.val - a) (by omega)
    convert this using 2
    exact Fin.ext (Nat.add_sub_of_le hk₁.1).symm
  have h2 : P (.inl ⟨a, by omega⟩) (.inl k₂) := by
    have := hstep (k₂.val - a) (by omega)
    convert this using 2
    exact Fin.ext (Nat.add_sub_of_le hk₂.1).symm
  exact P.trans' (P.symm' h1) h2

/-- A single break gives the join of the two segment blocks. -/
lemma iSup_stagePart_one_break [Fintype I] {r : Fin m → StageOutcome I}
    (hfp : NoFreePairs r) {s : Fin m} (hbrk : ∀ z, (r z).isBroken = decide (z = s)) :
    (⨆ z : Fin m, StageOutcome.stagePart z (r z)) =
      Setoid.block (leftSegSet s (leftSegHits r s)) ⊔
      Setoid.block (rightSegSet s (rightSegHits r s)) := by
  set P := ⨆ z : Fin m, StageOutcome.stagePart z (r z)
  set L' := leftSegHits r s
  set R' := rightSegHits r s
  refine le_antisymm (iSup_le fun z => ?_) (sup_le ?_ ?_)
  · rcases lt_trichotomy z s with hzs | hzeqs | hsz
    · have hnb : (r z).isBroken = false := by simp [hbrk z, hzs.ne]
      cases hrz : r z with
      | broken _ _ _ => simp [hrz, StageOutcome.isBroken] at hnb
      | intact H =>
        refine le_trans ?_ le_sup_left
        refine Setoid.block_mono fun x hx => ?_
        rcases Set.mem_insert_iff.1 hx with rfl | hx
        · exact Nat.le_of_lt hzs
        · rcases Set.mem_insert_iff.1 hx with rfl | hx
          · exact hzs
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
            simp only [leftSegSet, Set.mem_ofPred_eq, L', leftSegHits, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact Or.inl ⟨z, hzs, by simp [hrz, hi]⟩
    · subst z
      have hb : (r s).isBroken = true := by simp [hbrk s]
      cases hrs : r s with
      | intact _ => simp [hrs, StageOutcome.isBroken] at hb
      | broken Ls Rs fp =>
        cases fp with
        | some e => have := hfp s; simp [hrs] at this
        | none =>
          simp only [StageOutcome.stagePart, sup_bot_eq]
          refine sup_le ((Setoid.block_mono fun x hx => ?_).trans le_sup_left)
            ((Setoid.block_mono fun x hx => ?_).trans le_sup_right)
          · rcases Set.mem_insert_iff.1 hx with rfl | hx
            · exact Nat.le_refl s.val
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
              simp only [leftSegSet, Set.mem_ofPred_eq, L', leftSegHits, Finset.mem_filter,
                Finset.mem_univ, true_and]
              exact Or.inr (by simp [hrs, hi])
          · rcases Set.mem_insert_iff.1 hx with rfl | hx
            · exact Nat.lt_succ_self s.val
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
              simp only [rightSegSet, Set.mem_ofPred_eq, R', rightSegHits, Finset.mem_filter,
                Finset.mem_univ, true_and]
              exact Or.inr (by simp [hrs, hi])
    · have hnb : (r z).isBroken = false := by simp [hbrk z, hsz.ne']
      cases hrz : r z with
      | broken _ _ _ => simp [hrz, StageOutcome.isBroken] at hnb
      | intact H =>
        refine le_trans ?_ le_sup_right
        refine Setoid.block_mono fun x hx => ?_
        rcases Set.mem_insert_iff.1 hx with rfl | hx
        · exact hsz
        · rcases Set.mem_insert_iff.1 hx with rfl | hx
          · exact Nat.lt_trans hsz (Nat.lt_succ_self z.val)
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
            simp only [rightSegSet, Set.mem_ofPred_eq, R', rightSegHits, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact Or.inl ⟨z, hsz, by simp [hrz, hi]⟩
  · refine Setoid.block_le_iff.2 fun x hx y hy => ?_
    have hLconn : ∀ u ∈ leftSegSet s L', P (.inl 0) u := by
      intro u hu
      have hjunc : ∀ k : Fin (m + 1), k.val ≤ s.val → P (.inl 0) (.inl k) := fun k hk =>
        iSup_stagePart_intact_range (a := 0) (b := s.val) (Nat.le_of_lt s.isLt)
          (fun z _ hzs => by simp [hbrk z, Fin.ne_of_lt hzs])
          ⟨Nat.zero_le _, Nat.zero_le _⟩ ⟨Nat.zero_le _, hk⟩
      rcases u with k | i
      · exact hjunc k hu
      · simp only [leftSegSet, Set.mem_ofPred_eq, L', leftSegHits, Finset.mem_filter,
          Finset.mem_univ, true_and] at hu
        rcases hu with ⟨z, hzs, hz⟩ | hs
        · cases hrz : r z with
          | broken _ _ _ => simp [hrz] at hz
          | intact H =>
            rw [hrz] at hz
            have h1 : P (.inl 0) (.inl z.castSucc) := hjunc z.castSucc (Nat.le_of_lt hzs)
            have h2 : P (.inl z.castSucc) (.inr i) :=
              (le_iSup (fun z => StageOutcome.stagePart z (r z)) z) (by
                rw [hrz]
                exact Or.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _
                  (Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz)))⟩)
            exact P.trans' h1 h2
        · cases hrs : r s with
          | intact _ => simp [hrs] at hs
          | broken Ls Rs fp =>
            rw [hrs] at hs
            have h1 : P (.inl 0) (.inl s.castSucc) := hjunc s.castSucc le_rfl
            have h2 : P (.inl s.castSucc) (.inr i) :=
              (le_iSup (fun z => StageOutcome.stagePart z (r z)) s) (by
                rw [hrs]
                exact (le_sup_left.trans le_sup_left : Setoid.block _ ≤ _)
                  (Or.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _
                    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hs))⟩))
            exact P.trans' h1 h2
    exact P.trans' (P.symm' (hLconn x hx)) (hLconn y hy)
  · refine Setoid.block_le_iff.2 fun x hx y hy => ?_
    have hRconn : ∀ u ∈ rightSegSet s R', P (.inl (Fin.last m)) u := by
      intro u hu
      have hjunc : ∀ k : Fin (m + 1), s.val < k.val → P (.inl (Fin.last m)) (.inl k) :=
        fun k hk =>
          iSup_stagePart_intact_range (a := s.val + 1) (b := m) le_rfl
          (fun z hsz _ => by simp [hbrk z, Fin.ne_of_gt (show s < z from hsz)])
          ⟨s.isLt, le_rfl⟩ ⟨hk, Nat.le_of_lt_succ k.isLt⟩
      rcases u with k | i
      · exact hjunc k hu
      · simp only [rightSegSet, Set.mem_ofPred_eq, R', rightSegHits, Finset.mem_filter,
          Finset.mem_univ, true_and] at hu
        rcases hu with ⟨z, hsz, hz⟩ | hs
        · cases hrz : r z with
          | broken _ _ _ => simp [hrz] at hz
          | intact H =>
            rw [hrz] at hz
            have h1 : P (.inl (Fin.last m)) (.inl z.castSucc) := hjunc z.castSucc hsz
            have h2 : P (.inl z.castSucc) (.inr i) :=
              (le_iSup (fun z => StageOutcome.stagePart z (r z)) z) (by
                rw [hrz]
                exact Or.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _
                  (Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz)))⟩)
            exact P.trans' h1 h2
        · cases hrs : r s with
          | intact _ => simp [hrs] at hs
          | broken Ls Rs fp =>
            rw [hrs] at hs
            have h1 : P (.inl (Fin.last m)) (.inl s.succ) := hjunc s.succ (Nat.lt_succ_self _)
            have h2 : P (.inl s.succ) (.inr i) :=
              (le_iSup (fun z => StageOutcome.stagePart z (r z)) s) (by
                rw [hrs]
                exact (le_sup_right.trans le_sup_left : Setoid.block _ ≤ _)
                  (Or.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _
                    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hs))⟩))
            exact P.trans' h1 h2
    exact P.trans' (P.symm' (hRconn x hx)) (hRconn y hy)

private lemma iSup_stagePart_two_breaks_le [Fintype I] {r : Fin m → StageOutcome I}
    (hfp : NoFreePairs r) {s t : Fin m} (hst : s < t)
    (hbrk : ∀ z, (r z).isBroken = decide (z = s ∨ z = t)) :
    (⨆ z : Fin m, StageOutcome.stagePart z (r z)) ≤
      Setoid.block (leftSegSet s (leftSegHits r s)) ⊔
      Setoid.block (midSegSet s t (midSegHits r s t)) ⊔
      Setoid.block (rightSegSet t (rightSegHits r t)) := by
  set L' := leftSegHits r s
  set J' := midSegHits r s t
  set R' := rightSegHits r t
  refine iSup_le fun z => ?_
  rcases lt_trichotomy z s with hzs | hzeqs | hsz
  · have hnb : (r z).isBroken = false := by simp [hbrk z, hzs.ne, (hzs.trans hst).ne]
    cases hrz : r z with
    | broken _ _ _ => simp [hrz, StageOutcome.isBroken] at hnb
    | intact H =>
      refine le_trans ?_ (le_sup_left.trans le_sup_left)
      refine Setoid.block_mono fun x hx => ?_
      rcases Set.mem_insert_iff.1 hx with rfl | hx
      · exact Nat.le_of_lt hzs
      · rcases Set.mem_insert_iff.1 hx with rfl | hx
        · exact hzs
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
          simp only [leftSegSet, Set.mem_ofPred_eq, L', leftSegHits, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact Or.inl ⟨z, hzs, by simp [hrz, hi]⟩
  · subst z
    have hb : (r s).isBroken = true := by simp [hbrk s]
    cases hrs : r s with
    | intact _ => simp [hrs, StageOutcome.isBroken] at hb
    | broken Ls Rs fp =>
      cases fp with
      | some e => have := hfp s; simp [hrs] at this
      | none =>
        simp only [StageOutcome.stagePart, sup_bot_eq]
        refine sup_le
          ((Setoid.block_mono fun x hx => ?_).trans (le_sup_left.trans le_sup_left))
          ((Setoid.block_mono fun x hx => ?_).trans (le_sup_right.trans le_sup_left))
        · rcases Set.mem_insert_iff.1 hx with rfl | hx
          · exact Nat.le_refl s.val
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
            simp only [leftSegSet, Set.mem_ofPred_eq, L', leftSegHits, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact Or.inr (by simp [hrs, hi])
        · rcases Set.mem_insert_iff.1 hx with rfl | hx
          · exact ⟨Nat.lt_succ_self s.val, hst⟩
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
            simp only [midSegSet, Set.mem_ofPred_eq, J', midSegHits, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact Or.inl (by simp [hrs, hi])
  · rcases lt_trichotomy z t with hzt | hzeqt | htz
    · have hnb : (r z).isBroken = false := by simp [hbrk z, hsz.ne', hzt.ne]
      cases hrz : r z with
      | broken _ _ _ => simp [hrz, StageOutcome.isBroken] at hnb
      | intact H =>
        refine le_trans ?_ (le_sup_right.trans le_sup_left)
        refine Setoid.block_mono fun x hx => ?_
        rcases Set.mem_insert_iff.1 hx with rfl | hx
        · exact ⟨hsz, Nat.le_of_lt hzt⟩
        · rcases Set.mem_insert_iff.1 hx with rfl | hx
          · exact ⟨Nat.lt_trans hsz (Nat.lt_succ_self _), hzt⟩
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
            simp only [midSegSet, Set.mem_ofPred_eq, J', midSegHits, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact Or.inr (Or.inl ⟨z, hsz, hzt, by simp [hrz, hi]⟩)
    · subst z
      have hb : (r t).isBroken = true := by simp [hbrk t]
      cases hrt : r t with
      | intact _ => simp [hrt, StageOutcome.isBroken] at hb
      | broken Lt Rt fp =>
        cases fp with
        | some e => have := hfp t; simp [hrt] at this
        | none =>
          simp only [StageOutcome.stagePart, sup_bot_eq]
          refine sup_le
            ((Setoid.block_mono fun x hx => ?_).trans (le_sup_right.trans le_sup_left))
            ((Setoid.block_mono fun x hx => ?_).trans le_sup_right)
          · rcases Set.mem_insert_iff.1 hx with rfl | hx
            · exact ⟨hst, le_rfl⟩
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
              simp only [midSegSet, Set.mem_ofPred_eq, J', midSegHits, Finset.mem_filter,
                Finset.mem_univ, true_and]
              exact Or.inr (Or.inr (by simp [hrt, hi]))
          · rcases Set.mem_insert_iff.1 hx with rfl | hx
            · exact Nat.lt_succ_self t.val
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
              simp only [rightSegSet, Set.mem_ofPred_eq, R', rightSegHits, Finset.mem_filter,
                Finset.mem_univ, true_and]
              exact Or.inr (by simp [hrt, hi])
    · have hnb : (r z).isBroken = false := by simp [hbrk z, hsz.ne', htz.ne']
      cases hrz : r z with
      | broken _ _ _ => simp [hrz, StageOutcome.isBroken] at hnb
      | intact H =>
        refine le_trans ?_ le_sup_right
        refine Setoid.block_mono fun x hx => ?_
        rcases Set.mem_insert_iff.1 hx with rfl | hx
        · exact htz
        · rcases Set.mem_insert_iff.1 hx with rfl | hx
          · exact Nat.lt_trans htz (Nat.lt_succ_self z.val)
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
            simp only [rightSegSet, Set.mem_ofPred_eq, R', rightSegHits, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact Or.inl ⟨z, htz, by simp [hrz, hi]⟩

private lemma iSup_stagePart_two_breaks_ge [Fintype I] {r : Fin m → StageOutcome I}
    {s t : Fin m} (hst : s < t)
    (hbrk : ∀ z, (r z).isBroken = decide (z = s ∨ z = t)) :
    Setoid.block (leftSegSet s (leftSegHits r s)) ⊔
      Setoid.block (midSegSet s t (midSegHits r s t)) ⊔
      Setoid.block (rightSegSet t (rightSegHits r t)) ≤
      ⨆ z : Fin m, StageOutcome.stagePart z (r z) := by
  set P := ⨆ z : Fin m, StageOutcome.stagePart z (r z)
  set L' := leftSegHits r s
  set J' := midSegHits r s t
  set R' := rightSegHits r t
  refine sup_le (sup_le ?_ ?_) ?_
  · refine Setoid.block_le_iff.2 fun x hx y hy => ?_
    have hLconn : ∀ u ∈ leftSegSet s L', P (.inl 0) u := by
      intro u hu
      have hjunc : ∀ k : Fin (m + 1), k.val ≤ s.val → P (.inl 0) (.inl k) := fun k hk =>
        iSup_stagePart_intact_range (a := 0) (b := s.val) (Nat.le_of_lt s.isLt)
          (fun z _ hzs => by
            have hz1 : z < s := hzs
            simp [hbrk z, hz1.ne, (hz1.trans hst).ne])
          ⟨Nat.zero_le _, Nat.zero_le _⟩ ⟨Nat.zero_le _, hk⟩
      rcases u with k | i
      · exact hjunc k hu
      · simp only [leftSegSet, Set.mem_ofPred_eq, L', leftSegHits, Finset.mem_filter,
          Finset.mem_univ, true_and] at hu
        rcases hu with ⟨z, hzs, hz⟩ | hs
        · cases hrz : r z with
          | broken _ _ _ => simp [hrz] at hz
          | intact H =>
            rw [hrz] at hz
            have h1 : P (.inl 0) (.inl z.castSucc) := hjunc z.castSucc (Nat.le_of_lt hzs)
            have h2 : P (.inl z.castSucc) (.inr i) :=
              (le_iSup (fun z => StageOutcome.stagePart z (r z)) z) (by
                rw [hrz]
                exact Or.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _
                  (Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz)))⟩)
            exact P.trans' h1 h2
        · cases hrs : r s with
          | intact _ => simp [hrs] at hs
          | broken Ls Rs fp =>
            rw [hrs] at hs
            have h1 : P (.inl 0) (.inl s.castSucc) := hjunc s.castSucc le_rfl
            have h2 : P (.inl s.castSucc) (.inr i) :=
              (le_iSup (fun z => StageOutcome.stagePart z (r z)) s) (by
                rw [hrs]
                exact (le_sup_left.trans le_sup_left : Setoid.block _ ≤ _)
                  (Or.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _
                    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hs))⟩))
            exact P.trans' h1 h2
    exact P.trans' (P.symm' (hLconn x hx)) (hLconn y hy)
  · refine Setoid.block_le_iff.2 fun x hx y hy => ?_
    have hMconn : ∀ u ∈ midSegSet s t J', P (.inl s.succ) u := by
      intro u hu
      have hjunc : ∀ k : Fin (m + 1), s.val < k.val → k.val ≤ t.val →
          P (.inl s.succ) (.inl k) := fun k hsk hkt =>
        iSup_stagePart_intact_range (a := s.val + 1) (b := t.val) (Nat.le_of_lt t.isLt)
          (fun z hsz hzt => by
            have hz1 : s < z := hsz
            have hz2 : z < t := hzt
            simp [hbrk z, hz1.ne', hz2.ne])
          ⟨le_rfl, hst⟩ ⟨hsk, hkt⟩
      rcases u with k | i
      · exact hjunc k hu.1 hu.2
      · simp only [midSegSet, Set.mem_ofPred_eq, J', midSegHits, Finset.mem_filter,
          Finset.mem_univ, true_and] at hu
        rcases hu with hs | ⟨z, hsz, hzt, hz⟩ | ht
        · cases hrs : r s with
          | intact _ => simp [hrs] at hs
          | broken Ls Rs fp =>
            rw [hrs] at hs
            exact (le_iSup (fun z => StageOutcome.stagePart z (r z)) s) (by
              rw [hrs]
              exact (le_sup_right.trans le_sup_left : Setoid.block _ ≤ _)
                (Or.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _
                  (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hs))⟩))
        · cases hrz : r z with
          | broken _ _ _ => simp [hrz] at hz
          | intact H =>
            rw [hrz] at hz
            have h1 : P (.inl s.succ) (.inl z.castSucc) :=
              hjunc z.castSucc hsz (Nat.le_of_lt hzt)
            have h2 : P (.inl z.castSucc) (.inr i) :=
              (le_iSup (fun z => StageOutcome.stagePart z (r z)) z) (by
                rw [hrz]
                exact Or.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _
                  (Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz)))⟩)
            exact P.trans' h1 h2
        · cases hrt : r t with
          | intact _ => simp [hrt] at ht
          | broken Lt Rt fp =>
            rw [hrt] at ht
            have h1 : P (.inl s.succ) (.inl t.castSucc) := hjunc t.castSucc hst le_rfl
            have h2 : P (.inl t.castSucc) (.inr i) :=
              (le_iSup (fun z => StageOutcome.stagePart z (r z)) t) (by
                rw [hrt]
                exact (le_sup_left.trans le_sup_left : Setoid.block _ ≤ _)
                  (Or.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _
                    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ht))⟩))
            exact P.trans' h1 h2
    exact P.trans' (P.symm' (hMconn x hx)) (hMconn y hy)
  · refine Setoid.block_le_iff.2 fun x hx y hy => ?_
    have hRconn : ∀ u ∈ rightSegSet t R', P (.inl (Fin.last m)) u := by
      intro u hu
      have hjunc : ∀ k : Fin (m + 1), t.val < k.val → P (.inl (Fin.last m)) (.inl k) :=
        fun k hk =>
          iSup_stagePart_intact_range (a := t.val + 1) (b := m) le_rfl
          (fun z htz _ => by
            have hz1 : t < z := htz
            simp [hbrk z, (hst.trans hz1).ne', hz1.ne'])
          ⟨t.isLt, le_rfl⟩ ⟨hk, Nat.le_of_lt_succ k.isLt⟩
      rcases u with k | i
      · exact hjunc k hu
      · simp only [rightSegSet, Set.mem_ofPred_eq, R', rightSegHits, Finset.mem_filter,
          Finset.mem_univ, true_and] at hu
        rcases hu with ⟨z, htz, hz⟩ | ht
        · cases hrz : r z with
          | broken _ _ _ => simp [hrz] at hz
          | intact H =>
            rw [hrz] at hz
            have h1 : P (.inl (Fin.last m)) (.inl z.castSucc) := hjunc z.castSucc htz
            have h2 : P (.inl z.castSucc) (.inr i) :=
              (le_iSup (fun z => StageOutcome.stagePart z (r z)) z) (by
                rw [hrz]
                exact Or.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _
                  (Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz)))⟩)
            exact P.trans' h1 h2
        · cases hrt : r t with
          | intact _ => simp [hrt] at ht
          | broken Lt Rt fp =>
            rw [hrt] at ht
            have h1 : P (.inl (Fin.last m)) (.inl t.succ) := hjunc t.succ (Nat.lt_succ_self _)
            have h2 : P (.inl t.succ) (.inr i) :=
              (le_iSup (fun z => StageOutcome.stagePart z (r z)) t) (by
                rw [hrt]
                exact (le_sup_right.trans le_sup_left : Setoid.block _ ≤ _)
                  (Or.inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _
                    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ht))⟩))
            exact P.trans' h1 h2
    exact P.trans' (P.symm' (hRconn x hx)) (hRconn y hy)

/-- Two breaks give the join of the three segment blocks. -/
lemma iSup_stagePart_two_breaks [Fintype I] {r : Fin m → StageOutcome I}
    (hfp : NoFreePairs r) {s t : Fin m} (hst : s < t)
    (hbrk : ∀ z, (r z).isBroken = decide (z = s ∨ z = t)) :
    (⨆ z : Fin m, StageOutcome.stagePart z (r z)) =
      Setoid.block (leftSegSet s (leftSegHits r s)) ⊔
      Setoid.block (midSegSet s t (midSegHits r s t)) ⊔
      Setoid.block (rightSegSet t (rightSegHits r t)) :=
  le_antisymm (iSup_stagePart_two_breaks_le hfp hst hbrk)
    (iSup_stagePart_two_breaks_ge hst hbrk)

/-- The relation of two disjoint blocks is their union as relations. -/
lemma block2_rel_iff_of_disjoint {V : Type*} {A B : Set V} (hAB : Disjoint A B)
    {x y : V} :
    (Setoid.block A ⊔ Setoid.block B) x y ↔
      x = y ∨ (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) := by
  rw [Setoid.block_sup_block_rel_iff, Set.disjoint_iff_inter_eq_empty.1 hAB]
  simp

/-- Characterize the join of three pairwise disjoint blocks. -/
lemma block3_rel_iff_of_pairwiseDisjoint {V : Type*} {A B C : Set V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) {x y : V} :
    (Setoid.block A ⊔ Setoid.block B ⊔ Setoid.block C) x y ↔
      x = y ∨ (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) ∨ (x ∈ C ∧ y ∈ C) := by
  rw [Setoid.sup_block_iff, block2_rel_iff_of_disjoint hAB]
  have hC : ∀ u : V, (∃ s ∈ C, (Setoid.block A ⊔ Setoid.block B) u s) ↔ u ∈ C := by
    intro u
    constructor
    · rintro ⟨s, hs, hus⟩
      rcases (block2_rel_iff_of_disjoint hAB).1 hus with rfl | ⟨_, hsA⟩ | ⟨_, hsB⟩
      · exact hs
      · exact (Set.disjoint_left.1 hAC hsA hs).elim
      · exact (Set.disjoint_left.1 hBC hsB hs).elim
    · exact fun hu => ⟨u, hu, Setoid.refl' _ _⟩
  have hC' : ∀ u : V, (∃ s ∈ C, (Setoid.block A ⊔ Setoid.block B) s u) ↔ u ∈ C := by
    intro u
    simpa only [Setoid.comm'] using hC u
  rw [hC, hC']
  tauto

/-- Outside three blocks, a vertex is related only to itself. -/
lemma block3_eq_of_notMem {V : Type*} {A B C : Set V} {x y : V}
    (hxA : x ∉ A) (hxB : x ∉ B) (hxC : x ∉ C)
    (h : (Setoid.block A ⊔ Setoid.block B ⊔ Setoid.block C) x y) : x = y := by
  have hle :
      Setoid.block A ⊔ Setoid.block B ⊔ Setoid.block C ≤ Setoid.block (A ∪ B ∪ C) :=
    sup_le (sup_le (Setoid.block_mono (Set.subset_union_left.trans Set.subset_union_left))
      (Setoid.block_mono (Set.subset_union_right.trans Set.subset_union_left)))
      (Setoid.block_mono Set.subset_union_right)
  rcases Setoid.block_rel.1 (hle h) with rfl | ⟨hx, _⟩
  · rfl
  · rcases hx with (hx | hx) | hx
    · exact (hxA hx).elim
    · exact (hxB hx).elim
    · exact (hxC hx).elim

omit [DecidableEq I] in
/-- Outer segments with disjoint probe sets are disjoint. -/
lemma disjoint_leftSeg_rightSeg {s t : Fin m} (hst : s ≤ t) {L R : Finset I}
    (hLR : Disjoint L R) : Disjoint (leftSegSet s L) (rightSegSet t R) := by
  refine Set.disjoint_left.2 fun x h1 h2 => ?_
  rcases x with k | i
  · change k.val ≤ s.val at h1
    change t.val < k.val at h2
    have : s.val ≤ t.val := hst
    omega
  · exact Finset.disjoint_left.1 hLR h1 h2

omit [DecidableEq I] in
/-- Initial and middle segments with disjoint probe sets are disjoint. -/
lemma disjoint_leftSeg_midSeg {s t : Fin m} {L J : Finset I}
    (hJL : Disjoint J L) : Disjoint (leftSegSet s L) (midSegSet s t J) := by
  refine Set.disjoint_left.2 fun x h1 h2 => ?_
  rcases x with k | i
  · change k.val ≤ s.val at h1
    change s.val < k.val ∧ k.val ≤ t.val at h2
    omega
  · exact Finset.disjoint_right.1 hJL h1 h2

omit [DecidableEq I] in
/-- Middle and final segments with disjoint probe sets are disjoint. -/
lemma disjoint_midSeg_rightSeg {s t : Fin m} {J R : Finset I}
    (hJR : Disjoint J R) : Disjoint (midSegSet s t J) (rightSegSet t R) := by
  refine Set.disjoint_left.2 fun x h1 h2 => ?_
  rcases x with k | i
  · change s.val < k.val ∧ k.val ≤ t.val at h1
    change t.val < k.val at h2
    omega
  · exact Finset.disjoint_left.1 hJR h1 h2

end Percolation
