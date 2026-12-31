/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.Layout.Stars

/-!
# Testing and counting disabled arms on each side

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset
open Percolation.SiteRuler Percolation.SiteStars

namespace Percolation.SiteMain

/-- Boolean test for whether arm `j` is disabled by tag `t` on root side `side`. -/
def isDisabledArm (side : Bool) (t : Fin siteMainTagsPerSide) (j : Fin siteMainArms) : Bool :=
  let (l, x, k) := decodeArm j
  match decodeTagIdx t with
  | none => decide (k.side = side)
  | some (layer, aFin) =>
      let role := assignRole (finToAssign aFin)
      decide (k.side = side ∧ ¬(l = layer ∧ armUsedByRole (role x) k = true))

/-! ### Exact symbolic tag cardinalities and membership (zero unfolding of `4950`) -/

/-- The executable predicate detects exactly the arms disabled by the chosen tag. -/
theorem mem_disabledArms_iff (side : Bool) (t : Fin siteMainTagsPerSide) (j : Fin siteMainArms) :
    j ∈ disabledArms side t ↔ isDisabledArm side t j = true := by
  unfold disabledArms isDisabledArm
  cases decodeTagIdx t with
  | none => simp
  | some p =>
    rcases p with ⟨l, a⟩
    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq]

private theorem role_has_no_omit_of_not_tripleSepOmit (id : AssignId)
    (hne : ∀ g t, id ≠ .tripleSepOmit g t) (x : Port18) :
    assignRole id x ≠ .omit := by
  have hof : ∀ c : RulerCut, c.red ∪ c.blue = c.view → roleOfCut c true x ≠ .omit := by
    intro c hcb; unfold roleOfCut
    by_cases h1 : x ∈ c.red
    · simp [h1]
    · by_cases h2 : x ∈ c.blue
      · simp [h1, h2]
      · have h3 : x ∉ c.view := fun hx => by
          rcases mem_union.1 (hcb.symm ▸ hx) with h | h <;> contradiction
        simp [h1, h2, h3]
  cases id with
  | forbidden pq c r₁ r₂ =>
    refine hof _ ?_; ext y; simp [forbiddenPairCut]
  | triple1 g t =>
    refine hof _ ?_; ext y; simp [tripleCut1]; tauto
  | triple2 g t =>
    refine hof _ ?_; ext y; simp [tripleCut2]
  | triple3 g t =>
    refine hof _ ?_; ext y; simp [tripleCut3]; tauto
  | tripleSepOmit g t => exact absurd rfl (hne g t)
  | tripleSepOff g t =>
    unfold assignRole roleOfCut
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp
  | display P =>
    refine hof _ ?_; ext y; simp only [displayCut, mem_union, mem_chunkPorts, mem_groupPorts]
    cases y.2.1 <;> simp
  | twoDisplay pq =>
    refine hof _ ?_; ext y
    simp only [twoGroupDisplayCut, board, mem_union, mem_chunkPorts, mem_groupPorts]
    have hP : y.1 = (orderedGroupPair pq).1 → (y.2.1 = false ∨ y.2.1 = true) := fun _ => by
      cases y.2.1 <;> simp
    have hQ : y.1 = (orderedGroupPair pq).2 →
        (y.2.1 = facingChunk (orderedGroupPair pq).1 (orderedGroupPair pq).2 false ∨
         y.2.1 = facingChunk (orderedGroupPair pq).1 (orderedGroupPair pq).2 true) := fun _ => by
      have : facingChunk (orderedGroupPair pq).1 (orderedGroupPair pq).2 false ≠
          facingChunk (orderedGroupPair pq).1 (orderedGroupPair pq).2 true := fun h =>
        Bool.false_ne_true (facingChunk_injective _ _ h)
      cases h1 : facingChunk (orderedGroupPair pq).1 (orderedGroupPair pq).2 false <;>
        cases h2 : facingChunk (orderedGroupPair pq).1 (orderedGroupPair pq).2 true <;>
        cases y.2.1 <;> simp_all
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> simp [h]
    · rintro (h | h)
      · rcases hP h with hy | hy <;> simp [h, hy]
      · rcases hQ h with hy | hy <;> simp [h, hy, orderedGroupPair]
  | isolated pq c side r =>
    refine hof _ ?_
    set P := (orderedGroupPair pq).1; set Q := (orderedGroupPair pq).2
    set v : Port18 := if side then (Q, facingChunk P Q c, r) else (P, c, r)
    have hv : v ∈ board P Q c := by
      cases side <;> simp [v, board, mem_chunkPorts]
    have hboards : board P Q (!c) ∪ board P Q c = groupPorts P ∪ groupPorts Q := by
      ext y; simp only [board, mem_union, mem_chunkPorts, mem_groupPorts]
      have hneq : facingChunk P Q (!c) ≠ facingChunk P Q c := fun h =>
        (by cases c <;> simp : (!c) ≠ c) (facingChunk_injective P Q h)
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> simp [h]
      · rintro (h | h)
        · cases c <;> cases y.2.1 <;> simp [h]
        · cases h1 : facingChunk P Q c <;> cases h2 : facingChunk P Q (!c) <;>
            cases y.2.1 <;> simp_all
    change insert v (board P Q (!c)) ∪ (board P Q c).erase v = groupPorts P ∪ groupPorts Q
    rw [insert_union, union_comm, ← insert_union, insert_erase hv, union_comm, hboards]
  | treeEdge pq e r =>
    refine hof _ ?_
    unfold treeEdgeCut RulerCut.ofRed
    exact Finset.union_sdiff_of_subset fun y hy => by
      simp only [mem_insert, mem_singleton] at hy
      have hsp := mem_spanningTreeEdges_spec
        (List.getElem_mem (l := spanningTreeEdges (orderedGroupPair pq).1)
          (n := e.val) (h := by have := e.isLt; simp [spanningTreeEdges]))
      simp only [mem_union, mem_groupPorts]
      rcases hy with rfl | rfl | rfl | rfl
      · exact .inl hsp.1
      · exact .inl hsp.2.2.1
      · exact .inr rfl
      · exact .inr rfl
  | fullAgree =>
    refine hof _ ?_
    unfold fullAgreeCut RulerCut.ofRed
    exact Finset.union_sdiff_of_subset (subset_univ _)
  | oneOpp x opp s =>
    refine hof _ ?_
    unfold oneOppCut RulerCut.ofRed
    exact Finset.union_sdiff_of_subset fun y hy => by
      obtain ⟨u, _, rfl⟩ := mem_image.1 hy
      exact mem_insert_of_mem (mem_groupPorts.2 rfl)
  | twoOpp x q =>
    refine hof _ ?_
    unfold twoOppCut RulerCut.ofRed
    exact Finset.union_sdiff_of_subset fun y hy => by
      simp only [mem_union, mem_image] at hy
      rcases hy with (((⟨u, _, rfl⟩ | ⟨u, _, rfl⟩) | ⟨u, _, rfl⟩) | ⟨u, _, rfl⟩) <;>
        exact mem_insert_of_mem (mem_union.2 (by simp [mem_groupPorts]))

private theorem card_omit_tripleSepOmit (g : Fin 3) (t : Fin 20) :
    (univ.filter fun x : Port18 => assignRole (.tripleSepOmit g t) x = .omit).card = 1 := by
  have hinj := @groupPortAt_injective g
  set tr := triple t
  have hord : tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 := triple_lt t
  set u := groupPortAt g tr.1; set v := groupPortAt g tr.2.1; set w := groupPortAt g tr.2.2
  have huw : w ≠ u := fun h => ne_of_gt (hord.1.trans hord.2) (hinj h)
  have hvw : w ≠ v := fun h => ne_of_gt hord.2 (hinj h)
  have hset : (univ.filter fun x : Port18 => assignRole (.tripleSepOmit g t) x = .omit) = {w} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton, assignRole, roleOfCut, tripleSepCut,
      mem_insert, mem_singleton, ↓reduceIte]
    change (if x = u then PortRole.red else if x = v then PortRole.blue
      else if x = u ∨ x = v ∨ x = w then PortRole.omit else PortRole.off) =
      PortRole.omit ↔ x = w
    by_cases hx1 : x = u
    · subst hx1; simp [huw.symm]
    · by_cases hx2 : x = v
      · subst hx2; simp [hx1, hvw.symm]
      · by_cases hx3 : x = w
        · subst hx3; simp [hx1, hx2]
        · simp [hx1, hx2, hx3]
  rw [hset, card_singleton]

private theorem card_arms_layer_kind (layer : Fin siteMainLayers) (k : ArmKind) :
    (univ.filter fun idx : Fin siteMainArms =>
      (decodeArm idx).1 = layer ∧ (decodeArm idx).2.2 = k).card = 18 := by
  have hbij : (univ.filter fun idx : Fin siteMainArms =>
      (decodeArm idx).1 = layer ∧ (decodeArm idx).2.2 = k).card = (univ : Finset Port18).card := by
    refine Finset.card_bij (fun idx _ => (decodeArm idx).2.1) (fun _ _ => mem_univ _)
      (fun a ha b hb hEq => ?_) (fun x _ => ?_)
    · simp only [mem_filter, mem_univ, true_and] at ha hb
      have hdec : decodeArm a = decodeArm b :=
        Prod.ext (ha.1.trans hb.1.symm) (Prod.ext hEq (ha.2.trans hb.2.symm))
      rw [← encodeArm_decodeArm a, ← encodeArm_decodeArm b, hdec]
    · refine ⟨encodeArm layer x k, ?_, by simp [decodeArm_encodeArm]⟩
      simp [decodeArm_encodeArm]
  rw [hbij, card_univ, card_port18]

private theorem card_arms_kind (k : ArmKind) :
    (univ.filter fun idx : Fin siteMainArms => (decodeArm idx).2.2 = k).card = 990 := by
  have hbiu : (univ.filter fun idx : Fin siteMainArms => (decodeArm idx).2.2 = k) =
      (univ : Finset (Fin siteMainLayers)).biUnion fun layer =>
        univ.filter fun idx : Fin siteMainArms =>
          (decodeArm idx).1 = layer ∧ (decodeArm idx).2.2 = k := by
    ext idx; simp
  rw [hbiu, card_biUnion]
  · simp only [card_arms_layer_kind, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    norm_num [siteMainLayers]
  · intro l₁ _ l₂ _ hne
    refine Finset.disjoint_left.2 fun idx h1 h2 => ?_
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hne (h1.1.symm.trans h2.1)

/-- Exact symbolic count of arms on `side` across all `4950` arms (`2970` left, `1980` right). -/
private theorem card_arms_on_side (side : Bool) :
    (univ.filter fun idx : Fin siteMainArms => (decodeArm idx).2.2.side = side).card =
      if side then 1980 else 2970 := by
  cases side
  · have hu : (univ.filter fun idx : Fin siteMainArms => (decodeArm idx).2.2.side = false) =
        ((univ.filter fun idx : Fin siteMainArms => (decodeArm idx).2.2 = .markRed) ∪
          (univ.filter fun idx : Fin siteMainArms => (decodeArm idx).2.2 = .sockMandRed)) ∪
        (univ.filter fun idx : Fin siteMainArms => (decodeArm idx).2.2 = .sockOptRed) := by
      ext idx; simp only [mem_union, mem_filter, mem_univ, true_and]
      cases (decodeArm idx).2.2 <;> simp [ArmKind.side]
    rw [hu, card_union_of_disjoint, card_union_of_disjoint, card_arms_kind, card_arms_kind,
      card_arms_kind]
    · norm_num
    · refine Finset.disjoint_left.2 fun idx h1 h2 => ?_
      simp only [mem_filter, mem_univ, true_and] at h1 h2; rw [h1] at h2; cases h2
    · refine Finset.disjoint_left.2 fun idx h1 h2 => ?_
      simp only [mem_union, mem_filter, mem_univ, true_and] at h1 h2
      rcases h1 with h1 | h1 <;> rw [h1] at h2 <;> cases h2
  · have hu : (univ.filter fun idx : Fin siteMainArms => (decodeArm idx).2.2.side = true) =
        (univ.filter fun idx : Fin siteMainArms => (decodeArm idx).2.2 = .markBlue) ∪
        (univ.filter fun idx : Fin siteMainArms => (decodeArm idx).2.2 = .sockOptBlue) := by
      ext idx; simp only [mem_union, mem_filter, mem_univ, true_and]
      cases (decodeArm idx).2.2 <;> simp [ArmKind.side]
    rw [hu, card_union_of_disjoint, card_arms_kind, card_arms_kind]
    · norm_num
    · refine Finset.disjoint_left.2 fun idx h1 h2 => ?_
      simp only [mem_filter, mem_univ, true_and] at h1 h2; rw [h1] at h2; cases h2

/-- Exact symbolic count of arms used on `side` in one layer by `role`: `18 - #omitted`. -/
private theorem card_used_on_side (side : Bool) (layer : Fin siteMainLayers)
    (role : Port18 → PortRole) :
    (univ.filter fun idx : Fin siteMainArms =>
      (decodeArm idx).2.2.side = side ∧
      (decodeArm idx).1 = layer ∧
      armUsedByRole (role (decodeArm idx).2.1) (decodeArm idx).2.2 = true).card =
    18 - (univ.filter fun x : Port18 => role x = .omit).card := by
  let chooseK : PortRole → ArmKind := fun r =>
    if side then
      match r with
      | .red => .sockOptBlue
      | .blue => .markBlue
      | .off => .markBlue
      | .omit => .markBlue
    else
      match r with
      | .red => .markRed
      | .blue => .sockOptRed
      | .off => .sockMandRed
      | .omit => .markRed
  have huniq : ∀ (r : PortRole) (k : ArmKind),
      (k.side = side ∧ armUsedByRole r k = true) ↔ (r ≠ .omit ∧ k = chooseK r) := fun r k => by
    cases side <;> cases r <;> cases k <;> simp [chooseK, ArmKind.side, armUsedByRole]
  have hbij : (univ.filter fun idx : Fin siteMainArms =>
      (decodeArm idx).2.2.side = side ∧ (decodeArm idx).1 = layer ∧
      armUsedByRole (role (decodeArm idx).2.1) (decodeArm idx).2.2 = true).card =
      (univ.filter fun x : Port18 => role x ≠ .omit).card := by
    refine Finset.card_bij (fun idx _ => (decodeArm idx).2.1) (fun idx h => ?_)
      (fun a ha b hb hEq => ?_) (fun x hx => ?_)
    · simp only [mem_filter, mem_univ, true_and] at h ⊢
      exact ((huniq _ _).1 ⟨h.1, h.2.2⟩).1
    · simp only [mem_filter, mem_univ, true_and] at ha hb
      have hka := ((huniq _ _).1 ⟨ha.1, ha.2.2⟩).2
      have hkb := ((huniq _ _).1 ⟨hb.1, hb.2.2⟩).2
      have hdec : decodeArm a = decodeArm b :=
        Prod.ext (ha.2.1.trans hb.2.1.symm) (Prod.ext hEq (by rw [hka, hkb, hEq]))
      rw [← encodeArm_decodeArm a, ← encodeArm_decodeArm b, hdec]
    · simp only [mem_filter, mem_univ, true_and] at hx
      refine ⟨encodeArm layer x (chooseK (role x)), ?_, by simp [decodeArm_encodeArm]⟩
      simp only [mem_filter, mem_univ, true_and, decodeArm_encodeArm]
      have h1 := (huniq (role x) (chooseK (role x))).2 ⟨hx, rfl⟩
      exact ⟨h1.1, h1.2⟩
  rw [hbij]
  have hcomp := card_filter_add_card_filter_not (s := (univ : Finset Port18))
    (p := fun x => role x = .omit)
  rw [card_univ, card_port18] at hcomp
  simp only [ne_eq]
  omega

/-- Exact symbolic left-tag cardinality (`2970`, `2953`, or `2952`) — zero unfolding of `4950`. -/
theorem card_disabledArms_false (a : Fin siteMainTagsPerSide) :
    (disabledArms false a).card =
      match decodeTagIdx a with
      | none => 2970
      | some (_, aFin) =>
          match finToAssign aFin with
          | .tripleSepOmit _ _ => 2953
          | _ => 2952 := by
  unfold disabledArms
  cases hdec : decodeTagIdx a with
  | none => simpa using card_arms_on_side false
  | some p =>
    rcases p with ⟨layer, aFin⟩
    dsimp only
    have hfilt : (univ.filter fun idx : Fin siteMainArms =>
        match decodeArm idx with
        | (l, x, k) => k.side = false ∧
            ¬(l = layer ∧ armUsedByRole (assignRole (finToAssign aFin) x) k = true)) =
        (univ.filter fun idx : Fin siteMainArms =>
          (decodeArm idx).2.2.side = false ∧
          ¬((decodeArm idx).1 = layer ∧
            armUsedByRole (assignRole (finToAssign aFin) (decodeArm idx).2.1)
              (decodeArm idx).2.2 = true)) := by
      ext idx; rfl
    rw [hfilt]
    have hsplit : (univ.filter fun idx : Fin siteMainArms =>
        (decodeArm idx).2.2.side = false ∧
        ¬((decodeArm idx).1 = layer ∧
          armUsedByRole (assignRole (finToAssign aFin) (decodeArm idx).2.1)
            (decodeArm idx).2.2 = true)).card +
      (univ.filter fun idx : Fin siteMainArms =>
        (decodeArm idx).2.2.side = false ∧
        (decodeArm idx).1 = layer ∧
        armUsedByRole (assignRole (finToAssign aFin) (decodeArm idx).2.1)
          (decodeArm idx).2.2 = true).card = 2970 := by
      rw [← card_union_of_disjoint, show _ ∪ _ =
          univ.filter (fun idx : Fin siteMainArms => (decodeArm idx).2.2.side = false) from by
            ext idx; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto]
      · simpa using card_arms_on_side false
      · refine Finset.disjoint_left.2 fun idx h1 h2 => ?_
        simp only [mem_filter, mem_univ, true_and] at h1 h2
        exact h1.2 h2.2
    rw [card_used_on_side false layer (assignRole (finToAssign aFin))] at hsplit
    cases hid : finToAssign aFin
    case tripleSepOmit g t =>
      dsimp only
      have ho := card_omit_tripleSepOmit g t; rw [hid] at hsplit; omega
    all_goals
      dsimp only
      have h0 : (univ.filter fun x : Port18 =>
          assignRole (finToAssign aFin) x = .omit).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro x _
        exact role_has_no_omit_of_not_tripleSepOmit _ (fun g t h => by rw [hid] at h; cases h) x
      rw [h0, hid] at hsplit; omega

/-- Exact symbolic right-tag cardinality (`1980`, `1963`, or `1962`) — zero unfolding of `4950`. -/
theorem card_disabledArms_true (b : Fin siteMainTagsPerSide) :
    (disabledArms true b).card =
      match decodeTagIdx b with
      | none => 1980
      | some (_, aFin) =>
          match finToAssign aFin with
          | .tripleSepOmit _ _ => 1963
          | _ => 1962 := by
  unfold disabledArms
  cases hdec : decodeTagIdx b with
  | none => simpa using card_arms_on_side true
  | some p =>
    rcases p with ⟨layer, aFin⟩
    dsimp only
    have hfilt : (univ.filter fun idx : Fin siteMainArms =>
        match decodeArm idx with
        | (l, x, k) => k.side = true ∧
            ¬(l = layer ∧ armUsedByRole (assignRole (finToAssign aFin) x) k = true)) =
        (univ.filter fun idx : Fin siteMainArms =>
          (decodeArm idx).2.2.side = true ∧
          ¬((decodeArm idx).1 = layer ∧
            armUsedByRole (assignRole (finToAssign aFin) (decodeArm idx).2.1)
              (decodeArm idx).2.2 = true)) := by
      ext idx; rfl
    rw [hfilt]
    have hsplit : (univ.filter fun idx : Fin siteMainArms =>
        (decodeArm idx).2.2.side = true ∧
        ¬((decodeArm idx).1 = layer ∧
          armUsedByRole (assignRole (finToAssign aFin) (decodeArm idx).2.1)
            (decodeArm idx).2.2 = true)).card +
      (univ.filter fun idx : Fin siteMainArms =>
        (decodeArm idx).2.2.side = true ∧
        (decodeArm idx).1 = layer ∧
        armUsedByRole (assignRole (finToAssign aFin) (decodeArm idx).2.1)
          (decodeArm idx).2.2 = true).card = 1980 := by
      rw [← card_union_of_disjoint, show _ ∪ _ =
          univ.filter (fun idx : Fin siteMainArms => (decodeArm idx).2.2.side = true) from by
            ext idx; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto]
      · simpa using card_arms_on_side true
      · refine Finset.disjoint_left.2 fun idx h1 h2 => ?_
        simp only [mem_filter, mem_univ, true_and] at h1 h2
        exact h1.2 h2.2
    rw [card_used_on_side true layer (assignRole (finToAssign aFin))] at hsplit
    cases hid : finToAssign aFin
    case tripleSepOmit g t =>
      dsimp only
      have ho := card_omit_tripleSepOmit g t; rw [hid] at hsplit; omega
    all_goals
      dsimp only
      have h0 : (univ.filter fun x : Port18 =>
          assignRole (finToAssign aFin) x = .omit).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro x _
        exact role_has_no_omit_of_not_tripleSepOmit _ (fun g t h => by rw [hid] at h; cases h) x
      rw [h0, hid] at hsplit; omega

end Percolation.SiteMain
