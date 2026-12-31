/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.RowBounds.Exact

/-!
# Assignment views and their interpretation as contact events

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Mapping `AssignId` to `RulerCut` and view size -/

/-- The `RulerCut` associated with each `AssignId`. -/
def assignCut : AssignId → RulerCut
  | .forbidden pq c r₁ r₂ =>
      let (P, Q) := orderedGroupPair pq
      forbiddenPairCut ((P, c, r₁), (Q, !(facingChunk P Q c), r₂))
  | .triple1 g t =>
      let (i, j, k) := triple t
      tripleCut1 (groupPortAt g i) (groupPortAt g j) (groupPortAt g k)
  | .triple2 g t =>
      let (i, j, k) := triple t
      tripleCut2 (groupPortAt g i) (groupPortAt g j) (groupPortAt g k)
  | .triple3 g t =>
      let (i, j, k) := triple t
      tripleCut3 (groupPortAt g i) (groupPortAt g j) (groupPortAt g k)
  | .tripleSepOmit g t =>
      let (i, j, k) := triple t
      tripleSepCut (groupPortAt g i) (groupPortAt g j) (groupPortAt g k)
  | .tripleSepOff g t =>
      let (i, j, k) := triple t
      tripleSepCut (groupPortAt g i) (groupPortAt g j) (groupPortAt g k)
  | .display P => displayCut P
  | .twoDisplay pq =>
      let (P, Q) := orderedGroupPair pq
      twoGroupDisplayCut P Q
  | .isolated pq c side r =>
      let (P, Q) := orderedGroupPair pq
      let v : Port18 := if side then (Q, facingChunk P Q c, r) else (P, c, r)
      isolatedBoardCut P Q c v
  | .treeEdge pq e r =>
      let (P, Q) := orderedGroupPair pq
      let ed := (spanningTreeEdges P)[e.val]'(by have := e.isLt; simp [spanningTreeEdges])
      treeEdgeCut P Q ed r
  | .fullAgree => fullAgreeCut
  | .oneOpp x opp s =>
      let P := if opp then (opponents x.1).2 else (opponents x.1).1
      oneOppCut x P (properSubsetsZ3 s)
  | .twoOpp x q =>
      let (r, S, T) := twoOppQueries[q.val]'(by have := q.isLt; decide +revert)
      twoOppCut x r S T

/-- Active view cardinality `|view|` of each `AssignId`. -/
def assignViewCard : AssignId → ℕ
  | .forbidden _ _ _ _ => 2
  | .triple1 _ _ | .triple2 _ _ | .triple3 _ _
  | .tripleSepOmit _ _ | .tripleSepOff _ _ => 3
  | .display _ => 6
  | .oneOpp _ _ _ => 7
  | .twoDisplay _ | .isolated _ _ _ _ | .treeEdge _ _ _ => 12
  | .twoOpp _ _ => 13
  | .fullAgree => 18

/-- Except for the muted separation query, uncoloured ports in the view are omitted. -/
theorem assignRole_eq_roleOfCut_true {id : AssignId}
    (hoff : ∀ g t, id ≠ .tripleSepOff g t) :
    assignRole id = roleOfCut (assignCut id) true := by
  cases id with
  | tripleSepOff g t => exact absurd rfl (hoff g t)
  | _ => rfl

/-- The view of a cut has the cardinality used by its row. -/
theorem assignCut_view_card (id : AssignId) : (assignCut id).view.card = assignViewCard id := by
  cases id with
  | forbidden pq c r₁ r₂ =>
    have hne : (orderedGroupPair pq).1 ≠ (orderedGroupPair pq).2 := (orderedGroupPair_lt pq).ne
    simp only [assignCut, assignViewCard, forbiddenPairCut]
    rw [card_pair (fun h => hne (congrArg Prod.fst h))]
  | triple1 g t | triple2 g t | triple3 g t | tripleSepOmit g t | tripleSepOff g t =>
    have hlt := triple_lt t
    have hinj := groupPortAt_injective g
    simp only [assignCut, assignViewCard, tripleCut1, tripleCut2, tripleCut3, tripleSepCut]
    rw [card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => hlt.1.ne (hinj h), fun h => (hlt.1.trans hlt.2).ne (hinj h)⟩),
      card_pair (fun h => hlt.2.ne (hinj h))]
  | display P => exact card_groupPorts P
  | twoDisplay pq =>
    have hne : (orderedGroupPair pq).1 ≠ (orderedGroupPair pq).2 := (orderedGroupPair_lt pq).ne
    have hdisj : Disjoint (groupPorts (orderedGroupPair pq).1)
        (groupPorts (orderedGroupPair pq).2) :=
      Finset.disjoint_left.2 fun x h1 h2 =>
        hne ((mem_groupPorts.1 h1).symm.trans (mem_groupPorts.1 h2))
    simp only [assignCut, assignViewCard, twoGroupDisplayCut]
    rw [card_union_of_disjoint hdisj, card_groupPorts, card_groupPorts]
  | isolated pq c side r =>
    have hne : (orderedGroupPair pq).1 ≠ (orderedGroupPair pq).2 := (orderedGroupPair_lt pq).ne
    have hdisj : Disjoint (groupPorts (orderedGroupPair pq).1)
        (groupPorts (orderedGroupPair pq).2) :=
      Finset.disjoint_left.2 fun x h1 h2 =>
        hne ((mem_groupPorts.1 h1).symm.trans (mem_groupPorts.1 h2))
    simp only [assignCut, assignViewCard, isolatedBoardCut]
    rw [card_union_of_disjoint hdisj, card_groupPorts, card_groupPorts]
  | treeEdge pq e r =>
    have hne : (orderedGroupPair pq).1 ≠ (orderedGroupPair pq).2 := (orderedGroupPair_lt pq).ne
    have hdisj : Disjoint (groupPorts (orderedGroupPair pq).1)
        (groupPorts (orderedGroupPair pq).2) :=
      Finset.disjoint_left.2 fun x h1 h2 =>
        hne ((mem_groupPorts.1 h1).symm.trans (mem_groupPorts.1 h2))
    simp only [assignCut, assignViewCard, treeEdgeCut, RulerCut.ofRed]
    rw [card_union_of_disjoint hdisj, card_groupPorts, card_groupPorts]
  | fullAgree =>
    simp only [assignCut, assignViewCard, fullAgreeCut, RulerCut.ofRed, card_univ, card_port18]
  | oneOpp x opp s =>
    have hdisj : ∀ P : Fin 3, P ≠ x.1 → x ∉ groupPorts P := fun P hP hxP =>
      hP (mem_groupPorts.1 hxP).symm
    have hopp := opponents_spec x.1
    cases opp <;> simp only [assignCut, assignViewCard, oneOppCut, RulerCut.ofRed, ↓reduceIte,
      Bool.false_eq_true]
    · rw [card_insert_of_notMem (hdisj _ hopp.2.1.symm), card_groupPorts]
    · rw [card_insert_of_notMem (hdisj _ hopp.2.2.symm), card_groupPorts]
  | twoOpp x q =>
    have hopp := opponents_spec x.1
    have hdisjG : Disjoint (groupPorts (opponents x.1).1) (groupPorts (opponents x.1).2) :=
      Finset.disjoint_left.2 fun p h1 h2 =>
        hopp.1.ne ((mem_groupPorts.1 h1).symm.trans (mem_groupPorts.1 h2))
    have hxnot : x ∉ groupPorts (opponents x.1).1 ∪ groupPorts (opponents x.1).2 := by
      simp only [mem_union, mem_groupPorts, not_or]
      exact ⟨hopp.2.1, hopp.2.2⟩
    simp only [assignCut, assignViewCard, twoOppCut, RulerCut.ofRed]
    rw [card_insert_of_notMem hxnot, card_union_of_disjoint hdisjG, card_groupPorts,
      card_groupPorts]

/-! ### Geometric surjectivity and finite-list enumeration helpers -/

/-- Every increasing pair of groups occurs in the enumeration. -/
theorem orderedGroupPair_surj {P Q : Fin 3} (hPQ : P < Q) :
    ∃ pq : Fin 3, orderedGroupPair pq = (P, Q) := by
  revert P Q
  decide

/-- Every forbidden pair has an index among the compiled queries. -/
theorem nonfacingPairs_surj {e : Port18 × Port18} (he : e ∈ nonfacingPairs) :
    ∃ (pq : Fin 3) (c : Bool) (r₁ r₂ : ZMod 3),
      let (P, Q) := orderedGroupPair pq
      e = ((P, c, r₁), (Q, !(facingChunk P Q c), r₂)) := by
  rcases e with ⟨⟨P, c₁, r₁⟩, ⟨Q, c₂, r₂⟩⟩
  simp only [nonfacingPairs, mem_filter, mem_univ, true_and] at he
  obtain ⟨pq, hpq⟩ := orderedGroupPair_surj he.1
  refine ⟨pq, c₁, r₁, r₂, ?_⟩
  rw [hpq]; dsimp only
  have hc2 : c₂ = !(facingChunk P Q c₁) := by
    cases h : facingChunk P Q c₁ <;> cases c₂ <;> simp_all
  rw [hc2]

private lemma port18_eq_groupPortAt (p : Port18) :
    ∃ i : Fin 6, groupPortAt p.1 i = p ∧ (port18Equiv p).val = 6 * p.1.val + i.val := by
  rcases p with ⟨g, c, r⟩
  refine ⟨⟨(if c then 3 else 0) + r.val, by have := r.val_lt; cases c <;> simp <;> omega⟩, ?_, ?_⟩
  · unfold groupPortAt
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · cases c <;> simp [r.val_lt]
    · have hm : ((if c then 3 else 0) + r.val) % 3 = r.val := by
        have := r.val_lt; cases c <;> simp <;> omega
      rw [hm, ZMod.natCast_zmod_val]
  · simp [port18Equiv, port18ToFin, add_assoc]

/-- Every increasing triple of a single group has a compiled query. -/
theorem groupTriples_surj {t : Port18 × Port18 × Port18} (ht : t ∈ groupTriples) :
    ∃ (g : Fin 3) (idx : Fin 20),
      let (i, j, k) := triple idx
      t = (groupPortAt g i, groupPortAt g j, groupPortAt g k) := by
  rcases t with ⟨p₁, p₂, p₃⟩
  simp only [groupTriples, mem_filter, mem_univ, true_and] at ht
  obtain ⟨i, hi, he1⟩ := port18_eq_groupPortAt p₁
  obtain ⟨j, hj, he2⟩ := port18_eq_groupPortAt p₂
  obtain ⟨k, hk, he3⟩ := port18_eq_groupPortAt p₃
  have hij : i < j := by
    have : (port18Equiv p₁).val < (port18Equiv p₂).val := ht.2.2.1
    rw [he1, he2, ← ht.1] at this; exact Fin.mk_lt_mk.2 (by omega)
  have hjk : j < k := by
    have : (port18Equiv p₂).val < (port18Equiv p₃).val := ht.2.2.2
    rw [he2, he3, ← ht.1, ← ht.2.1] at this; exact Fin.mk_lt_mk.2 (by omega)
  obtain ⟨idx, hidx⟩ := triple_surjective i j k hij hjk
  refine ⟨p₁.1, idx, ?_⟩
  rw [hidx]; dsimp only
  rw [hi, ht.1, hj, ← ht.1, ht.2.1, hk]

/-- Every board vertex is indexed by its side and its position. -/
theorem board_mem_surj {P Q : Fin 3} {c : Bool} {v : Port18} (hv : v ∈ board P Q c) :
    ∃ (side : Bool) (r : ZMod 3),
      v = if side then (Q, facingChunk P Q c, r) else (P, c, r) := by
  rcases v with ⟨g, ch, r⟩
  simp only [board, mem_union, mem_chunkPorts] at hv
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨false, r, rfl⟩
  · exact ⟨true, r, rfl⟩

/-- The five tree-edge indices cover every edge of the chosen tree. -/
theorem spanningTreeEdges_surj {P : Fin 3} {e : Port18 × Port18} (he : e ∈ spanningTreeEdges P) :
    ∃ idx : Fin 5,
      (spanningTreeEdges P)[idx.val]'(by have := idx.isLt; simp [spanningTreeEdges]) = e := by
  simp only [spanningTreeEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩

/-- The six subset indices cover the nonempty proper subsets of the three signs. -/
theorem properSubsetsZ3_surj {S : Finset (ZMod 3)} (hne : S.Nonempty) (hnu : S ≠ univ) :
    ∃ s : Fin 6, properSubsetsZ3 s = S := by
  have hdec : ∀ S : Finset (ZMod 3), S.Nonempty → S ≠ univ → ∃ s : Fin 6,
      properSubsetsZ3 s = S := by
    decide
  exact hdec S hne hnu

/-- The explicit list sums a function once per sign in the set. -/
theorem sum_properSubsetsZ3List (s : Fin 6) (f : ZMod 3 → ℝ) :
    ((properSubsetsZ3List s).map f).sum = ∑ u ∈ properSubsetsZ3 s, f u := by
  fin_cases s <;>
    simp [properSubsetsZ3List, properSubsetsZ3, Finset.sum_pair (show (0 : ZMod 3) ≠ 1 by decide),
      Finset.sum_pair (show (0 : ZMod 3) ≠ 2 by decide),
      Finset.sum_pair (show (1 : ZMod 3) ≠ 2 by decide)]

/-- A different group is one of the two opponents. -/
theorem opponents_mem_cases {x : Port18} {P : Fin 3} (hP : P ≠ x.1) :
    ∃ opp : Bool, P = if opp then (opponents x.1).2 else (opponents x.1).1 := by
  rcases x with ⟨g, c, r⟩
  fin_cases g <;> fin_cases P <;> simp_all [opponents]

/-- The exact guard-and-cut event on `PortObs 18 L` determined by `role : Port18 → PortRole`. -/
def obsMatchesRole {L : Type*} (role : Port18 → PortRole) (y : PortObs 18 L) : Prop :=
  (∀ x : Port18, (role x = .red ∨ role x = .blue) → y.1 (port18Equiv x) = true) ∧
  (∀ x : Port18, role x = .off → y.1 (port18Equiv x) = false) ∧
  (∀ x y' : Port18, role x = .red → role y' = .blue →
    ¬y.2 (.inr (port18Equiv x)) (.inr (port18Equiv y')))

private lemma facingChunk_not (g₁ g₂ : Fin 3) (c : Bool) :
    facingChunk g₁ g₂ (!c) = !(facingChunk g₁ g₂ c) := by
  fin_cases g₁ <;> fin_cases g₂ <;> cases c <;> decide

private lemma facingChunk_true (g₁ g₂ : Fin 3) :
    facingChunk g₁ g₂ true = !(facingChunk g₁ g₂ false) :=
  facingChunk_not g₁ g₂ false

private lemma assignCut_disjoint_red_blue (id : AssignId) :
    Disjoint (assignCut id).red (assignCut id).blue ∧
    (assignCut id).red ⊆ (assignCut id).view ∧
    (assignCut id).blue ⊆ (assignCut id).view := by
  cases id with
  | forbidden pq c r₁ r₂ =>
    have hne : (orderedGroupPair pq).1 ≠ (orderedGroupPair pq).2 := (orderedGroupPair_lt pq).ne
    simp only [assignCut, forbiddenPairCut]
    refine ⟨Finset.disjoint_singleton.2 (fun h => hne (congrArg Prod.fst h)),
      singleton_subset_iff.2 (mem_insert_self ..),
      singleton_subset_iff.2 (mem_insert_of_mem (mem_singleton_self _))⟩
  | triple1 g t | triple2 g t | triple3 g t | tripleSepOmit g t | tripleSepOff g t =>
    have hlt := triple_lt t
    have hinj := groupPortAt_injective g
    have h12 : groupPortAt g (triple t).1 ≠
        groupPortAt g (triple t).2.1 :=
      fun h => hlt.1.ne (hinj h)
    have h13 : groupPortAt g (triple t).1 ≠
        groupPortAt g (triple t).2.2 :=
      fun h => (hlt.1.trans hlt.2).ne (hinj h)
    have h23 : groupPortAt g (triple t).2.1 ≠
        groupPortAt g (triple t).2.2 :=
      fun h => hlt.2.ne (hinj h)
    simp only [assignCut, tripleCut1, tripleCut2, tripleCut3, tripleSepCut]
    refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
    all_goals first
      | (rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_insert, mem_singleton] at hx hy;
         grind)
      | (simp only [mem_insert, mem_singleton] at hx ⊢; grind)
  | display P =>
    simp only [assignCut, displayCut]
    refine ⟨Finset.disjoint_left.2 fun x h1 h2 => ?_,
      fun x hx => mem_groupPorts.2 (mem_chunkPorts.1 hx).1,
      fun x hx => mem_groupPorts.2 (mem_chunkPorts.1 hx).1⟩
    simp only [mem_chunkPorts] at h1 h2; rw [h1.2] at h2; cases h2.2
  | twoDisplay pq =>
    have hne : (orderedGroupPair pq).1 ≠ (orderedGroupPair pq).2 := (orderedGroupPair_lt pq).ne
    simp only [assignCut, twoGroupDisplayCut, board]
    refine ⟨Finset.disjoint_left.2 fun x h1 h2 => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · simp only [mem_union, mem_chunkPorts] at h1 h2
      rcases h1 with ⟨hg1, hc1⟩ | ⟨hg1, hc1⟩ <;> rcases h2 with ⟨hg2, hc2⟩ | ⟨hg2, hc2⟩
      · rw [hc1] at hc2; cases hc2
      · exact hne (hg1.symm.trans hg2)
      · exact hne (hg2.symm.trans hg1)
      · have hfc := facingChunk_true (orderedGroupPair pq).1 (orderedGroupPair pq).2
        rw [hc1, hfc] at hc2
        cases hf : facingChunk (orderedGroupPair pq).1 (orderedGroupPair pq).2 false <;>
          rw [hf] at hc2 <;> exact Bool.noConfusion hc2
    · simp only [mem_union, mem_chunkPorts, mem_groupPorts] at hx ⊢
      rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact .inl h; exact .inr h]
    · simp only [mem_union, mem_chunkPorts, mem_groupPorts] at hx ⊢
      rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact .inl h; exact .inr h]
  | isolated pq c side r =>
    have hne : (orderedGroupPair pq).1 ≠ (orderedGroupPair pq).2 := (orderedGroupPair_lt pq).ne
    simp only [assignCut, isolatedBoardCut]
    refine ⟨Finset.disjoint_left.2 fun x h1 h2 => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · simp only [mem_insert, mem_erase, board, mem_union, mem_chunkPorts] at h1 h2
      rcases h1 with rfl | (⟨hg1, hc1⟩ | ⟨hg1, hc1⟩)
      · exact h2.1 rfl
      · rcases h2.2 with ⟨hg2, hc2⟩ | ⟨hg2, hc2⟩
        · rw [hc1] at hc2; cases c <;> cases hc2
        · exact hne (hg1.symm.trans hg2)
      · rcases h2.2 with ⟨hg2, hc2⟩ | ⟨hg2, hc2⟩
        · exact hne (hg2.symm.trans hg1)
        · have hfc := facingChunk_not (orderedGroupPair pq).1 (orderedGroupPair pq).2 c
          rw [hfc] at hc1; rw [hc1] at hc2
          cases hf : facingChunk (orderedGroupPair pq).1 (orderedGroupPair pq).2 c <;> simp_all
    · simp only [mem_insert, board, mem_union, mem_chunkPorts, mem_groupPorts] at hx ⊢
      rcases hx with rfl | (⟨h, _⟩ | ⟨h, _⟩)
      · cases side <;> simp
      · exact .inl h
      · exact .inr h
    · have hx' := (mem_erase.1 hx).2
      simp only [board, mem_union, mem_chunkPorts, mem_groupPorts] at hx' ⊢
      rcases hx' with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact .inl h; exact .inr h]
  | treeEdge pq e r =>
    simp only [assignCut, treeEdgeCut, RulerCut.ofRed]
    refine ⟨Finset.disjoint_sdiff, ?_, sdiff_subset⟩
    intro x hx
    have he := List.getElem_mem (l := spanningTreeEdges (orderedGroupPair pq).1)
      (n := e.val) (by have := e.isLt; simp [spanningTreeEdges])
    have heP : ∀ p : Port18 × Port18, p ∈ spanningTreeEdges (orderedGroupPair pq).1 →
        p.1.1 = (orderedGroupPair pq).1 ∧ p.2.1 = (orderedGroupPair pq).1 := fun p hp => by
      simp only [spanningTreeEdges, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    simp only [mem_insert, mem_singleton, mem_union, mem_groupPorts] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · exact .inl (heP _ he).1
    · exact .inl (heP _ he).2
    · exact .inr rfl
    · exact .inr rfl
  | fullAgree =>
    simp only [assignCut, fullAgreeCut, RulerCut.ofRed]
    exact ⟨Finset.disjoint_sdiff, subset_univ _, sdiff_subset⟩
  | oneOpp x opp s =>
    simp only [assignCut, oneOppCut, RulerCut.ofRed]
    refine ⟨Finset.disjoint_sdiff, fun p hp => ?_, sdiff_subset⟩
    obtain ⟨u, _, rfl⟩ := mem_image.1 hp
    exact mem_insert_of_mem (mem_groupPorts.2 rfl)
  | twoOpp x q =>
    simp only [assignCut, twoOppCut, RulerCut.ofRed]
    refine ⟨Finset.disjoint_sdiff, fun p hp => ?_, sdiff_subset⟩
    simp only [mem_union, mem_image] at hp
    rcases hp with ((⟨u, _, rfl⟩ | ⟨u, _, rfl⟩) | ⟨u, _, rfl⟩) | ⟨u, _, rfl⟩
    · exact mem_insert_of_mem (mem_union_left _ (mem_groupPorts.2 rfl))
    · exact mem_insert_of_mem (mem_union_right _ (mem_groupPorts.2 rfl))
    · exact mem_insert_of_mem (mem_union_right _ (mem_groupPorts.2 rfl))
    · exact mem_insert_of_mem (mem_union_left _ (mem_groupPorts.2 rfl))

private lemma assignCut_red_union_blue {id : AssignId}
    (hoff1 : ∀ g t, id ≠ .tripleSepOmit g t) (hoff2 : ∀ g t, id ≠ .tripleSepOff g t) :
    (assignCut id).red ∪ (assignCut id).blue = (assignCut id).view := by
  have ⟨_, hr, hb⟩ := assignCut_disjoint_red_blue id
  refine Subset.antisymm (union_subset hr hb) ?_
  cases id with
  | tripleSepOmit g t => exact absurd rfl (hoff1 g t)
  | tripleSepOff g t => exact absurd rfl (hoff2 g t)
  | forbidden pq c r₁ r₂ =>
    intro x hx
    simp only [assignCut, forbiddenPairCut, mem_union, mem_insert, mem_singleton] at hx ⊢
    exact hx
  | triple1 g t | triple2 g t | triple3 g t =>
    intro x hx
    simp only [assignCut, tripleCut1, tripleCut2, tripleCut3, mem_union, mem_insert,
      mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp
  | display P =>
    intro x hx
    simp only [assignCut, displayCut, mem_union, mem_chunkPorts, mem_groupPorts] at hx ⊢
    cases x.2.1 <;> [exact .inl ⟨hx, rfl⟩; exact .inr ⟨hx, rfl⟩]
  | twoDisplay pq =>
    intro x hx
    simp only [assignCut, twoGroupDisplayCut, board, mem_union, mem_chunkPorts,
      mem_groupPorts] at hx ⊢
    rcases hx with hP | hQ
    · cases x.2.1 <;> [exact .inl (.inl ⟨hP, rfl⟩); exact .inr (.inl ⟨hP, rfl⟩)]
    · have hfc := facingChunk_true (orderedGroupPair pq).1 (orderedGroupPair pq).2
      by_cases hc : x.2.1 = facingChunk (orderedGroupPair pq).1 (orderedGroupPair pq).2 false
      · exact .inl (.inr ⟨hQ, hc⟩)
      · refine .inr (.inr ⟨hQ, ?_⟩)
        rw [hfc]; cases hx2 : x.2.1 <;> cases hf : facingChunk _ _ false <;> simp_all
  | isolated pq c side r =>
    intro x hx
    simp only [assignCut, isolatedBoardCut, mem_union, mem_insert, mem_erase, board,
      mem_chunkPorts, mem_groupPorts] at hx ⊢
    by_cases hv : x = if side then ((orderedGroupPair pq).2,
        facingChunk (orderedGroupPair pq).1 (orderedGroupPair pq).2 c, r)
      else ((orderedGroupPair pq).1, c, r)
    · exact .inl (.inl hv)
    · rcases hx with hP | hQ
      · by_cases hc : x.2.1 = c
        · exact .inr ⟨hv, .inl ⟨hP, hc⟩⟩
        · exact .inl (.inr (.inl ⟨hP, by cases hx2 : x.2.1 <;> cases c <;> simp_all⟩))
      · by_cases hc : x.2.1 = facingChunk (orderedGroupPair pq).1 (orderedGroupPair pq).2 c
        · exact .inr ⟨hv, .inr ⟨hQ, hc⟩⟩
        · refine .inl (.inr (.inr ⟨hQ, ?_⟩))
          rw [facingChunk_not]; cases hx2 : x.2.1 <;> cases hf : facingChunk _ _ c <;> simp_all
  | treeEdge _ _ _ | fullAgree | oneOpp _ _ _ | twoOpp _ _ =>
    intro x hx
    simp only [assignCut, treeEdgeCut, fullAgreeCut, oneOppCut, twoOppCut, RulerCut.ofRed,
      mem_union, mem_sdiff] at hx ⊢
    exact (Classical.em _).elim .inl fun hr' => .inr ⟨hx, hr'⟩

/-- An ordinary role assignment tests exactly its guard pattern and cut. -/
theorem obsMatchesRole_std_iff {L : Type*} {id : AssignId}
    (hoff1 : ∀ g t, id ≠ .tripleSepOmit g t) (hoff2 : ∀ g t, id ≠ .tripleSepOff g t)
    (y : PortObs 18 L) :
    obsMatchesRole (assignRole id) y ↔
      y.1 = (fun i => decide (i ∈ (assignCut id).viewFin)) ∧ (assignCut id).holds y := by
  have hrole : assignRole id = roleOfCut (assignCut id) true := assignRole_eq_roleOfCut_true hoff2
  have ⟨hdisj, hrv, hbv⟩ := assignCut_disjoint_red_blue id
  have hunion := assignCut_red_union_blue hoff1 hoff2
  rw [hrole]
  have hred : ∀ x, roleOfCut (assignCut id) true x = .red ↔ x ∈ (assignCut id).red := fun x => by
    simp only [roleOfCut, ↓reduceIte]; split_ifs with h1 h2 h3 <;> simp [h1]
  have hblue : ∀ x, roleOfCut (assignCut id) true x = .blue ↔ x ∈ (assignCut id).blue := fun x => by
    simp only [roleOfCut, ↓reduceIte]; split_ifs with h1 h2 h3
    · exact ⟨by simp, fun hb => absurd hb (Finset.disjoint_left.1 hdisj h1)⟩
    · simp [h2]
    · simp [h2]
    · simp [h2]
  have hoff : ∀ x, roleOfCut (assignCut id) true x = .off ↔ x ∉ (assignCut id).view := fun x => by
    simp only [roleOfCut, ↓reduceIte]; split_ifs with h1 h2 h3
    · exact ⟨by simp, fun hn => absurd (hrv h1) hn⟩
    · exact ⟨by simp, fun hn => absurd (hbv h2) hn⟩
    · exact ⟨by simp, fun hn => absurd h3 hn⟩
    · simp [h3]
  unfold obsMatchesRole RulerCut.holds RulerCut.viewFin
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨funext fun i => ?_, fun r hr b hb => h3 r b ((hred r).2 hr) ((hblue b).2 hb)⟩
    set x := port18Equiv.symm i
    have hi : port18Equiv x = i := Equiv.apply_symm_apply _ _
    rw [← hi]
    have hmem : port18Equiv x ∈ (assignCut id).view.map port18Equiv.toEmbedding ↔
        x ∈ (assignCut id).view := by simp
    by_cases hx : x ∈ (assignCut id).view
    · rw [decide_eq_true (hmem.2 hx)]
      rw [← hunion, mem_union] at hx
      rcases hx with hr | hb
      · exact h1 x (.inl ((hred x).2 hr))
      · exact h1 x (.inr ((hblue x).2 hb))
    · rw [decide_eq_false (mt hmem.1 hx)]; exact h2 x ((hoff x).2 hx)
  · rintro ⟨hg, hh⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun r b hr hb => hh r ((hred r).1 hr) b
      ((hblue b).1 hb)⟩
    · rw [hg, decide_eq_true_iff, mem_map]
      refine ⟨x, ?_, rfl⟩
      rcases hx with hr | hb
      · exact hrv ((hred x).1 hr)
      · exact hbv ((hblue x).1 hb)
    · rw [hg, decide_eq_false_iff_not, mem_map]
      rintro ⟨x', hx', heq⟩
      have hxx : x' = x := port18Equiv.injective heq
      rw [hxx] at hx'; exact (hoff x).1 hx hx'

/-- Subtracting the muted query restricts the omitted third port to be active. -/
theorem obsMatchesRole_tripleSep_sub {L : Type*} (g' : Fin 3) (t : Fin 20)
    (y : PortObs 18 L) :
    (@ite ℝ (obsMatchesRole (assignRole (.tripleSepOmit g' t)) y) (Classical.propDecidable _) 1 0) -
      (@ite ℝ (obsMatchesRole (assignRole (.tripleSepOff g' t)) y) (Classical.propDecidable
        _) 1 0) =
      @ite ℝ (y.1 = (fun i => decide (i ∈ (assignCut (.tripleSepOmit g' t)).viewFin)) ∧
        (assignCut (.tripleSepOmit g' t)).holds y) (Classical.propDecidable _) 1 0 := by
  set tr := triple t
  set u := groupPortAt g' tr.1; set v := groupPortAt g' tr.2.1; set w := groupPortAt g' tr.2.2
  have hlt : tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 := by dsimp [tr]; fin_cases t <;> decide
  have hinj : Function.Injective (groupPortAt g') := by
    intro i j h
    have hdec : ∀ a b : Fin 6, decide (3 ≤ a.val) = decide (3 ≤ b.val) →
        ((a.val % 3 : ℕ) : ZMod 3) = ((b.val % 3 : ℕ) : ZMod 3) → a = b := by decide
    exact hdec i j (congrArg (fun p : Port18 => p.2.1) h) (congrArg (fun p : Port18 => p.2.2) h)
  have huv : u ≠ v := fun h => hlt.1.ne (hinj h)
  have huw : u ≠ w := fun h => (hlt.1.trans hlt.2).ne (hinj h)
  have hvw : v ≠ w := fun h => hlt.2.ne (hinj h)
  have hc_eq : assignCut (.tripleSepOmit g' t) = tripleSepCut u v w := rfl
  have ho_eq : assignRole (.tripleSepOmit g' t) = roleOfCut (tripleSepCut u v w) true := rfl
  have hf_eq : assignRole (.tripleSepOff g' t) = roleOfCut (tripleSepCut u v w) false := rfl
  have hiff_omit : obsMatchesRole (roleOfCut (tripleSepCut u v w) true) y ↔
      y.1 (port18Equiv u) = true ∧ y.1 (port18Equiv v) = true ∧
      (∀ x, x ≠ u → x ≠ v → x ≠ w → y.1 (port18Equiv x) = false) ∧
      ¬y.2 (.inr (port18Equiv u)) (.inr (port18Equiv v)) := by
    unfold obsMatchesRole roleOfCut tripleSepCut
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1 u (.inl (by simp)), h1 v (.inr (by simp [huv.symm])),
        fun x hxu hxv hxw => h2 x (by simp [hxu, hxv, hxw]),
        h3 u v (by simp) (by simp [huv.symm])⟩
    · rintro ⟨hu, hv, hout, hsep⟩
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun x y' hx hy => ?_⟩
      · by_cases hxu : x = u
        · subst hxu; exact hu
        · by_cases hxv : x = v
          · subst hxv; exact hv
          · simp [hxu, hxv] at hx
            split_ifs at hx <;> simp at hx
      · by_cases hxu : x = u
        · subst hxu; simp at hx
        · by_cases hxv : x = v
          · subst hxv; simp [huv.symm] at hx
          · by_cases hxw : x = w
            · subst hxw; simp [huw.symm, hvw.symm] at hx
            · exact hout x hxu hxv hxw
      · have hxu : x = u := by
          by_contra h; simp [h] at hx; split_ifs at hx
        have hyv : y' = v := by
          by_contra h
          by_cases hyu : y' = u
          · subst hyu; simp at hy
          · simp [hyu, h] at hy; split_ifs at hy
        subst hxu hyv; exact hsep
  have hiff_off : obsMatchesRole (roleOfCut (tripleSepCut u v w) false) y ↔
      obsMatchesRole (roleOfCut (tripleSepCut u v w) true) y ∧ y.1 (port18Equiv w) = false := by
    rw [hiff_omit]
    unfold obsMatchesRole roleOfCut tripleSepCut
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1 u (.inl (by simp)), h1 v (.inr (by simp [huv.symm])),
        fun x hxu hxv hxw => h2 x (by simp [hxu, hxv, hxw]),
        h3 u v (by simp) (by simp [huv.symm])⟩, h2 w (by simp [huw.symm, hvw.symm])⟩
    · rintro ⟨⟨hu, hv, hout, hsep⟩, hw⟩
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun x y' hx hy => ?_⟩
      · by_cases hxu : x = u
        · subst hxu; exact hu
        · by_cases hxv : x = v
          · subst hxv; exact hv
          · simp [hxu, hxv] at hx
      · by_cases hxu : x = u
        · subst hxu; simp at hx
        · by_cases hxv : x = v
          · subst hxv; simp [huv.symm] at hx
          · by_cases hxw : x = w
            · subst hxw; exact hw
            · exact hout x hxu hxv hxw
      · have hxu : x = u := by by_contra h; simp [h] at hx; split_ifs at hx
        have hyv : y' = v := by
          by_contra h
          by_cases hyu : y' = u
          · subst hyu; simp at hy
          · simp [hyu, h] at hy
        subst hxu hyv; exact hsep
  have hiff_cut : (y.1 = (fun i => decide (i ∈ (tripleSepCut u v w).viewFin)) ∧
        (tripleSepCut u v w).holds y) ↔
      obsMatchesRole (roleOfCut (tripleSepCut u v w) true) y ∧ y.1 (port18Equiv w) = true := by
    rw [hiff_omit]
    unfold RulerCut.holds RulerCut.viewFin tripleSepCut
    constructor
    · rintro ⟨hg, hh⟩
      have hval : ∀ x : Port18, y.1 (port18Equiv x) = decide (x ∈ ({u, v, w} : Finset Port18)) :=
        fun x => by
          rw [hg]; refine decide_eq_decide.2 ?_
          simp
      refine ⟨⟨by simp [hval], by simp [hval], fun x h1 h2 h3 => by simp [hval, h1, h2, h3],
        hh u (mem_singleton_self u) v (mem_singleton_self v)⟩, by simp [hval]⟩
    · rintro ⟨⟨hu, hv, hout, hsep⟩, hw⟩
      refine ⟨funext fun i => ?_, fun r hr b hb => by
        rw [mem_singleton.1 hr, mem_singleton.1 hb]; exact hsep⟩
      set x := port18Equiv.symm i
      have hi : port18Equiv x = i := Equiv.apply_symm_apply _ _
      rw [← hi]
      have hmem : port18Equiv x ∈ ({u, v, w} : Finset Port18).map port18Equiv.toEmbedding ↔
          x = u ∨ x = v ∨ x = w := by simp
      by_cases hxu : x = u
      · rw [decide_eq_true (hmem.2 (.inl hxu)), hxu]; exact hu
      · by_cases hxv : x = v
        · rw [decide_eq_true (hmem.2 (.inr (.inl hxv))), hxv]; exact hv
        · by_cases hxw : x = w
          · rw [decide_eq_true (hmem.2 (.inr (.inr hxw))), hxw]; exact hw
          · rw [decide_eq_false (mt hmem.1 (by tauto))]; exact hout x hxu hxv hxw
  rw [ho_eq, hf_eq, hc_eq, hiff_off, hiff_cut]
  by_cases hm : obsMatchesRole (roleOfCut (tripleSepCut u v w) true) y
  · cases hw : y.1 (port18Equiv w) <;> simp [hm]
  · simp [hm]

/-! ### Rate-adjusted `ContactExperiment` transfer lemmas -/

/-- The expected cut indicator factors into the pattern mass and the cut probability. -/
theorem ce_exp_cut_eq {L : Type*} {a : ℝ} (ha : 0 < a)
    (ce : ContactExperiment 18 L (fun _ => a ^ 2)) (c : RulerCut) :
    ce.exp (fun y =>
        @ite ℝ (y.1 = (fun i => decide (i ∈ c.viewFin)) ∧ c.holds y)
          (Classical.propDecidable _) 1 0) =
      (a ^ 2) ^ c.view.card * (1 - a ^ 2) ^ (18 - c.view.card) * cutProb ce c := by
  classical
  have hfun : (fun y : PortObs 18 L =>
        @ite ℝ (y.1 = (fun i => decide (i ∈ c.viewFin)) ∧ c.holds y)
          (Classical.propDecidable _) 1 0) =
      fun y => if y.1 = (fun i => decide (i ∈ c.viewFin)) then
        (if c.holds y then (1 : ℝ) else 0) else 0 :=
    funext fun y => by by_cases h1 : y.1 = (fun i => decide (i ∈ c.viewFin)) <;> simp [h1]
  rw [hfun, ContactExperiment.exp]
  have hcond : ce.condExp (fun y => if y.1 = (fun i => decide (i ∈ c.viewFin)) then
        (if c.holds y then (1 : ℝ) else 0) else 0) =
      fun z => patternProb (fun _ => a ^ 2) c.viewFin * condCutProb ce c z :=
    funext fun z => ce.condExp_pattern_eq (fun _ => sq_pos_of_pos ha) c.viewFin _ z
  rw [hcond, ce.envExp_const_mul, patternProb_const_eq, RulerCut.viewFin, card_map]
  rfl

end Percolation.SiteMain
