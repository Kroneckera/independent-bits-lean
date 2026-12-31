/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Sound.WordGraph

/-!
# Deterministic consequences of the graph conditions

See `GUIDE.md` §10. In a graph with the prescribed displays and shifts, the cut events are
equivalent to statements about reports, matches and agreement.
-/

@[expose] public section

open Finset Real

namespace Percolation.SiteRuler

/-- Local good-graph condition: no nonfacing edges, and every group is internally edgeless or
internally connected. -/
def GoodLocal (G : SimpleGraph Port18) : Prop :=
  (∀ e ∈ nonfacingPairs, ¬G.Adj e.1 e.2) ∧
  (∀ P : Fin 3, groupDisplay G P ∨
    ∀ (x : Port18) (hx : x ∈ groupPorts P) (y : Port18) (hy : y ∈ groupPorts P),
      (G.induce {u : Port18 | u.1 = P}).Reachable ⟨x, mem_groupPorts.1 hx⟩
        ⟨y, mem_groupPorts.1 hy⟩)

/-- An external edge in a locally good graph joins facing ports. -/
lemma goodLocal_adj_facing {G : SimpleGraph Port18} (hL : GoodLocal G)
    {x y : Port18} (hne : x.1 ≠ y.1) (hadj : G.Adj x y) : Facing x y := by
  classical
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_contra hnf
    have hfc : facingChunk x.1 y.1 x.2.1 ≠ y.2.1 := fun h => hnf ⟨hne, h⟩
    have hmem : (x, y) ∈ nonfacingPairs := by simp [nonfacingPairs, hlt, hfc]
    exact hL.1 (x, y) hmem hadj
  · by_contra hnf
    have hfc : facingChunk y.1 x.1 y.2.1 ≠ x.2.1 := fun h =>
      hnf ⟨hne, by rw [← h, facingChunk_symm]⟩
    have hmem : (y, x) ∈ nonfacingPairs := by simp [nonfacingPairs, hgt, hfc]
    exact hL.1 (y, x) hmem hadj.symm

private lemma goodLocal_groupDisplay_of_split {G : SimpleGraph Port18} (hL : GoodLocal G)
    {c : RulerCut} (hc : cutHoldsGraph G c) {P : Fin 3} (hsub : groupPorts P ⊆ c.view)
    {r b : Port18} (hrP : r ∈ groupPorts P) (hrR : r ∈ c.red)
    (hbP : b ∈ groupPorts P) (hbB : b ∈ c.blue) : groupDisplay G P := by
  classical
  rcases hL.2 P with hdisp | hconn
  · exact hdisp
  · exfalso
    have hreach := hconn r hrP b hbP
    have hmap : ((G.induce (c.view : Set Port18)).Reachable ⟨r, hsub hrP⟩ ⟨b, hsub hbP⟩) := by
      refine hreach.map (f := (SimpleGraph.induceHomOfLE (G := G)
        (fun u hu => hsub (mem_groupPorts.2 hu))).toHom)
    exact hc r hrR b hbB (hsub hrP) (hsub hbP) hmap

/-- A partition of the view without crossing edges separates the colours. -/
lemma cutHoldsGraph_of_no_cross {G : SimpleGraph Port18} {c : RulerCut}
    (hdisj : Disjoint c.red c.blue)
    (hno : ∀ u ∈ c.view, ∀ v ∈ c.view, u ∈ c.red → v ∉ c.red → ¬G.Adj u v) :
    cutHoldsGraph G c := by
  classical
  intro r hr b hb hrv hbv ⟨p⟩
  have hstay : ∀ {u v : {x : Port18 // x ∈ (c.view : Set Port18)}},
      (G.induce (c.view : Set Port18)).Walk u v → u.val ∈ c.red → v.val ∈ c.red := by
    intro u v p'
    induction p' with
    | nil => exact id
    | @cons a d e hadj _ ih =>
      intro ha
      refine ih ?_
      by_contra hd
      exact hno a.val a.property d.val d.property ha hd hadj
  have hbR : b ∈ c.red := hstay p hr
  exact Finset.disjoint_left.1 hdisj hbR hb

/-- Under the local conditions, the one-group cut detects a display. -/
lemma goodLocal_displayCut_iff {G : SimpleGraph Port18} (hL : GoodLocal G) (P : Fin 3) :
    cutHoldsGraph G (displayCut P) ↔ groupDisplay G P := by
  constructor
  · intro hc
    exact goodLocal_groupDisplay_of_split hL hc (Subset.refl _)
      (r := (P, false, 0)) (by simp) (by simp [displayCut])
      (b := (P, true, 0)) (by simp) (by simp [displayCut])
  · intro hdisp
    refine cutHoldsGraph_of_no_cross
      (by
        refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
        simp only [displayCut, mem_chunkPorts] at hx1 hx2
        exact Bool.false_ne_true (hx1.2.symm.trans hx2.2))
      fun u hu v hv _ _ hadj => hdisp u hu v hv hadj

/-- A board lies in the union of its two groups. -/
lemma board_subset_union (P Q : Fin 3) (c : Bool) :
    board P Q c ⊆ groupPorts P ∪ groupPorts Q := by
  classical
  intro x hx
  simp only [board, mem_union, mem_chunkPorts, mem_groupPorts] at hx ⊢
  rcases hx with ⟨h, _⟩ | ⟨h, _⟩
  · exact .inl h
  · exact .inr h

/-- The boards of a pair of different groups are disjoint. -/
lemma board_disjoint (P Q : Fin 3) (hPQ : P ≠ Q) :
    Disjoint (board P Q false) (board P Q true) := by
  classical
  refine Finset.disjoint_left.2 fun x h1 h2 => ?_
  simp only [board, mem_union, mem_chunkPorts] at h1 h2
  rcases h1 with ⟨hp, hc⟩ | ⟨hq, hc⟩ <;> rcases h2 with ⟨hp', hc'⟩ | ⟨hq', hc'⟩
  · exact Bool.false_ne_true (hc.symm.trans hc')
  · exact hPQ (hp.symm.trans hq')
  · exact hPQ (hp'.symm.trans hq)
  · exact Bool.false_ne_true (facingChunk_injective P Q (hc.symm.trans hc'))

/-- Removing the first board from the two groups leaves the second board. -/
lemma board_true_eq_sdiff (P Q : Fin 3) (hPQ : P ≠ Q) :
    board P Q true = (groupPorts P ∪ groupPorts Q) \ board P Q false := by
  ext x
  simp only [board, mem_sdiff, mem_union, mem_groupPorts, mem_chunkPorts]
  have hfc : ∀ b : Bool, facingChunk P Q true = b ↔ facingChunk P Q false ≠ b := fun b => by
    have hne : facingChunk P Q true ≠ facingChunk P Q false := fun h =>
      Bool.false_ne_true (facingChunk_injective P Q h).symm
    cases h1 : facingChunk P Q true <;> cases h2 : facingChunk P Q false <;>
      cases b <;> simp_all
  constructor
  · rintro (⟨hxP, hc⟩ | ⟨hxQ, hc⟩)
    · refine ⟨.inl hxP, ?_⟩
      rintro (⟨_, hc'⟩ | ⟨hxQ, _⟩)
      · exact Bool.false_ne_true (hc'.symm.trans hc)
      · exact hPQ (hxP.symm.trans hxQ)
    · refine ⟨.inr hxQ, ?_⟩
      rintro (⟨hxP, _⟩ | ⟨_, hc'⟩)
      · exact hPQ (hxP.symm.trans hxQ)
      · exact (hfc x.2.1).1 hc.symm hc'.symm
  · rintro ⟨hxP | hxQ, hnot⟩
    · refine .inl ⟨hxP, ?_⟩
      cases hc : x.2.1
      · exact absurd (.inl ⟨hxP, hc⟩) hnot
      · rfl
    · refine .inr ⟨hxQ, ?_⟩
      have hne : facingChunk P Q false ≠ x.2.1 := fun h => hnot (.inr ⟨hxQ, h.symm⟩)
      exact ((hfc x.2.1).2 hne).symm

/-- Under the local conditions, the two-board cut detects a double display. -/
lemma goodLocal_twoGroupDisplayCut_iff {G : SimpleGraph Port18} (hL : GoodLocal G)
    {P Q : Fin 3} (hPQ : P < Q) :
    cutHoldsGraph G (twoGroupDisplayCut P Q) ↔ twoDisplay G P Q := by
  classical
  constructor
  · intro hc
    have hP := goodLocal_groupDisplay_of_split hL hc Finset.subset_union_left
      (r := (P, false, 0)) (by simp) (by simp [twoGroupDisplayCut, board])
      (b := (P, true, 0)) (by simp) (by simp [twoGroupDisplayCut, board])
    have hQ := goodLocal_groupDisplay_of_split hL hc Finset.subset_union_right
      (r := (Q, facingChunk P Q false, 0)) (by simp) (by simp [twoGroupDisplayCut, board])
      (b := (Q, facingChunk P Q true, 0)) (by simp) (by simp [twoGroupDisplayCut, board])
    exact ⟨hP, hQ⟩
  · rintro ⟨hP, hQ⟩
    refine cutHoldsGraph_of_no_cross (board_disjoint P Q hPQ.ne)
      fun u hu v hv huR hvB hadj => ?_
    simp only [twoGroupDisplayCut, board, mem_union, mem_chunkPorts, mem_groupPorts]
      at hu hv huR hvB
    rcases huR with ⟨huP, huC⟩ | ⟨huQ, huC⟩
    · rcases hv with hvP | hvQ
      · exact hP u (mem_groupPorts.2 huP) v (mem_groupPorts.2 hvP) hadj
      · have hf := goodLocal_adj_facing hL (by rw [huP, hvQ]; exact hPQ.ne) hadj
        have hvc : v.2.1 = facingChunk P Q false := by
          have := hf.2; rw [huP, hvQ, huC] at this; exact this.symm
        exact hvB (.inr ⟨hvQ, hvc⟩)
    · rcases hv with hvP | hvQ
      · have hf := goodLocal_adj_facing hL (by rw [huQ, hvP]; exact hPQ.ne') hadj
        have hvc : v.2.1 = false := by
          have := hf.2; rw [huQ, hvP, huC, facingChunk_symm] at this; exact this.symm
        exact hvB (.inl ⟨hvP, hvc⟩)
      · exact hQ u (mem_groupPorts.2 huQ) v (mem_groupPorts.2 hvQ) hadj

/-- Every port in `groupPorts P` is an endpoint of some edge in `spanningTreeEdges P`. -/
lemma mem_spanningTreeEdges_of_mem_groupPorts {P : Fin 3} {x : Port18}
    (hx : x ∈ groupPorts P) :
    ∃ e ∈ spanningTreeEdges P, x = e.1 ∨ x = e.2 := by
  classical
  rcases x with ⟨g, c, r⟩
  have hg : g = P := mem_groupPorts.1 hx
  subst hg
  cases c <;> fin_cases r
  · exact ⟨((g, false, 0), (g, true, 0)), by simp [spanningTreeEdges], .inl rfl⟩
  · exact ⟨((g, false, 1), (g, true, 0)), by simp [spanningTreeEdges], .inl rfl⟩
  · exact ⟨((g, false, 2), (g, true, 0)), by simp [spanningTreeEdges], .inl rfl⟩
  · exact ⟨((g, false, 0), (g, true, 0)), by simp [spanningTreeEdges], .inr rfl⟩
  · exact ⟨((g, false, 0), (g, true, 1)), by simp [spanningTreeEdges], .inr rfl⟩
  · exact ⟨((g, false, 0), (g, true, 2)), by simp [spanningTreeEdges], .inr rfl⟩

/-- `hasShiftMatching` shifts are unique without assuming `GoodGraph`. -/
lemma hasShiftMatching_unique {G : SimpleGraph Port18} {P Q : Fin 3}
    {r₁ r₂ : ZMod 3} (h1 : hasShiftMatching G P Q r₁) (h2 : hasShiftMatching G P Q r₂) :
    r₁ = r₂ := by
  let x : Port18 := (P, false, 0)
  have hx : x ∈ groupPorts P := by simp [x]
  have hy : matePort x Q r₁ ∈ groupPorts Q := by simp
  have hadj : G.Adj x (matePort x Q r₁) := (h1 x hx _ hy).2 rfl
  have heq : matePort x Q r₁ = matePort x Q r₂ := (h2 x hx _ hy).1 hadj
  exact matePort_injective x Q heq

/-- Every red port in a tree-edge test belongs to its view. -/
lemma treeEdgeCut_red_subset {P Q : Fin 3} {e : Port18 × Port18}
    (he : e ∈ spanningTreeEdges P) (r : ZMod 3) :
    (treeEdgeCut P Q e r).red ⊆ (treeEdgeCut P Q e r).view := by
  classical
  obtain ⟨h1, _, h2, _⟩ := mem_spanningTreeEdges_spec he
  intro x hx
  simp only [treeEdgeCut, RulerCut.ofRed, mem_insert, mem_singleton, mem_union,
    mem_groupPorts] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl
  · exact .inl h1
  · exact .inl h2
  · exact .inr rfl
  · exact .inr rfl

/-- On `GoodLocal G`, a `treeEdgeCut` forces `twoDisplay G P Q`. -/
lemma twoDisplay_of_treeEdgeCut {G : SimpleGraph Port18} (hL : GoodLocal G)
    {P Q : Fin 3} (hPQ : P < Q) {e : Port18 × Port18} (he : e ∈ spanningTreeEdges P)
    (r : ZMod 3) (hc : cutHoldsGraph G (treeEdgeCut P Q e r)) : twoDisplay G P Q := by
  obtain ⟨h1, hc1, h2, hc2⟩ := mem_spanningTreeEdges_spec he
  have hblueP : ∃ b ∈ groupPorts P, b ∈ (treeEdgeCut P Q e r).blue := by
    let b : Port18 := (P, false, e.1.2.2 + 1)
    refine ⟨b, by simp [b], ?_⟩
    simp only [treeEdgeCut, RulerCut.ofRed, mem_sdiff, mem_union, mem_groupPorts, mem_insert,
      mem_singleton]
    refine ⟨.inl rfl, ?_⟩
    rintro (h | h | h | h)
    · have := congrArg (fun p : Port18 => p.2.2) h
      simp [b] at this
    · have := congrArg (fun p : Port18 => p.2.1) h
      simp [b, hc2] at this
    · have := congrArg Prod.fst h
      exact hPQ.ne (by simpa [b] using this)
    · have := congrArg Prod.fst h
      exact hPQ.ne (by simpa [b] using this)
  have hblueQ : ∃ b ∈ groupPorts Q, b ∈ (treeEdgeCut P Q e r).blue := by
    let b : Port18 := matePort e.1 Q (r + 1)
    refine ⟨b, by simp [b], ?_⟩
    simp only [treeEdgeCut, RulerCut.ofRed, mem_sdiff, mem_union, mem_groupPorts, mem_insert,
      mem_singleton]
    refine ⟨.inr rfl, ?_⟩
    rintro (h | h | h | h)
    · have := congrArg Prod.fst h; exact hPQ.ne' (by simpa [b, h1] using this)
    · have := congrArg Prod.fst h; exact hPQ.ne' (by simpa [b, h2] using this)
    · have := matePort_injective e.1 Q h; simp at this
    · have := congrArg (fun p : Port18 => p.2.1) h
      simp only [b, matePort_chunk, h1, h2, hc1, hc2] at this
      exact Bool.false_ne_true (facingChunk_injective P Q this)
  obtain ⟨bP, hbP1, hbP2⟩ := hblueP
  obtain ⟨bQ, hbQ1, hbQ2⟩ := hblueQ
  refine ⟨goodLocal_groupDisplay_of_split hL hc Finset.subset_union_left
      (r := e.1) (mem_groupPorts.2 h1) (by simp [treeEdgeCut, RulerCut.ofRed]) hbP1 hbP2,
    goodLocal_groupDisplay_of_split hL hc Finset.subset_union_right
      (r := matePort e.1 Q r) (by simp) (by simp [treeEdgeCut, RulerCut.ofRed]) hbQ1 hbQ2⟩

private lemma matePort_matePort_of_fst {x : Port18} {P Q : Fin 3} (hx : x.1 = P) (r : ZMod 3) :
    matePort (matePort x Q r) P (-r) = x := by
  rw [← hx]; exact matePort_matePort x Q r

/-- In a good graph the tree-edge test detects a displayed shift. -/
lemma goodGraph_treeEdgeCut_iff {G : SimpleGraph Port18} (hG : GoodGraph G)
    {P Q : Fin 3} (hPQ : P < Q) {e : Port18 × Port18} (he : e ∈ spanningTreeEdges P)
    (r : ZMod 3) :
    cutHoldsGraph G (treeEdgeCut P Q e r) ↔ twoDisplay G P Q ∧ hasShiftMatching G P Q r := by
  classical
  have hL : GoodLocal G := ⟨hG.1, hG.2.1⟩
  obtain ⟨h1, hc1, h2, hc2⟩ := mem_spanningTreeEdges_spec he
  constructor
  · intro hc
    have hd := twoDisplay_of_treeEdgeCut hL hPQ he r hc
    obtain ⟨r', hr', _⟩ := hG.2.2 P Q hPQ hd
    have hadj : G.Adj e.1 (matePort e.1 Q r') := (hr' e.1 (mem_groupPorts.2 h1) _ (by simp)).2 rfl
    have hred : matePort e.1 Q r' ∈ (treeEdgeCut P Q e r).red := by
      by_contra hnot
      have hbv : matePort e.1 Q r' ∈ (treeEdgeCut P Q e r).view := by
        simp [treeEdgeCut, RulerCut.ofRed]
      have hblue : matePort e.1 Q r' ∈ (treeEdgeCut P Q e r).blue := mem_sdiff.2 ⟨hbv, hnot⟩
      have hr_mem : e.1 ∈ (treeEdgeCut P Q e r).red := by simp [treeEdgeCut, RulerCut.ofRed]
      have hrv : e.1 ∈ (treeEdgeCut P Q e r).view := treeEdgeCut_red_subset he r hr_mem
      exact hc e.1 hr_mem _ hblue hrv hbv (SimpleGraph.Adj.reachable (show
        (G.induce _).Adj ⟨e.1, hrv⟩ ⟨matePort e.1 Q r', hbv⟩ from hadj))
    simp only [treeEdgeCut, RulerCut.ofRed, mem_insert, mem_singleton] at hred
    rcases hred with heq | heq | heq | heq
    · exact absurd (by simpa [h1] using congrArg Prod.fst heq) hPQ.ne'
    · exact absurd (by simpa [h2] using congrArg Prod.fst heq) hPQ.ne'
    · have := matePort_injective e.1 Q heq; subst this; exact ⟨hd, hr'⟩
    · have := congrArg (fun p : Port18 => p.2.1) heq
      simp only [matePort_chunk, h1, h2, hc1, hc2] at this
      exact absurd (facingChunk_injective P Q this) Bool.false_ne_true
  · rintro ⟨⟨hP, hQ⟩, hm⟩
    refine cutHoldsGraph_of_no_cross disjoint_sdiff_self_right
      fun u hu v hv huR hvB hadj => ?_
    simp only [treeEdgeCut, RulerCut.ofRed, mem_union, mem_groupPorts, mem_insert,
      mem_singleton] at hu hv huR hvB
    rcases huR with rfl | rfl | rfl | rfl
    · rcases hv with hvP | hvQ
      · exact hP e.1 (mem_groupPorts.2 h1) v (mem_groupPorts.2 hvP) hadj
      · have heq := (hm e.1 (mem_groupPorts.2 h1) v (mem_groupPorts.2 hvQ)).1 hadj
        exact hvB (.inr (.inr (.inl heq)))
    · rcases hv with hvP | hvQ
      · exact hP e.2 (mem_groupPorts.2 h2) v (mem_groupPorts.2 hvP) hadj
      · have heq := (hm e.2 (mem_groupPorts.2 h2) v (mem_groupPorts.2 hvQ)).1 hadj
        exact hvB (.inr (.inr (.inr heq)))
    · rcases hv with hvP | hvQ
      · have heq := (hm v (mem_groupPorts.2 hvP) (matePort e.1 Q r) (by simp)).1 hadj.symm
        have hve : v = e.1 := by
          have h := congrArg (fun p => matePort p P (-r)) heq
          rw [matePort_matePort_of_fst h1, matePort_matePort_of_fst hvP] at h
          exact h.symm
        exact hvB (.inl hve)
      · exact hQ _ (by simp) v (mem_groupPorts.2 hvQ) hadj
    · rcases hv with hvP | hvQ
      · have heq := (hm v (mem_groupPorts.2 hvP) (matePort e.2 Q r) (by simp)).1 hadj.symm
        have hve : v = e.2 := by
          have h := congrArg (fun p => matePort p P (-r)) heq
          rw [matePort_matePort_of_fst h2, matePort_matePort_of_fst hvP] at h
          exact h.symm
        exact hvB (.inr (.inl hve))
      · exact hQ _ (by simp) v (mem_groupPorts.2 hvQ) hadj

/-- The full agreement cut detects the zero shifts in a good graph. -/
lemma goodGraph_fullAgreeCut_iff {G : SimpleGraph Port18} (hG : GoodGraph G) :
    cutHoldsGraph G fullAgreeCut ↔ fullAgreeEvent G := by
  classical
  have hL : GoodLocal G := ⟨hG.1, hG.2.1⟩
  constructor
  · intro hc
    have hdisp : ∀ P : Fin 3, groupDisplay G P := fun P =>
      goodLocal_groupDisplay_of_split hL hc (subset_univ _)
        (r := (P, false, 0)) (by simp) (by simp [fullAgreeCut, RulerCut.ofRed])
        (b := (P, false, 1)) (by simp)
        (by simp [fullAgreeCut, RulerCut.ofRed, show (1 : ZMod 3) ≠ 0 by decide])
    refine ⟨hdisp, fun P Q hPQ => ?_⟩
    obtain ⟨r, hr, _⟩ := hG.2.2 P Q hPQ ⟨hdisp P, hdisp Q⟩
    let x : Port18 := (P, false, 0)
    have hadj : G.Adj x (matePort x Q r) := (hr x (by simp [x]) _ (by simp)).2 rfl
    have hred : matePort x Q r ∈ fullAgreeCut.red := by
      by_contra hnot
      have hblue : matePort x Q r ∈ fullAgreeCut.blue := mem_sdiff.2 ⟨mem_univ _, hnot⟩
      exact hc x (by simp [fullAgreeCut, RulerCut.ofRed, x]) _ hblue (mem_univ _) (mem_univ _)
        (SimpleGraph.Adj.reachable (show (G.induce _).Adj ⟨x, mem_univ _⟩
          ⟨matePort x Q r, mem_univ _⟩ from hadj))
    simp only [fullAgreeCut, RulerCut.ofRed, mem_filter, mem_univ, true_and, matePort_pos, x,
      zero_add] at hred
    rwa [hred] at hr
  · rintro ⟨hdisp, hmatch⟩
    refine cutHoldsGraph_of_no_cross disjoint_sdiff_self_right
      fun u _ v _ huR hvB hadj => ?_
    simp only [fullAgreeCut, RulerCut.ofRed, mem_filter, mem_univ, true_and] at huR hvB
    rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
    · have hv := (hmatch u.1 v.1 hlt u (by simp) v (by simp)).1 hadj
      exact hvB (by rw [hv, matePort_pos, huR, add_zero])
    · exact hdisp u.1 u (by simp) v (mem_groupPorts.2 heq.symm) hadj
    · have hu := (hmatch v.1 u.1 hgt v (by simp) u (by simp)).1 hadj.symm
      have hv0 : v.2.2 = 0 := by
        have := congrArg (fun p : Port18 => p.2.2) hu
        simpa [huR] using this.symm
      exact hvB hv0

/-- The red ports of a one-opponent test are active in its view. -/
lemma oneOppCut_red_subset (x : Port18) (P : Fin 3) (S : Finset (ZMod 3)) :
    (oneOppCut x P S).red ⊆ (oneOppCut x P S).view := by
  intro y hy
  simp only [oneOppCut, RulerCut.ofRed, mem_image] at hy
  obtain ⟨u, _, rfl⟩ := hy
  simp [oneOppCut, RulerCut.ofRed]

/-- The one-opponent cut detects a display without a selected report. -/
lemma goodGraph_oneOppCut_iff {G : SimpleGraph Port18} (hG : GoodGraph G)
    {x : Port18} {P : Fin 3} (hPx : P ≠ x.1) {S : Finset (ZMod 3)}
    (hSne : S.Nonempty) (hSnu : S ≠ univ) :
    cutHoldsGraph G (oneOppCut x P S) ↔ groupDisplay G P ∧ ¬hasReport G x P S := by
  classical
  have hL : GoodLocal G := ⟨hG.1, hG.2.1⟩
  have hx_not_red : x ∉ (oneOppCut x P S).red := by
    simp only [oneOppCut, RulerCut.ofRed, mem_image, not_exists, not_and]
    intro u _ h
    exact hPx (by simpa using congrArg Prod.fst h)
  constructor
  · intro hc
    obtain ⟨u₀, hu₀⟩ := hSne
    have hnot : ∃ v₀ : ZMod 3, v₀ ∉ S := by
      by_contra hall; push Not at hall
      exact hSnu (eq_univ_of_forall hall)
    obtain ⟨v₀, hv₀⟩ := hnot
    have hdisp : groupDisplay G P :=
      goodLocal_groupDisplay_of_split hL hc (Finset.subset_insert x _)
        (r := matePort x P u₀) (by simp)
        (mem_image.2 ⟨u₀, hu₀, rfl⟩)
        (b := matePort x P v₀) (by simp)
        (by
          simp only [oneOppCut, RulerCut.ofRed, mem_sdiff, mem_insert, mem_groupPorts,
            matePort_fst, or_true, true_and, mem_image, not_exists, not_and]
          intro u hu heq
          exact hv₀ ((matePort_injective x P heq) ▸ hu))
    refine ⟨hdisp, fun ⟨u, hu, hadj⟩ => ?_⟩
    have hr : matePort x P u ∈ (oneOppCut x P S).red := mem_image.2 ⟨u, hu, rfl⟩
    have hxv : x ∈ (oneOppCut x P S).view := by simp [oneOppCut, RulerCut.ofRed]
    have hb : x ∈ (oneOppCut x P S).blue := mem_sdiff.2 ⟨hxv, hx_not_red⟩
    exact hc (matePort x P u) hr x hb (oneOppCut_red_subset x P S hr) hxv
      (SimpleGraph.Adj.reachable (show (G.induce _).Adj
        ⟨matePort x P u, oneOppCut_red_subset x P S hr⟩ ⟨x, hxv⟩ from hadj.symm))
  · rintro ⟨hdisp, hnorep⟩
    refine cutHoldsGraph_of_no_cross disjoint_sdiff_self_right
      fun u hu v hv huR hvB hadj => ?_
    simp only [oneOppCut, RulerCut.ofRed, mem_image] at huR
    obtain ⟨a, haS, rfl⟩ := huR
    simp only [oneOppCut, RulerCut.ofRed, mem_insert, mem_groupPorts] at hv
    rcases hv with rfl | hvP
    · exact hnorep ⟨a, haS, hadj.symm⟩
    · exact hdisp _ (by simp) v (mem_groupPorts.2 hvP) hadj

/-- The red ports of a two-opponent test are active in its view. -/
lemma twoOppCut_red_subset (x : Port18) (r : ZMod 3) (S T : Finset (ZMod 3)) :
    (twoOppCut x r S T).red ⊆ (twoOppCut x r S T).view := by
  classical
  intro y hy
  simp only [twoOppCut, RulerCut.ofRed, mem_union, mem_image, mem_insert, mem_groupPorts] at hy ⊢
  rcases hy with ((⟨u, _, rfl⟩ | ⟨u, _, rfl⟩) | ⟨u, _, rfl⟩) | ⟨u, _, rfl⟩
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)

/-- On `ZMod 3`, a nonempty proper subset cannot be closed under translation by a nonzero `d`. -/
private lemma zmod3_shift_eq_zero {S : Finset (ZMod 3)} (hSne : S.Nonempty) (hSnu : S ≠ univ)
    {d : ZMod 3} (hinv : ∀ u ∈ S, u + d ∈ S) : d = 0 := by
  classical
  obtain ⟨u, hu⟩ := hSne
  have hu1 : u + d ∈ S := hinv u hu
  have hu2 : u + d + d ∈ S := hinv _ hu1
  by_contra hd
  apply hSnu
  refine eq_univ_of_forall fun v => ?_
  have hcov : v = u ∨ v = u + d ∨ v = u + d + d := by
    fin_cases u <;> fin_cases d <;> fin_cases v <;>
      first | exact absurd rfl hd | (left; rfl) | (right; left; rfl) | (right; right; rfl)
  rcases hcov with rfl | rfl | rfl
  · exact hu
  · exact hu1
  · exact hu2

/-- A two-opponent cut detects a matching and the absence of both report sets. -/
lemma goodGraph_twoOppCut_iff {G : SimpleGraph Port18} (hG : GoodGraph G)
    (x : Port18) (r : ZMod 3) {S T : Finset (ZMod 3)}
    (hne : S.Nonempty ∨ T.Nonempty) (hSnu : S ≠ univ) (hTnu : T ≠ univ) :
    cutHoldsGraph G (twoOppCut x r S T) ↔
      twoDisplay G (opponents x.1).1 (opponents x.1).2 ∧
      hasShiftMatching G (opponents x.1).1 (opponents x.1).2 r ∧
      ¬hasReport G x (opponents x.1).1 S ∧
      ¬hasReport G x (opponents x.1).2 T := by
  classical
  have hL : GoodLocal G := ⟨hG.1, hG.2.1⟩
  set P := (opponents x.1).1
  set Q := (opponents x.1).2
  obtain ⟨hPQ, hxP, hxQ⟩ := opponents_spec x.1
  have h6P : facingChunk P Q (facingChunk x.1 P x.2.1) ≠ facingChunk x.1 Q x.2.1 :=
    facingChunk_six_cycle hxP hxQ hPQ.ne x.2.1
  have h6Q : facingChunk Q P (facingChunk x.1 Q x.2.1) ≠ facingChunk x.1 P x.2.1 :=
    facingChunk_six_cycle hxQ hxP hPQ.ne' x.2.1
  have hx_not_red : x ∉ (twoOppCut x r S T).red := by
    simp only [twoOppCut, RulerCut.ofRed, mem_union, mem_image, not_or, not_exists, not_and]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> intro u _ heq
    · exact hxP (by simpa [P] using (congrArg Prod.fst heq).symm)
    · exact hxQ (by simpa [Q] using (congrArg Prod.fst heq).symm)
    · exact hxQ (by simpa [Q] using (congrArg Prod.fst heq).symm)
    · exact hxP (by simpa [P] using (congrArg Prod.fst heq).symm)
  have hmemP : ∀ u : ZMod 3, matePort x P u ∈ (twoOppCut x r S T).red ↔ u ∈ S := fun u => by
    simp only [twoOppCut, RulerCut.ofRed, mem_union, mem_image]
    constructor
    · rintro (((⟨a, ha, heq⟩ | ⟨a, _, heq⟩) | ⟨a, _, heq⟩) | ⟨a, _, heq⟩)
      · exact (matePort_injective x P heq) ▸ ha
      · exact absurd (by simpa [P, Q] using congrArg Prod.fst heq) hPQ.ne'
      · exact absurd (by simpa [P, Q] using congrArg Prod.fst heq) hPQ.ne'
      · exact absurd (by simpa [P, Q] using congrArg (fun p : Port18 => p.2.1) heq) h6Q
    · intro hu; exact .inl (.inl (.inl ⟨u, hu, rfl⟩))
  have hmemQ : ∀ u : ZMod 3, matePort x Q u ∈ (twoOppCut x r S T).red ↔ u ∈ T := fun u => by
    simp only [twoOppCut, RulerCut.ofRed, mem_union, mem_image]
    constructor
    · rintro (((⟨a, _, heq⟩ | ⟨a, _, heq⟩) | ⟨a, ha, heq⟩) | ⟨a, _, heq⟩)
      · exact absurd (by simpa [P, Q] using congrArg Prod.fst heq) hPQ.ne
      · exact absurd (by simpa [P, Q] using congrArg (fun p : Port18 => p.2.1) heq) h6P
      · exact (matePort_injective x Q heq) ▸ ha
      · exact absurd (by simpa [P, Q] using congrArg Prod.fst heq) hPQ.ne
    · intro hu; exact .inl (.inr ⟨u, hu, rfl⟩)
  constructor
  · intro hc
    -- Find red and blue vertices in both `P` and `Q`
    obtain ⟨vS, hvS⟩ : ∃ v : ZMod 3, v ∉ S := by
      by_contra h; push Not at h; exact hSnu (eq_univ_of_forall h)
    obtain ⟨vT, hvT⟩ : ∃ v : ZMod 3, v ∉ T := by
      by_contra h; push Not at h; exact hTnu (eq_univ_of_forall h)
    have hredPQ : (∃ a ∈ groupPorts P, a ∈ (twoOppCut x r S T).red) ∧
        (∃ b ∈ groupPorts Q, b ∈ (twoOppCut x r S T).red) := by
      rcases hne with ⟨u, hu⟩ | ⟨u, hu⟩
      · exact ⟨⟨matePort x P u, by simp, (hmemP u).2 hu⟩,
          ⟨matePort (matePort x P u) Q r, by simp,
            by simp only [twoOppCut, RulerCut.ofRed, mem_union, mem_image]
               exact .inl (.inl (.inr ⟨u, hu, rfl⟩))⟩⟩
      · exact ⟨⟨matePort (matePort x Q u) P (-r), by simp,
            by simp only [twoOppCut, RulerCut.ofRed, mem_union, mem_image]
               exact .inr ⟨u, hu, rfl⟩⟩,
          ⟨matePort x Q u, by simp, (hmemQ u).2 hu⟩⟩
    obtain ⟨⟨rP, hrP1, hrP2⟩, ⟨rQ, hrQ1, hrQ2⟩⟩ := hredPQ
    have hsubP : groupPorts P ⊆ (twoOppCut x r S T).view :=
      Finset.subset_union_left.trans (Finset.subset_insert x _)
    have hsubQ : groupPorts Q ⊆ (twoOppCut x r S T).view :=
      Finset.subset_union_right.trans (Finset.subset_insert x _)
    have hbP : matePort x P vS ∈ (twoOppCut x r S T).blue :=
      mem_sdiff.2 ⟨hsubP (by simp), mt (hmemP vS).1 hvS⟩
    have hbQ : matePort x Q vT ∈ (twoOppCut x r S T).blue :=
      mem_sdiff.2 ⟨hsubQ (by simp), mt (hmemQ vT).1 hvT⟩
    have hd : twoDisplay G P Q :=
      ⟨goodLocal_groupDisplay_of_split hL hc hsubP hrP1 hrP2 (by simp) hbP,
       goodLocal_groupDisplay_of_split hL hc hsubQ hrQ1 hrQ2 (by simp) hbQ⟩
    obtain ⟨r', hr', _⟩ := hG.2.2 P Q hPQ hd
    have hrr : r' = r := by
      rcases hne with hSne | hTne
      · have hinv : ∀ u ∈ S, u + (r' - r) ∈ S := fun u hu => by
          have hyR : matePort x P u ∈ (twoOppCut x r S T).red := (hmemP u).2 hu
          set w := matePort (matePort x P u) Q r'
          have hadj : G.Adj (matePort x P u) w := (hr' _ (by simp) w (by simp [w])).2 rfl
          have hwR : w ∈ (twoOppCut x r S T).red := by
            by_contra hnot
            have hwv : w ∈ (twoOppCut x r S T).view := hsubQ (by simp [w])
            have hwB : w ∈ (twoOppCut x r S T).blue := mem_sdiff.2 ⟨hwv, hnot⟩
            exact hc _ hyR w hwB (twoOppCut_red_subset x r S T hyR) hwv
              (SimpleGraph.Adj.reachable (show (G.induce _).Adj
                ⟨matePort x P u, twoOppCut_red_subset x r S T hyR⟩ ⟨w, hwv⟩ from hadj))
          simp only [twoOppCut, RulerCut.ofRed, mem_union, mem_image] at hwR
          rcases hwR with ((⟨a, _, heq⟩ | ⟨a, ha, heq⟩) | ⟨a, _, heq⟩) | ⟨a, _, heq⟩
          · exact absurd (by simpa [P, Q, w] using congrArg Prod.fst heq) hPQ.ne
          · have hpos := congrArg (fun p : Port18 => p.2.2) heq
            simp only [w, matePort_pos] at hpos
            have hEq : u + (r' - r) = a := by
              have : x.2.2 + a + r = x.2.2 + u + r' := hpos
              linear_combination -this
            rwa [hEq]
          · exact absurd (by simpa [P, Q, w] using (congrArg (fun p : Port18 => p.2.1) heq).symm)
              h6P
          · exact absurd (by simpa [P, Q, w] using congrArg Prod.fst heq) hPQ.ne
        have h0 := zmod3_shift_eq_zero hSne hSnu hinv
        exact sub_eq_zero.1 h0
      · have hinv : ∀ u ∈ T, u + (r - r') ∈ T := fun u hu => by
          have hyR : matePort x Q u ∈ (twoOppCut x r S T).red := (hmemQ u).2 hu
          set w := matePort (matePort x Q u) P (-r')
          have hwm : matePort w Q r' = matePort x Q u := by
            have := matePort_matePort (matePort x Q u) P (-r')
            simpa [w, Q] using this
          have hadj : G.Adj w (matePort x Q u) :=
            (hr' w (by simp [w]) _ (by simp)).2 hwm.symm
          have hwR : w ∈ (twoOppCut x r S T).red := by
            by_contra hnot
            have hwv : w ∈ (twoOppCut x r S T).view := hsubP (by simp [w])
            have hwB : w ∈ (twoOppCut x r S T).blue := mem_sdiff.2 ⟨hwv, hnot⟩
            exact hc _ hyR w hwB (twoOppCut_red_subset x r S T hyR) hwv
              (SimpleGraph.Adj.reachable (show (G.induce _).Adj
                ⟨matePort x Q u, twoOppCut_red_subset x r S T hyR⟩ ⟨w, hwv⟩ from hadj.symm))
          simp only [twoOppCut, RulerCut.ofRed, mem_union, mem_image] at hwR
          rcases hwR with ((⟨a, _, heq⟩ | ⟨a, _, heq⟩) | ⟨a, _, heq⟩) | ⟨a, ha, heq⟩
          · exact absurd (by simpa [P, Q, w] using (congrArg (fun p : Port18 => p.2.1) heq).symm)
              h6Q
          · exact absurd (by simpa [P, Q, w] using congrArg Prod.fst heq) hPQ.ne'
          · exact absurd (by simpa [P, Q, w] using congrArg Prod.fst heq) hPQ.ne'
          · have hpos := congrArg (fun p : Port18 => p.2.2) heq
            simp only [w, matePort_pos] at hpos
            have hEq : u + (r - r') = a := by
              have : x.2.2 + a + -r = x.2.2 + u + -r' := hpos
              linear_combination -this
            rwa [hEq]
        have h0 := zmod3_shift_eq_zero hTne hTnu hinv
        exact (sub_eq_zero.1 h0).symm
    rw [hrr] at hr'
    have hxv : x ∈ (twoOppCut x r S T).view := by simp [twoOppCut, RulerCut.ofRed]
    have hxB : x ∈ (twoOppCut x r S T).blue := mem_sdiff.2 ⟨hxv, hx_not_red⟩
    refine ⟨hd, hr', ?_, ?_⟩
    · rintro ⟨u, hu, hadj⟩
      have hyR : matePort x P u ∈ (twoOppCut x r S T).red := (hmemP u).2 hu
      exact hc _ hyR x hxB (twoOppCut_red_subset x r S T hyR) hxv
        (SimpleGraph.Adj.reachable (show (G.induce _).Adj
          ⟨matePort x P u, twoOppCut_red_subset x r S T hyR⟩ ⟨x, hxv⟩ from hadj.symm))
    · rintro ⟨u, hu, hadj⟩
      have hyR : matePort x Q u ∈ (twoOppCut x r S T).red := (hmemQ u).2 hu
      exact hc _ hyR x hxB (twoOppCut_red_subset x r S T hyR) hxv
        (SimpleGraph.Adj.reachable (show (G.induce _).Adj
          ⟨matePort x Q u, twoOppCut_red_subset x r S T hyR⟩ ⟨x, hxv⟩ from hadj.symm))
  · rintro ⟨⟨hP, hQ⟩, hm, hnoS, hnoT⟩
    refine cutHoldsGraph_of_no_cross disjoint_sdiff_self_right
      fun u hu v hv huR hvB hadj => ?_
    simp only [twoOppCut, RulerCut.ofRed, mem_insert, mem_union, mem_groupPorts] at hv
    simp only [twoOppCut, RulerCut.ofRed, mem_union, mem_image] at huR hvB
    rcases huR with ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · -- `u = matePort x P a`
      rcases hv with rfl | hvP | hvQ
      · exact hnoS ⟨a, ha, hadj.symm⟩
      · exact hP _ (by simp [P]) v (mem_groupPorts.2 hvP) hadj
      · have heq := (hm _ (by simp [P]) v (mem_groupPorts.2 hvQ)).1 hadj
        exact hvB (.inl (.inl (.inr ⟨a, ha, heq.symm⟩)))
    · -- `u = matePort (matePort x P a) Q r`
      rcases hv with rfl | hvP | hvQ
      · have hf := goodLocal_adj_facing hL hxQ hadj.symm
        exact h6P (by simpa [P, Q] using hf.2.symm)
      · have heq := (hm v (mem_groupPorts.2 hvP) _ (by simp [Q])).1 hadj.symm
        have hve : v = matePort x P a := by
          have h := congrArg (fun p => matePort p P (-r)) heq
          rw [matePort_matePort_of_fst (by simp [P]), matePort_matePort_of_fst hvP] at h
          exact h.symm
        exact hvB (.inl (.inl (.inl ⟨a, ha, hve.symm⟩)))
      · exact hQ _ (by simp [Q]) v (mem_groupPorts.2 hvQ) hadj
    · -- `u = matePort x Q a`
      rcases hv with rfl | hvP | hvQ
      · exact hnoT ⟨a, ha, hadj.symm⟩
      · have heq := (hm v (mem_groupPorts.2 hvP) _ (by simp [Q])).1 hadj.symm
        have hve : v = matePort (matePort x Q a) P (-r) := by
          have h := congrArg (fun p => matePort p P (-r)) heq
          rw [matePort_matePort_of_fst hvP] at h
          exact h.symm
        exact hvB (.inr ⟨a, ha, hve.symm⟩)
      · exact hQ _ (by simp [Q]) v (mem_groupPorts.2 hvQ) hadj
    · -- `u = matePort (matePort x Q a) P (-r)`
      rcases hv with rfl | hvP | hvQ
      · have hf := goodLocal_adj_facing hL hxP hadj.symm
        exact h6Q (by simpa [P, Q] using hf.2.symm)
      · exact hP _ (by simp [P]) v (mem_groupPorts.2 hvP) hadj
      · have heq := (hm _ (by simp [P]) v (mem_groupPorts.2 hvQ)).1 hadj
        have hve : v = matePort x Q a := by
          have hmp := matePort_matePort (matePort x Q a) P (-r)
          simp only [matePort_fst, neg_neg] at hmp
          exact heq.trans hmp
        exact hvB (.inl (.inr ⟨a, ha, hve.symm⟩))

end Percolation.SiteRuler
