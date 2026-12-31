/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Realize.Views

/-!
# Synchronization from separation

See `GUIDE.md` §10. A separated group shares one name. On two synchronized groups the comparison
of these names fixes the unique shift detected by the tree cuts.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteRuler

open SiteRegister

/-- All ports in the indicated set carry the specified singleton name. -/
def SyncOn {k : ℕ} (W : (i : Fin 18) → Finset (Fin k)) (T : Finset Port18)
    (c : Fin k) : Prop :=
  ∀ p ∈ T, W (port18Equiv p) = {c}

/-- The group is synchronized on a common name. -/
def GroupSync {k : ℕ} (W : (i : Fin 18) → Finset (Fin k)) (P : Fin 3)
    (c : Fin k) : Prop :=
  SyncOn W (groupPorts P) c

/-- A synchronized group has a unique common name. -/
lemma GroupSync.unique {k : ℕ} {W : (i : Fin 18) → Finset (Fin k)} {P : Fin 3}
    {c₁ c₂ : Fin k} (h1 : GroupSync W P c₁) (h2 : GroupSync W P c₂) : c₁ = c₂ := by
  have hp : (P, false, (0 : ZMod 3)) ∈ groupPorts P := mem_groupPorts.2 rfl
  have eq1 := h1 _ hp
  have eq2 := h2 _ hp
  exact singleton_injective (eq1.symm.trans eq2)

private lemma not_syncOn_connected {k : ℕ} {W : (i : Fin 18) → Finset (Fin k)}
    (hW : ∀ i, (W i).Nonempty) {g : Fin 3} {T S : Finset Port18}
    (hTg : ∀ p ∈ T, p.1 = g) (hTS : T ⊆ S) (hns : ¬∃ c : Fin k, SyncOn W T c) :
    ∀ a ∈ T, ∀ b ∈ T, siteConn (rulerDirectGraph W) (fun p => decide (p ∈ S)) a b := by
  set openS : Port18 → Bool := fun p => decide (p ∈ S)
  intro a ha b hb
  obtain ⟨ca, hca⟩ := hW (port18Equiv a)
  have hnot_all : ¬SyncOn W T ca := fun h => hns ⟨ca, h⟩
  unfold SyncOn at hnot_all
  push Not at hnot_all
  obtain ⟨p₁, hp₁T, hp₁ne⟩ := hnot_all
  have hex_c₁ : ∃ c₁ ∈ W (port18Equiv p₁), c₁ ≠ ca := by
    by_contra h
    push Not at h
    apply hp₁ne
    ext x
    simp only [mem_singleton]
    refine ⟨fun hx => h x hx, ?_⟩
    rintro rfl
    obtain ⟨y, hy⟩ := hW (port18Equiv p₁)
    rwa [h y hy] at hy
  obtain ⟨c₁, hc₁, hc₁ne⟩ := hex_c₁
  have hconn_to_a : ∀ q ∈ T, siteConn (rulerDirectGraph W) openS q a := by
    intro q hqT
    by_cases hqa : q = a
    · subst hqa; exact Setoid.refl' _ _
    · obtain ⟨cq, hcq⟩ := hW (port18Equiv q)
      by_cases hcq_a : cq ≠ ca
      · have hadj : (rulerDirectGraph W).Adj q a := by
          rw [rulerDirectGraph_adj_iff]
          exact .inl ⟨(hTg q hqT).trans (hTg a ha).symm, hqa, cq, hcq, ca, hca, hcq_a⟩
        exact .rel _ _ ⟨hadj, by simp [openS, hTS hqT], by simp [openS, hTS ha]⟩
      · push Not at hcq_a
        have hcq_c₁ : cq ≠ c₁ := hcq_a ▸ hc₁ne.symm
        by_cases hp₁a : p₁ = a
        · subst hp₁a
          have hadj : (rulerDirectGraph W).Adj q p₁ := by
            rw [rulerDirectGraph_adj_iff]
            exact .inl ⟨(hTg q hqT).trans (hTg p₁ ha).symm, hqa, cq, hcq, c₁, hc₁, hcq_c₁⟩
          exact .rel _ _ ⟨hadj, by simp [openS, hTS hqT], by simp [openS, hTS ha]⟩
        · have hp₁_a : siteConn (rulerDirectGraph W) openS p₁ a := by
            have hadj : (rulerDirectGraph W).Adj p₁ a := by
              rw [rulerDirectGraph_adj_iff]
              exact .inl ⟨(hTg p₁ hp₁T).trans (hTg a ha).symm, hp₁a, c₁, hc₁, ca, hca, hc₁ne⟩
            exact .rel _ _ ⟨hadj, by simp [openS, hTS hp₁T], by simp [openS, hTS ha]⟩
          by_cases hqp₁ : q = p₁
          · rwa [hqp₁]
          · have hadj : (rulerDirectGraph W).Adj q p₁ := by
              rw [rulerDirectGraph_adj_iff]
              exact .inl ⟨(hTg q hqT).trans (hTg p₁ hp₁T).symm, hqp₁, cq, hcq, c₁, hc₁, hcq_c₁⟩
            exact Setoid.trans' _
              (.rel _ _ ⟨hadj, by simp [openS, hTS hqT], by simp [openS, hTS hp₁T]⟩) hp₁_a
  exact Setoid.symm' _ (hconn_to_a b hb)

/-- A separated active group must synchronize. -/
lemma syncOn_of_directCutHolds {k : ℕ} {W : (i : Fin 18) → Finset (Fin k)}
    (hW : ∀ i, (W i).Nonempty) {c : RulerCut} (hc : directCutHolds W c)
    {g : Fin 3} {T : Finset Port18} (hTg : ∀ p ∈ T, p.1 = g) (hTview : T ⊆ c.view)
    {r b : Port18} (hrT : r ∈ T) (hrRed : r ∈ c.red) (hbT : b ∈ T) (hbBlue : b ∈ c.blue) :
    ∃ name : Fin k, SyncOn W T name := by
  by_contra hns
  exact hc r hrRed b hbBlue (not_syncOn_connected hW hTg hTview hns r hrT b hbT)

/-- At fixed shift the mate map is injective on one group. -/
lemma matePort_inj_on_group {P Q : Fin 3} {r : ZMod 3} {p₁ p₂ : Port18}
    (h1 : p₁.1 = P) (h2 : p₂.1 = P) (heq : matePort p₁ Q r = matePort p₂ Q r) : p₁ = p₂ := by
  have h := congrArg (fun q => matePort q P (-r)) heq
  have hl : matePort (matePort p₁ Q r) P (-r) = p₁ := by rw [← h1]; exact matePort_matePort p₁ Q r
  have hr : matePort (matePort p₂ Q r) P (-r) = p₂ := by rw [← h2]; exact matePort_matePort p₂ Q r
  exact hl.symm.trans (h.trans hr)

private lemma directCutHolds_forbiddenPairCut {k : ℕ} (W : (i : Fin 18) → Finset (Fin k))
    {e : Port18 × Port18} (he : e ∈ nonfacingPairs) :
    directCutHolds W (forbiddenPairCut e) := by
  simp only [nonfacingPairs, mem_filter, mem_univ, true_and] at he
  refine directCutHolds_of_edge_preserves (fun p => p = e.1) ?_ (by simp [forbiddenPairCut]) ?_
  · intro a b hab ha hb
    simp only [forbiddenPairCut, mem_insert, mem_singleton] at ha hb
    rw [rulerDirectGraph_adj_iff] at hab
    have hne : e.1.1 ≠ e.2.1 := ne_of_lt he.1
    have hnf : ¬Facing e.1 e.2 := fun hf => he.2 hf.2
    have hnf' : ¬Facing e.2 e.1 := fun hf => hnf hf.symm
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Iff.rfl
    · exfalso; rcases hab with ⟨h1, _⟩ | ⟨hf, _⟩
      · exact hne h1
      · exact hnf hf
    · exfalso; rcases hab with ⟨h1, _⟩ | ⟨hf, _⟩
      · exact hne h1.symm
      · exact hnf' hf
    · exact Iff.rfl
  · intro b hb
    simp only [forbiddenPairCut, mem_singleton] at hb
    subst hb
    exact fun h => ne_of_lt he.1 (congrArg Prod.fst h).symm

private lemma directCutHolds_triple_iff {k : ℕ} {W : (i : Fin 18) → Finset (Fin k)}
    (hW : ∀ i, (W i).Nonempty) {u v w : Port18}
    (huv_g : u.1 = v.1) (huw_g : u.1 = w.1) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {c : RulerCut} (hview : c.view = {u, v, w}) (hdisj : Disjoint c.red c.blue)
    (hrsub : c.red ⊆ {u, v, w}) (hbsub : c.blue ⊆ {u, v, w})
    (hrne : c.red.Nonempty) (hbne : c.blue.Nonempty) :
    directCutHolds W c ↔ ∃ name : Fin k, SyncOn W {u, v, w} name := by
  have hTg : ∀ p ∈ ({u, v, w} : Finset Port18), p.1 = u.1 := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rfl
    · exact huv_g.symm
    · exact huw_g.symm
  constructor
  · intro hc
    obtain ⟨r, hr⟩ := hrne
    obtain ⟨b, hb⟩ := hbne
    exact syncOn_of_directCutHolds hW hc hTg (by rw [hview]) (hrsub hr) hr (hbsub hb) hb
  · rintro ⟨name, hsync⟩
    refine directCutHolds_of_edge_preserves (fun p => p ∈ c.red) ?_ (fun _ h => h) ?_
    · intro a b hab ha hb
      rw [hview] at ha hb
      rw [rulerDirectGraph_adj_iff] at hab
      exfalso
      rcases hab with ⟨_, _, c₁, hc₁, c₂, hc₂, hcc⟩ | ⟨hf, _⟩
      · rw [hsync a ha, mem_singleton] at hc₁
        rw [hsync b hb, mem_singleton] at hc₂
        exact hcc (hc₁.trans hc₂.symm)
      · exact hf.1 ((hTg a ha).trans (hTg b hb).symm)
    · intro b hb hr
      exact disjoint_left.1 hdisj hr hb

/-- A group display characterizes synchronization of that group. -/
lemma directCutHolds_displayCut_iff {k : ℕ} {W : (i : Fin 18) → Finset (Fin k)}
    (hW : ∀ i, (W i).Nonempty) (P : Fin 3) :
    directCutHolds W (displayCut P) ↔ ∃ c : Fin k, GroupSync W P c := by
  constructor
  · intro hc
    exact syncOn_of_directCutHolds hW hc (fun _ h => mem_groupPorts.1 h) (Subset.refl _)
      (r := (P, false, 0)) (b := (P, true, 0))
      (mem_groupPorts.2 rfl) (mem_chunkPorts.2 ⟨rfl, rfl⟩)
      (mem_groupPorts.2 rfl) (mem_chunkPorts.2 ⟨rfl, rfl⟩)
  · rintro ⟨name, hsync⟩
    refine directCutHolds_of_edge_preserves (fun p => p.2.1 = false) ?_
      (fun r hr => (mem_chunkPorts.1 hr).2) (fun b hb => by simp [(mem_chunkPorts.1 hb).2])
    intro a b hab ha hb
    rw [rulerDirectGraph_adj_iff] at hab
    exfalso
    rcases hab with ⟨_, _, c₁, hc₁, c₂, hc₂, hcc⟩ | ⟨hf, _⟩
    · rw [hsync a ha, mem_singleton] at hc₁
      rw [hsync b hb, mem_singleton] at hc₂
      exact hcc (hc₁.trans hc₂.symm)
    · exact hf.1 ((mem_groupPorts.1 ha).trans (mem_groupPorts.1 hb).symm)

/-- A two-board display characterizes synchronization in both groups. -/
lemma directCutHolds_twoGroupDisplayCut_iff {k : ℕ} {W : (i : Fin 18) → Finset (Fin k)}
    (hW : ∀ i, (W i).Nonempty) {P Q : Fin 3} (hPQ : P ≠ Q) :
    directCutHolds W (twoGroupDisplayCut P Q) ↔
      (∃ cP : Fin k, GroupSync W P cP) ∧ (∃ cQ : Fin k, GroupSync W Q cQ) := by
  constructor
  · intro hc
    refine ⟨?_, ?_⟩
    · exact syncOn_of_directCutHolds hW hc (fun _ h => mem_groupPorts.1 h) subset_union_left
        (r := (P, false, 0)) (b := (P, true, 0))
        (mem_groupPorts.2 rfl) (mem_union_left _ (mem_chunkPorts.2 ⟨rfl, rfl⟩))
        (mem_groupPorts.2 rfl) (mem_union_left _ (mem_chunkPorts.2 ⟨rfl, rfl⟩))
    · exact syncOn_of_directCutHolds hW hc (fun _ h => mem_groupPorts.1 h) subset_union_right
        (r := (Q, facingChunk P Q false, 0)) (b := (Q, facingChunk P Q true, 0))
        (mem_groupPorts.2 rfl) (mem_union_right _ (mem_chunkPorts.2 ⟨rfl, rfl⟩))
        (mem_groupPorts.2 rfl) (mem_union_right _ (mem_chunkPorts.2 ⟨rfl, rfl⟩))
  · rintro ⟨⟨cP, hP⟩, ⟨cQ, hQ⟩⟩
    refine directCutHolds_of_edge_preserves (fun p => p ∈ board P Q false) ?_ (fun _ h => h) ?_
    · intro a b hab ha hb
      simp only [twoGroupDisplayCut, mem_union, mem_groupPorts] at ha hb
      rw [rulerDirectGraph_adj_iff] at hab
      rcases hab with ⟨hgab, _, c₁, hc₁, c₂, hc₂, hcc⟩ | ⟨hf, _⟩
      · exfalso
        rcases ha with haP | haQ
        · have hbP : b.1 = P := hgab.symm.trans haP
          rw [hP a (mem_groupPorts.2 haP), mem_singleton] at hc₁
          rw [hP b (mem_groupPorts.2 hbP), mem_singleton] at hc₂
          exact hcc (hc₁.trans hc₂.symm)
        · have hbQ : b.1 = Q := hgab.symm.trans haQ
          rw [hQ a (mem_groupPorts.2 haQ), mem_singleton] at hc₁
          rw [hQ b (mem_groupPorts.2 hbQ), mem_singleton] at hc₂
          exact hcc (hc₁.trans hc₂.symm)
      · rcases ha with haP | haQ <;> rcases hb with hbP | hbQ
        · exact absurd (haP.trans hbP.symm) hf.1
        · simp only [board, mem_union, mem_chunkPorts, haP, hbQ, hPQ, hPQ.symm, false_and,
            or_false, false_or, true_and]
          have hfc : facingChunk P Q a.2.1 = b.2.1 := by simpa [haP, hbQ] using hf.2
          rw [← hfc]
          exact ⟨fun h => by rw [h], fun h => facingChunk_injective P Q h⟩
        · simp only [board, mem_union, mem_chunkPorts, haQ, hbP, hPQ, hPQ.symm, false_and,
            or_false, false_or, true_and]
          have hfc : facingChunk P Q b.2.1 = a.2.1 := by simpa [haQ, hbP] using hf.symm.2
          rw [← hfc]
          exact ⟨fun h => facingChunk_injective P Q h, fun h => by rw [h]⟩
        · exact absurd (haQ.trans hbQ.symm) hf.1
    · intro b hb hfalse
      simp only [twoGroupDisplayCut, board, mem_union, mem_chunkPorts] at hb hfalse
      rcases hb with ⟨hbP, hbt⟩ | ⟨hbQ, hbt⟩
      · rcases hfalse with ⟨_, hbf⟩ | ⟨hbQ, _⟩
        · exact Bool.false_ne_true (hbf.symm.trans hbt)
        · exact hPQ (hbP.symm.trans hbQ)
      · rcases hfalse with ⟨hbP, _⟩ | ⟨_, hbf⟩
        · exact hPQ (hbP.symm.trans hbQ)
        · have hne : facingChunk P Q true ≠ facingChunk P Q false := fun h =>
            Bool.false_ne_true.symm (facingChunk_injective P Q h)
          exact hne (hbt.symm.trans hbf)

private lemma not_directCutHolds_isolatedBoardCut {k : ℕ} {W : (i : Fin 18) → Finset (Fin k)}
    (hW : ∀ i, (W i).Nonempty) {P Q : Fin 3} (hPQ : P < Q) {ch : Bool} {v : Port18}
    (hv : v ∈ board P Q ch) :
    ¬directCutHolds W (isolatedBoardCut P Q ch v) := by
  intro hc
  have hnePQ : P ≠ Q := ne_of_lt hPQ
  have hexP : ∃ p ∈ chunkPorts P ch, p ≠ v := by
    have hcard : 1 < (chunkPorts P ch).card := by rw [card_chunkPorts]; decide
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hcard
    by_cases hav : a = v
    · exact ⟨b, hb, fun hbv => hab (hav.trans hbv.symm)⟩
    · exact ⟨a, ha, hav⟩
  have hexQ : ∃ q ∈ chunkPorts Q (facingChunk P Q ch), q ≠ v := by
    have hcard : 1 < (chunkPorts Q (facingChunk P Q ch)).card := by rw [card_chunkPorts]; decide
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hcard
    by_cases hav : a = v
    · exact ⟨b, hb, fun hbv => hab (hav.trans hbv.symm)⟩
    · exact ⟨a, ha, hav⟩
  obtain ⟨pB, hpB, hpBv⟩ := hexP
  obtain ⟨qB, hqB, hqBv⟩ := hexQ
  obtain ⟨cP, hP⟩ := syncOn_of_directCutHolds hW hc (fun _ h => mem_groupPorts.1 h)
    subset_union_left (r := (P, !ch, 0)) (b := pB)
    (mem_groupPorts.2 rfl)
    (mem_insert_of_mem (mem_union_left _ (mem_chunkPorts.2 ⟨rfl, rfl⟩)))
    (mem_groupPorts.2 (mem_chunkPorts.1 hpB).1)
    (mem_erase.2 ⟨hpBv, mem_union_left _ hpB⟩)
  obtain ⟨cQ, hQ⟩ := syncOn_of_directCutHolds hW hc (fun _ h => mem_groupPorts.1 h)
    subset_union_right (r := (Q, facingChunk P Q (!ch), 0)) (b := qB)
    (mem_groupPorts.2 rfl)
    (mem_insert_of_mem (mem_union_right _ (mem_chunkPorts.2 ⟨rfl, rfl⟩)))
    (mem_groupPorts.2 (mem_chunkPorts.1 hqB).1)
    (mem_erase.2 ⟨hqBv, mem_union_right _ hqB⟩)
  simp only [board, mem_union, mem_chunkPorts] at hv
  rcases hv with ⟨hvP, hvch⟩ | ⟨hvQ, hvch⟩
  · let w := matePort v Q (rankSignZ cP cQ)
    have hwQ : w.1 = Q := rfl
    have hwch : w.2.1 = facingChunk P Q ch := by simp [w, hvP, hvch]
    have hw_ne : w ≠ v := fun h => hnePQ (hvP.symm.trans (congrArg Prod.fst h).symm)
    have hw_blue : w ∈ (isolatedBoardCut P Q ch v).blue :=
      mem_erase.2 ⟨hw_ne, mem_union_right _ (mem_chunkPorts.2 ⟨hwQ, hwch⟩)⟩
    have hv_red : v ∈ (isolatedBoardCut P Q ch v).red := mem_insert_self _ _
    have hadj : (rulerDirectGraph W).Adj v w := by
      rw [rulerDirectGraph_adj_iff]
      refine .inr ⟨⟨hvP.symm ▸ hnePQ, by simp [w]⟩, cP, ?_, cQ, ?_, rfl⟩
      · rw [hP v (mem_groupPorts.2 hvP)]; exact mem_singleton_self _
      · rw [hQ w (mem_groupPorts.2 hwQ)]; exact mem_singleton_self _
    have hconn : siteConn (rulerDirectGraph W)
        (fun p => decide (p ∈ (isolatedBoardCut P Q ch v).view)) v w :=
      .rel _ _ ⟨hadj, by simp [isolatedBoardCut, hvP], by simp [isolatedBoardCut, hwQ]⟩
    exact hc v hv_red w hw_blue hconn
  · let w := matePort v P (rankSignZ cQ cP)
    have hwP : w.1 = P := rfl
    have hwch : w.2.1 = ch := by simp [w, hvQ, hvch]
    have hw_ne : w ≠ v := fun h => hnePQ (hwP.symm.trans ((congrArg Prod.fst h).trans hvQ))
    have hw_blue : w ∈ (isolatedBoardCut P Q ch v).blue :=
      mem_erase.2 ⟨hw_ne, mem_union_left _ (mem_chunkPorts.2 ⟨hwP, hwch⟩)⟩
    have hv_red : v ∈ (isolatedBoardCut P Q ch v).red := mem_insert_self _ _
    have hadj : (rulerDirectGraph W).Adj v w := by
      rw [rulerDirectGraph_adj_iff]
      refine .inr ⟨⟨hvQ.symm ▸ hnePQ.symm, by simp [w]⟩, cQ, ?_, cP, ?_, rfl⟩
      · rw [hQ v (mem_groupPorts.2 hvQ)]; exact mem_singleton_self _
      · rw [hP w (mem_groupPorts.2 hwP)]; exact mem_singleton_self _
    have hconn : siteConn (rulerDirectGraph W)
        (fun p => decide (p ∈ (isolatedBoardCut P Q ch v).view)) v w :=
      .rel _ _ ⟨hadj, by simp [isolatedBoardCut, hvQ], by simp [isolatedBoardCut, hwP]⟩
    exact hc v hv_red w hw_blue hconn

/-- Tree-edge cuts detect the sign of two synchronized names. -/
lemma directCutHolds_treeEdgeCut_iff {k : ℕ} {W : (i : Fin 18) → Finset (Fin k)}
    (hW : ∀ i, (W i).Nonempty) {P Q : Fin 3} (hPQ : P < Q) {e : Port18 × Port18}
    (he : e ∈ spanningTreeEdges P) (r : ZMod 3) :
    directCutHolds W (treeEdgeCut P Q e r) ↔
      ∃ cP cQ : Fin k, GroupSync W P cP ∧ GroupSync W Q cQ ∧ rankSignZ cP cQ = r := by
  have hnePQ : P ≠ Q := ne_of_lt hPQ
  obtain ⟨he1P, he1c, he2P, he2c⟩ := mem_spanningTreeEdges_spec he
  set cut := treeEdgeCut P Q e r
  constructor
  · intro hc
    have hblueP : ∃ b ∈ groupPorts P, b ∉ cut.red := by
      have hlt : ({e.1, e.2, matePort e.1 Q r, matePort e.2 Q r} : Finset Port18).card <
          (groupPorts P).card := by
        rw [card_groupPorts]
        exact lt_of_le_of_lt (card_insert_le _ _)
          (lt_of_le_of_lt (Nat.add_le_add_right (card_insert_le _ _) 1)
            (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) 1) 1)
              (by simp)))
      obtain ⟨b, hbP, hbR⟩ := exists_mem_notMem_of_card_lt_card hlt
      exact ⟨b, hbP, hbR⟩
    have hblueQ : ∃ b ∈ groupPorts Q, b ∉ cut.red := by
      have hlt : ({e.1, e.2, matePort e.1 Q r, matePort e.2 Q r} : Finset Port18).card <
          (groupPorts Q).card := by
        rw [card_groupPorts]
        exact lt_of_le_of_lt (card_insert_le _ _)
          (lt_of_le_of_lt (Nat.add_le_add_right (card_insert_le _ _) 1)
            (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) 1) 1)
              (by simp)))
      obtain ⟨b, hbQ, hbR⟩ := exists_mem_notMem_of_card_lt_card hlt
      exact ⟨b, hbQ, hbR⟩
    obtain ⟨bP, hbP, hbPR⟩ := hblueP
    obtain ⟨bQ, hbQ, hbQR⟩ := hblueQ
    obtain ⟨cP, hP⟩ := syncOn_of_directCutHolds hW hc (fun _ h => mem_groupPorts.1 h)
      subset_union_left (r := e.1) (b := bP)
      (mem_groupPorts.2 he1P) (by simp [cut, treeEdgeCut, RulerCut.ofRed])
      hbP (mem_sdiff.2 ⟨mem_union_left _ hbP, hbPR⟩)
    obtain ⟨cQ, hQ⟩ := syncOn_of_directCutHolds hW hc (fun _ h => mem_groupPorts.1 h)
      subset_union_right (r := matePort e.1 Q r) (b := bQ)
      (mem_groupPorts.2 rfl) (by simp [cut, treeEdgeCut, RulerCut.ofRed])
      hbQ (mem_sdiff.2 ⟨mem_union_right _ hbQ, hbQR⟩)
    refine ⟨cP, cQ, hP, hQ, ?_⟩
    set r' := rankSignZ cP cQ
    set q := matePort e.1 Q r'
    have hq_red : q ∈ cut.red := by
      by_contra hq_not
      have hq_blue : q ∈ cut.blue :=
        mem_sdiff.2 ⟨mem_union_right _ (mem_groupPorts.2 rfl), hq_not⟩
      have hadj : (rulerDirectGraph W).Adj e.1 q := by
        rw [rulerDirectGraph_adj_iff]
        refine .inr ⟨⟨he1P.symm ▸ hnePQ, by simp [q]⟩, cP, ?_, cQ, ?_, rfl⟩
        · rw [hP e.1 (mem_groupPorts.2 he1P)]; exact mem_singleton_self _
        · rw [hQ q (mem_groupPorts.2 rfl)]; exact mem_singleton_self _
      have hconn : siteConn (rulerDirectGraph W) (fun p => decide (p ∈ cut.view)) e.1 q :=
        .rel _ _ ⟨hadj, by simp [cut, treeEdgeCut, RulerCut.ofRed, he1P],
          by simp [cut, treeEdgeCut, RulerCut.ofRed, q]⟩
      exact hc e.1 (by simp [cut, treeEdgeCut, RulerCut.ofRed]) q hq_blue hconn
    simp only [cut, treeEdgeCut, RulerCut.ofRed, mem_insert, mem_singleton] at hq_red
    rcases hq_red with h | h | h | h
    · exact absurd ((congrArg Prod.fst h).trans he1P) hnePQ.symm
    · exact absurd ((congrArg Prod.fst h).trans he2P) hnePQ.symm
    · exact matePort_injective e.1 Q h
    · have hch := congrArg (fun p : Port18 => p.2.1) h
      simp only [q, matePort_chunk, he1P, he1c, he2P, he2c] at hch
      exact absurd (facingChunk_injective P Q hch) Bool.false_ne_true
  · rintro ⟨cP, cQ, hP, hQ, hr⟩
    refine directCutHolds_of_edge_preserves (fun p => p ∈ cut.red) ?_ (fun _ h => h)
      (fun b hb => (mem_sdiff.1 hb).2)
    intro a b hab ha hb
    simp only [cut, treeEdgeCut, RulerCut.ofRed, mem_union, mem_groupPorts] at ha hb
    rw [rulerDirectGraph_adj_iff] at hab
    have hmatch : ∀ p : Port18, p.1 = P → (p ∈ cut.red ↔ matePort p Q r ∈ cut.red) := by
      intro p hp
      simp only [cut, treeEdgeCut, RulerCut.ofRed, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | h | h)
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr rfl))
        · exact absurd (hp.symm.trans (congrArg Prod.fst h)) hnePQ
        · exact absurd (hp.symm.trans (congrArg Prod.fst h)) hnePQ
      · rintro (h | h | h | h)
        · exact absurd ((congrArg Prod.fst h).trans he1P) hnePQ.symm
        · exact absurd ((congrArg Prod.fst h).trans he2P) hnePQ.symm
        · exact .inl (matePort_inj_on_group hp he1P h)
        · exact .inr (.inl (matePort_inj_on_group hp he2P h))
    rcases hab with ⟨hgab, _, c₁, hc₁, c₂, hc₂, hcc⟩ | ⟨hf, c₁, hc₁, c₂, hc₂, hm⟩
    · exfalso
      rcases ha with haP | haQ
      · have hbP : b.1 = P := hgab.symm.trans haP
        rw [hP a (mem_groupPorts.2 haP), mem_singleton] at hc₁
        rw [hP b (mem_groupPorts.2 hbP), mem_singleton] at hc₂
        exact hcc (hc₁.trans hc₂.symm)
      · have hbQ : b.1 = Q := hgab.symm.trans haQ
        rw [hQ a (mem_groupPorts.2 haQ), mem_singleton] at hc₁
        rw [hQ b (mem_groupPorts.2 hbQ), mem_singleton] at hc₂
        exact hcc (hc₁.trans hc₂.symm)
    · rcases ha with haP | haQ <;> rcases hb with hbP | hbQ
      · exact absurd (haP.trans hbP.symm) hf.1
      · rw [hP a (mem_groupPorts.2 haP), mem_singleton] at hc₁
        rw [hQ b (mem_groupPorts.2 hbQ), mem_singleton] at hc₂
        subst hc₁ hc₂
        rw [hbQ, hr] at hm
        rw [hm]
        exact hmatch a haP
      · rw [hQ a (mem_groupPorts.2 haQ), mem_singleton] at hc₁
        rw [hP b (mem_groupPorts.2 hbP), mem_singleton] at hc₂
        have hm' : a = matePort b Q r := by
          rw [hc₁, hc₂, hbP, rankSignZ_comm cP cQ, hr] at hm
          have h' : matePort (matePort a P (-r)) Q (-(-r)) = a := by
            rw [← haQ]; exact matePort_matePort a P (-r)
          rw [neg_neg, ← hm] at h'
          exact h'.symm
        rw [hm']
        exact (hmatch b hbP).symm
      · exact absurd (haQ.trans hbQ.symm) hf.1

/-- **Exact deterministic cut tests.**
In `rulerContactExp`, forbidden external pair separations equal `1`, internal triple cuts all agree
with `tripleCut1`, isolated board cuts equal `0`, and tree-edge shift cuts sum to
`twoGroupDisplayCut`. -/
theorem ruler_exact_cuts (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (hg : x₀.1 = y₀.1) (thresh : L → Fin (k + 1))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
    (∀ e ∈ nonfacingPairs, cutProb ce (forbiddenPairCut e) = 1) ∧
    (∀ tr ∈ groupTriples,
      cutProb ce (tripleCut2 tr.1 tr.2.1 tr.2.2) = cutProb ce (tripleCut1 tr.1 tr.2.1 tr.2.2) ∧
      cutProb ce (tripleCut3 tr.1 tr.2.1 tr.2.2) = cutProb ce (tripleCut1 tr.1 tr.2.1 tr.2.2) ∧
      cutProb ce (tripleSepCut tr.1 tr.2.1 tr.2.2) = cutProb ce (tripleCut1 tr.1 tr.2.1 tr.2.2)) ∧
    (∀ P Q : Fin 3, P < Q → ∀ c : Bool, ∀ v ∈ board P Q c,
      cutProb ce (isolatedBoardCut P Q c v) = 0) ∧
    (∀ P Q : Fin 3, P < Q → ∀ e ∈ spanningTreeEdges P,
      ∑ r : ZMod 3, cutProb ce (treeEdgeCut P Q e r) = cutProb ce (twoGroupDisplayCut P Q)) := by
  classical
  dsimp only
  let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    rw [ruler_cutProb_eq_sum k hk hxy hg thresh ht0 ht1]
    have h1 : ∀ W : Fin 18 → Finset (Fin k),
        (if directCutHolds W (forbiddenPairCut e) then (1 : ℝ) else 0) = 1 := fun W =>
      ite_eq_left_iff.2 fun hn => absurd (directCutHolds_forbiddenPairCut W he) hn
    simp_rw [h1, mul_one]
    exact ruler_sum_prod_activeWordProb_nonempty k hk x₀ y₀ thresh ht0 ht1
  · intro ⟨u, v, w⟩ htr
    simp only [groupTriples, mem_filter, mem_univ, true_and] at htr
    obtain ⟨huv_g, huw_g, huv_lt, hvw_lt⟩ := htr
    have huv : u ≠ v := fun h => ne_of_lt huv_lt (congrArg port18Equiv h)
    have hvw : v ≠ w := fun h => ne_of_lt hvw_lt (congrArg port18Equiv h)
    have huw : u ≠ w := fun h => ne_of_lt (huv_lt.trans hvw_lt) (congrArg port18Equiv h)
    have hsame : ∀ c : RulerCut, c.view = {u, v, w} → Disjoint c.red c.blue →
        c.red ⊆ {u, v, w} → c.blue ⊆ {u, v, w} → c.red.Nonempty → c.blue.Nonempty →
        cutProb ce c = cutProb ce (tripleCut1 u v w) := by
      intro c hv hd hrs hbs hrn hbn
      rw [ruler_cutProb_eq_sum k hk hxy hg thresh ht0 ht1 c,
        ruler_cutProb_eq_sum k hk hxy hg thresh ht0 ht1 (tripleCut1 u v w)]
      refine sum_congr rfl fun W hW => ?_
      have hall : ∀ i, (W i).Nonempty := (mem_filter.1 hW).2
      have hiff1 := directCutHolds_triple_iff hall huv_g huw_g huv huw hvw hv hd hrs hbs hrn hbn
      have hiff0 := directCutHolds_triple_iff hall huv_g huw_g huv huw hvw (c := tripleCut1 u v w)
        rfl (by simp [tripleCut1, huv, huw]) (by simp [tripleCut1]) (by simp [tripleCut1])
        (singleton_nonempty u) (insert_nonempty v {w})
      congr 1
      have hiff := hiff1.trans hiff0.symm
      by_cases h : directCutHolds W (tripleCut1 u v w)
      · rw [ite_eq_left_iff.2 (fun hn => absurd (hiff.2 h) hn),
          ite_eq_left_iff.2 (fun hn => absurd h hn)]
      · rw [ite_eq_right_iff.2 (fun hp => absurd (hiff.1 hp) h),
          ite_eq_right_iff.2 (fun hp => absurd hp h)]
    refine ⟨?_, ?_, ?_⟩
    · exact hsame (tripleCut2 u v w) rfl (by simp [tripleCut2, huv.symm, hvw])
        (by simp [tripleCut2]) (by simp [tripleCut2]) (singleton_nonempty v) (insert_nonempty u {w})
    · exact hsame (tripleCut3 u v w) rfl (by simp [tripleCut3, huw.symm, hvw.symm])
        (by simp [tripleCut3]) (by simp [tripleCut3]) (singleton_nonempty w) (insert_nonempty u {v})
    · exact hsame (tripleSepCut u v w) rfl (by simp [tripleSepCut, huv])
        (by simp [tripleSepCut]) (by simp [tripleSepCut])
        (singleton_nonempty u) (singleton_nonempty v)
  · intro P Q hPQ ch v hv
    rw [ruler_cutProb_eq_sum k hk hxy hg thresh ht0 ht1]
    refine sum_eq_zero fun W hW => ?_
    have hall : ∀ i, (W i).Nonempty := (mem_filter.1 hW).2
    have hnot := not_directCutHolds_isolatedBoardCut hall hPQ hv
    rw [ite_eq_right_iff.2 (fun h => absurd h hnot), mul_zero]
  · intro P Q hPQ e he
    simp_rw [ruler_cutProb_eq_sum k hk hxy hg thresh ht0 ht1]
    rw [sum_comm]
    refine sum_congr rfl fun W hW => ?_
    have hall : ∀ i, (W i).Nonempty := (mem_filter.1 hW).2
    rw [← mul_sum]
    congr 1
    by_cases hdisp : directCutHolds W (twoGroupDisplayCut P Q)
    · rw [ite_eq_left_iff.2 (fun hn => absurd hdisp hn)]
      obtain ⟨⟨cP, hP⟩, ⟨cQ, hQ⟩⟩ :=
        (directCutHolds_twoGroupDisplayCut_iff hall (ne_of_lt hPQ)).1 hdisp
      rw [sum_eq_single (rankSignZ cP cQ)]
      · exact ite_eq_left_iff.2 fun hn => absurd
          ((directCutHolds_treeEdgeCut_iff hall hPQ he _).2 ⟨cP, cQ, hP, hQ, rfl⟩) hn
      · intro r _ hrne
        refine ite_eq_right_iff.2 fun htr => absurd ?_ hrne
        obtain ⟨cP', cQ', hP', hQ', hr'⟩ :=
          (directCutHolds_treeEdgeCut_iff hall hPQ he r).1 htr
        rw [← hr', hP'.unique hP, hQ'.unique hQ]
      · intro h; exact absurd (mem_univ _) h
    · rw [ite_eq_right_iff.2 (fun hp => absurd hp hdisp)]
      refine sum_eq_zero fun r _ => ite_eq_right_iff.2 fun htr => absurd ?_ hdisp
      obtain ⟨cP, cQ, hP, hQ, _⟩ := (directCutHolds_treeEdgeCut_iff hall hPQ he r).1 htr
      exact (directCutHolds_twoGroupDisplayCut_iff hall (ne_of_lt hPQ)).2 ⟨⟨cP, hP⟩, ⟨cQ, hQ⟩⟩

end Percolation.SiteRuler
