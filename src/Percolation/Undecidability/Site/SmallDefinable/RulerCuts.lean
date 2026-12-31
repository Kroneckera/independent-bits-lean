/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.SmallDefinable.PairSupport
public import Percolation.Undecidability.Ruler.Tests
public import Percolation.Undecidability.Site.Laws

/-!
# Reading contact cuts from partitions

See `GUIDE.md` §10. A valid cut on an active view corresponds to an event of the partition
together with its exact guard pattern. A deterministic environment gives a site network, which
can be extended by isolated terminals.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open Percolation.SiteRuler
open scoped Percolation.Partitions

namespace Percolation.SmallDefinable

/-! ### Pair-support cut events and exact relation to `cutProb` -/

/-- Valid ruler cut: `red` and `blue` are disjoint subsets of `view`. -/
def isValidCut (c : RulerCut) : Prop :=
  c.red ⊆ c.view ∧ c.blue ⊆ c.view ∧ Disjoint c.red c.blue

/-- The partition event on `Fin 18 × Bool` corresponding to a ruler cut `c`: exact active guard
pattern `c.viewFin` and no red port linked to any blue port. -/
def rulerCutEvent (c : RulerCut) : Set (Setoid (Fin 18 × Bool)) :=
  {π | π ∈ exactGuardEvent c.viewFin ∧
    ∀ r ∈ c.red, ∀ b ∈ c.blue, ¬π (port18Equiv r, false) (port18Equiv b, false)}

/-- The partition read from an observation has the same guard pattern. -/
theorem partOfPortObs_mem_exactGuardEvent {m : ℕ} (y : PortObs m Empty) (S : Finset (Fin m)) :
    partOfPortObs y ∈ exactGuardEvent S ↔ y.1 = (fun i => decide (i ∈ S)) := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  change (((i, false) = (i, true) ∨ (y.1 i = true ∧ y.1 i = true ∧
    y.2 (.inr i) (.inr i))) ↔ i ∈ S) ↔ _
  by_cases hi : i ∈ S <;> cases y.1 i <;> simp [hi]

/-- For any valid `RulerCut` `c` and any `ContactExperiment 18 Empty t`, the probability of
`rulerCutEvent c` under `pairLaw ce` equals `patternProb t c.viewFin * cutProb ce c`. -/
theorem lawProb_pairLaw_rulerCutEvent {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 Empty t) (ht : ∀ i, 0 < t i)
    {c : RulerCut} (hc : isValidCut c) :
    lawProb (pairLaw ce) (rulerCutEvent c) = patternProb t c.viewFin * cutProb ce c := by
  classical
  rw [lawProb_pairLaw]
  have hobs : ∀ (z : ce.Env) (σ : ce.SiteIdx z → Bool),
      (if partOfPortObs (ce.obs z σ) ∈ rulerCutEvent c then (1 : ℝ) else 0) =
      (if (ce.obs z σ).1 = (fun i => decide (i ∈ c.viewFin)) then
        (if c.holds (ce.obs z σ) then (1 : ℝ) else 0) else 0) := fun z σ => by
    have hpat := partOfPortObs_mem_exactGuardEvent (ce.obs z σ) c.viewFin
    by_cases hp : (ce.obs z σ).1 = (fun i => decide (i ∈ c.viewFin))
    · rw [ite_eq_left hp]
      have hcut : (∀ r ∈ c.red, ∀ b ∈ c.blue,
          ¬partOfPortObs (ce.obs z σ) (port18Equiv r, false) (port18Equiv b, false)) ↔
          c.holds (ce.obs z σ) := by
        refine forall₂_congr fun r hr => forall₂_congr fun b hb => ?_
        have hrb : r ≠ b := fun hEq => Finset.disjoint_left.1 hc.2.2 hr (hEq ▸ hb)
        have hne : (port18Equiv r, false) ≠ (port18Equiv b, false) := fun h =>
          hrb (port18Equiv.injective (congrArg Prod.fst h))
        have hr_on : (ce.obs z σ).1 (port18Equiv r) = true := by
          rw [hp]; simp [RulerCut.viewFin, hc.1 hr]
        have hb_on : (ce.obs z σ).1 (port18Equiv b) = true := by
          rw [hp]; simp [RulerCut.viewFin, hc.2.1 hb]
        change ¬((port18Equiv r, false) = (port18Equiv b, false) ∨
          ((ce.obs z σ).1 (port18Equiv r) = true ∧ (ce.obs z σ).1 (port18Equiv b) = true ∧
            (ce.obs z σ).2 (.inr (port18Equiv r)) (.inr (port18Equiv b)))) ↔ _
        simp [hne, hr_on, hb_on]
      by_cases hch : c.holds (ce.obs z σ)
      · rw [ite_eq_left hch, ite_eq_left ⟨hpat.2 hp, hcut.2 hch⟩]
      · rw [ite_eq_right hch, ite_eq_right (fun h => hch (hcut.1 h.2))]
    · rw [ite_eq_right hp, ite_eq_right (fun h => hp (hpat.1 h.1))]
  have hcond : ∀ z : ce.Env,
      ce.condExp (fun y => if partOfPortObs y ∈ rulerCutEvent c then (1 : ℝ) else 0) z =
        patternProb t c.viewFin * condCutProb ce c z := fun z => by
    have h1 := ce.condExp_pattern_eq ht c.viewFin (fun y => if c.holds y then (1 : ℝ) else 0) z
    unfold condCutProb
    rw [← h1]
    exact bernExp_congr _ fun σ => hobs z σ
  unfold ContactExperiment.exp cutProb
  rw [show ce.condExp (fun y => if partOfPortObs y ∈ rulerCutEvent c then (1 : ℝ) else 0) =
      fun z => patternProb t c.viewFin * condCutProb ce c z from funext hcond]
  exact ce.envExp_const_mul _ _

/-- Colouring the complement of a red subset blue yields a valid cut. -/
lemma isValidCut_ofRed (view red : Finset Port18) (hsub : red ⊆ view) :
    isValidCut (RulerCut.ofRed view red) :=
  ⟨hsub, sdiff_subset, disjoint_sdiff⟩

/-- The forbidden pair has distinct endpoints, so the two colours do not overlap. -/
lemma forbiddenPairCut_isValid {e : Port18 × Port18} (he : e ∈ nonfacingPairs) :
    isValidCut (forbiddenPairCut e) := by
  have hne : e.1 ≠ e.2 := fun h => by
    have hlt := (mem_filter.1 he).2.1
    rw [h] at hlt; exact lt_irrefl _ hlt
  refine ⟨by intro x hx; simp_all [forbiddenPairCut],
    by intro x hx; simp_all [forbiddenPairCut],
    Finset.disjoint_singleton.2 hne⟩

/-- All three isolations and the separation test are valid for distinct ports. -/
lemma tripleCut_isValid {u v w : Port18} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    isValidCut (tripleCut1 u v w) ∧ isValidCut (tripleCut2 u v w) ∧
    isValidCut (tripleCut3 u v w) ∧ isValidCut (tripleSepCut u v w) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals first
    | (refine Finset.disjoint_left.2 fun x h1 h2 => ?_;
        simp_all [tripleCut1, tripleCut2, tripleCut3, tripleSepCut, huv.symm, huw.symm,
          hvw.symm])
    | (intro x hx; simp_all [tripleCut1, tripleCut2, tripleCut3, tripleSepCut])
  all_goals tauto

/-- The two chunks of a group are disjoint. -/
lemma displayCut_isValid (P : Fin 3) : isValidCut (displayCut P) :=
  ⟨fun x hx => by simp_all [displayCut], fun x hx => by simp_all [displayCut],
    Finset.disjoint_left.2 fun x h1 h2 => by simp_all [displayCut]⟩

/-- The board colours form a valid two-group cut. -/
lemma twoGroupDisplayCut_isValid (P Q : Fin 3) : isValidCut (twoGroupDisplayCut P Q) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, Finset.disjoint_left.2 fun x h1 h2 => ?_⟩
  · simp only [twoGroupDisplayCut, board, mem_union, mem_chunkPorts, mem_groupPorts] at hx ⊢
    rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  · simp only [twoGroupDisplayCut, board, mem_union, mem_chunkPorts, mem_groupPorts] at hx ⊢
    rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  · simp only [twoGroupDisplayCut, board, mem_union, mem_chunkPorts] at h1 h2
    rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · rw [h1b] at h2b; exact Bool.false_ne_true h2b
    · have hPQ : P = Q := h1a.symm.trans h2a; subst hPQ
      rw [h1b] at h2b; fin_cases P <;> simp [facingChunk] at h2b
    · have hPQ : Q = P := h1a.symm.trans h2a; subst hPQ
      rw [h2b] at h1b; fin_cases Q <;> simp [facingChunk] at h1b
    · have h := facingChunk_injective P Q (h1b.symm.trans h2b); exact Bool.false_ne_true h

/-- The isolated vertex and the other board avoid the blue subset. -/
lemma isolatedBoardCut_isValid {P Q : Fin 3} (hPQ : P < Q) (c : Bool) {v : Port18}
    (hv : v ∈ board P Q c) : isValidCut (isolatedBoardCut P Q c v) := by
  have hdisj : Disjoint (board P Q (!c)) (board P Q c) := by
    refine Finset.disjoint_left.2 fun x h1 h2 => ?_
    simp only [board, mem_union, mem_chunkPorts] at h1 h2
    rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · rw [h1b] at h2b; cases c <;> simp at h2b
    · exact hPQ.ne (h1a.symm.trans h2a)
    · exact hPQ.ne' (h1a.symm.trans h2a)
    · have h := facingChunk_injective P Q (h1b.symm.trans h2b); cases c <;> simp at h
  have hsub : ∀ b : Bool, board P Q b ⊆ groupPorts P ∪ groupPorts Q := fun b x hx => by
    simp only [board, mem_union, mem_chunkPorts, mem_groupPorts] at hx ⊢
    rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  refine ⟨insert_subset (hsub c hv) (hsub (!c)), (erase_subset _ _).trans (hsub c), ?_⟩
  refine Finset.disjoint_left.2 fun x h1 h2 => ?_
  rcases mem_insert.1 h1 with rfl | h1'
  · exact (mem_erase.1 h2).1 rfl
  · exact Finset.disjoint_left.1 hdisj h1' (mem_of_mem_erase h2)

/-- The endpoints of a tree edge and their mates lie in the two-group view. -/
lemma treeEdgeCut_isValid {P Q : Fin 3} {e : Port18 × Port18}
    (he : e ∈ spanningTreeEdges P) (r : ZMod 3) : isValidCut (treeEdgeCut P Q e r) := by
  have hsp := mem_spanningTreeEdges_spec he
  refine isValidCut_ofRed _ _ fun x hx => ?_
  simp only [mem_insert, mem_singleton] at hx
  simp only [mem_union, mem_groupPorts]
  rcases hx with rfl | rfl | rfl | rfl
  · exact .inl hsp.1
  · exact .inl hsp.2.2.1
  · exact .inr rfl
  · exact .inr rfl

/-- A single-opponent test colours only active ports. -/
lemma oneOppCut_isValid (x : Port18) (P : Fin 3) (S : Finset (ZMod 3)) :
    isValidCut (oneOppCut x P S) :=
  isValidCut_ofRed _ _ fun y hy => by
    obtain ⟨u, _, rfl⟩ := mem_image.1 hy
    exact mem_insert_of_mem (mem_groupPorts.2 rfl)

/-- The translated reports in a two-opponent test lie in the active groups. -/
lemma twoOppCut_isValid (x : Port18) (r : ZMod 3) (S T : Finset (ZMod 3)) :
    isValidCut (twoOppCut x r S T) :=
  isValidCut_ofRed _ _ fun y hy => by
    simp only [mem_union, mem_image] at hy
    rcases hy with (((⟨u, _, rfl⟩ | ⟨u, _, rfl⟩) | ⟨u, _, rfl⟩) | ⟨u, _, rfl⟩) <;>
      exact mem_insert_of_mem (mem_union.2 (by simp [mem_groupPorts]))

/-! ### Realizing a deterministic-environment `ContactExperiment` in `siteLaws` -/

/-- Site graph on `(Fin m × Bool) ⊕ ce.SiteIdx z0` realizing `pairLaw ce` for a
deterministic-environment `ContactExperiment m Empty t`. -/
def unitCESiteGraph {m : ℕ} {t : Fin m → ℝ} (ce : ContactExperiment m Empty t) (z0 : ce.Env) :
    SimpleGraph ((Fin m × Bool) ⊕ ce.SiteIdx z0) :=
  SimpleGraph.fromRel fun u v => match u, v with
    | .inl (i, _), .inr s => s.1 = i
    | .inr s₁, .inr s₂ => (ce.graph z0).Adj (.inr s₁) (.inr s₂)
    | _, _ => False

/-- Any deterministic-environment `ContactExperiment m Empty t` (`∀ z, z = z0`) has
`pairLaw ce ∈ siteLaws (Fin m × Bool)`. -/
theorem pairLaw_mem_siteLaws_of_unit {m : ℕ} {t : Fin m → ℝ}
    (ce : ContactExperiment m Empty t) (z0 : ce.Env) (hz0 : ∀ z : ce.Env, z = z0) :
    pairLaw ce ∈ siteLaws (Fin m × Bool) := by
  classical
  let G := unitCESiteGraph ce z0
  have huniv : (univ : Finset ce.Env) = {z0} := by
    ext z; simp only [mem_univ, mem_singleton, true_iff]; exact hz0 z
  have hw1 : ce.envW z0 = 1 := by
    have hsum := ce.sum_envW
    rw [huniv, sum_singleton] at hsum; exact hsum
  have hconn : ∀ (σ : ce.SiteIdx z0 → Bool),
      (siteConn G (Sum.elim (fun _ => true) σ)).comap Sum.inl = partOfPortObs (ce.obs z0 σ) := by
    intro σ
    ext ⟨i, bi⟩ ⟨j, bj⟩
    change siteConn G (Sum.elim (fun _ => true) σ) (.inl (i, bi)) (.inl (j, bj)) ↔
      (i, bi) = (j, bj) ∨ ((ce.obs z0 σ).1 i = true ∧ (ce.obs z0 σ).1 j = true ∧
        (ce.obs z0 σ).2 (.inr i) (.inr j))
    let proj : (Fin m × Bool) ⊕ ce.SiteIdx z0 → (Empty ⊕ Fin m) ⊕ ce.SiteIdx z0 :=
      Sum.elim (fun p => .inl (.inr p.1)) Sum.inr
    constructor
    · intro h
      by_cases hEq : (i, bi) = (j, bj)
      · exact .inl hEq
      · right
        have hstep_from : ∀ (p : Fin m × Bool) (v : (Fin m × Bool) ⊕ ce.SiteIdx z0),
            v ≠ .inl p → siteConn G (Sum.elim (fun _ => true) σ) (.inl p) v →
            (ce.obs z0 σ).1 p.1 = true := fun p v hne hpath => by
          have hker : siteConn G (Sum.elim (fun _ => true) σ) ≤
              Setoid.ker (fun w : (Fin m × Bool) ⊕ ce.SiteIdx z0 =>
                decide ((ce.obs z0 σ).1 p.1 = true ∨ w = .inl p)) := by
            refine Setoid.eqvGen_le fun a b ⟨hadj, ha, hb⟩ => ?_
            change decide _ = decide _
            rcases (SimpleGraph.fromRel_adj ..).1 hadj with ⟨_, hrel | hrel⟩
            · rcases a with ⟨ia, ba⟩ | sa <;> rcases b with ⟨ib, bb⟩ | sb
              · exact hrel.elim
              · dsimp only [G, unitCESiteGraph] at hrel
                by_cases hp1 : ia = p.1
                · have hon : (ce.obs z0 σ).1 p.1 = true := by
                    unfold ContactExperiment.obs; simp only [decide_eq_true_eq]
                    cases sb with
                    | mk si ss => dsimp at hrel; subst hrel; subst hp1; exact ⟨ss, hb⟩
                  simp [hon]
                · have hna : (Sum.inl (ia, ba) : (Fin m × Bool) ⊕ ce.SiteIdx z0) ≠ .inl p :=
                    fun h => hp1 (congrArg Prod.fst (Sum.inl.inj h))
                  simp [hna]
              · exact hrel.elim
              · simp
            · rcases b with ⟨ib, bb⟩ | sb <;> rcases a with ⟨ia, ba⟩ | sa
              · exact hrel.elim
              · dsimp only [G, unitCESiteGraph] at hrel
                by_cases hp1 : ib = p.1
                · have hon : (ce.obs z0 σ).1 p.1 = true := by
                    unfold ContactExperiment.obs; simp only [decide_eq_true_eq]
                    cases sa with
                    | mk si ss => dsimp at hrel; subst hrel; subst hp1; exact ⟨ss, ha⟩
                  simp [hon]
                · have hnb : (Sum.inl (ib, bb) : (Fin m × Bool) ⊕ ce.SiteIdx z0) ≠ .inl p :=
                    fun h => hp1 (congrArg Prod.fst (Sum.inl.inj h))
                  simp [hnb]
              · exact hrel.elim
              · simp
          have h1 : decide ((ce.obs z0 σ).1 p.1 = true ∨ Sum.inl p = Sum.inl p) =
              decide ((ce.obs z0 σ).1 p.1 = true ∨ v = Sum.inl p) := hker hpath
          simp only [or_true, decide_true, true_eq_decide_iff, hne, or_false] at h1
          exact h1
        have hi := hstep_from (i, bi) (.inl (j, bj)) (fun h' => hEq (Sum.inl.inj h').symm) h
        have hj := hstep_from (j, bj) (.inl (i, bi)) (fun h' => hEq (Sum.inl.inj h'))
          ((siteConn G _).symm' h)
        have hmap : siteConn G (Sum.elim (fun _ => true) σ) ≤
            (siteConn (ce.fullGraph z0) (Sum.elim (fun _ => true) σ)).comap proj := by
          refine Setoid.eqvGen_le fun a b ⟨hadj, ha, hb⟩ => ?_
          change siteConn (ce.fullGraph z0) (Sum.elim (fun _ => true) σ) (proj a) (proj b)
          rcases (SimpleGraph.fromRel_adj ..).1 hadj with ⟨hne, hrel | hrel⟩
          · rcases a with ⟨ia, ba⟩ | sa <;> rcases b with ⟨ib, bb⟩ | sb
            · exact hrel.elim
            · exact .rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2 ⟨by simp [proj], .inl hrel⟩, rfl, hb⟩
            · exact hrel.elim
            · exact .rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2
                ⟨fun h' => hne (congrArg Sum.inr (Sum.inr.inj h')), .inl hrel⟩, ha, hb⟩
          · rcases b with ⟨ib, bb⟩ | sb <;> rcases a with ⟨ia, ba⟩ | sa
            · exact hrel.elim
            · exact .rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2 ⟨by simp [proj], .inr hrel⟩, ha, rfl⟩
            · exact hrel.elim
            · exact .rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2
                ⟨fun h' => hne (congrArg Sum.inr (Sum.inr.inj h')), .inr hrel⟩, ha, hb⟩
        exact ⟨hi, hj, hmap h⟩
    · rintro (hEq | ⟨hi, hj, hrel⟩)
      · rw [hEq]
      · let lift : (Empty ⊕ Fin m) ⊕ ce.SiteIdx z0 → (Fin m × Bool) ⊕ ce.SiteIdx z0 :=
          Sum.elim (Sum.elim Empty.elim fun k => .inl (k, false)) Sum.inr
        have hlift : siteConn (ce.fullGraph z0) (Sum.elim (fun _ => true) σ) ≤
            (siteConn G (Sum.elim (fun _ => true) σ)).comap lift := by
          refine Setoid.eqvGen_le fun a b ⟨hadj, ha, hb⟩ => ?_
          change siteConn G (Sum.elim (fun _ => true) σ) (lift a) (lift b)
          rcases (SimpleGraph.fromRel_adj ..).1 hadj with ⟨hne, hrel' | hrel'⟩
          · rcases a with (e | ia) | sa <;> rcases b with (e' | ib) | sb
            · exact Empty.elim e
            · exact Empty.elim e
            · exact Empty.elim e
            · exact Empty.elim e'
            · exact hrel'.elim
            · exact .rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2
                ⟨by simp [lift], .inl hrel'⟩, rfl, hb⟩
            · exact Empty.elim e'
            · exact hrel'.elim
            · exact .rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2
                ⟨fun h' => hne (congrArg Sum.inr (Sum.inr.inj h')), .inl hrel'⟩, ha, hb⟩
          · rcases b with (e | ib) | sb <;> rcases a with (e' | ia) | sa
            · exact Empty.elim e
            · exact Empty.elim e
            · exact Empty.elim e
            · exact Empty.elim e'
            · exact hrel'.elim
            · exact .rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2
                ⟨by simp [lift], .inr hrel'⟩, ha, rfl⟩
            · exact Empty.elim e'
            · exact hrel'.elim
            · exact .rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2
                ⟨fun h' => hne (congrArg Sum.inr (Sum.inr.inj h')), .inr hrel'⟩, ha, hb⟩
        have hstep_b : ∀ (k : Fin m) (b : Bool), (ce.obs z0 σ).1 k = true →
            siteConn G (Sum.elim (fun _ => true) σ) (.inl (k, b)) (.inl (k, false)) :=
              fun k b hk => by
          obtain ⟨s, hs⟩ := of_decide_eq_true hk
          have h1 : siteConn G (Sum.elim (fun _ => true) σ) (.inl (k, b)) (.inr ⟨k, s⟩) :=
            .rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2 ⟨by simp, .inl rfl⟩, rfl, hs⟩
          have h2 : siteConn G (Sum.elim (fun _ => true) σ) (.inl (k, false)) (.inr ⟨k, s⟩) :=
            .rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2 ⟨by simp, .inl rfl⟩, rfl, hs⟩
          exact (siteConn G _).trans' h1 ((siteConn G _).symm' h2)
        exact (siteConn G _).trans' (hstep_b i bi hi)
          ((siteConn G _).trans' (hlift hrel) ((siteConn G _).symm' (hstep_b j bj hj)))
  have hlaw : siteLaw G (ce.siteBias z0) = pairLaw ce := by
    funext π
    rw [siteLaw_apply, bernProb_def, pairLaw, ContactExperiment.exp, ContactExperiment.envExp_apply,
      huniv, sum_singleton, hw1, one_mul, ContactExperiment.condExp]
    refine bernExp_congr _ fun σ => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hconn σ]
  rw [← hlaw]
  exact siteLaw_mem_siteLaws _ (ce.isBias_siteBias z0)

/-- Extend a site law along an embedding, without any contact with the new terminals. -/
theorem exists_siteLaw_comap_eq {U T : Type*} [Finite U] [Finite T] (ι : U ↪ T)
    {ν : Setoid U → ℝ} (hν : ν ∈ siteLaws U) :
    ∃ μ ∈ siteLaws T, lawComap ι μ = ν ∧
      lawProb μ {π | ∃ u ∈ Set.range ι, ∃ v ∉ Set.range ι, π u v} = 0 := by
  refine ⟨lawMap ι ν, lawMap_mem_siteLaws ι hν, lawComap_lawMap ι.injective ν, ?_⟩
  rw [lawProb_lawMap]
  refine Eq.trans (congrArg (lawProb ν) (Set.eq_empty_iff_forall_notMem.2 ?_)) (lawProb_empty ν)
  rintro π ⟨u, hu, v, hv, h⟩
  exact hv ((π.map_rel_iff_eq_of_notMem_range_right hv).1 h ▸ hu)

end Percolation.SmallDefinable
