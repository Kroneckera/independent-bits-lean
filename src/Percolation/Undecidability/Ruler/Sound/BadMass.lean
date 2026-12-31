/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Sound.GoodGraph

/-!
# Mass of local graph violations

See `GUIDE.md` §10. Bound the probabilities of a forbidden contact, a partially connected triple
and an isolated vertex on a displayed board by their cut errors.
-/

@[expose] public section

open Finset Real

namespace Percolation.SiteRuler

/-- A triple `(u, v, w)` is bad if it has exactly one internal edge. -/
private def badTriple (G : SimpleGraph Port18) (u v w : Port18) : Prop :=
  (G.Adj u v ∧ ¬G.Adj u w ∧ ¬G.Adj v w) ∨
  (¬G.Adj u v ∧ G.Adj u w ∧ ¬G.Adj v w) ∨
  (¬G.Adj u v ∧ ¬G.Adj u w ∧ G.Adj v w)

private lemma mem_groupTriples_iff {t : Port18 × Port18 × Port18} :
    t ∈ groupTriples ↔
      t.1.1 = t.2.1.1 ∧ t.1.1 = t.2.2.1 ∧
        port18Equiv t.1 < port18Equiv t.2.1 ∧ port18Equiv t.2.1 < port18Equiv t.2.2 := by
  simp [groupTriples]

/-- If no triple of distinct vertices in a group has exactly one edge, then the group is either
edgeless or internally connected. -/
private lemma group_display_or_connected_of_no_badTriple {G : SimpleGraph Port18} {P : Fin 3}
    (hno : ∀ t ∈ groupTriples, ¬badTriple G t.1 t.2.1 t.2.2) :
    groupDisplay G P ∨
      ∀ (x : Port18) (hx : x ∈ groupPorts P) (y : Port18) (hy : y ∈ groupPorts P),
        (G.induce {u : Port18 | u.1 = P}).Reachable ⟨x, mem_groupPorts.1 hx⟩
          ⟨y, mem_groupPorts.1 hy⟩ := by
  classical
  have hno_any : ∀ a b c : Port18, a.1 = P → b.1 = P → c.1 = P →
      a ≠ b → a ≠ c → b ≠ c → ¬badTriple G a b c := by
    intro a b c ha hb hc hab hac hbc hbad
    have hsort : ∀ x y z : Port18, x.1 = P → y.1 = P → z.1 = P →
        x ≠ y → x ≠ z → y ≠ z → badTriple G x y z →
        ∃ t ∈ groupTriples, badTriple G t.1 t.2.1 t.2.2 := by
      intro x y z hx hy hz hxy hxz hyz h
      have hsym : ∀ p q r : Port18, badTriple G p q r →
          badTriple G p r q ∧ badTriple G q p r := by
        intro p q r hp
        rcases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact ⟨.inr (.inl ⟨h2, h1, fun h => h3 h.symm⟩),
            .inl ⟨h1.symm, fun h => h3 h, fun h => h2 h⟩⟩
        · exact ⟨.inl ⟨h2, h1, fun h => h3 h.symm⟩,
            .inr (.inr ⟨fun h => h1 h.symm, fun h => h3 h, h2⟩)⟩
        · exact ⟨.inr (.inr ⟨h2, h1, h3.symm⟩),
            .inr (.inl ⟨fun h => h1 h.symm, h3, fun h => h2 h⟩)⟩
      have hlt_ne : ∀ p q : Port18, p ≠ q → port18Equiv p < port18Equiv q ∨
          port18Equiv q < port18Equiv p := fun p q hpq =>
        lt_or_gt_of_ne (port18Equiv.injective.ne hpq)
      rcases hlt_ne x y hxy with h1 | h1 <;> rcases hlt_ne y z hyz with h2 | h2 <;>
        rcases hlt_ne x z hxz with h3 | h3
      · exact ⟨(x, y, z), mem_groupTriples_iff.2 ⟨hx.trans hy.symm, hx.trans hz.symm, h1, h2⟩, h⟩
      · exact absurd (h1.trans h2) (not_lt.2 h3.le)
      · exact ⟨(x, z, y), mem_groupTriples_iff.2 ⟨hx.trans hz.symm, hx.trans hy.symm, h3, h2⟩,
          (hsym x y z h).1⟩
      · exact ⟨(z, x, y), mem_groupTriples_iff.2 ⟨hz.trans hx.symm, hz.trans hy.symm, h3, h1⟩,
          (hsym x z y (hsym x y z h).1).2⟩
      · exact ⟨(y, x, z), mem_groupTriples_iff.2 ⟨hy.trans hx.symm, hy.trans hz.symm, h1, h3⟩,
          (hsym x y z h).2⟩
      · exact ⟨(y, z, x), mem_groupTriples_iff.2 ⟨hy.trans hz.symm, hy.trans hx.symm, h2, h3⟩,
          (hsym y x z (hsym x y z h).2).1⟩
      · exact absurd (h3.trans h2) (not_lt.2 h1.le)
      · exact ⟨(z, y, x), mem_groupTriples_iff.2 ⟨hz.trans hy.symm, hz.trans hx.symm, h2, h1⟩,
          (hsym y z x (hsym y x z (hsym x y z h).2).1).2⟩
    obtain ⟨t, ht, hbt⟩ := hsort a b c ha hb hc hab hac hbc hbad
    exact hno t ht hbt
  by_cases hdisp : groupDisplay G P
  · exact .inl hdisp
  · right
    unfold groupDisplay at hdisp
    push Not at hdisp
    obtain ⟨u, huP, v, hvP, huv⟩ := hdisp
    have huv_ne : u ≠ v := G.ne_of_adj huv
    -- Every `x ∈ groupPorts P` is adjacent to `u` or to `v` (or equal to one of them)
    have hreach_u : ∀ (x : Port18) (hx : x ∈ groupPorts P),
        (G.induce {w : Port18 | w.1 = P}).Reachable ⟨x, mem_groupPorts.1 hx⟩
          ⟨u, mem_groupPorts.1 huP⟩ := by
      intro x hx
      by_cases hxu : x = u
      · subst hxu; exact .refl _
      by_cases hxv : x = v
      · subst hxv; exact SimpleGraph.Adj.reachable huv.symm
      by_cases haxu : G.Adj x u
      · exact SimpleGraph.Adj.reachable haxu
      by_cases haxv : G.Adj x v
      · exact (SimpleGraph.Adj.reachable (G := G.induce {w : Port18 | w.1 = P})
          (u := ⟨x, mem_groupPorts.1 hx⟩) (v := ⟨v, mem_groupPorts.1 hvP⟩) haxv).trans
          (SimpleGraph.Adj.reachable (G := G.induce {w : Port18 | w.1 = P})
            (u := ⟨v, mem_groupPorts.1 hvP⟩) (v := ⟨u, mem_groupPorts.1 huP⟩) huv.symm)
      exfalso
      exact hno_any x u v (mem_groupPorts.1 hx) (mem_groupPorts.1 huP) (mem_groupPorts.1 hvP)
        hxu hxv huv_ne (.inr (.inr ⟨haxu, haxv, huv⟩))
    intro x hx y hy
    exact (hreach_u x hx).trans (hreach_u y hy).symm

open scoped Classical in
/-- Each triple in `groupTriples` has bad-triple mass at most `6 * a ^ 3`. -/
private lemma badTriple_mass_le {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    {t : Port18 × Port18 × Port18} (ht : t ∈ groupTriples) :
    rulerExp ce (fun z W => if badTriple (wordGraph ce z W) t.1 t.2.1 t.2.2 then 1 else 0) ≤
      6 * a ^ 3 := by
  set u := t.1; set v := t.2.1; set w := t.2.2
  have huv_lt : port18Equiv u < port18Equiv v := (mem_filter.1 ht).2.2.2.1
  have hvw_lt : port18Equiv v < port18Equiv w := (mem_filter.1 ht).2.2.2.2
  have huv : u ≠ v := fun he => huv_lt.ne (congrArg port18Equiv he)
  have hvw : v ≠ w := fun he => hvw_lt.ne (congrArg port18Equiv he)
  have huw : u ≠ w := fun he => (huv_lt.trans hvw_lt).ne (congrArg port18Equiv he)
  have hC1 : ∀ G : SimpleGraph Port18, cutHoldsGraph G (tripleCut1 u v w) ↔
      ¬G.Adj u v ∧ ¬G.Adj u w := fun G => by
    constructor
    · intro hc
      refine ⟨fun hadj => hc u (by simp [tripleCut1]) v (by simp [tripleCut1])
          (by simp [tripleCut1]) (by simp [tripleCut1]) (SimpleGraph.Adj.reachable hadj),
        fun hadj => hc u (by simp [tripleCut1]) w (by simp [tripleCut1])
          (by simp [tripleCut1]) (by simp [tripleCut1]) (SimpleGraph.Adj.reachable hadj)⟩
    · rintro ⟨h1, h2⟩
      refine cutHoldsGraph_of_no_cross (by simp [tripleCut1, huv, huw])
        fun a _ b hb haR hbB hadj => ?_
      simp only [tripleCut1, mem_singleton] at haR; subst haR
      simp only [tripleCut1, mem_insert, mem_singleton] at hb hbB
      rcases hb with rfl | rfl | rfl
      · exact absurd rfl hbB
      · exact h1 hadj
      · exact h2 hadj
  have hC2 : ∀ G : SimpleGraph Port18, cutHoldsGraph G (tripleCut2 u v w) ↔
      ¬G.Adj u v ∧ ¬G.Adj v w := fun G => by
    constructor
    · intro hc
      refine ⟨fun hadj => hc v (by simp [tripleCut2]) u (by simp [tripleCut2])
          (by simp [tripleCut2]) (by simp [tripleCut2]) (SimpleGraph.Adj.reachable hadj.symm),
        fun hadj => hc v (by simp [tripleCut2]) w (by simp [tripleCut2])
          (by simp [tripleCut2]) (by simp [tripleCut2]) (SimpleGraph.Adj.reachable hadj)⟩
    · rintro ⟨h1, h2⟩
      refine cutHoldsGraph_of_no_cross (by simp [tripleCut2, huv.symm, hvw])
        fun a _ b hb haR hbB hadj => ?_
      simp only [tripleCut2, mem_singleton] at haR; subst haR
      simp only [tripleCut2, mem_insert, mem_singleton] at hb hbB
      rcases hb with rfl | rfl | rfl
      · exact h1 hadj.symm
      · exact absurd rfl hbB
      · exact h2 hadj
  have hC3 : ∀ G : SimpleGraph Port18, cutHoldsGraph G (tripleCut3 u v w) ↔
      ¬G.Adj u w ∧ ¬G.Adj v w := fun G => by
    constructor
    · intro hc
      refine ⟨fun hadj => hc w (by simp [tripleCut3]) u (by simp [tripleCut3])
          (by simp [tripleCut3]) (by simp [tripleCut3]) (SimpleGraph.Adj.reachable hadj.symm),
        fun hadj => hc w (by simp [tripleCut3]) v (by simp [tripleCut3])
          (by simp [tripleCut3]) (by simp [tripleCut3]) (SimpleGraph.Adj.reachable hadj.symm)⟩
    · rintro ⟨h1, h2⟩
      refine cutHoldsGraph_of_no_cross (by simp [tripleCut3, huw.symm, hvw.symm])
        fun a _ b hb haR hbB hadj => ?_
      simp only [tripleCut3, mem_singleton] at haR; subst haR
      simp only [tripleCut3, mem_insert, mem_singleton] at hb hbB
      rcases hb with rfl | rfl | rfl
      · exact h1 hadj.symm
      · exact h2 hadj.symm
      · exact absurd rfl hbB
  have hCS : ∀ G : SimpleGraph Port18, cutHoldsGraph G (tripleSepCut u v w) ↔
      ¬G.Adj u v ∧ ¬(G.Adj u w ∧ G.Adj v w) := fun G => by
    constructor
    · intro hc
      refine ⟨fun hadj => hc u (by simp [tripleSepCut]) v (by simp [tripleSepCut])
          (by simp [tripleSepCut]) (by simp [tripleSepCut]) (SimpleGraph.Adj.reachable hadj),
        fun ⟨h1, h2⟩ => hc u (by simp [tripleSepCut]) v (by simp [tripleSepCut])
          (by simp [tripleSepCut]) (by simp [tripleSepCut])
          ((SimpleGraph.Adj.reachable (G := G.induce ((tripleSepCut u v w).view : Set Port18))
            (u := ⟨u, by simp [tripleSepCut]⟩) (v := ⟨w, by simp [tripleSepCut]⟩) h1).trans
            (SimpleGraph.Adj.reachable (G := G.induce ((tripleSepCut u v w).view : Set Port18))
              (u := ⟨w, by simp [tripleSepCut]⟩) (v := ⟨v, by simp [tripleSepCut]⟩) h2.symm))⟩
    · rintro ⟨h1, h2⟩ r hr b hb hrv hbv ⟨p⟩
      simp only [tripleSepCut, mem_singleton] at hr hb; subst hr hb
      have hnotv : ∀ {a d : {x : Port18 // x ∈ (({u, v, w} : Finset Port18) : Set Port18)}},
          (G.induce _).Walk a d → (a.val = u ∨ (a.val = w ∧ G.Adj u w)) → d.val ≠ v := by
        intro a d p'
        induction p' with
        | nil =>
          rintro (h | ⟨h, _⟩)
          · rw [h]; exact huv
          · rw [h]; exact hvw.symm
        | @cons x₁ x₂ x₃ hadj _ ih =>
          intro hx1
          refine ih ?_
          have hx2 : x₂.val = u ∨ x₂.val = v ∨ x₂.val = w := by simpa using x₂.property
          rcases hx1 with hxu | ⟨hxw, huw'⟩
          · rcases hx2 with h | h | h
            · exact .inl h
            · exact absurd (by simpa [hxu, h] using hadj) h1
            · exact .inr ⟨h, by simpa [hxu, h] using hadj⟩
          · rcases hx2 with h | h | h
            · exact .inl h
            · exact absurd ⟨huw', by simpa [hxw, h] using hadj.symm⟩ h2
            · exact .inr ⟨h, huw'⟩
      exact hnotv p (.inl rfl) rfl
  -- Pointwise identity: `1_{badTriple} = 3 * 1_{CS} - 2 * 1_{C1} - 2 * 1_{C2} + 1_{C3}`.
  have hpt : ∀ G : SimpleGraph Port18,
      (if badTriple G u v w then (1 : ℝ) else 0) =
        3 * (if cutHoldsGraph G (tripleSepCut u v w) then 1 else 0) -
        2 * (if cutHoldsGraph G (tripleCut1 u v w) then 1 else 0) -
        2 * (if cutHoldsGraph G (tripleCut2 u v w) then 1 else 0) +
        (if cutHoldsGraph G (tripleCut3 u v w) then 1 else 0) := fun G => by
    simp only [hC1, hC2, hC3, hCS, badTriple]
    by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj u w <;> by_cases h3 : G.Adj v w <;>
      simp [h1, h2, h3] <;> norm_num
  have hcut : ∀ (c : RulerCut), c.red ⊆ c.view → c.blue ⊆ c.view →
      cutProb ce c = rulerExp ce (fun z W => if cutHoldsGraph (wordGraph ce z W) c then 1 else 0) :=
    fun c hr hb => by
      rw [cutProb_eq_rulerExp]
      congr 1; funext z W
      exact if_congr (holds_viewObs_iff_cutHoldsGraph ce z W c hr hb) rfl rfl
  have hc1 := hcut (tripleCut1 u v w) (by simp [tripleCut1]) (by simp [tripleCut1, subset_iff])
  have hc2 := hcut (tripleCut2 u v w) (by simp [tripleCut2]) (by simp [tripleCut2, subset_iff])
  have hc3 := hcut (tripleCut3 u v w) (by simp [tripleCut3]) (by simp [tripleCut3, subset_iff])
  have hcS := hcut (tripleSepCut u v w) (by simp [tripleSepCut]) (by simp [tripleSepCut])
  have heq : rulerExp ce (fun z W => if badTriple (wordGraph ce z W) u v w then 1 else 0) =
      3 * (cutProb ce (tripleSepCut u v w) - cutProb ce (tripleCut1 u v w)) -
      2 * (cutProb ce (tripleCut2 u v w) - cutProb ce (tripleCut1 u v w)) +
      (cutProb ce (tripleCut3 u v w) - cutProb ce (tripleCut1 u v w)) := by
    have h1 : (fun z W => if badTriple (wordGraph ce z W) u v w then (1 : ℝ) else 0) =
        fun z W => 3 * (if cutHoldsGraph (wordGraph ce z W) (tripleSepCut u v w) then 1 else 0) -
          2 * (if cutHoldsGraph (wordGraph ce z W) (tripleCut1 u v w) then 1 else 0) -
          2 * (if cutHoldsGraph (wordGraph ce z W) (tripleCut2 u v w) then 1 else 0) +
          (if cutHoldsGraph (wordGraph ce z W) (tripleCut3 u v w) then 1 else 0) :=
      funext fun z => funext fun W => hpt (wordGraph ce z W)
    rw [h1, rulerExp_add, rulerExp_sub, rulerExp_sub, rulerExp_const_mul, rulerExp_const_mul,
      rulerExp_const_mul, ← hc1, ← hc2, ← hc3, ← hcS]
    ring
  obtain ⟨hb2, hb3, hbS⟩ := h.cuts.triple t ht
  rw [heq]
  have hS' := (abs_le.1 hbS).2
  have h2' := (abs_le.1 hb2).1
  have h3' := (abs_le.1 hb3).2
  linarith

open scoped Classical in
/-- Mass of `¬GoodLocal` is at most `414 * a ^ 3`. -/
lemma badLocal_mass_le {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce) :
    rulerExp ce (fun z W => if GoodLocal (wordGraph ce z W) then 0 else 1) ≤ 414 * a ^ 3 := by
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  have htp : ∀ _ : Fin 18, 0 < a ^ 2 := fun _ => h.params.t_pos
  have hpt : ∀ G : SimpleGraph Port18,
      (if GoodLocal G then (0 : ℝ) else 1) ≤
        (∑ e ∈ nonfacingPairs, if G.Adj e.1 e.2 then (1 : ℝ) else 0) +
        (∑ t ∈ groupTriples, if badTriple G t.1 t.2.1 t.2.2 then (1 : ℝ) else 0) := fun G => by
    by_cases hL : GoodLocal G
    · rw [ite_eq_left hL]
      exact add_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    · rw [ite_eq_right hL]
      by_cases hnf : ∀ e ∈ nonfacingPairs, ¬G.Adj e.1 e.2
      · have hbt : ∃ t ∈ groupTriples, badTriple G t.1 t.2.1 t.2.2 := by
          by_contra hall; push Not at hall
          exact hL ⟨hnf, fun P => group_display_or_connected_of_no_badTriple hall⟩
        obtain ⟨t₀, ht₀, hbt₀⟩ := hbt
        have h1 : (1 : ℝ) ≤ ∑ t ∈ groupTriples, if badTriple G t.1 t.2.1 t.2.2 then 1 else 0 := by
          have hle := single_le_sum (f := fun t : Port18 × Port18 × Port18 =>
            if badTriple G t.1 t.2.1 t.2.2 then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) ht₀
          rwa [ite_eq_left hbt₀] at hle
        linarith [sum_nonneg (s := nonfacingPairs)
          (f := fun e => if G.Adj e.1 e.2 then (1 : ℝ) else 0) fun _ _ => by split_ifs <;> norm_num]
      · push Not at hnf
        obtain ⟨e₀, he₀, hadj₀⟩ := hnf
        have h1 : (1 : ℝ) ≤ ∑ e ∈ nonfacingPairs, if G.Adj e.1 e.2 then 1 else 0 := by
          have hle := single_le_sum (f := fun e : Port18 × Port18 =>
            if G.Adj e.1 e.2 then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) he₀
          rwa [ite_eq_left hadj₀] at hle
        linarith [sum_nonneg (s := groupTriples)
          (f := fun t => if badTriple G t.1 t.2.1 t.2.2 then (1 : ℝ) else 0)
          fun _ _ => by split_ifs <;> norm_num]
  have hnf_bound : ∀ e ∈ nonfacingPairs,
      rulerExp ce (fun z W => if (wordGraph ce z W).Adj e.1 e.2 then 1 else 0) ≤ a ^ 3 := by
    intro e he
    have hne : e.1 ≠ e.2 := fun h1 => by
      have hlt : e.1.1 < e.2.1 := (mem_filter.1 he).2.1
      rw [h1] at hlt; exact lt_irrefl _ hlt
    have hiff : ∀ G : SimpleGraph Port18, cutHoldsGraph G (forbiddenPairCut e) ↔ ¬G.Adj e.1 e.2 :=
      fun G => by
        constructor
        · intro hc hadj
          exact hc e.1 (by simp [forbiddenPairCut]) e.2 (by simp [forbiddenPairCut])
            (by simp [forbiddenPairCut]) (by simp [forbiddenPairCut])
            (SimpleGraph.Adj.reachable hadj)
        · intro hna
          refine cutHoldsGraph_of_no_cross (by simp [forbiddenPairCut, hne])
            fun a _ b hb haR hbB hadj => ?_
          simp only [forbiddenPairCut, mem_singleton] at haR; subst haR
          simp only [forbiddenPairCut, mem_insert, mem_singleton] at hb hbB
          rcases hb with rfl | rfl
          · exact absurd rfl hbB
          · exact hna hadj
    have hcut : cutProb ce (forbiddenPairCut e) =
        1 - rulerExp ce (fun z W => if (wordGraph ce z W).Adj e.1 e.2 then 1 else 0) := by
      rw [cutProb_eq_rulerExp]
      conv_rhs => arg 1; rw [← rulerExp_const ce htp 1]
      rw [← rulerExp_sub]
      congr 1; funext z W
      rw [holds_viewObs_iff_cutHoldsGraph ce z W (forbiddenPairCut e)
        (by simp [forbiddenPairCut]) (by simp [forbiddenPairCut]), hiff]
      by_cases h1 : (wordGraph ce z W).Adj e.1 e.2 <;> simp [h1]
    have hf := (abs_le.1 (h.cuts.forbidden e he)).1
    linarith
  calc rulerExp ce (fun z W => if GoodLocal (wordGraph ce z W) then 0 else 1)
      ≤ rulerExp ce (fun z W =>
          (∑ e ∈ nonfacingPairs, if (wordGraph ce z W).Adj e.1 e.2 then (1 : ℝ) else 0) +
          (∑ t ∈ groupTriples, if badTriple (wordGraph ce z W) t.1 t.2.1 t.2.2 then 1 else 0)) :=
        rulerExp_mono ce ht fun z W => hpt (wordGraph ce z W)
    _ = (∑ e ∈ nonfacingPairs,
          rulerExp ce (fun z W => if (wordGraph ce z W).Adj e.1 e.2 then 1 else 0)) +
        (∑ t ∈ groupTriples,
          rulerExp ce (fun z W =>
            if badTriple (wordGraph ce z W) t.1 t.2.1 t.2.2 then 1 else 0)) := by
        rw [rulerExp_add, rulerExp_finset_sum, rulerExp_finset_sum]
    _ ≤ (∑ _ ∈ nonfacingPairs, a ^ 3) + (∑ _ ∈ groupTriples, 6 * a ^ 3) :=
        add_le_add (sum_le_sum hnf_bound) (sum_le_sum fun t ht => badTriple_mass_le h ht)
    _ = 414 * a ^ 3 := by
        simp only [sum_const, nsmul_eq_mul, card_nonfacingPairs, card_groupTriples]
        ring

/-- No isolated vertex in the bipartite graph between groups `P` and `Q`. -/
def noIsoPair (G : SimpleGraph Port18) (P Q : Fin 3) : Prop :=
  ∀ u ∈ groupPorts P ∪ groupPorts Q, ∃ w ∈ groupPorts P ∪ groupPorts Q, G.Adj u w

open scoped Classical in
/-- Isolated vertices in displayed pairs have small exceptional mass. -/
lemma badIso_mass_le {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    {P Q : Fin 3} (hPQ : P < Q) :
    rulerExp ce (fun z W =>
      if GoodLocal (wordGraph ce z W) ∧ twoDisplay (wordGraph ce z W) P Q ∧
        ¬noIsoPair (wordGraph ce z W) P Q then 1 else 0) ≤ 12 * a ^ 3 := by
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  have hiso_cut : ∀ (G : SimpleGraph Port18) (c : Bool) (v : Port18),
      v ∈ board P Q c → GoodLocal G → twoDisplay G P Q →
      (∀ w ∈ groupPorts P ∪ groupPorts Q, ¬G.Adj v w) →
      cutHoldsGraph G (isolatedBoardCut P Q c v) := by
    intro G c v hv hL ⟨hP, hQ⟩ hiso
    have hdisj : Disjoint (isolatedBoardCut P Q c v).red (isolatedBoardCut P Q c v).blue := by
      refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
      simp only [isolatedBoardCut, mem_insert, mem_erase] at hx1 hx2
      rcases hx1 with rfl | hx1
      · exact hx2.1 rfl
      · cases c
        · exact Finset.disjoint_right.1 (board_disjoint P Q hPQ.ne) hx1 hx2.2
        · exact Finset.disjoint_left.1 (board_disjoint P Q hPQ.ne) hx1 hx2.2
    refine cutHoldsGraph_of_no_cross hdisj fun u hu w hw huR hwB hadj => ?_
    simp only [isolatedBoardCut, mem_insert] at huR hwB
    rcases huR with rfl | hu_other
    · exact hiso w hw hadj
    · -- `u ∈ board P Q (!c)` and `w ∉ insert v (board P Q (!c))`, so `w ∈ board P Q c`
      have hw_c : w ∈ board P Q c := by
        have hbc : w ∈ board P Q c ∨ w ∈ board P Q (!c) := by
          cases c
          · by_cases h1 : w ∈ board P Q false
            · exact .inl h1
            · exact .inr (by simp only [Bool.not_false]; rw [board_true_eq_sdiff P Q hPQ.ne]
                             exact mem_sdiff.2 ⟨hw, h1⟩)
          · by_cases h1 : w ∈ board P Q false
            · exact .inr h1
            · exact .inl (by rw [board_true_eq_sdiff P Q hPQ.ne]; exact mem_sdiff.2 ⟨hw, h1⟩)
        exact hbc.resolve_right fun h1 => hwB (.inr h1)
      have h2 := (goodLocal_twoGroupDisplayCut_iff hL hPQ).2 ⟨hP, hQ⟩
      cases c
      · exact h2 w hw_c u hu_other (board_subset_union P Q false hw_c)
          (board_subset_union P Q true hu_other) (SimpleGraph.Adj.reachable hadj.symm)
      · exact h2 u hu_other w hw_c (board_subset_union P Q false hu_other)
          (board_subset_union P Q true hw_c) (SimpleGraph.Adj.reachable hadj)
  have hpt : ∀ G : SimpleGraph Port18,
      (if GoodLocal G ∧ twoDisplay G P Q ∧ ¬noIsoPair G P Q then (1 : ℝ) else 0) ≤
        (∑ v ∈ board P Q false, if cutHoldsGraph G (isolatedBoardCut P Q false v) then 1 else 0) +
        (∑ v ∈ board P Q true, if cutHoldsGraph G (isolatedBoardCut P Q true v) then 1 else 0) :=
    fun G => by
      by_cases hcond : GoodLocal G ∧ twoDisplay G P Q ∧ ¬noIsoPair G P Q
      · rw [ite_eq_left hcond]
        obtain ⟨hL, hd, hni⟩ := hcond
        unfold noIsoPair at hni; push Not at hni
        obtain ⟨v, hv, hiso⟩ := hni
        by_cases hvf : v ∈ board P Q false
        · have h1 : (1 : ℝ) ≤ ∑ u ∈ board P Q false,
              if cutHoldsGraph G (isolatedBoardCut P Q false u) then 1 else 0 := by
            have hle := single_le_sum (f := fun u : Port18 =>
              if cutHoldsGraph G (isolatedBoardCut P Q false u) then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hvf
            rwa [ite_eq_left (hiso_cut G false v hvf hL hd hiso)] at hle
          linarith [sum_nonneg (s := board P Q true)
            (f := fun u => if cutHoldsGraph G (isolatedBoardCut P Q true u) then (1 : ℝ) else 0)
            fun _ _ => by split_ifs <;> norm_num]
        · have hvt : v ∈ board P Q true := by
            rw [board_true_eq_sdiff P Q hPQ.ne]; exact mem_sdiff.2 ⟨hv, hvf⟩
          have h1 : (1 : ℝ) ≤ ∑ u ∈ board P Q true,
              if cutHoldsGraph G (isolatedBoardCut P Q true u) then 1 else 0 := by
            have hle := single_le_sum (f := fun u : Port18 =>
              if cutHoldsGraph G (isolatedBoardCut P Q true u) then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hvt
            rwa [ite_eq_left (hiso_cut G true v hvt hL hd hiso)] at hle
          linarith [sum_nonneg (s := board P Q false)
            (f := fun u => if cutHoldsGraph G (isolatedBoardCut P Q false u) then (1 : ℝ) else 0)
            fun _ _ => by split_ifs <;> norm_num]
      · rw [ite_eq_right hcond]
        exact add_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have hcard_board : ∀ c : Bool, (board P Q c).card = 6 := fun c => by
    unfold board
    rw [card_union_of_disjoint]
    · rw [card_chunkPorts, card_chunkPorts]
    · refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
      exact hPQ.ne ((mem_chunkPorts.1 hx1).1.symm.trans (mem_chunkPorts.1 hx2).1)
  have hiso_prob : ∀ (c : Bool) (v : Port18), v ∈ board P Q c →
      rulerExp ce (fun z W =>
        if cutHoldsGraph (wordGraph ce z W) (isolatedBoardCut P Q c v) then 1 else 0) ≤ a ^ 3 := by
    intro c v hv
    have hred : (isolatedBoardCut P Q c v).red ⊆ (isolatedBoardCut P Q c v).view :=
      insert_subset (board_subset_union P Q c hv) (board_subset_union P Q (!c))
    have hblue : (isolatedBoardCut P Q c v).blue ⊆ (isolatedBoardCut P Q c v).view :=
      (erase_subset v _).trans (board_subset_union P Q c)
    have hcut : cutProb ce (isolatedBoardCut P Q c v) =
        rulerExp ce (fun z W =>
          if cutHoldsGraph (wordGraph ce z W) (isolatedBoardCut P Q c v) then 1 else 0) := by
      rw [cutProb_eq_rulerExp]; congr 1; funext z W
      exact if_congr (holds_viewObs_iff_cutHoldsGraph ce z W _ hred hblue) rfl rfl
    rw [← hcut]
    exact (abs_le.1 (h.cuts.isolated P Q hPQ c v hv)).2
  calc rulerExp ce (fun z W =>
        if GoodLocal (wordGraph ce z W) ∧ twoDisplay (wordGraph ce z W) P Q ∧
          ¬noIsoPair (wordGraph ce z W) P Q then 1 else 0)
      ≤ rulerExp ce (fun z W =>
          (∑ v ∈ board P Q false,
            if cutHoldsGraph (wordGraph ce z W) (isolatedBoardCut P Q false v) then 1 else 0) +
          (∑ v ∈ board P Q true,
            if cutHoldsGraph (wordGraph ce z W) (isolatedBoardCut P Q true v) then 1 else 0)) :=
        rulerExp_mono ce ht fun z W => hpt (wordGraph ce z W)
    _ = (∑ v ∈ board P Q false, rulerExp ce (fun z W =>
            if cutHoldsGraph (wordGraph ce z W) (isolatedBoardCut P Q false v) then 1 else 0)) +
        (∑ v ∈ board P Q true, rulerExp ce (fun z W =>
            if cutHoldsGraph (wordGraph ce z W) (isolatedBoardCut P Q true v) then 1 else 0)) := by
        rw [rulerExp_add, rulerExp_finset_sum, rulerExp_finset_sum]
    _ ≤ (∑ _ ∈ board P Q false, a ^ 3) + (∑ _ ∈ board P Q true, a ^ 3) :=
        add_le_add (sum_le_sum fun v hv => hiso_prob false v hv)
          (sum_le_sum fun v hv => hiso_prob true v hv)
    _ = 12 * a ^ 3 := by
        simp only [sum_const, nsmul_eq_mul, hcard_board]; ring

end Percolation.SiteRuler
