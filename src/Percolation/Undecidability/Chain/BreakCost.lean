/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.EightTerminals

/-!
# Break probabilities and local activity

On isolation of all probes, a break is equivalent to separation of the anchors. Harris
therefore controls the total break probability. Local activity can be invisible at the
terminals only in the presence of at least two breaks.

See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

variable {C : SerialChain (Fin 6)} {μ : Setoid (Fin 8) → ℝ}

/-- Keeping just the constant and linear terms of a nonnegative product expansion. -/
theorem one_add_sum_le_prod {ι : Type*} [LinearOrder ι] (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) : 1 + ∑ i ∈ s, p i ≤ ∏ i ∈ s, (1 + p i) := by
  rw [prod_one_add_ordered]
  refine add_le_add le_rfl (sum_le_sum fun z hz => le_mul_of_one_le_right (hp z hz) ?_)
  exact one_le_prod₀ fun i hi => le_add_of_nonneg_right (hp i (mem_filter.mp hi).1)

/-- The miss product times one plus the total rate is at most one. -/
theorem prod_miss_mul_one_add_sum_le {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ z, p z ∈ Set.Icc (0 : ℝ) 1) :
    (∏ z, (1 - p z)) * (1 + ∑ z, p z) ≤ 1 := by
  have h := one_add_sum_le_prod univ p fun z _ => (hp z).1
  refine (mul_le_mul_of_nonneg_left h (prod_nonneg fun z _ => sub_nonneg.mpr (hp z).2)).trans ?_
  rw [← prod_mul_distrib]
  exact prod_le_one₀ (fun z _ => mul_nonneg (sub_nonneg.mpr (hp z).2)
    (add_nonneg zero_le_one (hp z).1)) fun z _ => by linarith only [sq_nonneg (p z)]

/-- An isolated pair of anchors forces every stage to be intact with no hits. -/
theorem intactNoHits_of_anchor {ω : C.Edge → Bool}
    (ha : C.toNetwork.termPartition C.termMap ω = serialAnchorBlock (Fin 6))
    (z : Fin C.len) : (C.stages z).intactNoHits (fun e => ω ⟨z, e⟩) := by
  have hiso : ∀ i : Fin 6, ¬C.toNetwork.conn ω (.inl 0) (.inr (.inl i)) := by
    intro i hi
    change C.toNetwork.termPartition C.termMap ω (.inl false) (.inr i) at hi
    rw [ha] at hi
    rcases hi with he | ⟨_, h⟩
    · exact Sum.inl_ne_inr he
    · simp at h
  have hc : C.toNetwork.termPartition C.termMap ω (.inl false) (.inl true) := by
    rw [ha]; exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
  have hn := C.noBreak_of_iso_conn_anchors ω hiso hc
  refine ⟨hn z, fun i hi => hiso i ?_⟩
  have hreach (k : Fin (C.len + 1)) := C.conn_junctions_of_intact_range ω (Fin.zero_le k)
    (fun w _ _ => hn w)
  rcases hi with hl | hr
  · exact (C.toNetwork.conn ω).trans' (hreach z.castSucc)
      ((C.toNetwork.conn ω).symm' (C.conn_embedVert z ω hl))
  · exact (C.toNetwork.conn ω).trans' (hreach z.succ)
      ((C.toNetwork.conn ω).symm' (C.conn_embedVert z ω hr))

/-- Given isolated probes, the only two possible partitions are the reference atoms. -/
theorem eq_bot_or_anchor_of_isolated {π : Setoid (Bool ⊕ Fin 6)}
    (hi : ∀ i, IsSingleton π (.inr i)) : π = ⊥ ∨ π = serialAnchorBlock (Fin 6) := by
  by_cases h : π (.inl false) (.inl true)
  · right
    refine le_antisymm ?_ (Setoid.block_le_iff.2 ?_)
    · rintro (a | i) (b | j) hx
      · cases a <;> cases b <;> exact Or.inr ⟨by simp, by simp⟩
      · exact Or.inl (hi j _ (π.symm' hx))
      · exact Or.inl (hi i _ hx).symm
      · exact Or.inl (hi i _ hx).symm
    · intro x hx y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact π.refl' _
      · exact h
      · exact π.symm' h
      · exact π.refl' _
  · left
    refine le_antisymm ?_ bot_le
    rintro (a | i) (b | j) hx
    · cases a <;> cases b
      · rfl
      · exact (h hx).elim
      · exact (h (π.symm' hx)).elim
      · rfl
    · exact hi j _ (π.symm' hx)
    · exact (hi i _ hx).symm
    · exact (hi i _ hx).symm

/-- The sum of all stage break probabilities is at most the discrete-to-anchor mass ratio. -/
theorem sum_breakProb_le_rho {C : SerialChain (Fin 6)} {μ : Setoid (Fin 8) → ℝ}
    (hC : chainLawEight C = μ) (hA : 0 < massA μ) :
    ∑ z : Fin C.len, (C.stages z).breakProb ≤ ratioRho μ := by
  let I : Set (C.Edge → Bool) :=
    {ω | ∀ i : Fin 6, IsSingleton (C.toNetwork.termPartition C.termMap ω) (.inr i)}
  let N : Set (C.Edge → Bool) :=
    {ω | ∀ z : Fin C.len, (fun e => ω ⟨z, e⟩) ∉ (C.stages z).breakEvent}
  have hI : IsLowerSet I := fun _ _ h hω i x hx => hω i x (C.toNetwork.conn_mono h hx)
  have hN : IsUpperSet N := fun _ _ h hω z hb =>
    hω z ((C.stages z).isLowerSet_breakEvent (fun e => h ⟨z, e⟩) hb)
  have hh := bernCov_nonpos C.isBias_toBias hN.monotone_indicator_one hI.antitone_indicator_one
  rw [bernCov_indicator_one, sub_nonpos] at hh
  have hi : bernProb C.toBias I ≤ massO μ + massA μ := by
    rw [massA_eq_bernProb hC, massO_eq_chainLaw hC, SerialChain.chainLaw, Network.termLaw_apply]
    exact (bernProb_mono C.isBias_toBias (fun _ hω => eq_bot_or_anchor_of_isolated hω)).trans
      (bernProb_union_le C.isBias_toBias _ _)
  have ha : massA μ ≤ bernProb C.toBias (N ∩ I) := by
    rw [massA_eq_bernProb hC]
    refine bernProb_mono C.isBias_toBias fun ω hω =>
      ⟨fun z => (intactNoHits_of_anchor hω z).1, fun i x hx => ?_⟩
    rw [show C.toNetwork.termPartition C.termMap ω = _ from hω] at hx
    rcases hx with hx | ⟨hi, _⟩
    · exact hx.symm
    · simp at hi
  have pn : bernProb C.toBias N = ∏ z, (1 - (C.stages z).breakProb) := by
    unfold N
    rw [C.bernProb_forall_stage (fun z ω => ω ∉ (C.stages z).breakEvent)]
    exact prod_congr rfl fun z _ => bernProb_compl _ (C.stages z).breakEvent
  have hb (z : Fin C.len) : (C.stages z).breakProb ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨bernProb_nonneg (C.stages z).isBias _, bernProb_le_one (C.stages z).isBias _⟩
  have hprod := prod_miss_mul_one_add_sum_le _ hb
  rw [← pn] at hprod
  have hm := (ha.trans hh).trans (mul_le_mul_of_nonneg_left hi (bernProb_nonneg C.isBias_toBias _))
  have hsum := sum_nonneg (s := univ) fun z _ => (hb z).1
  have hstep := mul_le_mul_of_nonneg_right hm (add_nonneg zero_le_one hsum)
  have hfin := mul_le_mul_of_nonneg_right hprod ((bernProb_nonneg C.isBias_toBias I).trans hi)
  rw [ratioRho, le_div_iff₀ hA]
  linarith only [hstep, hfin]

/-- The no-hit event over any subcollection has the product of its stage miss rates. -/
theorem prob_no_hits (C : SerialChain (Fin 6)) (i : Fin 6) (B : Finset (Fin C.len)) :
    bernProb C.toBias {ω | ∀ z ∈ B, ¬(C.stages z).hitsEnd i (fun e => ω ⟨z, e⟩)} =
      ∏ z ∈ B, (C.stages z).missProb i := by
  rw [C.bernProb_forall_stage_subset B (fun z ω => ¬(C.stages z).hitsEnd i ω)]
  exact prod_congr rfl fun z _ => bernProb_compl _ {ω | (C.stages z).hitsEnd i ω}

/-- Every isolated anchor configuration contributes to the stage-miss product. -/
theorem massA_le_qHat {C : SerialChain (Fin 6)} {μ : Setoid (Fin 8) → ℝ}
    (hC : chainLawEight C = μ) (i : Fin 6) :
    massA μ ≤ C.qHat i := by
  rw [massA_eq_bernProb hC, SerialChain.qHat, ← prob_no_hits]
  exact bernProb_mono C.isBias_toBias fun _ h z _ => (intactNoHits_of_anchor h z).2 i

/-- A probe which connects to a missing probe also misses both ends. -/
theorem misses_of_conn {S : SerialStage (Fin 6)} {ω : Fin S.numEdges → Bool} {i j : Fin 6}
    (hi : ¬S.hitsEnd i ω) (hc : S.net.conn ω (.inr (.inl i)) (.inr (.inl j))) :
    ¬S.hitsEnd j ω := fun h => hi (h.imp ((S.net.conn ω).trans' hc) ((S.net.conn ω).trans' hc))

/-- A probe set closed under all local connections, disjoint from the ends, stays closed
when copies are glued together. -/
theorem closed_probes (C : SerialChain (Fin 6)) (ω : C.Edge → Bool) (P : Fin 6 → Prop)
    (hm : ∀ z i, P i → ¬(C.stages z).hitsEnd i (fun e => ω ⟨z, e⟩))
    (hc : ∀ z i j, P i → (C.stages z).net.conn (fun e => ω ⟨z, e⟩)
      (.inr (.inl i)) (.inr (.inl j)) → P j)
    {i : Fin 6} (hi : P i) {x : Bool ⊕ Fin 6}
    (hx : C.toNetwork.termPartition C.termMap ω (.inr i) x) : ∃ j, P j ∧ x = .inr j := by
  let W : Set C.Vert := {u | match u with
    | .inl _ => False
    | .inr (.inl j) => P j
    | .inr (.inr ⟨z, v⟩) => ∃ k, P k ∧
      (C.stages z).net.conn (fun e => ω ⟨z, e⟩) (.inr (.inl k)) (.inr (.inr v))}
  have hw : ∀ e, ω e = true → ∀ a ∈ C.toNetwork.members e, a ∈ W →
      ∀ b ∈ C.toNetwork.members e, b ∈ W := by
    rintro ⟨z, e⟩ he a ha haW b hb
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ha
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hb
    obtain ⟨k, hk, hku⟩ : ∃ k, P k ∧ (C.stages z).net.conn (fun e => ω ⟨z, e⟩)
        (.inr (.inl k)) u := by
      rcases u with (s | j | t)
      · cases s <;> exact haW.elim
      · exact ⟨j, haW, Setoid.refl' _ _⟩
      · exact haW
    have hkv := ((C.stages z).net.conn _).trans' hku (Network.conn_of_mem_members he hu hv)
    rcases v with (s | j | t)
    · cases s
      · exact (hm z k hk (.inl hkv)).elim
      · exact (hm z k hk (.inr hkv)).elim
    · exact hc z k j hk hkv
    · exact ⟨k, hk, hkv⟩
  have h := Network.mem_of_conn hw hx (show C.termMap (.inr i) ∈ W from hi)
  rcases x with b | j
  · cases b <;> exact h.elim
  · exact ⟨j, h, rfl⟩

/-- Every observed hit witnesses local activity at some stage. -/
theorem chainGlobalHit_subset_localActivity (C : SerialChain (Fin 6)) (i : Fin 6) :
    {ω | chainGlobalHit C i ω} ⊆ {ω | chainLocalActivity C i ω} := by
  rintro ω ⟨x, hx, hc⟩
  by_contra hn
  have hm (z : Fin C.len) : ¬(C.stages z).hitsEnd i (fun e => ω ⟨z, e⟩) :=
    fun h => hn ⟨z, .inl h⟩
  obtain ⟨j, rfl, rfl⟩ := closed_probes C ω (· = i) (by rintro z _ rfl; exact hm z)
    (by
      rintro z _ j rfl h
      by_contra hne
      exact hn ⟨z, .inr ⟨j, Ne.symm hne, h, hm z, misses_of_conn (hm z) h⟩⟩) rfl hc
  exact hx rfl

/-- Local activity increases with the configuration, even though a free pair can disappear. -/
theorem isUpperSet_chainLocalActivity (C : SerialChain (Fin 6)) (i : Fin 6) :
    IsUpperSet {ω | chainLocalActivity C i ω} := by
  rintro ω ω' h ⟨z, hz⟩
  have hle : (fun e => ω ⟨z, e⟩) ≤ fun e => ω' ⟨z, e⟩ := fun e => h ⟨z, e⟩
  refine ⟨z, ?_⟩
  rcases hz with hi | ⟨j, hij, hc, _⟩
  · exact .inl ((C.stages z).isUpperSet_hitsEnd i hle hi)
  · by_cases hi : (C.stages z).hitsEnd i (fun e => ω' ⟨z, e⟩)
    · exact .inl hi
    have hconn := (C.stages z).net.conn_mono hle hc
    exact .inr ⟨j, hij, hconn, hi, misses_of_conn hi hconn⟩

private def twoBreaks (C : SerialChain (Fin 6)) : Set (C.Edge → Bool) :=
  {ω | ∃ z w : Fin C.len, z ≠ w ∧ (fun e => ω ⟨z, e⟩) ∈ (C.stages z).breakEvent ∧
    (fun e => ω ⟨w, e⟩) ∈ (C.stages w).breakEvent}

private theorem hidden_activity {ω : C.Edge → Bool} {i : Fin 6} (hj : chainLocalActivity C i ω)
    (hg : ¬chainGlobalHit C i ω) : ω ∈ twoBreaks C := by
  obtain ⟨z, hz | ⟨j, hij, hc, _⟩⟩ := hj
  · obtain ⟨k, hk⟩ : ∃ k, C.toNetwork.conn ω (.inr (.inl i)) (.inl k) := by
      rcases hz with hl | hr
      · exact ⟨z.castSucc, C.conn_embedVert z ω hl⟩
      · exact ⟨z.succ, C.conn_embedVert z ω hr⟩
    have hl : ¬∀ w : Fin C.len, w.val < k.val → (fun e => ω ⟨w, e⟩) ∉ (C.stages w).breakEvent :=
      fun hn => hg ⟨.inl false, Sum.inl_ne_inr, (C.toNetwork.conn ω).trans' hk
        ((C.toNetwork.conn ω).symm' (C.conn_junctions_of_intact_range ω (Fin.zero_le k)
          (fun w _ hw => hn w hw)))⟩
    have hr : ¬∀ w : Fin C.len, k.val ≤ w.val → (fun e => ω ⟨w, e⟩) ∉ (C.stages w).breakEvent :=
      fun hn => hg ⟨.inl true, Sum.inl_ne_inr, (C.toNetwork.conn ω).trans' hk
        (C.conn_junctions_of_intact_range ω (Fin.le_last k) (fun w hw _ => hn w hw))⟩
    push Not at hl hr
    obtain ⟨a, ha, hba⟩ := hl
    obtain ⟨b, hb, hbb⟩ := hr
    exact ⟨a, b, (show a < b from ha.trans_le hb).ne, hba, hbb⟩
  · exact (hg ⟨.inr j, fun h => hij (Sum.inr.inj h).symm, C.conn_embedVert z ω hc⟩).elim

private theorem prob_twoBreaks_le (C : SerialChain (Fin 6)) :
    bernProb C.toBias (twoBreaks C) ≤ (∑ z, (C.stages z).breakProb) ^ 2 := by
  let E (p : Fin C.len × Fin C.len) := {ω : C.Edge → Bool | p.1 ≠ p.2 ∧
    (fun e => ω ⟨p.1, e⟩) ∈ (C.stages p.1).breakEvent ∧
    (fun e => ω ⟨p.2, e⟩) ∈ (C.stages p.2).breakEvent}
  have hs : twoBreaks C ⊆ ⋃ p, E p := fun _ ⟨z, w, h⟩ => Set.mem_iUnion.mpr ⟨(z, w), h⟩
  refine (bernProb_mono C.isBias_toBias hs).trans ((bernProb_iUnion_le C.isBias_toBias E).trans ?_)
  rw [sq, sum_mul_sum, Fintype.sum_prod_type]
  refine sum_le_sum fun z _ => sum_le_sum fun w _ => ?_
  by_cases hne : z = w
  · rw [show E (z, w) = ∅ from Set.eq_empty_of_forall_notMem fun _ h => h.1 hne, bernProb_empty]
    exact mul_nonneg (bernProb_nonneg (C.stages z).isBias _) (bernProb_nonneg (C.stages w).isBias _)
  · refine le_trans ?_ (C.bernProb_two_stages hne (· ∈ (C.stages z).breakEvent)
      (· ∈ (C.stages w).breakEvent)).le
    exact bernProb_mono C.isBias_toBias fun _ h => h.2

/-- The invisible part of local activity has relative cost at most the square of the ratio. -/
theorem localActivity_gap (hC : chainLawEight C = μ) (hA : 0 < massA μ) (i : Fin 6) :
    bernProb C.toBias {ω | chainLocalActivity C i ω} - probeHitProb μ i ≤
      bernProb C.toBias {ω | chainLocalActivity C i ω} * ratioRho μ ^ 2 := by
  let J := {ω | chainLocalActivity C i ω}
  let G := {ω | chainGlobalHit C i ω}
  have hl : IsLowerSet (twoBreaks C) := by
    rintro _ _ h ⟨z, w, hne, hz, hw⟩
    exact ⟨z, w, hne, (C.stages z).isLowerSet_breakEvent (fun e => h ⟨z, e⟩) hz,
      (C.stages w).isLowerSet_breakEvent (fun e => h ⟨w, e⟩) hw⟩
  have hh := bernCov_nonpos C.isBias_toBias
    (isUpperSet_chainLocalActivity C i).monotone_indicator_one hl.antitone_indicator_one
  rw [bernCov_indicator_one, sub_nonpos] at hh
  have hs : J \ G ⊆ J ∩ twoBreaks C := fun _ h => ⟨h.1, hidden_activity h.1 h.2⟩
  have he := bernProb_inter_add_bernProb_diff C.toBias J G
  rw [Set.inter_eq_right.2 (chainGlobalHit_subset_localActivity C i)] at he
  rw [probeHitProb_eq_bernProb hC]
  change bernProb C.toBias J - bernProb C.toBias G ≤ _
  rw [show bernProb C.toBias J - bernProb C.toBias G = bernProb C.toBias (J \ G) from
    sub_eq_iff_eq_add'.mpr he.symm]
  exact ((bernProb_mono C.isBias_toBias hs).trans hh).trans (mul_le_mul_of_nonneg_left
    ((prob_twoBreaks_le C).trans (pow_le_pow_left₀ (sum_nonneg fun z _ =>
      bernProb_nonneg (C.stages z).isBias _) (sum_breakProb_le_rho hC hA) 2))
    (bernProb_nonneg C.isBias_toBias _))

end Percolation.BondChain
