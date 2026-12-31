/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Freeze.Word

/-!
# Reachability and ignored atoms

Opening edges between reached vertices cannot change an unreached component. Strict lower
cuts of the freeze time can be read directly from the ordinary configuration. Thus atoms
below their freeze times can be added without changing any earlier time. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Finset

namespace Percolation.Influence.BondExponent

variable {V E : Type*} [Fintype V] (G : Network V E) (eqv : Setoid V)
  {O P : E → Bool} {x y : V} {s s' : ℝ}

/-- Opening more edges can only enlarge a component. -/
theorem wbRank_mono (h : O ≤ P) (x : V) : wbRank G eqv O x ≤ wbRank G eqv P x := by
  classical
  refine card_le_card fun q hq => mem_filter.mpr ⟨mem_univ _, ?_⟩
  exact (sup_le_sup_left (G.conn_mono h) eqv) (mem_filter.mp hq).2

variable (a b : V)

/-- Reaching a vertex persists under more openings or a lower threshold. -/
theorem wbReached_mono (h : O ≤ P) (hs : s' ≤ s) (hx : wbReached G eqv a b O s x) :
    wbReached G eqv a b P s' x := by
  have hp := sup_le_sup_left (G.conn_mono h) eqv
  exact hx.imp (fun ha => hp ha) fun h' => h'.imp (fun hb => hp hb) fun hr =>
    hs.trans (hr.trans (sub_le_sub (Nat.cast_le.mpr (wbRank_mono G eqv h x)) le_rfl))

/-- The all-endpoints test is monotone with the same conventions. -/
theorem wbEdge_mono {e : E} (h : O ≤ P) (hs : s' ≤ s) (he : wbEdge G eqv a b O s e) :
    wbEdge G eqv a b P s' e := fun x hx => wbReached_mono G eqv a b h hs (he x hx)

private theorem reached_congr (hr : ∀ z, (eqv ⊔ G.conn O) x z ↔ (eqv ⊔ G.conn P) y z) :
    wbReached G eqv a b O s x ↔ wbReached G eqv a b P s y := by
  classical
  simp only [wbReached, wbRank, hr]

/-- Reaching a vertex is a property of its whole component. -/
theorem wbReached_of_rel (h : (eqv ⊔ G.conn O) x y) :
    wbReached G eqv a b O s x ↔ wbReached G eqv a b O s y := by
  let R := eqv ⊔ G.conn O
  exact reached_congr G eqv a b fun _ => ⟨R.trans' (R.symm' h), R.trans' h⟩

/-- Opening any family of reached edges preserves the component of an unreached vertex. -/
theorem wb_component_of_not_reached (hx : ¬wbReached G eqv a b O s x)
    (hP : ∀ e, P e = true → wbEdge G eqv a b O s e) (y : V) :
    (eqv ⊔ G.conn (O ⊔ P)) x y ↔ (eqv ⊔ G.conn O) x y := by
  rw [Network.conn_sup, ← sup_assoc]
  let R := eqv ⊔ G.conn O
  have h : R ⊔ G.conn P ≤ Setoid.ker (R x) := by
    refine sup_le (fun u v huv => Setoid.ker_def.mpr (propext
      ⟨fun hu => R.trans' hu huv, fun hv => R.trans' hv (R.symm' huv)⟩)) ?_
    refine Setoid.eqvGen_le fun u v ⟨e, he, hu, hv⟩ => Setoid.ker_def.mpr (propext ?_)
    have hnot (z : V) (hz : z ∈ G.members e) : ¬R x z := fun hxz =>
      hx ((wbReached_of_rel G eqv a b hxz).mpr (hP e he z hz))
    exact iff_of_false (hnot u hu) (hnot v hv)
  exact ⟨fun hxy => (Setoid.ker_def.mp (h hxy)).mp (R.refl' x),
    fun hxy => (le_sup_left : R ≤ R ⊔ G.conn P) hxy⟩

/-- Edges whose endpoints have all reached the threshold do not affect any reach test. -/
theorem wbReached_sup_of_wbEdge (hP : ∀ e, P e = true → wbEdge G eqv a b O s e) (x : V) :
    wbReached G eqv a b (O ⊔ P) s x ↔ wbReached G eqv a b O s x := by
  by_cases hx : wbReached G eqv a b O s x
  · exact iff_of_true (wbReached_mono G eqv a b le_sup_left le_rfl hx) hx
  · exact reached_congr G eqv a b (wb_component_of_not_reached G eqv a b hx hP)

private theorem exists_search_gap (w : List (E × ℝ)) {v t : ℝ} (h : v < t) :
    ∃ u, v < u ∧ u ≤ t ∧ wbOpen w v ≤ wbOpen w u := by
  let S := insert t ((w.map Prod.snd).toFinset.filter (v < ·))
  have ht : t ∈ S := mem_insert_self ..
  have hn : S.Nonempty := ⟨t, ht⟩
  have hmin : v < S.min' hn := by
    rcases mem_insert.mp (min'_mem S hn) with h' | h'
    · exact h.trans_eq h'.symm
    · exact (mem_filter.mp h').2
  obtain ⟨u, hvu, hu⟩ := exists_between hmin
  refine ⟨u, hvu, hu.le.trans (min'_le S _ ht), fun e => Bool.le_iff_imp.mpr fun he => ?_⟩
  obtain ⟨p, hp, rfl, hv⟩ := wbOpen_eq_true.mp he
  refine wbOpen_eq_true.mpr ⟨p, hp, rfl, hu.trans_le (min'_le S _ ?_)⟩
  exact mem_insert_of_mem (mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨p, hp, rfl⟩), hv⟩)

/-- At a nonnegative level, strict survival is exactly the ordinary search test below the cut.
Finiteness of the word supplies a gap to the next larger mark. -/
theorem lt_wbFreezeTime_iff (L : ℝ) (w : List (E × ℝ)) (e : E) {v : ℝ} (hv : 0 ≤ v) :
    v < wbFreezeTime G eqv a b L w e ↔ v < Real.exp (-L) ∧
      wbEdge G eqv a b (wbOpen w v) (bThresh ^ 2 * Real.exp (2 * L)) e := by
  rw [wbFreezeTime_def]
  constructor
  · intro h
    obtain ⟨u, hu, hvu⟩ := exists_lt_of_lt_csSup (Set.union_nonempty.mpr
      (Or.inr (Set.singleton_nonempty _))) h
    rcases hu with ⟨_, ht, he⟩ | rfl
    · exact ⟨hvu.trans_le ht, wbEdge_mono G eqv a b (wbOpen_anti_v w hvu.le) le_rfl he⟩
    · exact (hvu.not_ge hv).elim
  · rintro ⟨ht, he⟩
    obtain ⟨u, hvu, hu, ho⟩ := exists_search_gap w ht
    refine lt_csSup_of_lt ⟨Real.exp (-L), ?_⟩
      (.inl ⟨hv.trans hvu.le, hu, wbEdge_mono G eqv a b ho le_rfl he⟩) hvu
    rintro z (⟨_, hz, _⟩ | rfl)
    · exact hz
    · exact (Real.exp_pos _).le

/-- Increasing the age decreases every freeze time. -/
theorem wbFreezeTime_anti_L (w : List (E × ℝ)) {l L : ℝ} (hl : l ≤ L) (e : E) :
    wbFreezeTime G eqv a b L w e ≤ wbFreezeTime G eqv a b l w e := by
  by_contra! h
  have hv := wbFreezeTime_nonneg G eqv a b l w e
  obtain ⟨ht, he⟩ := (lt_wbFreezeTime_iff G eqv a b L w e hv).mp h
  refine lt_irrefl _ ((lt_wbFreezeTime_iff G eqv a b l w e hv).mpr
    ⟨ht.trans_le (Real.exp_le_exp.mpr (neg_le_neg hl)), wbEdge_mono G eqv a b le_rfl ?_ he⟩)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by gcongr)) (sq_nonneg _)

/-- Appending atoms strictly below their old freeze times preserves the times at all
smaller ages as well. The appended edges need not be distinct. -/
theorem wbFreezeTime_append_of_frozen {L l : ℝ} (hl : l ≤ L) (w z : List (E × ℝ))
    (hz : ∀ p ∈ z, p.2 < wbFreezeTime G eqv a b L w p.1) :
    wbFreezeTime G eqv a b l (w ++ z) = wbFreezeTime G eqv a b l w := by
  funext e
  refine eq_of_forall_lt_iff fun v => ?_
  rcases lt_or_ge v 0 with hv | hv
  · exact iff_of_true (hv.trans_le (wbFreezeTime_nonneg G eqv a b l _ e))
      (hv.trans_le (wbFreezeTime_nonneg G eqv a b l _ e))
  rw [lt_wbFreezeTime_iff G eqv a b _ _ _ hv, lt_wbFreezeTime_iff G eqv a b _ _ _ hv,
    wbOpen_append]
  refine and_congr_right fun _ => forall₂_congr fun x _ =>
    wbReached_sup_of_wbEdge G eqv a b (fun f hf => ?_) x
  obtain ⟨p, hp, rfl, hvp⟩ := wbOpen_eq_true.mp hf
  exact ((lt_wbFreezeTime_iff G eqv a b l w p.1 hv).mp
    (hvp.trans ((hz p hp).trans_le (wbFreezeTime_anti_L G eqv a b w hl p.1)))).2

/-- Adding only omitted atoms leaves the exposed configuration unchanged. -/
theorem wbExposed_append_of_frozen {L : ℝ} (w z : List (E × ℝ))
    (hz : ∀ p ∈ z, p.2 < wbFreezeTime G eqv a b L w p.1) :
    wbExposed G eqv a b L (w ++ z) = wbExposed G eqv a b L w := by
  funext e
  rw [Bool.eq_iff_iff, wbExposed_eq_true, wbExposed_eq_true,
    wbFreezeTime_append_of_frozen G eqv a b le_rfl w z hz]
  constructor
  · rintro ⟨p, hp, rfl, ht⟩
    exact ⟨p, (List.mem_append.mp hp).resolve_right fun h => (hz p h).not_ge ht, rfl, ht⟩
  · rintro ⟨p, hp, rfl, ht⟩
    exact ⟨p, List.mem_append_left _ hp, rfl, ht⟩

/-- If a new atom on `e` reaches the old freeze time, some atom on `e` is exposed in the
new word. A maximal new mark suffices even when several marks are tied. -/
theorem wbExposed_append_of_ge {L : ℝ} (w z : List (E × ℝ)) {e : E}
    (he : ∀ p ∈ z, p.1 = e) (hz : ∃ p ∈ z, p.2 ≥ wbFreezeTime G eqv a b L w e) :
    wbExposed G eqv a b L (w ++ z) e = true := by
  classical
  obtain ⟨p, hp, ht⟩ := hz
  obtain ⟨q, hq, hmax⟩ := z.toFinset.exists_max_image Prod.snd ⟨p, List.mem_toFinset.mpr hp⟩
  have hq' := List.mem_toFinset.mp hq
  refine (wbExposed_eq_true G eqv a b).mpr ⟨q, List.mem_append_right _ hq', he q hq', ?_⟩
  have hle := ht.trans (hmax p (List.mem_toFinset.mpr hp))
  have hv := (wbFreezeTime_nonneg G eqv a b L w e).trans hle
  refine le_of_not_gt fun h => hle.not_gt ?_
  rw [lt_wbFreezeTime_iff G eqv a b _ _ _ hv,
    wbOpen_append_of_le w z (fun r hr => hmax r (List.mem_toFinset.mpr hr))] at h
  exact (lt_wbFreezeTime_iff G eqv a b L w e hv).mpr h

end Percolation.Influence.BondExponent
