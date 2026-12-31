/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Realize.Network

/-!
# Views of the ordered-name network

See `GUIDE.md` §10. Exterior terminals can be eliminated from a port view without changing its
connectivity. Thus each cut probability is a sum over tuples of nonempty words on the direct
graph.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteRuler

open SiteRegister

/-- **Induced-subgraph contact characterization with outputs.**
In `rulerContactExp` (with distinct same-group ports `x₀ ≠ y₀`, `x₀.1 = y₀.1`), two distinct ports
`p₁ ≠ p₂` are adjacent in the projected port-contact graph (including paths through `L`) iff either
`p₁.1 = p₂.1` and `W p₁, W p₂` contain distinct names, or `Facing p₁ p₂` and `W p₁, W p₂` contain
names whose `rankSignZ` equals the shift from `p₁` to `p₂`. In particular, output terminals in `L`
add no new connections between ports. -/
theorem ruler_viewObs_port_conn_iff (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (hg : x₀.1 = y₀.1) (thresh : L → Fin (k + 1))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (S : Finset Port18) (W : (i : Fin 18) → Finset (Fin k))
    (hW : ∀ i, (W i).Nonempty) (p₁ p₂ : Port18) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
    let directG : SimpleGraph Port18 := SimpleGraph.fromRel fun a b =>
      (a.1 = b.1 ∧ a ≠ b ∧ ∃ c₁ ∈ W (port18Equiv a), ∃ c₂ ∈ W (port18Equiv b), c₁ ≠ c₂) ∨
      (Facing a b ∧ ∃ c₁ ∈ W (port18Equiv a), ∃ c₂ ∈ W (port18Equiv b),
        b = matePort a b.1 (rankSignZ c₁ c₂))
    (ce.viewObs () (S.map port18Equiv.toEmbedding) W).2
        (.inr (port18Equiv p₁)) (.inr (port18Equiv p₂)) ↔
      siteConn directG (fun p => decide (p ∈ S)) p₁ p₂ := by
  classical
  have _ := hW
  dsimp only
  change ((rulerContactExp k hk x₀ y₀ thresh t ht0 ht1).viewObs ()
      (S.map port18Equiv.toEmbedding) W).2
      (.inr (port18Equiv p₁)) (.inr (port18Equiv p₂)) ↔
    siteConn (rulerDirectGraph W) (fun p => decide (p ∈ S)) p₁ p₂
  set ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
  set SFin : Finset (Fin 18) := S.map port18Equiv.toEmbedding
  set openV : L ⊕ Fin 18 → Bool := Sum.elim (fun _ => true) (fun i => decide (i ∈ SFin))
  set openS : Port18 → Bool := fun p => decide (p ∈ S)
  rw [ce.viewObs_rel_iff () SFin W]
  have hmemSFin (i : Fin 18) : i ∈ SFin ↔ port18Equiv.symm i ∈ S := by
    simp only [SFin, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨p, hp, rfl⟩; simpa using hp
    · intro h; exact ⟨port18Equiv.symm i, h, port18Equiv.apply_symm_apply i⟩
  constructor
  · intro h
    let Q : Setoid (L ⊕ Port18) :=
      { r := fun u v => match u, v with
          | .inl l₁, .inl l₂ => l₁ = l₂
          | .inr a, .inr b => siteConn (rulerDirectGraph W) openS a b
          | _, _ => False
        iseqv :=
          ⟨fun u => by cases u <;> [rfl; exact Setoid.refl' _ _],
           fun {u v} h => by
            cases u <;> cases v
            · exact h.symm
            · exact h.elim
            · exact h.elim
            · exact Setoid.symm' _ h,
           fun {u v w} h1 h2 => by
            cases u <;> cases v <;> cases w
            · exact h1.trans h2
            · exact h2.elim
            · exact h1.elim
            · exact h1.elim
            · exact h1.elim
            · exact h1.elim
            · exact h2.elim
            · exact Setoid.trans' _ h1 h2⟩ }
    let proj : L ⊕ Fin 18 → L ⊕ Port18 := fun u => match u with
      | .inr i => .inr (port18Equiv.symm i)
      | .inl l =>
          if x₀ ∈ S ∧ ∃ c ∈ W (port18Equiv x₀), c.val < (thresh l).val then .inr x₀
          else if y₀ ∈ S ∧ ∃ c ∈ W (port18Equiv y₀), (thresh l).val ≤ c.val then .inr y₀
          else .inl l
    have hInlInr : ∀ (l : L) (i : Fin 18), openV (.inr i) = true →
        (ce.contactGraph () W).Adj (.inl l) (.inr i) → Q.r (proj (.inl l)) (proj (.inr i)) := by
      intro l i hv hadj
      have hiS : port18Equiv.symm i ∈ S := (hmemSFin i).1 (by simpa [openV] using hv)
      obtain ⟨c, hcW, hcond⟩ :=
        (ruler_contactGraph_adj_inl_inr_iff k hk x₀ y₀ thresh ht0 ht1 W l i).1 hadj
      rcases hcond with ⟨hix, hcl⟩ | ⟨hiy, hcl⟩
      · have hcondX : x₀ ∈ S ∧ ∃ c' ∈ W (port18Equiv x₀), c'.val < (thresh l).val :=
          ⟨hix ▸ hiS, c, by simpa [← hix] using hcW, hcl⟩
        dsimp only [proj]
        rw [ite_eq_left_iff.2 (fun hn => absurd hcondX hn), hix]
      · have hcondY : y₀ ∈ S ∧ ∃ c' ∈ W (port18Equiv y₀), (thresh l).val ≤ c'.val :=
          ⟨hiy ▸ hiS, c, by simpa [← hiy] using hcW, hcl⟩
        dsimp only [proj]
        rw [hiy]
        by_cases hcondX : x₀ ∈ S ∧ ∃ c' ∈ W (port18Equiv x₀), c'.val < (thresh l).val
        · rw [ite_eq_left_iff.2 (fun hn => absurd hcondX hn)]
          obtain ⟨hxS, cx, hcxW, hcxl⟩ := hcondX
          have hne_c : cx ≠ c := fun heq => by omega
          have hadjD : (rulerDirectGraph W).Adj x₀ y₀ := by
            rw [rulerDirectGraph_adj_iff]
            exact .inl ⟨hg, hxy, cx, hcxW, c, by simpa [← hiy] using hcW, hne_c⟩
          exact .rel _ _ ⟨hadjD, by simp [openS, hxS], by simp [openS, hcondY.1]⟩
        · rw [ite_eq_right_iff.2 (fun hp => absurd hp hcondX),
            ite_eq_left_iff.2 (fun hn => absurd hcondY hn)]
    have hle : siteConn (ce.contactGraph () W) openV ≤ Q.comap proj := by
      refine Setoid.eqvGen_le fun a b ⟨hab, ha, hb⟩ => ?_
      change Q.r (proj a) (proj b)
      match a, b with
      | .inl l₁, .inl l₂ =>
        exact absurd hab (ruler_contactGraph_adj_inl_inl k hk x₀ y₀ thresh ht0 ht1 W l₁ l₂)
      | .inl l, .inr i => exact hInlInr l i hb hab
      | .inr i, .inl l => exact Q.iseqv.symm (hInlInr l i ha hab.symm)
      | .inr i, .inr j =>
        have hiS : port18Equiv.symm i ∈ S := (hmemSFin i).1 (by simpa [openV] using ha)
        have hjS : port18Equiv.symm j ∈ S := (hmemSFin j).1 (by simpa [openV] using hb)
        have hadjD := (ruler_contactGraph_adj_inr_inr_iff k hk x₀ y₀ thresh ht0 ht1 W i j).1 hab
        exact .rel _ _ ⟨hadjD, by simp [openS, hiS], by simp [openS, hjS]⟩
    have hq : Q.r (proj (.inr (port18Equiv p₁))) (proj (.inr (port18Equiv p₂))) := hle h
    have hq' : Q.r (.inr p₁) (.inr p₂) := by simpa only [proj, Equiv.symm_apply_apply] using hq
    exact hq'
  · intro h
    have hle : siteConn (rulerDirectGraph W) openS ≤
        (siteConn (ce.contactGraph () W) openV).comap (fun p => .inr (port18Equiv p)) := by
      refine Setoid.eqvGen_le fun a b ⟨hab, ha, hb⟩ => ?_
      have haS : a ∈ S := by simpa [openS] using ha
      have hbS : b ∈ S := by simpa [openS] using hb
      have hadjC : (ce.contactGraph () W).Adj (.inr (port18Equiv a)) (.inr (port18Equiv b)) :=
        (ruler_contactGraph_adj_inr_inr_iff k hk x₀ y₀ thresh ht0 ht1 W
          (port18Equiv a) (port18Equiv b)).2 (by simpa only [Equiv.symm_apply_apply] using hab)
      exact .rel _ _ ⟨hadjC, by simp [openV, hmemSFin, haS], by simp [openV, hmemSFin, hbS]⟩
    exact hle h

/-- No red port reaches a blue port in the active direct graph. -/
def directCutHolds {k : ℕ} (W : (i : Fin 18) → Finset (Fin k)) (c : RulerCut) : Prop :=
  ∀ r ∈ c.red, ∀ b ∈ c.blue, ¬siteConn (rulerDirectGraph W) (fun p => decide (p ∈ c.view)) r b

/-- An invariant of open edges is constant on each open component. -/
lemma siteConn_preserves_pred {V : Type*} {G : SimpleGraph V} {ω : V → Bool}
    {P : V → Prop} (hP : ∀ a b, G.Adj a b → ω a = true → ω b = true → (P a ↔ P b))
    {x y : V} (h : siteConn G ω x y) : P x ↔ P y := by
  let R : Setoid V :=
    { r := fun a b => P a ↔ P b
      iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ }
  have hle : siteConn G ω ≤ R := Setoid.eqvGen_le fun a b ⟨hab, ha, hb⟩ => hP a b hab ha hb
  exact hle h

/-- A colouring preserved on active edges certifies a cut. -/
lemma directCutHolds_of_edge_preserves {k : ℕ} {W : (i : Fin 18) → Finset (Fin k)}
    {c : RulerCut} (P : Port18 → Prop)
    (hP : ∀ a b, (rulerDirectGraph W).Adj a b → a ∈ c.view → b ∈ c.view → (P a ↔ P b))
    (hred : ∀ r ∈ c.red, P r) (hblue : ∀ b ∈ c.blue, ¬P b) :
    directCutHolds W c := fun r hr b hb hconn => by
  have hiff := siteConn_preserves_pred (P := P)
    (fun a b hab ha hb => hP a b hab (by simpa using ha) (by simpa using hb)) hconn
  exact hblue b hb (hiff.1 (hred r hr))

open scoped Classical in
/-- Expand a cut probability over tuples of nonempty words. -/
lemma ruler_cutProb_eq_sum (k : ℕ) (hk : 0 < k) {L : Type} {x₀ y₀ : Port18}
    (hxy : x₀ ≠ y₀) (hg : x₀.1 = y₀.1) (thresh : L → Fin (k + 1))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (c : RulerCut) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
    cutProb ce c =
      ∑ W : (i : Fin 18) → Finset (Fin k) with (∀ i, (W i).Nonempty),
        (∏ i : Fin 18, ce.activeWordProb () i (W i)) * if directCutHolds W c then 1 else 0 := by
  dsimp only
  let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
  have hcut : cutProb ce c =
      ∑ W : (i : Fin 18) → Finset (Fin k),
        (∏ i : Fin 18, ce.activeWordProb () i (W i)) *
          if c.holds (ce.viewObs () c.viewFin W) then 1 else 0 := by
    change ∑ _z : Unit, (1 : ℝ) * condCutProb ce c () = _
    simp only [Fintype.sum_unique, one_mul]
    rfl
  rw [hcut, ← sum_filter_add_sum_filter_not univ (fun W : Fin 18 → Finset (Fin k) =>
    ∀ i, (W i).Nonempty)]
  have hzero : ∑ W : Fin 18 → Finset (Fin k) with ¬∀ i, (W i).Nonempty,
      (∏ i : Fin 18, ce.activeWordProb () i (W i)) *
        (if c.holds (ce.viewObs () c.viewFin W) then 1 else 0) = 0 := by
    refine sum_eq_zero fun W hW => ?_
    have hnot : ¬∀ i, (W i).Nonempty := (mem_filter.1 hW).2
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have hp0 : ce.activeWordProb () i₀ (W i₀) = 0 := by
      have hne : ¬(W i₀).Nonempty := not_nonempty_iff_eq_empty.2 hi₀
      change (if (W i₀).Nonempty then ce.wordWeight () i₀ (W i₀) / t else 0) = 0
      exact ite_eq_right_iff.2 fun h => absurd h hne
    rw [prod_eq_zero (mem_univ i₀) hp0, zero_mul]
  rw [hzero, add_zero]
  refine sum_congr rfl fun W hW => ?_
  have hall : ∀ i, (W i).Nonempty := (mem_filter.1 hW).2
  congr 1
  have hiff : c.holds (ce.viewObs () c.viewFin W) ↔ directCutHolds W c := by
    refine forall₂_congr fun r _ => forall₂_congr fun b _ => not_congr ?_
    exact ruler_viewObs_port_conn_iff k hk hxy hg thresh ht0 ht1 c.view W hall r b
  by_cases h : directCutHolds W c
  · rw [ite_eq_left_iff.2 (fun hn => absurd (hiff.2 h) hn),
      ite_eq_left_iff.2 (fun hn => absurd h hn)]
  · rw [ite_eq_right_iff.2 (fun hp => absurd (hiff.1 hp) h),
      ite_eq_right_iff.2 (fun hp => absurd hp h)]

/-- The product weights of nonempty words sum to one. -/
lemma ruler_sum_prod_activeWordProb_nonempty (k : ℕ) (hk : 0 < k) {L : Type}
    (x₀ y₀ : Port18) (thresh : L → Fin (k + 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
    ∑ W : (i : Fin 18) → Finset (Fin k) with (∀ i, (W i).Nonempty),
      ∏ i : Fin 18, ce.activeWordProb () i (W i) = 1 := by
  dsimp only
  let ce := rulerContactExp k hk x₀ y₀ thresh t ht0 ht1
  let awp : Fin 18 → Finset (Fin k) → ℝ := fun i w => ce.activeWordProb () i w
  change ∑ W : Fin 18 → Finset (Fin k) with (∀ i, (W i).Nonempty), ∏ i, awp i (W i) = 1
  have htot : ∑ W : Fin 18 → Finset (Fin k), ∏ i : Fin 18, awp i (W i) = 1 := by
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun i _ => ce.sum_activeWordProb () i ht0
  rw [← sum_filter_add_sum_filter_not univ (fun W : Fin 18 → Finset (Fin k) =>
    ∀ i, (W i).Nonempty)] at htot
  have hzero : ∑ W : Fin 18 → Finset (Fin k) with ¬∀ i, (W i).Nonempty,
      ∏ i : Fin 18, awp i (W i) = 0 := by
    refine sum_eq_zero fun W hW => ?_
    have hnot : ¬∀ i, (W i).Nonempty := (mem_filter.1 hW).2
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have hp0 : awp i₀ (W i₀) = 0 := by
      have hne : ¬(W i₀).Nonempty := not_nonempty_iff_eq_empty.2 hi₀
      change (if (W i₀).Nonempty then ce.wordWeight () i₀ (W i₀) / t else 0) = 0
      exact ite_eq_right_iff.2 fun h => absurd h hne
    exact prod_eq_zero (mem_univ i₀) hp0
  linarith

end Percolation.SiteRuler
