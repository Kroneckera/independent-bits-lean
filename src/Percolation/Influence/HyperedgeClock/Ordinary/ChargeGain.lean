/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.Charge

/-!
# The charge gain on insertion of one hyperedge atom

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-! We only track the two components witnessing qualification. All other old atoms
pay at least their old charge; there is no need to enumerate the other components. -/

variable (G : Network V E) (eqv : Setoid V) (a b : V) {s : ℝ} {m : ℕ} (π : Fin m → E) (e : E)

private abbrev joined (π : Fin m → E) := eqv ⊔ G.conn (occupied π)

private abbrev terminal (π : Fin m → E) (u : V) :=
  joined G eqv π u a ∨ joined G eqv π u b

omit [Fintype E] in
private theorem joined_insert_mono : joined G eqv π ≤ joined G eqv (Fin.cons e π) := by
  refine sup_le_sup_left (G.conn_mono fun f => Bool.le_iff_imp.mpr fun hf => ?_) _
  obtain ⟨j, rfl⟩ := (of_decide_eq_true hf : ∃ j, π j = f)
  exact decide_eq_true ⟨j.succ, Fin.cons_succ _ _ _⟩

omit [Fintype E] in
private theorem joined_insert_ports {u v : V} (hu : u ∈ G.members e) (hv : v ∈ G.members e) :
    joined G eqv (Fin.cons e π) u v := by
  have ho : occupied (Fin.cons e π : Fin (m + 1) → E) e = true :=
    decide_eq_true ⟨0, Fin.cons_zero _ _⟩
  exact (le_sup_right : G.conn _ ≤ joined G eqv (Fin.cons e π))
    (Network.conn_of_mem_members ho hu hv)

omit [Fintype E] in
private theorem compAtoms_lift {u v : V} (h : joined G eqv (Fin.cons e π) u v)
    {k : Fin m} (hk : k ∈ compAtoms G eqv π v) : k.succ ∈ compAtoms G eqv (Fin.cons e π) u := by
  obtain ⟨x, hx, hvx⟩ := (mem_compAtoms G eqv π v k).mp hk
  exact (mem_compAtoms G eqv _ _ _).mpr ⟨x, by simpa only [Fin.cons_succ] using hx,
    Setoid.trans' _ h (joined_insert_mono G eqv π e hvx)⟩

omit [Fintype E] in
private theorem terminal_lift {u v : V} (h : joined G eqv (Fin.cons e π) u v)
    (ht : terminal G eqv a b π v) : terminal G eqv a b (Fin.cons e π) u :=
  ht.imp (fun hv => Setoid.trans' _ h (joined_insert_mono G eqv π e hv))
    (fun hv => Setoid.trans' _ h (joined_insert_mono G eqv π e hv))

private theorem charge_succ_mono (hs : 0 ≤ s) (k : Fin m) :
    atomCharge G eqv a b s π k ≤ atomCharge G eqv a b s (Fin.cons e π) k.succ := by
  classical
  by_cases hk : (G.members (π k)).Nonempty
  · obtain ⟨x, hx⟩ := hk
    have h : k ∈ compAtoms G eqv π x := (mem_compAtoms G eqv π x k).mpr
      ⟨x, hx, Setoid.refl' _ _⟩
    have lift : ∀ {j}, j ∈ compAtoms G eqv π x →
        j.succ ∈ compAtoms G eqv (Fin.cons e π) x :=
      fun h => compAtoms_lift G eqv π e (Setoid.refl' _ _) h
    have hl : (compAtoms G eqv π x).card ≤ (compAtoms G eqv (Fin.cons e π) x).card :=
      card_le_card_of_injOn Fin.succ (fun _ hi => lift hi) (Fin.succ_injective _).injOn
    have hp : 0 < ((compAtoms G eqv π x).card : ℝ) := by
      exact_mod_cast card_pos.mpr ⟨k, h⟩
    rw [atomCharge_of_mem G eqv a b s π h, atomCharge_of_mem G eqv a b s _ (lift h)]
    split_ifs with h₁ h₂ h₃
    · exact le_rfl
    · exact (h₂ (terminal_lift G eqv a b π e (Setoid.refl' _ _) h₁)).elim
    · exact max_le (sub_le_self _ (div_nonneg hs hp.le)) zero_le_one
    · exact max_le_max (sub_le_sub le_rfl (div_le_div_of_nonneg_left hs hp
        (by exact_mod_cast hl))) le_rfl
  · rw [atomCharge, ite_eq_right hk]
    exact atomCharge_nonneg G eqv a b _ _ _

/-- A subset of the atoms in a new component loses at most one threshold in total. -/
private theorem new_charge_lower (hs : 0 < s) (T : Finset (Fin m)) {u : V}
    (hl : ∀ k ∈ T, k.succ ∈ compAtoms G eqv (Fin.cons e π) u) :
    (T.card : ℝ) - s ≤ ∑ k ∈ T, atomCharge G eqv a b s (Fin.cons e π) k.succ := by
  classical
  let y : ℝ := (compAtoms G eqv (Fin.cons e π) u).card
  have hy : (T.card : ℝ) ≤ y := by
    unfold y
    exact_mod_cast card_le_card_of_injOn Fin.succ (fun i hi => hl i hi) (Fin.succ_injective _).injOn
  calc
    _ ≤ (T.card : ℝ) * (1 - s / y) := by
      rw [mul_sub, mul_one]
      refine sub_le_sub le_rfl ?_
      have hy0 : 0 ≤ y := (Nat.cast_nonneg _).trans hy
      refine (mul_le_mul_of_nonneg_right hy (div_nonneg hs.le hy0)).trans ?_
      rcases hy0.eq_or_lt with h | h
      · rw [← h, zero_mul]; exact hs.le
      · rw [mul_div_cancel₀ _ h.ne']
    _ = ∑ _k ∈ T, (1 - s / y) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun k hk => ?_
      rw [atomCharge_of_mem G eqv a b s _ (hl k hk)]
      split_ifs
      · exact sub_le_self _ (div_nonneg hs.le (Nat.cast_nonneg _))
      · exact le_max_left _ _

private noncomputable def gains (s : ℝ) (k : Fin m) : ℝ :=
  atomCharge G eqv a b s (Fin.cons e π) k.succ - atomCharge G eqv a b s π k

private theorem gains_subset (hs : 0 ≤ s) (T : Finset (Fin m)) :
    (∑ k ∈ T, atomCharge G eqv a b s (Fin.cons e π) k.succ) -
      (∑ k ∈ T, atomCharge G eqv a b s π k) ≤ ∑ k, gains G eqv a b π e s k := by
  rw [← sum_sub_distrib]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ =>
    sub_nonneg.mpr (charge_succ_mono G eqv a b π e hs k)

private theorem gains_terminal (hs : 0 < s) {u : V} (ht : ¬terminal G eqv a b π u)
    (hy : s ≤ (vertCompMassOcc G eqv π u : ℝ)) (ht' : terminal G eqv a b (Fin.cons e π) u) :
    s ≤ ∑ k, gains G eqv a b π e s k := by
  classical
  refine le_trans ?_ (gains_subset G eqv a b π e hs.le (compAtoms G eqv π u))
  rw [sum_atomCharge_of_nonterm G eqv a b hs π ht hy, vertCompMassOcc_eq_card]
  have heq : ∀ k ∈ compAtoms G eqv π u,
      atomCharge G eqv a b s (Fin.cons e π) k.succ = 1 := fun k hk => by
    rw [atomCharge_of_mem G eqv a b s _ (compAtoms_lift G eqv π e (Setoid.refl' _ _) hk),
      ite_eq_left ht']
  rw [sum_congr rfl heq, sum_const, nsmul_eq_mul, mul_one, sub_sub_cancel]

private theorem gains_two (hs : 0 < s) {u v : V} (hu : u ∈ G.members e) (hv : v ∈ G.members e)
    (huv : ¬joined G eqv π u v) (htu : ¬terminal G eqv a b π u) (htv : ¬terminal G eqv a b π v)
    (hyu : s ≤ (vertCompMassOcc G eqv π u : ℝ)) (hyv : s ≤ (vertCompMassOcc G eqv π v : ℝ)) :
    s ≤ ∑ k, gains G eqv a b π e s k := by
  let T := compAtoms G eqv π u ∪ compAtoms G eqv π v
  have hl : ∀ k ∈ T, k.succ ∈ compAtoms G eqv (Fin.cons e π) u := by
    intro k hk
    rcases mem_union.mp hk with h | h
    · exact compAtoms_lift G eqv π e (Setoid.refl' _ _) h
    · exact compAtoms_lift G eqv π e (joined_insert_ports G eqv π e hu hv) h
  have hd := compAtoms_disjoint G eqv π huv
  refine le_trans ?_ (gains_subset G eqv a b π e hs.le T)
  refine le_trans ?_ (sub_le_sub (new_charge_lower G eqv a b π e hs T hl) le_rfl)
  unfold T
  rw [sum_union hd, card_union_of_disjoint hd, Nat.cast_add,
    sum_atomCharge_of_nonterm G eqv a b hs π htu hyu,
    sum_atomCharge_of_nonterm G eqv a b hs π htv hyv, vertCompMassOcc_eq_card,
    vertCompMassOcc_eq_card]
  exact le_of_eq (by ring)

omit [Fintype E] in
private theorem terminals_merge {u v : V} (hu : u ∈ G.members e) (hv : v ∈ G.members e)
    (huv : ¬joined G eqv π u v) (htu : terminal G eqv a b π u) (htv : terminal G eqv a b π v) :
    ¬joined G eqv π a b ∧ joined G eqv (Fin.cons e π) a b := by
  let R := joined G eqv π
  let R' := joined G eqv (Fin.cons e π)
  have hle : R ≤ R' := joined_insert_mono G eqv π e
  have h : R' u v := joined_insert_ports G eqv π e hu hv
  rcases htu with h₁ | h₁ <;> rcases htv with h₂ | h₂
  · exact (huv (R.trans' h₁ (R.symm' h₂))).elim
  · exact ⟨fun hab => huv (R.trans' (R.trans' h₁ hab) (R.symm' h₂)),
      R'.trans' (R'.symm' (hle h₁)) (R'.trans' h (hle h₂))⟩
  · exact ⟨fun hab => huv (R.trans' h₁ (R.symm' (R.trans' h₂ hab))),
      R'.trans' (R'.symm' (hle h₂)) (R'.trans' (R'.symm' h) (hle h₁))⟩
  · exact (huv (R.trans' h₁ (R.symm' h₂))).elim

open scoped Classical in
private theorem qualified_gain (hs : 0 < s) (hq : isQualOcc G eqv a b s π e) :
    s ≤ (∑ k, gains G eqv a b π e s k) ∨
      (¬joined G eqv π a b ∧ joined G eqv (Fin.cons e π) a b) := by
  obtain ⟨u, hu, v, hv, huv, h₁, h₂⟩ := hq
  rw [← or_assoc] at h₁ h₂
  have h := joined_insert_ports G eqv π e hu hv
  by_cases htu : terminal G eqv a b π u
  · by_cases htv : terminal G eqv a b π v
    · exact .inr (terminals_merge G eqv a b π e hu hv huv htu htv)
    · exact .inl (gains_terminal G eqv a b π e hs htv (h₂.resolve_left htv)
        (terminal_lift G eqv a b π e (Setoid.symm' _ h) htu))
  · by_cases htv : terminal G eqv a b π v
    · exact .inl (gains_terminal G eqv a b π e hs htu (h₁.resolve_left htu)
        (terminal_lift G eqv a b π e h htv))
    · exact .inl (gains_two G eqv a b π e hs hu hv huv htu htv
        (h₁.resolve_left htu) (h₂.resolve_left htv))

/-- Inserting one atom cannot lower the total charge. If the edge qualifies, the two
witness components release at least one threshold, or the terminal bonus does. -/
theorem totalCharge_insert_gain {sThr : ℝ} (hsThr : 0 ≤ sThr) {m : ℕ} (π : Fin m → E) (e : E) :
    totalCharge G eqv a b sThr π ≤ totalCharge G eqv a b sThr (Fin.cons e π) ∧
      ((∃ u ∈ G.members e, ∃ v ∈ G.members e,
          ¬(eqv ⊔ G.conn (occupied π)) u v ∧
          ((eqv ⊔ G.conn (occupied π)) u a ∨ (eqv ⊔ G.conn (occupied π)) u b ∨
            sThr ≤ (vertCompMassOcc G eqv π u : ℝ)) ∧
          ((eqv ⊔ G.conn (occupied π)) v a ∨ (eqv ⊔ G.conn (occupied π)) v b ∨
            sThr ≤ (vertCompMassOcc G eqv π v : ℝ))) →
        totalCharge G eqv a b sThr π + sThr ≤ totalCharge G eqv a b sThr (Fin.cons e π)) := by
  classical
  have hmon : (∑ k, atomCharge G eqv a b sThr π k) ≤
      ∑ k : Fin m, atomCharge G eqv a b sThr (Fin.cons e π) k.succ :=
    sum_le_sum fun k _ => charge_succ_mono G eqv a b π e hsThr k
  have hb : (if joined G eqv π a b then sThr else 0) ≤
      if joined G eqv (Fin.cons e π) a b then sThr else 0 := by
    split_ifs with h h'
    · exact le_rfl
    · exact (h' (joined_insert_mono G eqv π e h)).elim
    · exact hsThr
    · exact le_rfl
  have ha := atomCharge_nonneg G eqv a b sThr (Fin.cons e π) 0
  have hmain := add_le_add (hmon.trans (le_add_of_nonneg_left ha)) hb
  unfold totalCharge
  rw [Fin.sum_univ_succ]
  refine ⟨hmain, fun hq => ?_⟩
  rcases hsThr.eq_or_lt with h | hs
  · subst sThr
    rwa [add_zero]
  · rcases qualified_gain G eqv a b π e hs hq with hg | ⟨h₁, h₂⟩
    · unfold gains at hg
      rw [sum_sub_distrib, le_sub_iff_add_le'] at hg
      rw [add_right_comm]
      exact add_le_add (hg.trans (le_add_of_nonneg_left ha)) hb
    · rw [ite_eq_right h₁, ite_eq_left h₂, add_zero]
      exact add_le_add (hmon.trans (le_add_of_nonneg_left ha)) le_rfl

end Percolation.Influence.HyperedgeClock
