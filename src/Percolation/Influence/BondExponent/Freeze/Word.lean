/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Scalar.Constants
public import Percolation.Influence.Clock.Label
public import Percolation.Tools.Probability.MarkedPoisson.Word

/-!
# Decreasing-mark search and disclosure

The ordinary search sees marks strictly above the current level. When the search first
reaches both ends of an edge, disclosure includes the atom at that level. The two conventions
also specify the process on words with ties or zero marks. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Finset ProbabilityTheory

namespace Percolation.Influence.BondExponent

variable {V E : Type*}

open Classical in
/-- Edges having an atom strictly above the search level `v`. -/
noncomputable def wbOpen (w : List (E × ℝ)) (v : ℝ) : E → Bool :=
  fun e => decide (∃ p ∈ w, p.1 = e ∧ v < p.2)

open Classical in
/-- Edges having an atom at or above the disclosure level `v`. -/
noncomputable def wbLeft (w : List (E × ℝ)) (v : ℝ) : E → Bool :=
  fun e => decide (∃ p ∈ w, p.1 = e ∧ p.2 ≥ v)

/-- The ordinary search excludes ties. -/
@[simp] theorem wbOpen_eq_true {w : List (E × ℝ)} {v : ℝ} {e : E} :
    wbOpen w v e = true ↔ ∃ p ∈ w, p.1 = e ∧ v < p.2 := by simp [wbOpen]

/-- The left limit includes ties. -/
@[simp] theorem wbLeft_eq_true {w : List (E × ℝ)} {v : ℝ} {e : E} :
    wbLeft w v e = true ↔ ∃ p ∈ w, p.1 = e ∧ p.2 ≥ v := by simp [wbLeft]

/-- Reordering the atoms does not change the ordinary search. -/
theorem wbOpen_perm {w w' : List (E × ℝ)} (h : w.Perm w') (v : ℝ) :
    wbOpen w v = wbOpen w' v := by
  funext e
  rw [Bool.eq_iff_iff]
  simp only [wbOpen_eq_true, h.mem_iff]

/-- Search on an indexed placement. -/
theorem wbOpen_ofFn {m : ℕ} (π : Fin m → E) (mark : Fin m → ℝ) (v : ℝ) (e : E) :
    wbOpen (List.ofFn fun k => (π k, mark k)) v e = true ↔
      ∃ k, π k = e ∧ v < mark k := by
  simp only [wbOpen_eq_true, List.mem_ofFn, exists_exists_eq_and]

/-- The ordinary open set of a concatenation is the union of the two open sets. -/
theorem wbOpen_append (w z : List (E × ℝ)) (v : ℝ) :
    wbOpen (w ++ z) v = wbOpen w v ⊔ wbOpen z v := by
  funext e
  rw [Bool.eq_iff_iff]
  simp only [Pi.sup_apply, Bool.sup_eq_bor, Bool.or_eq_true, wbOpen_eq_true,
    List.mem_append, or_and_right, exists_or]

/-- Lowering the level opens more edges. -/
theorem wbOpen_anti_v (w : List (E × ℝ)) : Antitone (wbOpen w) := by
  intro u v huv e
  refine Bool.le_iff_imp.mpr fun he => ?_
  obtain ⟨p, hp, rfl, hv⟩ := wbOpen_eq_true.mp he
  exact wbOpen_eq_true.mpr ⟨p, hp, rfl, huv.trans_lt hv⟩

/-- If all appended marks are at most `v`, the strict search at `v` is unchanged. -/
theorem wbOpen_append_of_le (w z : List (E × ℝ)) {v : ℝ} (hz : ∀ p ∈ z, p.2 ≤ v) :
    wbOpen (w ++ z) v = wbOpen w v := by
  rw [wbOpen_append, sup_eq_left]
  intro e
  refine Bool.le_iff_imp.mpr fun he => ?_
  obtain ⟨p, hp, _, hv⟩ := wbOpen_eq_true.mp he
  exact (hv.not_ge (hz p hp)).elim

variable [Fintype V] (G : Network V E) (eqv : Setoid V)

open Classical in
/-- Number of original classes in the component of `x`, before subtracting one for rank. -/
noncomputable def wbRank (O : E → Bool) (x : V) : ℕ :=
  #{q : Quotient eqv | (eqv ⊔ G.conn O) x q.out}

open Classical in
/-- Each original class contributes once to the size of the component. -/
theorem wbRank_def (O : E → Bool) (x : V) :
    wbRank G eqv O x = #{q : Quotient eqv | (eqv ⊔ G.conn O) x q.out} := rfl

variable (a b : V)

/-- A component has reached a terminal or attained rank at least `s`. -/
def wbReached (O : E → Bool) (s : ℝ) (x : V) : Prop :=
  (eqv ⊔ G.conn O) x a ∨ (eqv ⊔ G.conn O) x b ∨ s ≤ (wbRank G eqv O x : ℝ) - 1

/-- The three ways to reach the threshold. -/
theorem wbReached_iff (O : E → Bool) (s : ℝ) (x : V) : wbReached G eqv a b O s x ↔
    (eqv ⊔ G.conn O) x a ∨ (eqv ⊔ G.conn O) x b ∨ s ≤ (wbRank G eqv O x : ℝ) - 1 := Iff.rfl

/-- An edge can be frozen once all of its vertices have reached the threshold. -/
def wbEdge (O : E → Bool) (s : ℝ) (e : E) : Prop :=
  ∀ x ∈ G.members e, wbReached G eqv a b O s x

/-- Read the edge test at each member. -/
theorem wbEdge_iff (O : E → Bool) (s : ℝ) (e : E) : wbEdge G eqv a b O s e ↔
    ∀ x ∈ G.members e, wbReached G eqv a b O s x := Iff.rfl

/-- Residual length `T_e(L)` at first simultaneous reach, or zero on exhaustion. -/
noncomputable def wbFreezeTime (L : ℝ) (w : List (E × ℝ)) (e : E) : ℝ :=
  sSup ({v : ℝ | 0 ≤ v ∧ v ≤ Real.exp (-L) ∧
    wbEdge G eqv a b (wbOpen w v) (bThresh ^ 2 * Real.exp (2 * L)) e} ∪ {0})

/-- The time is the supremum of the successful ordinary search levels, with zero adjoined. -/
theorem wbFreezeTime_def (L : ℝ) (w : List (E × ℝ)) (e : E) :
    wbFreezeTime G eqv a b L w e = sSup ({v : ℝ | 0 ≤ v ∧ v ≤ Real.exp (-L) ∧
      wbEdge G eqv a b (wbOpen w v) (bThresh ^ 2 * Real.exp (2 * L)) e} ∪ {0}) := rfl

/-- An edge is exposed open if an atom has `mark ≥ T_e(L)`. -/
noncomputable def wbExposed (L : ℝ) (w : List (E × ℝ)) : E → Bool :=
  fun e => wbLeft w (wbFreezeTime G eqv a b L w e) e

/-- Actual exposure includes the triggering atom, even for tied or zero marks. -/
@[simp] theorem wbExposed_eq_true {L : ℝ} {w : List (E × ℝ)} {e : E} :
    wbExposed G eqv a b L w e = true ↔
      ∃ p ∈ w, p.1 = e ∧ p.2 ≥ wbFreezeTime G eqv a b L w e := wbLeft_eq_true

/-- Freeze times depend on the marked multiset alone. -/
theorem wbFreezeTime_perm (L : ℝ) {w z : List (E × ℝ)} (h : w.Perm z) :
    wbFreezeTime G eqv a b L w = wbFreezeTime G eqv a b L z := by
  funext e
  simp only [wbFreezeTime_def, wbOpen_perm h]

/-- The exposed configuration depends on the marked multiset alone. -/
theorem wbExposed_perm (L : ℝ) {w z : List (E × ℝ)} (h : w.Perm z) :
    wbExposed G eqv a b L w = wbExposed G eqv a b L z := by
  funext e
  rw [Bool.eq_iff_iff]
  simp only [wbExposed_eq_true, h.mem_iff, wbFreezeTime_perm G eqv a b L h]

/-- Exposure only opens edges present in the word. -/
theorem wbExposed_le_wordOccupied [DecidableEq E] (L : ℝ) (w : List (E × ℝ)) :
    wbExposed G eqv a b L w ≤ wordOccupied w := by
  intro e
  refine Bool.le_iff_imp.mpr fun he => ?_
  obtain ⟨p, hp, hpe, _⟩ := (wbExposed_eq_true G eqv a b).mp he
  exact decide_eq_true ⟨p, hp, hpe⟩

/-- Every freeze time lies between zero and the initial cut. -/
theorem wbFreezeTime_mem (L : ℝ) (w : List (E × ℝ)) (e : E) :
    wbFreezeTime G eqv a b L w e ∈ Set.Icc 0 (Real.exp (-L)) := by
  rw [wbFreezeTime_def]
  have h : Real.exp (-L) ∈ upperBounds ({v : ℝ | 0 ≤ v ∧ v ≤ Real.exp (-L) ∧
      wbEdge G eqv a b (wbOpen w v) (bThresh ^ 2 * Real.exp (2 * L)) e} ∪ {0}) := by
    rintro v (⟨_, hv, _⟩ | rfl)
    · exact hv
    · exact (Real.exp_pos _).le
  exact ⟨le_csSup ⟨_, h⟩ (.inr rfl), csSup_le ⟨0, .inr rfl⟩ h⟩

/-- Nonnegativity of residual length. -/
theorem wbFreezeTime_nonneg (L : ℝ) (w : List (E × ℝ)) (e : E) :
    0 ≤ wbFreezeTime G eqv a b L w e := (wbFreezeTime_mem G eqv a b L w e).1

/-- No edge retains more than the initial cut. -/
theorem wbFreezeTime_le_exp_neg (L : ℝ) (w : List (E × ℝ)) (e : E) :
    wbFreezeTime G eqv a b L w e ≤ Real.exp (-L) := (wbFreezeTime_mem G eqv a b L w e).2

end Percolation.Influence.BondExponent
