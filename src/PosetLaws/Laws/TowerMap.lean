/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Patterns
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.UpperLower.Basic

/-!
# Increasing maps into a tower of diamonds

On the tower with `k` diamonds the up-set above the point `side i e` is the event `e` of the
level `i`. A point of the tower is determined by the events in which it lies, and it is larger if
and only if it lies in more of them (`Tower.le_iff_forall_side`). Conversely, take two increasing
events on every level, such that each event of a level implies both events of every lower level.
They come from an increasing map into the tower (`Tower.exists_monotone_side_le_iff`).

Source: *Monotone Functions of Independent Bits*, the chapter on the laws that independent bits
produce.
-/

@[expose] public section

namespace PosetLaws.Tower

variable {k : ℕ}

/-- `side i e ≤ side j e'` if the level is lower or the points are equal. -/
theorem side_le_side_iff {i j : Fin k} {e e' : Bool} :
    (side i e : Tower k) ≤ side j e' ↔ i < j ∨ i = j ∧ e = e' := by
  rw [le_iff, side.injEq]
  simp only [rank, Fin.lt_def]
  constructor <;> rintro (h | h) <;> first | exact Or.inr h | exact Or.inl (by omega) |
    exact Or.inr (by omega)

/-- `side i e` lies below exactly the nodes of the higher levels. -/
theorem side_le_node_iff {i : Fin k} {e : Bool} {j : Fin (k + 1)} :
    (side i e : Tower k) ≤ node j ↔ (i : ℕ) < j := by
  rw [le_iff]
  simp only [rank, reduceCtorEq, false_or]
  omega

/-- A point of the tower is larger if and only if it lies in more of the up-sets above the points
`side i e`. -/
theorem le_iff_forall_side {x y : Tower k} :
    x ≤ y ↔ ∀ i e, side i e ≤ x → side i e ≤ y := by
  refine ⟨fun h i e hx => hx.trans h, fun h => ?_⟩
  rcases x with i | ⟨i, e⟩
  · -- the events of the level below `node i`
    rcases y with j | ⟨j, e'⟩
    · refine le_iff.2 ?_
      by_contra! hne
      have hij : (j : ℕ) < i := by
        have h1 : (i : ℕ) ≠ j := fun he => hne.1 (congrArg node (Fin.ext he))
        have h2 := hne.2
        simp only [rank] at h2
        omega
      have hjk : (j : ℕ) < k := by omega
      have := side_le_node_iff.1 (h ⟨j, hjk⟩ true (side_le_node_iff.2 hij))
      exact lt_irrefl _ this
    · refine le_iff.2 (Or.inr ?_)
      simp only [rank]
      by_contra! hlt
      have hij : (j : ℕ) < i := by omega
      have := side_le_side_iff.1 (h j (!e') (side_le_node_iff.2 hij))
      simp at this
  · exact h i e le_rfl

/-- **Increasing maps into a tower**: let `G i e` be increasing events such that the events of a
level imply both events of every lower level. Then there is an increasing map `F` into the tower
such that `G i e` is the event that `F` lies above `side i e`. -/
theorem exists_monotone_side_le_iff {Ω : Type*} [Preorder Ω] {G : Fin k → Bool → Set Ω}
    (hG : ∀ i e, IsUpperSet (G i e)) (hnest : ∀ i j, i < j → ∀ e e', G j e ⊆ G i e') :
    ∃ F : Ω → Tower k, Monotone F ∧ ∀ x i e, side i e ≤ F x ↔ x ∈ G i e := by
  classical
  have key : ∀ x, ∃ q : Tower k, ∀ i e, side i e ≤ q ↔ x ∈ G i e := fun x => by
    by_cases hall : ∀ i, ∀ e, x ∈ G i e
    · exact ⟨node (Fin.last k), fun i e => iff_of_true (side_le_node_iff.2 i.isLt) (hall i e)⟩
    -- the lowest level at which not both events occur
    have hne : (Finset.univ.filter fun i => ¬∀ e, x ∈ G i e).Nonempty := by
      push Not at hall
      obtain ⟨i, e, h⟩ := hall
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, fun h' => h (h' e)⟩⟩
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ id hne
    have hi' : ¬∀ e, x ∈ G i e := (Finset.mem_filter.1 hi).2
    have hlow : ∀ j, j < i → ∀ e, x ∈ G j e := fun j hj => by
      by_contra h
      exact (hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)).not_gt hj
    have hhigh : ∀ j, i < j → ∀ e, x ∉ G j e := fun j hj e h =>
      hi' fun e' => hnest i j hj e e' h
    by_cases h1 : ∃ e, x ∈ G i e
    · obtain ⟨e, he⟩ := h1
      refine ⟨side i e, fun j e' => ?_⟩
      rw [side_le_side_iff]
      rcases lt_trichotomy j i with h | rfl | h
      · exact iff_of_true (Or.inl h) (hlow j h e')
      · refine ⟨fun h => ?_, fun h => Or.inr ⟨rfl, ?_⟩⟩
        · obtain ⟨-, rfl⟩ := h.resolve_left (lt_irrefl j)
          exact he
        · by_contra hne
          refine hi' fun e'' => ?_
          rcases eq_or_ne e'' e with rfl | h'
          · exact he
          · have : e'' = e' := by cases e <;> cases e' <;> cases e'' <;> simp_all
            exact this ▸ h
      · exact iff_of_false (fun h' => h'.elim (fun h'' => h''.not_gt h) fun h'' => h.ne' h''.1)
          (hhigh j h e')
    · push Not at h1
      refine ⟨node i.castSucc, fun j e' => ?_⟩
      rw [side_le_node_iff, Fin.val_castSucc, ← Fin.lt_def]
      rcases lt_trichotomy j i with h | rfl | h
      · exact iff_of_true h (hlow j h e')
      · exact iff_of_false (lt_irrefl j) (h1 e')
      · exact iff_of_false h.not_gt (hhigh j h e')
  choose F hF using key
  exact ⟨F, fun x y hxy => le_iff_forall_side.2 fun i e h =>
    (hF y i e).2 (hG i e hxy ((hF x i e).1 h)), hF⟩

end PosetLaws.Tower
