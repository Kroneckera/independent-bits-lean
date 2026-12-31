/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.BoundedOrder.Basic

/-!
# Gluing monotone maps on cross-incomparable pieces

Pieces `D i` of a preorder are *cross-incomparable* when no element of one piece lies below an
element of another (`CrossIncomparable`); in particular they are disjoint. Given maps `f i` into a
bounded order, the *glue* (`crossGlue`) is `f i` on `D i`, the top `⊤` on the elements that lie
strictly above some piece but in none, and the bottom `⊥` elsewhere.

Statement in words (`monotone_crossGlue`): if the pieces are cross-incomparable and order-convex
(`Set.OrdConnected`) and each `f i` is monotone on its piece, the glue is monotone. Products with an
extra preorder of inputs keep both properties (`CrossIncomparable.prod_univ`), so the maps may also
read private inputs.

Used for the payload of the displays, GUIDE.md §6.9 and §11.3.
-/

@[expose] public section

variable {ι α β γ : Type*}

/-- Pieces of a preorder are cross-incomparable: no element of one piece lies below an element of
another piece. -/
def CrossIncomparable [LE α] (D : ι → Set α) : Prop :=
  Pairwise fun i j => ∀ a ∈ D i, ∀ b ∈ D j, ¬a ≤ b

open Classical in
/-- The glue of maps `f i` on pieces `D i`: `f i` on `D i`, `⊤` above some piece outside all
pieces, `⊥` elsewhere. -/
noncomputable def crossGlue [LE α] [Top β] [Bot β] (D : ι → Set α) (f : ι → α → β) (a : α) : β :=
  if h : ∃ i, a ∈ D i then f h.choose a else if ∃ i, ∃ b ∈ D i, b ≤ a then ⊤ else ⊥

section Preorder

variable [Preorder α] {D : ι → Set α}

/-- Cross-incomparable pieces are disjoint: an element lies in at most one piece. -/
theorem CrossIncomparable.eq_of_mem (hD : CrossIncomparable D) {i j : ι} {a : α} (hi : a ∈ D i)
    (hj : a ∈ D j) : i = j := by
  by_contra hij
  exact hD hij a hi a hj le_rfl

/-- Products with a preorder of extra inputs keep cross-incomparability. -/
theorem CrossIncomparable.prod_univ [Preorder γ] (hD : CrossIncomparable D) :
    CrossIncomparable fun i => D i ×ˢ (Set.univ : Set γ) :=
  fun _ _ hij x hx y hy hle => hD hij x.1 hx.1 y.1 hy.1 hle.1

variable [Top β] [Bot β] (f : ι → α → β)

/-- On a piece the glue is the map of that piece. -/
theorem crossGlue_of_mem (hD : CrossIncomparable D) {i : ι} {a : α} (ha : a ∈ D i) :
    crossGlue D f a = f i a := by
  have hex : ∃ j, a ∈ D j := ⟨i, ha⟩
  have hc : hex.choose = i := hD.eq_of_mem hex.choose_spec ha
  unfold crossGlue
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg (fun j => f j a) hc

/-- Above a piece and outside all pieces the glue is `⊤`. -/
theorem crossGlue_of_le {a : α} (hn : ∀ i, a ∉ D i) {i : ι} {b : α} (hb : b ∈ D i) (hba : b ≤ a) :
    crossGlue D f a = ⊤ := by
  have hex : ¬∃ j, a ∈ D j := fun ⟨j, hj⟩ => hn j hj
  unfold crossGlue
  rw [dite_eq_right_of_eq_false (eq_false hex),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨i, b, hb, hba⟩)]

/-- Outside all pieces and above none the glue is `⊥`. -/
theorem crossGlue_of_not_le {a : α} (hn : ∀ i, ∀ b ∈ D i, ¬b ≤ a) : crossGlue D f a = ⊥ := by
  have hex : ¬∃ j, a ∈ D j := fun ⟨j, hj⟩ => hn j a hj le_rfl
  have hif : ¬∃ i, ∃ b ∈ D i, b ≤ a := fun ⟨i, b, hb, hba⟩ => hn i b hb hba
  unfold crossGlue
  rw [dite_eq_right_of_eq_false (eq_false hex), ite_eq_right_of_eq_false _ _ (eq_false hif)]

end Preorder

/-- **Monotone glue.** On cross-incomparable order-convex pieces, maps that are monotone on their
pieces glue, with `⊤` above the pieces and `⊥` elsewhere, to a monotone map. -/
theorem monotone_crossGlue [Preorder α] [Preorder β] [OrderTop β] [OrderBot β] {D : ι → Set α}
    (hD : CrossIncomparable D) (hconv : ∀ i, (D i).OrdConnected) {f : ι → α → β}
    (hf : ∀ i, MonotoneOn (f i) (D i)) : Monotone (crossGlue D f) := by
  intro a a' hle
  by_cases ha : ∃ i, a ∈ D i
  · obtain ⟨i, hi⟩ := ha
    rw [crossGlue_of_mem f hD hi]
    by_cases ha' : ∃ j, a' ∈ D j
    · obtain ⟨j, hj⟩ := ha'
      have hji : i = j := by
        by_contra hne
        exact hD hne a hi a' hj hle
      subst hji
      rw [crossGlue_of_mem f hD hj]
      exact hf _ hi hj hle
    · have hn : ∀ j, a' ∉ D j := fun j hj => ha' ⟨j, hj⟩
      rw [crossGlue_of_le f hn hi hle]
      exact le_top
  · by_cases hb : ∃ i, ∃ b ∈ D i, b ≤ a
    · obtain ⟨i, b, hb', hba⟩ := hb
      have hn : ∀ j, a ∉ D j := fun j hj => ha ⟨j, hj⟩
      have hn' : ∀ j, a' ∉ D j := by
        intro j hj
        by_cases hij : i = j
        · subst hij
          exact ha ⟨i, (hconv i).out hb' hj ⟨hba, hle⟩⟩
        · exact hD hij b hb' a' hj (hba.trans hle)
      rw [crossGlue_of_le f hn hb' hba, crossGlue_of_le f hn' hb' (hba.trans hle)]
    · have hn : ∀ j, ∀ b ∈ D j, ¬b ≤ a := fun j b hb' hba => hb ⟨j, b, hb', hba⟩
      rw [crossGlue_of_not_le f hn]
      exact bot_le
