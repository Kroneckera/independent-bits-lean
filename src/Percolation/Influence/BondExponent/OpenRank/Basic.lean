/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Rates
public import Percolation.ClusterCount.Basic
public import Percolation.Network.CrossingRate

/-!
# Open rank after contraction

Contract the classes of a fixed partition before opening the edges. The open rank is the
number of classes lost. A bond contributes one exactly when it joins two different classes.
The terminal crossing rate counts edges meeting both terminal classes, provided the classes
are distinct. See `GUIDE.md` §11.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Influence.BondExponent

variable {V E : Type*} (G : Network V E) (π : Setoid V)

/-- Pulling back connectivity after contraction joins the original partition to connectivity. -/
theorem comap_conn_quotient [DecidableEq (Quotient π)] (ω : E → Bool) :
    ((G.map (Quotient.mk π)).conn ω).comap (Quotient.mk π) = π ⊔ G.conn ω := by
  rw [Network.conn_map, Setoid.comap_map_eq_sup_ker, sup_comm]
  exact congrArg (· ⊔ G.conn ω) (Setoid.ker_mk_eq π)

open Classical in
/-- The drop in the number of clusters when the edges of `ω` open after contracting `π`. -/
noncomputable def openRank (ω : E → Bool) : ℕ :=
  Nat.card (Quotient π) - (G.map (Quotient.mk π)).numClusters ω

open Classical in
/-- Open rank in terms of the cluster count of the image network. -/
theorem openRank_def (ω : E → Bool) :
    openRank G π ω = Nat.card (Quotient π) - (G.map (Quotient.mk π)).numClusters ω := rfl

/-- Equivalently, the open rank counts classes lost by joining `π` with `G.conn ω`. -/
theorem openRank_eq_card (ω : E → Bool) :
    openRank G π ω = Nat.card (Quotient π) - Nat.card (Quotient (π ⊔ G.conn ω)) := by
  classical
  rw [openRank_def, Network.numClusters, ← comap_conn_quotient G π, Setoid.comap_eq]
  exact congrArg (Nat.card (Quotient π) - ·) (Nat.card_congr
    (Setoid.quotientKerEquivOfSurjective _
      (Quotient.mk_surjective.comp Quotient.mk_surjective))).symm

/-- All edges closed gives zero rank. -/
@[simp] theorem openRank_false : openRank G π (fun _ => false) = 0 := by
  rw [openRank_eq_card, Network.conn_false, sup_bot_eq, Nat.sub_self]

/-- Each lost class costs at least one vertex. -/
theorem openRank_le_card [Fintype V] (ω : E → Bool) : openRank G π ω ≤ Fintype.card V := by
  rw [openRank_def, ← Nat.card_eq_fintype_card]
  exact (Nat.sub_le _ _).trans (Nat.card_le_card_of_surjective _ Quotient.mk_surjective)

/-- Opening additional edges cannot lower the rank. -/
theorem openRank_mono [Finite V] : Monotone (openRank G π) := by
  intro x y hxy
  rw [openRank_eq_card, openRank_eq_card]
  have h : π ⊔ G.conn x ≤ π ⊔ G.conn y := sup_le_sup_left (G.conn_mono hxy) _
  exact Nat.sub_le_sub_left (Nat.card_le_card_of_surjective _
    (Quotient.map_surjective (f := id) (fun _ _ hab => h hab) Function.surjective_id)) _

private theorem linked_quotient_iff [DecidableEq (Quotient π)] (ω : E → Bool) (e : E) :
    (G.map (Quotient.mk π)).Linked ω e ↔ Setoid.block (G.members e : Set V) ≤ π ⊔ G.conn ω := by
  rw [← comap_conn_quotient G π, Setoid.block_le_iff]
  simp only [Network.Linked, Network.members_map, forall_mem_image, mem_coe, Setoid.comap_rel]

open Classical in
/-- A bond raises the rank by one unless all its vertices already lie in one class. -/
theorem openRank_update_sub [Finite V] [DecidableEq E] {G : Network V E} (hG : G.IsBond)
    (π : Setoid V) (ω : E → Bool) (e : E) :
    (openRank G π (Function.update ω e true) : ℝ) - openRank G π ω =
      if Setoid.block (G.members e : Set V) ≤ π ⊔ G.conn ω then 0 else 1 := by
  let H := G.map (Quotient.mk π)
  have hb (x : E → Bool) : H.numClusters x ≤ Nat.card (Quotient π) :=
    Nat.card_le_card_of_surjective _ Quotient.mk_surjective
  have hd := (Network.isBond_map hG (Quotient.mk π)).numClusters_update_true_sub ω e
  rw [openRank_def, openRank_def, Nat.cast_sub (hb _), Nat.cast_sub (hb _),
    sub_sub_sub_cancel_left, ← neg_sub, hd, linked_quotient_iff]
  split <;> simp

variable [Fintype E]

open Classical in
/-- Rate between the two terminal classes, set to zero once the terminals are joined. -/
noncomputable def termCrossRate (r : E → ℝ) (ω : E → Bool) (a b : V) : ℝ :=
  if (π ⊔ G.conn ω) a b then 0 else G.crossingRate r (π ⊔ G.conn ω) s(⟦a⟧, ⟦b⟧)

open Classical in
/-- The terminal crossing rate uses the unordered pair of the two classes. -/
theorem termCrossRate_def (r : E → ℝ) (ω : E → Bool) (a b : V) :
    termCrossRate G π r ω a b =
      if (π ⊔ G.conn ω) a b then 0 else G.crossingRate r (π ⊔ G.conn ω) s(⟦a⟧, ⟦b⟧) := rfl

/-- Joined terminals have zero crossing rate. -/
@[simp] theorem termCrossRate_of_rel (r : E → ℝ) {ω : E → Bool} {a b : V}
    (h : (π ⊔ G.conn ω) a b) : termCrossRate G π r ω a b = 0 := ite_eq_left h

variable [DecidableEq E]

/-- Mean open rank at the Bernoulli biases induced by the rates `r`. -/
noncomputable def expOpenRank (r : E → ℝ) : ℝ :=
  bernExp (rateBias r) fun ω => (openRank G π ω : ℝ)

/-- Formula for the expected open rank. -/
theorem expOpenRank_def (r : E → ℝ) :
    expOpenRank G π r = bernExp (rateBias r) (fun ω => (openRank G π ω : ℝ)) := rfl

/-- Nonnegative rates give a nonnegative expected rank. -/
theorem expOpenRank_nonneg {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) : 0 ≤ expOpenRank G π r :=
  bernExp_nonneg (isBias_rateBias hr) fun _ => Nat.cast_nonneg _

/-- With zero rates the expected rank vanishes. -/
@[simp] theorem expOpenRank_zero : expOpenRank G π 0 = 0 := by
  have h : rateBias (0 : E → ℝ) = fun i => if (fun _ : E => false) i then 1 else 0 :=
    funext fun _ => rateBias_eq_zero rfl
  rw [expOpenRank_def, h, bernExp_ite_word, openRank_false, Nat.cast_zero]

end Percolation.Influence.BondExponent
