/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Percolation.Elimination.BHK
public import Percolation.Tools.Order.FreeClasses

/-!
# Repulsion of the red and the blue clusters under fair colours

Outline: `GUIDE.md` §5.6.

Let `S` and `A` be sets of vertices. Colour `A` red and the points of `S` red or blue, with fair
independent colours, and condition on the event that no blue point is joined to a red point. By
`Setoid.freeWeight_eq_card` the open clusters then have the law with the density `2 ^ b`, up to a
constant, where `b` is the number of the clusters that meet `S` and do not meet `A`. For a fixed
colouring, functions of the red and of the blue clusters are negatively correlated
(`Network.openCluster_repulsion`). This file proves that the negative correlation survives the
average over the colourings (`Network.freeWeight_repulsion_union`).

The average is controlled by the four functions theorem of Ahlswede and Daykin on the lattice of
the blue sets. Its hypothesis combines the negative correlation for one colouring with two
consequences of the inequalities of van den Berg, Häggström and Kahn: the probability of separation
is log-supermodular (`Network.avoidProb_mul_le_inter_union`), and a cluster that is conditioned to
avoid a set grows when its root set grows and the avoided set shrinks
(`Network.openCluster_avoid_mono`). No bias has to be positive, and there is no limit over auxiliary
networks.
-/

@[expose] public section

open BernoulliCube Finset
open scoped FinsetFamily

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Two sets are apart in the partition into open clusters when the first does not meet the cluster
of the second. -/
theorem disjoint_cluster_iff_apart {ω : E → Bool} {U T : Finset V} :
    Disjoint U (G.cluster ω T) ↔ (G.conn ω).Apart U T := by
  simp only [Finset.disjoint_left, mem_cluster, not_exists, not_and, Setoid.Apart]
  exact forall₂_congr fun u _ => forall₂_congr fun t _ => not_congr (G.conn ω).comm'

omit [Fintype E] in
/-- The event that `X` meets the cluster of `U`, as an increasing function of the set of open
hyperedges. -/
private theorem monotone_meets (X U : Finset V) : Monotone fun F : Finset E =>
    if Disjoint X (G.cluster (fun e => decide (e ∈ F)) U) then (0 : ℝ) else 1 := by
  intro F F' h
  have hω : (fun e => decide (e ∈ F)) ≤ fun e => decide (e ∈ F') := fun e =>
    Bool.le_iff_imp.2 fun he => by simpa using h (by simpa using he)
  dsimp only
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact zero_le_one
  · exact absurd (h2.mono_right (G.cluster_mono hω U)) h1
  · exact le_rfl

/-! ### The average over the colourings -/

/-- The arithmetic of `Network.four_functions_colours`: the product of the four inequalities is
divided by the common factors. -/
private theorem mul_le_mul_of_chain {a b b₂ c d C D u v : ℝ} (hb : 0 ≤ b) (hb₂ : 0 ≤ b₂)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hD : 0 ≤ D) (hu : 0 ≤ u) (hab : a ≤ b)
    (h1 : b * a ≤ d * c) (h2 : d * v ≤ b * D) (h3 : c * u ≤ b * C) (h4 : b * b₂ ≤ u * v) :
    a * b₂ ≤ C * D := by
  rcases hb.eq_or_lt with rfl | hb
  · exact (mul_nonpos_of_nonpos_of_nonneg hab hb₂).trans (mul_nonneg hC hD)
  rcases hb₂.eq_or_lt with rfl | hb₂
  · rw [mul_zero]
    exact mul_nonneg hC hD
  have huv : 0 < u * v := (mul_pos hb hb₂).trans_le h4
  refine le_of_mul_le_mul_left ?_ (mul_pos hb huv)
  calc b * (u * v) * (a * b₂) = b * a * (u * v * b₂) := by ring
    _ ≤ d * c * (u * v * b₂) := by gcongr
    _ = d * v * (c * u) * b₂ := by ring
    _ ≤ b * D * (b * C) * b₂ := by gcongr
    _ = b * b₂ * (b * (C * D)) := by ring
    _ ≤ u * v * (b * (C * D)) := by gcongr
    _ = b * (u * v) * (C * D) := by ring

/-- The hypothesis of the four functions theorem, for an arbitrary finite set `Y`. -/
private theorem four_functions_colours_union {p : E → ℝ} (hp : IsBias p) {T : Finset V}
    (S Y : Finset V) (B₁ R₁ B₂ R₂ : Finset V) (hT : T ⊆ R₁ ∩ R₂) :
    (bernExp p fun ω => if Disjoint B₁ (G.cluster ω R₁) then
        (if Disjoint Y (G.cluster ω B₁) then 0 else 1) *
          (if Disjoint S (G.cluster ω T) then (0 : ℝ) else 1) else 0) * G.avoidProb p B₂ R₂ ≤
      (bernExp p fun ω => if Disjoint (B₁ ∩ B₂) (G.cluster ω (R₁ ∪ R₂)) then
        (if Disjoint S (G.cluster ω T) then (0 : ℝ) else 1) else 0) *
      bernExp p fun ω => if Disjoint (B₁ ∪ B₂) (G.cluster ω (R₁ ∩ R₂)) then
        (if Disjoint Y (G.cluster ω (B₁ ∪ B₂)) then (0 : ℝ) else 1) else 0 := by
  have h0 := G.avoidProb_nonneg hp
  have hT₁ : T ⊆ R₁ := hT.trans inter_subset_left
  have hind : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then 0 else 1 := fun P _ => by
    split_ifs <;> simp
  have hE0 : ∀ (P Q : (E → Bool) → Prop) [DecidablePred P] [DecidablePred Q],
      0 ≤ bernExp p fun ω => if P ω then (if Q ω then (0 : ℝ) else 1) else 0 := fun P Q _ _ =>
    bernExp_nonneg hp fun ω => by split_ifs <;> simp
  -- negative correlation for the first colouring
  have h1 := G.openCluster_repulsion hp B₁ R₁ (G.monotone_meets Y B₁) (G.monotone_meets S T)
  -- the blue cluster grows when the blue set grows
  have h2 := G.openCluster_avoid_mono hp (subset_union_left (s₁ := B₁) (s₂ := B₂))
    (inter_subset_left (s₁ := R₁) (s₂ := R₂)) (G.monotone_meets Y B₁) fun _ => hind _
  -- the red cluster grows when the red set grows
  have h3 := G.openCluster_avoid_mono hp (subset_union_left (s₁ := R₁) (s₂ := R₂))
    (inter_subset_left (s₁ := B₁) (s₂ := B₂)) (G.monotone_meets S T) fun _ => hind _
  have h4 := G.avoidProb_mul_le_inter_union hp B₁ R₁ B₂ R₂
  simp only [G.cluster_openCluster _ subset_rfl, G.cluster_openCluster _ hT₁] at h1 h2 h3
  simp only [G.disjoint_cluster_comm (U := R₁), G.disjoint_cluster_comm (U := R₁ ∪ R₂),
    G.avoidProb_comm p R₁, G.avoidProb_comm p (R₁ ∪ R₂)] at h3
  have h5 : (bernExp p fun ω => if Disjoint (B₁ ∪ B₂) (G.cluster ω (R₁ ∩ R₂)) then
      (if Disjoint Y (G.cluster ω B₁) then (0 : ℝ) else 1) else 0) ≤
        bernExp p fun ω => if Disjoint (B₁ ∪ B₂) (G.cluster ω (R₁ ∩ R₂)) then
          (if Disjoint Y (G.cluster ω (B₁ ∪ B₂)) then (0 : ℝ) else 1) else 0 := by
    refine bernExp_mono hp fun ω => ?_
    have himp : Disjoint Y (G.cluster ω (B₁ ∪ B₂)) → Disjoint Y (G.cluster ω B₁) :=
      fun hd => hd.mono_right (G.cluster_mono_right ω subset_union_left)
    split_ifs with _ h₁ h₂ h₂
    exacts [le_rfl, zero_le_one, absurd (himp h₂) h₁, le_rfl, le_rfl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (hE0 _ _))
  refine mul_le_mul_of_chain (h0 B₁ R₁) (h0 B₂ R₂) (hE0 _ _) (hE0 _ _) (hE0 _ _) (h0 _ _) ?_
    h1 h2 h3 h4
  rw [avoidProb_apply]
  exact bernExp_mono hp fun ω => by split_ifs <;> simp

omit [Fintype E] [DecidableEq E] in
/-- The weight of the free clusters is the number of the colourings `B` in which no blue point is
joined to a red point. -/
private theorem freeWeight_eq_sum (ω : E → Bool) (S A : Finset V) : (G.conn ω).freeWeight S A =
    ∑ B ∈ S.powerset, if Disjoint B (G.cluster ω (S \ B ∪ A)) then (1 : ℝ) else 0 := by
  classical
  simp only [disjoint_cluster_iff_apart, Setoid.freeWeight_eq_card, sum_boole]

omit [Fintype E] [DecidableEq E] in
/-- The loss of the weight when a set `Y` is coloured red is the number of the colourings in which
`Y` is joined to a blue point. -/
private theorem freeWeight_sub_union_eq_sum (ω : E → Bool) (S A Y : Finset V) :
    (G.conn ω).freeWeight S A - (G.conn ω).freeWeight S (A ∪ Y) =
      ∑ B ∈ S.powerset, if Disjoint B (G.cluster ω (S \ B ∪ A)) then
        (if Disjoint Y (G.cluster ω B) then (0 : ℝ) else 1) else 0 := by
  rw [freeWeight_eq_sum, freeWeight_eq_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun B _ => ?_
  have hiff : Disjoint B (G.cluster ω (S \ B ∪ (A ∪ Y))) ↔
      Disjoint Y (G.cluster ω B) ∧ Disjoint B (G.cluster ω (S \ B ∪ A)) := by
    rw [← union_assoc, disjoint_cluster_union, and_comm, G.disjoint_cluster_comm (B := Y)]
  simp only [hiff]
  by_cases hB : Disjoint B (G.cluster ω (S \ B ∪ A)) <;>
    by_cases hY : Disjoint Y (G.cluster ω B) <;>
      simp only [hB, hY, and_true, and_false, ite_true, ite_false, sub_self, sub_zero]

/-- **Repulsion under the weight `2 ^ b`, for a finite set `Y`.** Let `T ⊆ A`, and let `w ω` be the
weight `2 ^ b`, where `b` is the number of the open clusters that meet `S` and do not meet `A`.
Let `w' ω` be the same weight when the set `Y` is added to `A`. Then `w - w'` is the weight of the
colourings in which `Y` is joined to a blue point, and this event is negatively correlated with the
event `T ∼ S` that concerns the red clusters. -/
theorem freeWeight_repulsion_union {p : E → ℝ} (hp : IsBias p) (S : Finset V) {A T : Finset V}
    (hT : T ⊆ A) (Y : Finset V) :
    (bernExp p fun ω => if Disjoint S (G.cluster ω T) then 0 else
        (G.conn ω).freeWeight S A - (G.conn ω).freeWeight S (A ∪ Y)) *
        (bernExp p fun ω => (G.conn ω).freeWeight S A) ≤
      (bernExp p fun ω => if Disjoint S (G.cluster ω T) then 0 else (G.conn ω).freeWeight S A) *
        bernExp p fun ω => (G.conn ω).freeWeight S A - (G.conn ω).freeWeight S (A ∪ Y) := by
  classical
  set R : Finset V → Finset V := fun B => S \ B ∪ A with hR
  have hinter : ∀ B₁ B₂, R B₁ ∩ R B₂ = R (B₁ ∪ B₂) := fun B₁ B₂ => by
    simp only [hR, sdiff_union_distrib, inter_union_distrib_right]
  have hunion : ∀ B₁ B₂, R B₁ ∪ R B₂ = R (B₁ ∩ B₂) := fun B₁ B₂ => by
    simp only [hR, sdiff_inter_distrib_right, ← union_union_distrib_right]
  have hw : ∀ ω, (G.conn ω).freeWeight S A =
      ∑ B ∈ S.powerset, if Disjoint B (G.cluster ω (R B)) then (1 : ℝ) else 0 := fun ω =>
    G.freeWeight_eq_sum ω S A
  have hw' : ∀ ω, (G.conn ω).freeWeight S A - (G.conn ω).freeWeight S (A ∪ Y) =
      ∑ B ∈ S.powerset, if Disjoint B (G.cluster ω (R B)) then
        (if Disjoint Y (G.cluster ω B) then (0 : ℝ) else 1) else 0 := fun ω =>
    G.freeWeight_sub_union_eq_sum ω S A Y
  have hsum : ∀ F : Finset V → (E → Bool) → ℝ, (bernExp p fun ω => ∑ B ∈ S.powerset, F B ω) =
      ∑ B ∈ S.powerset, bernExp p (F B) := fun F => bernExp_finset_sum p _ F
  have h := Finset.four_functions_theorem S
    (f₁ := fun B => bernExp p fun ω => if Disjoint B (G.cluster ω (R B)) then
      (if Disjoint Y (G.cluster ω B) then 0 else 1) *
        (if Disjoint S (G.cluster ω T) then (0 : ℝ) else 1) else 0)
    (f₂ := fun B => G.avoidProb p B (R B))
    (f₃ := fun B => bernExp p fun ω => if Disjoint B (G.cluster ω (R B)) then
      (if Disjoint S (G.cluster ω T) then (0 : ℝ) else 1) else 0)
    (f₄ := fun B => bernExp p fun ω => if Disjoint B (G.cluster ω (R B)) then
      (if Disjoint Y (G.cluster ω B) then (0 : ℝ) else 1) else 0)
    (fun B => bernExp_nonneg hp fun ω => by split_ifs <;> simp)
    (fun B => G.avoidProb_nonneg hp _ _)
    (fun B => bernExp_nonneg hp fun ω => by split_ifs <;> simp)
    (fun B => bernExp_nonneg hp fun ω => by split_ifs <;> simp)
    (fun B₁ _ B₂ _ => by
      have := G.four_functions_colours_union hp S Y B₁ (R B₁) B₂ (R B₂)
        (subset_inter (hT.trans subset_union_right) (hT.trans subset_union_right))
      rwa [hinter, hunion] at this)
    (subset_refl S.powerset) (subset_refl S.powerset)
  have hinf : S.powerset ⊼ S.powerset = S.powerset := by simp
  rw [hinf, powerset_sups_powerset_self] at h
  simp only [avoidProb_apply] at h
  rw [← hsum, ← hsum, ← hsum, ← hsum] at h
  refine le_of_eq_of_le ?_ (h.trans_eq ?_)
  · refine congrArg₂ (· * ·) (bernExp_congr p fun ω => ?_) (bernExp_congr p fun ω => hw ω)
    rw [hw' ω]
    split_ifs <;> simp
  · refine congrArg₂ (· * ·) (bernExp_congr p fun ω => ?_) (bernExp_congr p fun ω => (hw' ω).symm)
    rw [hw ω]
    split_ifs <;> simp

/-- **Repulsion under the weight `2 ^ b`.** Let `T ⊆ A`, and let `w ω` be the weight `2 ^ b`, where
`b` is the number of the open clusters that meet `S` and do not meet `A`. Let `w' ω` be the same
weight when the vertex `y` is added to `A`. Then `w - w'` is the weight of the colourings in which
`y` is joined to a blue point, and this event is negatively correlated with the event `T ∼ S` that
concerns the red clusters. -/
theorem freeWeight_repulsion {p : E → ℝ} (hp : IsBias p) (S : Finset V) {A T : Finset V}
    (hT : T ⊆ A) (y : V) :
    (bernExp p fun ω => if Disjoint S (G.cluster ω T) then 0 else
        (G.conn ω).freeWeight S A - (G.conn ω).freeWeight S (insert y A)) *
        (bernExp p fun ω => (G.conn ω).freeWeight S A) ≤
      (bernExp p fun ω => if Disjoint S (G.cluster ω T) then 0 else (G.conn ω).freeWeight S A) *
        bernExp p fun ω => (G.conn ω).freeWeight S A - (G.conn ω).freeWeight S (insert y A) := by
  simpa only [union_singleton] using G.freeWeight_repulsion_union hp S hT {y}

end Percolation.Network
