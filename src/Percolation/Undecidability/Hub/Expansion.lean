/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Percolation.Tools.Combinatorics.FinsetCounting
public import Percolation.Undecidability.Hub.ArmShapes

/-!
# The block probabilities of independent stars in small arm probabilities

Outline: `GUIDE.md` §10.4. Source: the hub undecidability theorem, proof §1, equation (2), catalog
`docs/06-law-spaces-computability-and-undecidability.md`, §6.4.

With the moments `M_B = ∑_h ∏_{i ∈ B} a h i` (`slopeMoment`) of the slopes and the shapes of few
arms of `Hub/ArmShapes`:

* `P_B = t ^ |B| M_B + O(t ^ (|B| + 1))` for `2 ≤ |B|` (`abs_blockProb_starFamilyLaw_sub_le`):
  with one arm per terminal of `B`, the terminals of `B` are joined only through one common star;
* `P_ij = t ^ 2 M_ij + O(t ^ 4)` (`abs_blockProb_pair_starFamilyLaw_sub_le`): a third arm at the
  star of a pair does not change the probability at order three.

The error terms are `t ^ l exp Γ` with absolute constants, for all slopes.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-! ### Blocks of terminals -/

section Blocks

variable {T H : Type*} [Fintype H] [DecidableEq H]

open scoped Classical in
/-- The indicator of the event that the terminals of `B` lie in one block. -/
noncomputable def blockEvent (B : Finset T) (π : Setoid T) : ℝ :=
  if ∀ i ∈ B, ∀ j ∈ B, π i j then 1 else 0

/-- The mean of `blockEvent B` is `blockProb`. -/
theorem sum_mul_blockEvent [Finite T] (μ : Setoid T → ℝ) (B : Finset T) :
    ∑ π, μ π * blockEvent B π = blockProb μ B := by
  rw [blockProb_def, lawProb_def]
  refine Finset.sum_congr rfl fun π _ => ?_
  unfold blockEvent
  by_cases h : ∀ i ∈ B, ∀ j ∈ B, π i j
  · rw [ite_eq_left h, mul_one,
      Set.indicator_of_mem (s := {π : Setoid T | ∀ i ∈ B, ∀ j ∈ B, π i j}) h]
  · rw [ite_eq_right h, mul_zero,
      Set.indicator_of_notMem (s := {π : Setoid T | ∀ i ∈ B, ∀ j ∈ B, π i j}) h]

omit [DecidableEq H] in
/-- Two different terminals joined by the partition of the arm sets have arms. -/
theorem mem_biUnion_of_hubPartition_rel [DecidableEq T] {φ : H → Finset T} {x y : T}
    (hxy : x ≠ y) (h : hubPartition φ x y) : x ∈ univ.biUnion φ ∧ y ∈ univ.biUnion φ := by
  rcases Setoid.block_rel.1 (hubPartition_le_block_biUnion φ h) with h' | ⟨hx, hy⟩
  · exact absurd h' hxy
  · exact ⟨Finset.mem_coe.1 hx, Finset.mem_coe.1 hy⟩

omit [DecidableEq H] in
/-- If the terminals of `B` lie in one block of `hubPartition φ`, they all have arms. -/
private theorem subset_biUnion_of_blockEvent [DecidableEq T] {B : Finset T}
    (hB : 2 ≤ B.card) {φ : H → Finset T} (h : ∀ i ∈ B, ∀ j ∈ B, hubPartition φ i j) :
    B ⊆ univ.biUnion φ := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) x
  exact (mem_biUnion_of_hubPartition_rel hyx.symm (h x hx y hy)).1

omit [DecidableEq H] in
/-- Fewer arms than terminals of `B` do not join the terminals of `B`. -/
private theorem blockEvent_hubPartition_eq_zero {B : Finset T} (hB : 2 ≤ B.card) :
    ∀ φ : H → Finset T, armCount φ < B.card → blockEvent B (hubPartition φ) = 0 := by
  classical
  intro φ hφ
  unfold blockEvent
  refine ite_eq_right fun h => ?_
  have hle := (Finset.card_le_card (subset_biUnion_of_blockEvent hB h)).trans
    (card_biUnion_le (s := univ) (t := φ))
  unfold armCount at hφ
  omega

/-- Fewer arms than terminals of `B` do not join `B`. -/
theorem armCoeff_blockEvent_of_lt [Fintype T]
    (a : H → T → ℝ) {B : Finset T} (hB : 2 ≤ B.card) {j : ℕ}
    (hj : j < B.card) : armCoeff a (blockEvent B) j = 0 := by
  classical
  unfold armCoeff
  refine Finset.sum_eq_zero fun U hU => ?_
  have hU' : armCount U = j := (Finset.mem_filter.1 hU).2
  rw [starCoeff_eq_zero_of_armCount_lt (blockEvent_hubPartition_eq_zero hB) (by omega), mul_zero]

omit [Fintype H] in
/-- The arms of one star `h` on `B` join exactly the terminals of `B`. -/
private theorem blockEvent_hubPartition_singleArms {h : H} {B : Finset T} :
    blockEvent B (hubPartition (singleArms h B)) = 1 := by
  unfold blockEvent
  refine ite_eq_left fun i hi j hj => ?_
  have hle : Setoid.block ((singleArms h B h : Finset T) : Set T) ≤
      hubPartition (singleArms h B) :=
    le_iSup (fun k => Setoid.block ((singleArms h B k : Finset T) : Set T)) h
  rw [singleArms_apply, ite_eq_left rfl] at hle
  exact hle (Setoid.block_rel.2 (Or.inr ⟨Finset.mem_coe.2 hi, Finset.mem_coe.2 hj⟩))

/-- The product of the slopes over the arms of `singleArms h B`. -/
theorem prod_singleArms (a : H → T → ℝ) (h : H) (B : Finset T) :
    ∏ k, ∏ i ∈ singleArms h B k, a k i = ∏ i ∈ B, a h i := by
  rw [Finset.prod_eq_single h]
  · simp only [singleArms, Function.update_self]
  · intro k _ hk
    simp only [singleArms, Function.update_of_ne hk, Finset.prod_empty]
  · intro hh
    exact absurd (Finset.mem_univ h) hh

/-- The number of arms of `singleArms h X` is `|X|`. -/
theorem armCount_singleArms (h : H) (X : Finset T) :
    armCount (singleArms h X) = X.card := by
  unfold armCount
  rw [Finset.sum_eq_single h]
  · simp [singleArms]
  · intro k _ hk
    simp [singleArms, Function.update_of_ne hk]
  · intro hh
    exact absurd (Finset.mem_univ h) hh

/-- A family of arms that fills exactly the terminals of `B` (with `|B| ≥ 2` arms in total)
and joins `B` is the family of arms of one star on `B`. -/
private theorem eq_singleArms_of_blockEvent {B : Finset T}
    (hB : 2 ≤ B.card) {U : H → Finset T} (hU : armCount U = B.card)
    (h : ∀ i ∈ B, ∀ j ∈ B, hubPartition U i j) : ∃ h₀, U = singleArms h₀ B := by
  classical
  have hsub := subset_biUnion_of_blockEvent hB h
  have hcard : (univ.biUnion U).card ≤ B.card := (card_biUnion_le).trans (le_of_eq hU)
  have hS : univ.biUnion U = B := (Finset.eq_of_subset_of_card_le hsub hcard).symm
  have hsub' : ∀ k, U k ⊆ B := fun k => by
    rw [← hS]; exact Finset.subset_biUnion_of_mem U (Finset.mem_univ k)
  -- each terminal of `B` lies in exactly one arm set: equality in the union bound
  have hdisj := pairwiseDisjoint_of_card_biUnion_eq (s := univ) (t := U) (by rw [hS, ← hU]; rfl)
  have huniq : ∀ {z : T} {k₁ k₂ : H}, z ∈ U k₁ → z ∈ U k₂ → k₁ = k₂ := fun h₁ h₂ =>
    by_contra fun hne => Finset.disjoint_left.1
      (hdisj (Finset.mem_coe.2 (mem_univ _)) (Finset.mem_coe.2 (mem_univ _)) hne) h₁ h₂
  obtain ⟨x0, hx0⟩ : B.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨h₀, hx₀⟩ : ∃ h₀, x0 ∈ U h₀ := by
    have hmem : x0 ∈ univ.biUnion U := hS ▸ hx0
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hmem
    exact ⟨k, hk⟩
  have hB₀ : U h₀ = B := by
    refine Finset.Subset.antisymm (hsub' h₀) fun y hy => ?_
    by_cases hyx : y = x0
    · subst hyx
      exact hx₀
    · rcases (hubPartition_rel_iff_of_pairwiseDisjoint fun k₁ k₂ hne =>
        hdisj (mem_coe.2 (mem_univ _)) (mem_coe.2 (mem_univ _)) hne).1 (h x0 hx0 y hy) with
        h' | ⟨k, hk1, hk2⟩
      · exact absurd h'.symm hyx
      · rw [huniq hk1 hx₀] at hk2
        exact hk2
  refine ⟨h₀, funext fun k => ?_⟩
  by_cases hk : k = h₀
  · rw [hk, singleArms, Function.update_self, hB₀]
  · rw [singleArms, Function.update_of_ne hk]
    show U k = ∅
    refine Finset.eq_empty_of_forall_notMem fun z hz => hk (huniq hz ?_)
    have hzB : z ∈ B := hsub' k hz
    rw [← hB₀] at hzB
    exact hzB

/-- **Order `|B|`**: with one arm per terminal of `B`, the terminals of `B` are joined only
through one common star. -/
theorem armCoeff_blockEvent_card [Fintype T] (a : H → T → ℝ) {B : Finset T} (hB : 2 ≤ B.card) :
    armCoeff a (blockEvent B) B.card = slopeMoment a B := by
  classical
  unfold armCoeff slopeMoment
  rw [Finset.sum_congr rfl fun U hU => by
    rw [starCoeff_eq_of_armCount_eq (blockEvent_hubPartition_eq_zero hB)
    (Finset.mem_filter.1 hU).2]]
  have hIS : univ.image (fun h : H => singleArms h B) ⊆
      univ.filter (fun U : H → Finset T => armCount U = B.card) := by
    intro U hU
    obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hU
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, armCount_singleArms h B⟩
  have hzero : ∀ U ∈ univ.filter (fun U : H → Finset T => armCount U = B.card),
      U ∉ univ.image (fun h : H => singleArms h B) →
        (∏ h, ∏ i ∈ U h, a h i) * blockEvent B (hubPartition U) = 0 := by
    intro U hUS hUI
    have hb : blockEvent B (hubPartition U) = 0 := by
      unfold blockEvent
      refine ite_eq_right fun h => hUI ?_
      obtain ⟨h₀, rfl⟩ := eq_singleArms_of_blockEvent hB (Finset.mem_filter.1 hUS).2 h
      exact Finset.mem_image.2 ⟨h₀, Finset.mem_univ _, rfl⟩
    rw [hb, mul_zero]
  have hinj : ∀ x ∈ (univ : Finset H), ∀ y ∈ (univ : Finset H),
      singleArms x B = singleArms y B → x = y := by
    intro x _ y _ hxy
    by_contra hne
    have h1 := congrArg (fun U => U x) hxy
    simp only [singleArms, Function.update_self, Function.update_of_ne hne] at h1
    rw [h1, Finset.card_empty] at hB
    omega
  rw [← Finset.sum_subset hIS hzero, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [blockEvent_hubPartition_singleArms, mul_one, prod_singleArms]

/-- The number of arms of `pairArms h X k Y` is `|X| + |Y|`. -/
theorem armCount_pairArms {h k : H} (hhk : h ≠ k) (X Y : Finset T) :
    armCount (pairArms h X k Y) = X.card + Y.card := by
  unfold armCount
  rw [Finset.sum_eq_add h k hhk]
  · simp [pairArms, singleArms, hhk]
  · intro m _ hm2
    simp [pairArms, singleArms, hm2]
  · intro hh
    exact absurd (Finset.mem_univ h) hh
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- A pair `{i, j}` of terminals is joined in the block of `X'` iff both lie in `X'`. -/
private theorem blockEvent_pair_block [DecidableEq T] {i j : T} (hij : i ≠ j) (X' : Finset T) :
    blockEvent {i, j} (Setoid.block (X' : Set T)) = if i ∈ X' ∧ j ∈ X' then 1 else 0 := by
  have key : (∀ p ∈ ({i, j} : Finset T), ∀ q ∈ ({i, j} : Finset T),
      Setoid.block (X' : Set T) p q) ↔ (i ∈ X' ∧ j ∈ X') := by
    constructor
    · intro hk
      have hi := hk i (by simp) j (by simp)
      obtain ⟨hi', hj'⟩ := (Setoid.block_rel.1 hi).resolve_left hij
      exact ⟨Finset.mem_coe.1 hi', Finset.mem_coe.1 hj'⟩
    · rintro ⟨hi, hj⟩ p hp q hq
      rw [Setoid.block_rel]
      right
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp [hi, hj]
  unfold blockEvent
  by_cases h : i ∈ X' ∧ j ∈ X'
  · rw [ite_eq_left (key.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun hk => h (key.1 hk)), ite_eq_right h]

/-- The alternating sum of the indicator of `i, j ∈ X'` over the subsets `X'` of `X` vanishes
when `X` has a third point `x`. -/
private theorem sum_powerset_pair_sign [DecidableEq T] {X : Finset T} {i j x : T}
    (hx : x ∈ X) (hxi : x ≠ i) (hxj : x ≠ j) :
    ∑ X' ∈ X.powerset, (-1 : ℝ) ^ (X.card - X'.card) *
      (if i ∈ X' ∧ j ∈ X' then 1 else 0) = 0 := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, x ∉ s ∧ X = insert x s :=
    ⟨X.erase x, Finset.notMem_erase x X, (Finset.insert_erase hx).symm⟩
  rw [Finset.sum_powerset_insert (β := ℝ) hs, ← Finset.sum_add_distrib,
    Finset.card_insert_of_notMem hs]
  refine Finset.sum_eq_zero fun t ht => ?_
  have hts : t ⊆ s := Finset.mem_powerset.1 ht
  have hxt : x ∉ t := fun h => hs (hts h)
  have hcs : t.card ≤ s.card := Finset.card_le_card hts
  have hind : (i ∈ insert x t ∧ j ∈ insert x t) ↔ (i ∈ t ∧ j ∈ t) := by
    simp only [Finset.mem_insert, hxi.symm, hxj.symm, false_or]
  rw [Finset.card_insert_of_notMem hxt, show s.card + 1 - t.card = (s.card - t.card) + 1 by omega,
    show s.card + 1 - (t.card + 1) = s.card - t.card by omega, pow_succ]
  by_cases hit : i ∈ t ∧ j ∈ t
  · rw [ite_eq_left hit, ite_eq_left (hind.2 hit)]
    ring
  · rw [ite_eq_right hit, ite_eq_right (fun h => hit (hind.1 h))]
    ring

/-- A third arm at the star of a pair does not change the probability of the pair at order
three. -/
theorem armCoeff_blockEvent_pair_three [Fintype T] [DecidableEq T]
    (a : H → T → ℝ) {i j : T} (hij : i ≠ j) :
    armCoeff a (blockEvent {i, j}) 3 = 0 := by
  unfold armCoeff
  refine Finset.sum_eq_zero fun U hU => ?_
  have hU3 : armCount U = 3 := (Finset.mem_filter.1 hU).2
  have hstar : starCoeff (blockEvent {i, j}) U = 0 := by
    by_cases h1 : ∃ h, (U h).card = 1
    · obtain ⟨h, hh⟩ := h1
      exact starCoeff_eq_zero_of_card_eq_one _ hh
    · have h1' : ∀ h, (U h).card ≠ 1 := fun h hh => h1 ⟨h, hh⟩
      rcases eq_zero_or_singleArms_or_pairArms h1' (by omega) with
        h0 | ⟨h, X, -, rfl⟩ | ⟨h, k, X, Y, hhk, hX, hY, rfl⟩
      · rw [h0] at hU3
        simp [armCount] at hU3
      · rw [armCount_singleArms] at hU3
        obtain ⟨x, hx, hxi, hxj⟩ : ∃ x ∈ X, x ≠ i ∧ x ≠ j := by
          by_contra hno
          have hno' : ∀ x ∈ X, x ≠ i → x = j := fun x hx hxi => by
            by_contra hxj
            exact hno ⟨x, hx, hxi, hxj⟩
          have hsub : X ⊆ {i, j} := fun x hx => by
            by_cases hxi : x = i
            · simp [hxi]
            · simp [hno' x hx hxi]
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair hij] at hle
          omega
        rw [starCoeff_singleArms]
        simp only [blockEvent_pair_block hij]
        exact sum_powerset_pair_sign hx hxi hxj
      · rw [armCount_pairArms hhk] at hU3
        omega
  rw [hstar, mul_zero]

/-- **The block probabilities** (source (2)): `P_B = t ^ |B| M_B + O(t ^ (|B| + 1))`. -/
theorem abs_blockProb_starFamilyLaw_sub_le [Fintype T] [DecidableEq T]
    (a : H → T → ℝ) (ha : ∀ h i, 0 ≤ a h i) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {B : Finset T} (hB : 2 ≤ B.card) :
    |blockProb (starFamilyLaw fun h i => t * a h i) B - t ^ B.card * slopeMoment a B| ≤
      t ^ (B.card + 1) * Real.exp (slopeGamma a) := by
  have hF : ∀ π, |blockEvent B π| ≤ 1 := fun π => by
    unfold blockEvent
    split_ifs <;> norm_num
  have key := abs_sum_starFamilyLaw_mul_sub_le a ha ht0 ht1 (F := blockEvent B) hF (B.card + 1)
  have hsum : ∑ j ∈ range (B.card + 1), t ^ j * armCoeff a (blockEvent B) j =
      t ^ B.card * slopeMoment a B := by
    rw [sum_range_succ, sum_eq_zero fun j hj => by
      rw [armCoeff_blockEvent_of_lt a hB (mem_range.1 hj), mul_zero], zero_add,
      armCoeff_blockEvent_card a hB]
  rw [one_mul] at key
  rw [hsum] at key
  rw [← sum_mul_blockEvent]
  exact key

/-- **The pair probabilities** have no term of order three:
`P_ij = t ^ 2 M_ij + O(t ^ 4)`. -/
theorem abs_blockProb_pair_starFamilyLaw_sub_le [Fintype T] [DecidableEq T]
    (a : H → T → ℝ) (ha : ∀ h i, 0 ≤ a h i) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {i j : T} (hij : i ≠ j) :
    |blockProb (starFamilyLaw fun h i => t * a h i) {i, j} - t ^ 2 * slopeMoment a {i, j}| ≤
      t ^ 4 * Real.exp (slopeGamma a) := by
  have hF : ∀ π, |blockEvent {i, j} π| ≤ 1 := fun π => by
    unfold blockEvent
    split_ifs <;> norm_num
  have key := abs_sum_starFamilyLaw_mul_sub_le a ha ht0 ht1 (F := blockEvent {i, j}) hF 4
  have h2 : ({i, j} : Finset T).card = 2 := Finset.card_pair hij
  have c0 : armCoeff a (blockEvent {i, j}) 0 = 0 :=
    armCoeff_blockEvent_of_lt a h2.ge (by rw [h2]; norm_num)
  have c1 : armCoeff a (blockEvent {i, j}) 1 = 0 :=
    armCoeff_blockEvent_of_lt a h2.ge (by rw [h2]; norm_num)
  have c2 : armCoeff a (blockEvent {i, j}) 2 = slopeMoment a {i, j} := by
    have := armCoeff_blockEvent_card a h2.ge
    rwa [h2] at this
  have c3 : armCoeff a (blockEvent {i, j}) 3 = 0 := armCoeff_blockEvent_pair_three a hij
  have hsum : ∑ k ∈ range 4, t ^ k * armCoeff a (blockEvent {i, j}) k =
      t ^ 2 * slopeMoment a {i, j} := by
    simp only [sum_range_succ, sum_range_zero, c0, c1, c2, c3, mul_zero, zero_add, add_zero]
  rw [one_mul] at key
  rw [hsum] at key
  rw [← sum_mul_blockEvent]
  exact key

end Blocks

end Percolation
