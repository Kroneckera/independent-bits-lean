/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Algebra.ProductEstimates
public import Percolation.Tools.Algebra.BigOperators
public import Percolation.Undecidability.Hub.Expansion

/-!
# The covariance of two pairs of terminals of independent stars

Outline: `GUIDE.md` §10.4. Source: the hub undecidability theorem, proof §1, equation (3), catalog
`docs/06-law-spaces-computability-and-undecidability.md`, §6.4.

On four terminals, with `L_z = ∑_h a h z ∏_i a h i` (`slopeL`),
`C_{12,34} = t ^ 5 ∑_z (M_zuv M_zw + M_zv M_zuw - 2 L_z) + O(t ^ 6)`
(`abs_pairCov_starFamilyLaw_sub_le`), where `u` is the partner of `z` and `{v, w}` the other pair.
The coefficient `registerCoeff` is a sum over the eight pairs `(z, w)` of terminals in different
pairs (`registerPairs`). The terms of order four cancel (`armCoeff_pairPairEvent_four`); at order
five one terminal `z` has arms at two stars, one carrying every terminal but `w` and the other
carrying `z` and `w` (`armCoeff_pairPairEvent_five`).
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-! ### The covariance of two pairs on four terminals -/

section Covariance

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- `L_z = ∑_h a h z ∏_i a h i`. -/
noncomputable def slopeL (a : H → Fin 4 → ℝ) (z : Fin 4) : ℝ :=
  ∑ h, a h z * ∏ i, a h i

/-- The pairs `(z, w)` of terminals in different pairs `{0, 1}`, `{2, 3}`. -/
def registerPairs : Finset (Fin 4 × Fin 4) :=
  univ.filter fun zw => zw.1 < 2 ∧ 2 ≤ zw.2 ∨ 2 ≤ zw.1 ∧ zw.2 < 2

/-- Membership in `registerPairs`. -/
theorem mem_registerPairs {z w : Fin 4} :
    (z, w) ∈ registerPairs ↔ z < 2 ∧ 2 ≤ w ∨ 2 ≤ z ∧ w < 2 := by
  simp [registerPairs]

/-- The terminals of a pair of `registerPairs` are different. -/
theorem ne_of_mem_registerPairs {z w : Fin 4} (h : (z, w) ∈ registerPairs) : z ≠ w := by
  rintro rfl
  rcases mem_registerPairs.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd h1 (not_lt.2 h2)
  · exact absurd h2 (not_lt.2 h1)

/-- There are eight pairs of terminals in different pairs. -/
theorem card_registerPairs : registerPairs.card = 8 := by
  decide

/-- The coefficient `∑_z (M_zuv M_zw + M_zv M_zuw - 2 L_z)` of `t ^ 5` in the covariance of the
pairs `01` and `23`, where `u` is the partner of `z` and `{v, w}` the other pair: the sum of
`M_{[4] \ w} M_{zw}` over the pairs `(z, w)` of `registerPairs`, minus `2 ∑_z L_z`. -/
noncomputable def registerCoeff (a : H → Fin 4 → ℝ) : ℝ :=
  ∑ zw ∈ registerPairs, slopeMoment a (univ.erase zw.2) * slopeMoment a {zw.1, zw.2} -
    2 * ∑ z, slopeL a z

open scoped Classical in
/-- The indicator of the event that `0 ∼ 1` and `2 ∼ 3`. -/
noncomputable def pairPairEvent (π : Setoid (Fin 4)) : ℝ :=
  if π 0 1 ∧ π 2 3 then 1 else 0

/-- The relation of the join of two blocks of `Fin 4`, in the decidable form of
`Setoid.block_sup_block_rel_iff`. -/
private abbrev blockRel (X Y : Finset (Fin 4)) (x y : Fin 4) : Prop :=
  x = y ∨ (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y) ∨
    ((X ∩ Y).Nonempty ∧ (x ∈ X ∨ x ∈ Y) ∧ (y ∈ X ∨ y ∈ Y))

/-- The pairs `01` and `23` are both joined by the join of the blocks `X` and `Y`. -/
private abbrev pairJoin (X Y : Finset (Fin 4)) : Prop := blockRel X Y 0 1 ∧ blockRel X Y 2 3

/-- The join of two blocks of `Fin 4` gives `pairPairEvent` the value of `pairJoin`. -/
private theorem pairPairEvent_block_sup (X Y : Finset (Fin 4)) :
    pairPairEvent (Setoid.block (X : Set (Fin 4)) ⊔ Setoid.block (Y : Set (Fin 4))) =
      if pairJoin X Y then 1 else 0 := by
  unfold pairPairEvent
  simp only [Setoid.block_sup_block_rel_iff, pairJoin, blockRel, Finset.mem_coe, Set.mem_union,
    ← Finset.coe_inter, Finset.coe_nonempty]

/-- Two different terminals joined by the join of two blocks lie in their union. -/
private theorem mem_union_of_blockRel {X Y : Finset (Fin 4)} {x y : Fin 4} (hxy : x ≠ y)
    (h : blockRel X Y x y) : x ∈ X ∪ Y ∧ y ∈ X ∪ Y := by
  simp only [blockRel, hxy, false_or] at h
  simp only [mem_union]
  tauto

/-- A join of the pairs `01` and `23` covers every terminal. -/
private theorem pairJoin_union {X Y : Finset (Fin 4)} (h : pairJoin X Y) : X ∪ Y = univ := by
  obtain ⟨h0, h1⟩ := mem_union_of_blockRel (by decide) h.1
  obtain ⟨h2, h3⟩ := mem_union_of_blockRel (by decide) h.2
  refine eq_univ_of_forall fun x => ?_
  fin_cases x
  exacts [h0, h1, h2, h3]

/-- A set of two terminals containing `x ≠ y` is `{x, y}`. -/
private theorem eq_pair_of_card_eq_two {Z : Finset (Fin 4)} (hZ : Z.card = 2) {x y : Fin 4}
    (hxy : x ≠ y) (hx : x ∈ Z) (hy : y ∈ Z) : Z = {x, y} :=
  (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.2 hy))
    (by rw [hZ, card_pair hxy])).symm

/-- Two joined pairs of two-element blocks are `{0, 1}` and `{2, 3}`. -/
private theorem pairJoin_two {X Y : Finset (Fin 4)} (hX : X.card = 2) (hY : Y.card = 2)
    (h : pairJoin X Y) : (X = {0, 1} ∧ Y = {2, 3}) ∨ (X = {2, 3} ∧ Y = {0, 1}) := by
  have hI : ¬ (X ∩ Y).Nonempty := by
    have h4 := card_union_add_card_inter X Y
    rw [pairJoin_union h, card_univ, Fintype.card_fin, hX, hY] at h4
    rw [← card_pos]
    omega
  obtain ⟨h01, h23⟩ := h
  simp only [blockRel, hI, false_and, or_false] at h01 h23
  rcases h01 with h | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact absurd h (by decide)
  · obtain rfl := eq_pair_of_card_eq_two hX (by decide) h0 h1
    rcases h23 with h | ⟨h2, -⟩ | ⟨h2, h3⟩
    · exact absurd h (by decide)
    · exact absurd h2 (by decide)
    · exact Or.inl ⟨rfl, eq_pair_of_card_eq_two hY (by decide) h2 h3⟩
  · obtain rfl := eq_pair_of_card_eq_two hY (by decide) h0 h1
    rcases h23 with h | ⟨h2, h3⟩ | ⟨h2, -⟩
    · exact absurd h (by decide)
    · exact Or.inr ⟨eq_pair_of_card_eq_two hX (by decide) h2 h3, rfl⟩
    · exact absurd h2 (by decide)

/-- If the pairs `01` and `23` are joined, `pairPairEvent` takes the value one. -/
private theorem pairPairEvent_eq_one_of_rel (π : Setoid (Fin 4)) (h01 : π 0 1) (h23 : π 2 3) :
    pairPairEvent π = 1 := by
  unfold pairPairEvent
  rw [ite_eq_left ⟨h01, h23⟩]

omit [DecidableEq H] in
/-- Joining both pairs needs four arms: the partitions of fewer arms do not join both pairs. -/
private theorem four_le_armCount_of_pairPairEvent {φ : H → Finset (Fin 4)}
    (hφ : pairPairEvent (hubPartition φ) ≠ 0) : 4 ≤ armCount φ := by
  unfold pairPairEvent at hφ
  have hj : hubPartition φ 0 1 ∧ hubPartition φ 2 3 := by
    by_contra hc
    exact hφ (ite_eq_right hc)
  obtain ⟨h0, h1⟩ := mem_biUnion_of_hubPartition_rel (by decide) hj.1
  obtain ⟨h2, h3⟩ := mem_biUnion_of_hubPartition_rel (by decide) hj.2
  have hsub : (univ : Finset (Fin 4)) ⊆ univ.biUnion φ := by
    intro x _
    fin_cases x
    exacts [h0, h1, h2, h3]
  calc 4 = (univ : Finset (Fin 4)).card := by simp
    _ ≤ (univ.biUnion φ).card := card_le_card hsub
    _ ≤ ∑ h, (φ h).card := card_biUnion_le
    _ = armCount φ := rfl

omit [DecidableEq H] in
/-- The partition of fewer than four arms does not join both pairs. -/
private theorem pairPairEvent_hubPartition_eq_zero {φ : H → Finset (Fin 4)}
    (hφ : armCount φ < 4) : pairPairEvent (hubPartition φ) = 0 := by
  by_contra hne
  exact absurd (four_le_armCount_of_pairPairEvent hne) (by omega)

/-- Fewer than four arms do not join both pairs. -/
theorem armCoeff_pairPairEvent_of_lt (a : H → Fin 4 → ℝ) {j : ℕ} (hj : j < 4) :
    armCoeff a pairPairEvent j = 0 := by
  unfold armCoeff
  refine sum_eq_zero fun U hU => ?_
  simp only [mem_filter, mem_univ, true_and] at hU
  rw [starCoeff_eq_zero_of_armCount_lt (m := 4) (U := U)
    (fun φ hφ => pairPairEvent_hubPartition_eq_zero hφ) (by omega), mul_zero]

omit [Fintype H] in
/-- Two families of arms at two stars coincide only with the same stars and arm sets, when the
arm sets are nonempty and the two pairs of arm sets are not interchanged. -/
private theorem pairArms_inj {h k h' k' : H} (hne : h ≠ k) (hne' : h' ≠ k')
    {X Y X' Y' : Finset (Fin 4)} (hX : X ≠ ∅) (hY : Y ≠ ∅) (hXY : X ≠ Y') (hYX : Y ≠ X')
    (e : pairArms h X k Y = pairArms h' X' k' Y') :
    h = h' ∧ k = k' ∧ X = X' ∧ Y = Y' := by
  have e1 := congrFun e h
  have e2 := congrFun e k
  simp only [pairArms_apply, hne, ite_false, ite_true] at e1 e2
  by_cases hk' : h = k'
  · simp only [hk', ite_true] at e1
    exact absurd e1 hXY
  by_cases hh : h = h'
  swap
  · simp only [hk', hh, ite_false] at e1
    exact absurd e1 hX
  subst hh
  simp only [hk', ite_false, ite_true] at e1
  by_cases hkk : k = k'
  · simp only [hkk, ite_true] at e2
    exact ⟨rfl, hkk, e1, e2⟩
  by_cases hkh : k = h
  · simp only [hkh, hk', ite_false, ite_true] at e2
    exact absurd e2 hYX
  · simp only [hkk, hkh, ite_false] at e2
    exact absurd e2 hY

omit [Fintype H] in
/-- A single star with all four terminals is not a pair of stars. -/
private theorem singleArms_ne_pairArms (d h k : H) :
    singleArms d (univ : Finset (Fin 4)) ≠ pairArms h {0, 1} k {2, 3} := by
  intro e
  have e1 := congrFun e d
  rw [singleArms_apply, pairArms_apply, ite_eq_left rfl] at e1
  split_ifs at e1 <;> (have h4 := congrArg Finset.card e1; revert h4; decide)

/-- **Order four**: all four arms at one star, or the two pairs at two stars. -/
theorem armCoeff_pairPairEvent_four (a : H → Fin 4 → ℝ) :
    armCoeff a pairPairEvent 4 = slopeMoment a {0, 1} * slopeMoment a {2, 3} := by
  have hR : slopeMoment a {0, 1} * slopeMoment a {2, 3} =
      ∑ p : H × H, (∏ i ∈ ({0, 1} : Finset (Fin 4)), a p.1 i) *
        ∏ i ∈ ({2, 3} : Finset (Fin 4)), a p.2 i := by
    rw [Fintype.sum_prod_type]
    simp only [slopeMoment, sum_mul_sum]
  have hsingle : ∀ h : H, starCoeff pairPairEvent (singleArms h univ) = 1 := by
    intro h
    rw [starCoeff_eq_of_armCount_eq (m := 4) (U := singleArms h univ)
      (fun φ hφ => pairPairEvent_hubPartition_eq_zero hφ)
      (by rw [armCount_singleArms, card_univ, Fintype.card_fin])]
    have hmem : ∀ x : Fin 4, x ∈ singleArms h univ h := fun x => by simp [singleArms_apply]
    exact pairPairEvent_eq_one_of_rel _ (hubPartition_rel_of_mem _ (h := h) (hmem 0) (hmem 1))
      (hubPartition_rel_of_mem _ (h := h) (hmem 2) (hmem 3))
  have hpair : ∀ h k : H, h ≠ k →
      starCoeff pairPairEvent (pairArms h {0, 1} k {2, 3}) = 1 := by
    intro h k hne
    rw [starCoeff_eq_of_armCount_eq (m := 4) (U := pairArms h {0, 1} k {2, 3})
      (fun φ hφ => pairPairEvent_hubPartition_eq_zero hφ)
      (by rw [armCount_pairArms hne]; decide), hubPartition_pairArms hne,
      pairPairEvent_block_sup, ite_eq_left (by decide)]
  have hvalO : ∀ h k : H, h ≠ k →
      (∏ i ∈ ({0, 1} : Finset (Fin 4)), a h i) * ∏ i ∈ ({2, 3} : Finset (Fin 4)), a k i =
        (∏ h', ∏ i ∈ pairArms h {0, 1} k {2, 3} h', a h' i) *
          starCoeff pairPairEvent (pairArms h {0, 1} k {2, 3}) := by
    intro h k hne
    rw [hpair h k hne, mul_one, prod_pairArms a hne]
  have hvalD : ∀ h : H, (∏ i ∈ ({0, 1} : Finset (Fin 4)), a h i) *
      ∏ i ∈ ({2, 3} : Finset (Fin 4)), a h i =
        (∏ h', ∏ i ∈ singleArms h univ h', a h' i) *
          starCoeff pairPairEvent (singleArms h univ) := by
    intro h
    rw [hsingle h, mul_one, prod_singleArms, ← prod_union (by decide),
      show ({0, 1} ∪ {2, 3} : Finset (Fin 4)) = univ by decide]
  have hbij : armCoeff a pairPairEvent 4 = ∑ p : H × H,
      (∏ i ∈ ({0, 1} : Finset (Fin 4)), a p.1 i) * ∏ i ∈ ({2, 3} : Finset (Fin 4)), a p.2 i := by
    unfold armCoeff
    refine Eq.symm (sum_bij_ne_zero (fun p _ _ =>
      if p.1 = p.2 then singleArms p.1 univ else pairArms p.1 {0, 1} p.2 {2, 3}) ?_ ?_ ?_ ?_)
    · intro p _ _
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      split_ifs with hd
      · rw [armCount_singleArms, card_univ, Fintype.card_fin]
      · rw [armCount_pairArms hd]
        decide
    · rintro ⟨p1, p2⟩ - - ⟨q1, q2⟩ - - e
      dsimp only at e
      by_cases hp : p1 = p2 <;> by_cases hq : q1 = q2
      · rw [ite_eq_left hp, ite_eq_left hq] at e
        have e1 := congrFun e p1
        rw [singleArms_apply, singleArms_apply, ite_eq_left rfl] at e1
        split_ifs at e1 with h1
        · exact Prod.ext h1 (show p2 = q2 by rw [← hp, h1, hq])
        · simp at e1
      · rw [ite_eq_left hp, ite_eq_right hq] at e
        exact (singleArms_ne_pairArms _ _ _ e).elim
      · rw [ite_eq_right hp, ite_eq_left hq] at e
        exact (singleArms_ne_pairArms _ _ _ e.symm).elim
      · rw [ite_eq_right hp, ite_eq_right hq] at e
        obtain ⟨h1, h2, -, -⟩ := pairArms_inj hp hq (by decide) (by decide) (by decide)
          (by decide) e
        exact Prod.ext h1 h2
    · intro U hU hgU
      have hc : armCount U = 4 := by
        simpa only [mem_filter, mem_univ, true_and] using hU
      have hsc : starCoeff pairPairEvent U ≠ 0 := right_ne_zero_of_mul hgU
      have hcard : ∀ h, (U h).card ≠ 1 := fun h h1 => hsc (starCoeff_eq_zero_of_card_eq_one _ h1)
      rcases eq_zero_or_singleArms_or_pairArms hcard (by omega) with
        h0 | ⟨h, X, -, rfl⟩ | ⟨h, k, X, Y, hne, hX, hY, rfl⟩
      · rw [h0] at hc
        simp [armCount] at hc
      · rw [armCount_singleArms] at hc
        obtain rfl : X = univ := eq_univ_of_card X (by rw [hc]; simp)
        refine ⟨(h, h), mem_univ _, ?_, ?_⟩
        · change (∏ i ∈ ({0, 1} : Finset (Fin 4)), a h i) *
            ∏ i ∈ ({2, 3} : Finset (Fin 4)), a h i ≠ 0
          rw [hvalD h]
          exact hgU
        · simp
      · rw [armCount_pairArms hne] at hc
        have hc4 : armCount (pairArms h X k Y) = 4 := by
          rw [armCount_pairArms hne]; omega
        rw [starCoeff_eq_of_armCount_eq (m := 4)
          (fun φ hφ => pairPairEvent_hubPartition_eq_zero hφ) hc4, hubPartition_pairArms hne,
          pairPairEvent_block_sup] at hsc
        have hj : pairJoin X Y := by
          by_contra hj
          exact hsc (ite_eq_right hj)
        rcases pairJoin_two (by omega) (by omega) hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨(h, k), mem_univ _, ?_, ?_⟩
          · change (∏ i ∈ ({0, 1} : Finset (Fin 4)), a h i) *
              ∏ i ∈ ({2, 3} : Finset (Fin 4)), a k i ≠ 0
            rw [hvalO h k hne]
            exact hgU
          · simp [hne]
        · rw [pairArms_comm hne] at hgU
          refine ⟨(k, h), mem_univ _, ?_, ?_⟩
          · change (∏ i ∈ ({0, 1} : Finset (Fin 4)), a k i) *
              ∏ i ∈ ({2, 3} : Finset (Fin 4)), a h i ≠ 0
            rw [hvalO k h hne.symm]
            exact hgU
          · simp only [ite_eq_right hne.symm]
            exact pairArms_comm hne.symm _ _
    · rintro ⟨h, k⟩ - -
      dsimp only
      by_cases hk : h = k
      · subst hk
        rw [ite_eq_left rfl]
        exact hvalD h
      · rw [ite_eq_right hk]
        exact hvalO h k hk
  rw [hbij, hR]

/-- The Möbius table of the arm sets `univ.erase w` and `{z, w}`, over `ℤ` (by `decide` over
`Fin 4 × Fin 4`): it is one when `z` and `w` lie in different pairs, and zero otherwise. -/
private theorem sum_powerset_sign_pairJoin_int : ∀ z w : Fin 4, z ≠ w →
    (∑ X' ∈ (univ.erase w).powerset, ∑ Y' ∈ ({z, w} : Finset (Fin 4)).powerset,
      (-1 : ℤ) ^ ((univ.erase w).card - X'.card) *
        (-1 : ℤ) ^ (({z, w} : Finset (Fin 4)).card - Y'.card) *
          if pairJoin X' Y' then 1 else 0) =
      if z < 2 ∧ 2 ≤ w ∨ 2 ≤ z ∧ w < 2 then 1 else 0 := by
  decide

/-- The coefficient of the arm sets `univ.erase w` at `h` and `{z, w}` at `k`: one when `z` and
`w` lie in different pairs, and zero otherwise. -/
private theorem starCoeff_pairPairEvent_erase_pair {h k : H} (hne : h ≠ k) {z w : Fin 4}
    (hzw : z ≠ w) : starCoeff pairPairEvent (pairArms h (univ.erase w) k {z, w}) =
      if (z, w) ∈ registerPairs then 1 else 0 := by
  rw [starCoeff_pairArms _ hne]
  simp only [pairPairEvent_block_sup, mem_registerPairs]
  exact_mod_cast sum_powerset_sign_pairJoin_int z w hzw

/-- Arm sets that do not cover the terminals have no join of both pairs below them. -/
private theorem starCoeff_pairPairEvent_eq_zero {h k : H} (hne : h ≠ k) {X Y : Finset (Fin 4)}
    (hU : X ∪ Y ≠ univ) : starCoeff pairPairEvent (pairArms h X k Y) = 0 := by
  rw [starCoeff_pairArms _ hne]
  refine sum_eq_zero fun X' hX' => sum_eq_zero fun Y' hY' => ?_
  refine mul_eq_zero_of_right _ ((pairPairEvent_block_sup X' Y').trans (ite_eq_right fun hj =>
    hU (eq_univ_of_forall fun x => union_subset_union (mem_powerset.1 hX') (mem_powerset.1 hY')
      ?_)))
  rw [pairJoin_union hj]
  exact mem_univ x

/-- Arm sets of sizes three and two with a nonzero coefficient are `univ.erase w` and `{z, w}`
for a pair `(z, w)` of `registerPairs`. -/
private theorem exists_mem_registerPairs_of_starCoeff_ne_zero {h k : H} (hne : h ≠ k)
    {X Y : Finset (Fin 4)} (hX : X.card = 3) (hY : Y.card = 2)
    (hsc : starCoeff pairPairEvent (pairArms h X k Y) ≠ 0) :
    ∃ z w, (z, w) ∈ registerPairs ∧ X = univ.erase w ∧ Y = {z, w} := by
  have hU : X ∪ Y = univ := by_contra fun hU => hsc (starCoeff_pairPairEvent_eq_zero hne hU)
  obtain ⟨w, hw⟩ := card_eq_one.1 (show Xᶜ.card = 1 by simp [card_compl, hX])
  have hX' : X = univ.erase w := by rw [← compl_compl X, hw, compl_singleton]
  have hwY : w ∈ Y := by
    rcases mem_union.1 (hU ▸ mem_univ w) with h' | h'
    · exact absurd h' (by rw [hX']; exact notMem_erase w univ)
    · exact h'
  obtain ⟨z, hz⟩ := card_eq_one.1 (show (Y.erase w).card = 1 by rw [card_erase_of_mem hwY, hY])
  have hzw : z ≠ w := ne_of_mem_erase (hz ▸ mem_singleton_self z)
  have hY' : Y = {z, w} := by rw [← insert_erase hwY, hz, pair_comm]
  subst hX' hY'
  refine ⟨z, w, by_contra fun hn => hsc ?_, rfl, rfl⟩
  rw [starCoeff_pairPairEvent_erase_pair hne hzw, ite_eq_right hn]

/-- **Order five**: one terminal `z` has arms at two stars `h ≠ k`; the star `h` carries every
terminal but a terminal `w` of the other pair, and `k` carries `z` and `w`. -/
theorem armCoeff_pairPairEvent_five (a : H → Fin 4 → ℝ) :
    armCoeff a pairPairEvent 5 = registerCoeff a := by
  have hmem {q : (H × H) × Fin 4 × Fin 4} :
      q ∈ (univ : Finset H).offDiag ×ˢ registerPairs ↔ q.1.1 ≠ q.1.2 ∧ q.2 ∈ registerPairs := by
    simp [mem_offDiag]
  have hval : ∀ q ∈ (univ : Finset H).offDiag ×ˢ registerPairs,
      (∏ h', ∏ i ∈ pairArms q.1.1 (univ.erase q.2.2) q.1.2 {q.2.1, q.2.2} h', a h' i) *
        starCoeff pairPairEvent (pairArms q.1.1 (univ.erase q.2.2) q.1.2 {q.2.1, q.2.2}) =
      (∏ i ∈ univ.erase q.2.2, a q.1.1 i) * ∏ i ∈ {q.2.1, q.2.2}, a q.1.2 i := by
    rintro ⟨⟨h, k⟩, z, w⟩ hq
    obtain ⟨hne, hzw⟩ := hmem.1 hq
    rw [starCoeff_pairPairEvent_erase_pair hne (ne_of_mem_registerPairs hzw), ite_eq_left hzw,
      mul_one, prod_pairArms a hne]
  have hbij : armCoeff a pairPairEvent 5 = ∑ q ∈ (univ : Finset H).offDiag ×ˢ registerPairs,
      (∏ i ∈ univ.erase q.2.2, a q.1.1 i) * ∏ i ∈ {q.2.1, q.2.2}, a q.1.2 i := by
    unfold armCoeff
    refine Eq.symm (sum_bij_ne_zero
      (fun q _ _ => pairArms q.1.1 (univ.erase q.2.2) q.1.2 {q.2.1, q.2.2}) ?_ ?_ ?_
      fun q hq _ => (hval q hq).symm)
    · rintro ⟨⟨h, k⟩, z, w⟩ hq -
      obtain ⟨hne, hzw⟩ := hmem.1 hq
      rw [mem_filter, armCount_pairArms hne, card_pair (ne_of_mem_registerPairs hzw)]
      exact ⟨mem_univ _, by simp⟩
    · rintro ⟨⟨h, k⟩, z, w⟩ hq - ⟨⟨h', k'⟩, z', w'⟩ hq' - e
      obtain ⟨hne, hzw⟩ := hmem.1 hq
      obtain ⟨hne', hzw'⟩ := hmem.1 hq'
      have hc (w : Fin 4) : (univ.erase w).card = 3 := by simp
      have hlt (w z' w' : Fin 4) : univ.erase w ≠ {z', w'} := fun h0 => by
        have h3 := hc w
        rw [h0] at h3
        have := card_le_two (a := z') (b := w')
        omega
      obtain ⟨rfl, rfl, hX, hY⟩ := pairArms_inj hne hne' (fun h0 => by simpa [h0] using hc w)
        (insert_nonempty _ _).ne_empty (hlt w z' w') (fun h0 => hlt w' z w h0.symm) e
      obtain rfl := (erase_inj univ (mem_univ w)).1 hX
      obtain rfl : z = z' := by
        rcases mem_insert.1 (hY ▸ mem_insert_self z {w}) with h0 | h0
        · exact h0
        · exact absurd (mem_singleton.1 h0) (ne_of_mem_registerPairs hzw)
      rfl
    · intro U hU hgU
      have hc : armCount U = 5 := (mem_filter.1 hU).2
      have hsc : starCoeff pairPairEvent U ≠ 0 := right_ne_zero_of_mul hgU
      have hcard : ∀ h, (U h).card ≠ 1 := fun h h1 => hsc (starCoeff_eq_zero_of_card_eq_one _ h1)
      rcases eq_zero_or_singleArms_or_pairArms hcard hc.le with
        h0 | ⟨h, X, -, rfl⟩ | ⟨h, k, X, Y, hne, hX, hY, rfl⟩
      · rw [h0] at hc
        simp [armCount] at hc
      · rw [armCount_singleArms] at hc
        have hle := card_le_univ X
        simp only [Fintype.card_fin] at hle
        omega
      · rw [armCount_pairArms hne] at hc
        rcases (show X.card = 3 ∧ Y.card = 2 ∨ X.card = 2 ∧ Y.card = 3 by omega) with
          ⟨hX3, hY2⟩ | ⟨hX2, hY3⟩
        · obtain ⟨z, w, hzw, rfl, rfl⟩ :=
            exists_mem_registerPairs_of_starCoeff_ne_zero hne hX3 hY2 hsc
          have hq := (hmem (q := ((h, k), (z, w)))).2 ⟨hne, hzw⟩
          exact ⟨_, hq, by rwa [← hval _ hq], rfl⟩
        · rw [pairArms_comm hne] at hsc hgU ⊢
          obtain ⟨z, w, hzw, rfl, rfl⟩ :=
            exists_mem_registerPairs_of_starCoeff_ne_zero hne.symm hY3 hX2 hsc
          have hq := (hmem (q := ((k, h), (z, w)))).2 ⟨hne.symm, hzw⟩
          exact ⟨_, hq, by rwa [← hval _ hq], rfl⟩
  have hpair : ∀ zw ∈ registerPairs, ∑ hk ∈ (univ : Finset H).offDiag,
      (∏ i ∈ univ.erase zw.2, a hk.1 i) * ∏ i ∈ {zw.1, zw.2}, a hk.2 i =
        slopeMoment a (univ.erase zw.2) * slopeMoment a {zw.1, zw.2} - slopeL a zw.1 := by
    rintro ⟨z, w⟩ hzw
    refine (sum_offDiag_mul univ (fun h => ∏ i ∈ univ.erase w, a h i)
      fun h => ∏ i ∈ {z, w}, a h i).trans ?_
    rw [slopeMoment, slopeMoment, slopeL]
    refine congrArg _ (sum_congr rfl fun h _ => ?_)
    rw [prod_pair (ne_of_mem_registerPairs hzw), ← prod_erase_mul univ (a h) (mem_univ w)]
    ring
  have hfib : ∑ zw ∈ registerPairs, slopeL a zw.1 = 2 * ∑ z, slopeL a z := by
    have hcard : ∀ z : Fin 4, (registerPairs.filter fun zw => zw.1 = z).card = 2 := by decide
    rw [sum_comp, mul_sum, show registerPairs.image Prod.fst = univ by decide]
    exact sum_congr rfl fun z _ => by rw [hcard z, two_nsmul, two_mul]
  rw [hbij, sum_product_right, sum_congr rfl fun zw hzw => hpair zw hzw, sum_sub_distrib, hfib,
    registerCoeff]

/-- The probability of the event `0 ∼ 1` and `2 ∼ 3` is the mean of `pairPairEvent`. -/
private theorem lawProb_pair_eq_sum (μ : Setoid (Fin 4) → ℝ) :
    lawProb μ {π | π 0 1 ∧ π 2 3} = ∑ π, μ π * pairPairEvent π := by
  unfold lawProb
  refine sum_congr rfl fun π _ => ?_
  unfold pairPairEvent
  by_cases hc : π 0 1 ∧ π 2 3 <;> simp [hc, Set.indicator]

/-- **The covariance of two pairs** (source (3)):
`C_{12,34} = t ^ 5 ∑_z (M_zuv M_zw + M_zv M_zuw - 2 L_z) + O(t ^ 6)`. -/
theorem abs_pairCov_starFamilyLaw_sub_le (a : H → Fin 4 → ℝ) (ha : ∀ h i, 0 ≤ a h i) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |pairCov (starFamilyLaw fun h i => t * a h i) 0 1 2 3 - t ^ 5 * registerCoeff a| ≤
      t ^ 6 * ((1 + slopeMoment a {0, 1} + slopeMoment a {2, 3}) * Real.exp (slopeGamma a) +
        Real.exp (2 * slopeGamma a)) := by
  have hF : ∀ π : Setoid (Fin 4), |pairPairEvent π| ≤ 1 := fun π => by
    unfold pairPairEvent
    split_ifs <;> norm_num
  have hS : |lawProb (starFamilyLaw fun h i => t * a h i) {π | π 0 1 ∧ π 2 3} -
      (t ^ 4 * (slopeMoment a {0, 1} * slopeMoment a {2, 3}) + t ^ 5 * registerCoeff a)| ≤
        t ^ 6 * Real.exp (slopeGamma a) := by
    have h := abs_sum_starFamilyLaw_mul_sub_le a ha ht0 ht1 hF 6
    simp only [sum_range_succ, sum_range_zero, armCoeff_pairPairEvent_of_lt a (by norm_num : 0 < 4),
      armCoeff_pairPairEvent_of_lt a (by norm_num : 1 < 4),
      armCoeff_pairPairEvent_of_lt a (by norm_num : 2 < 4),
      armCoeff_pairPairEvent_of_lt a (by norm_num : 3 < 4), armCoeff_pairPairEvent_four,
      armCoeff_pairPairEvent_five, mul_zero, zero_add, one_mul] at h
    rwa [lawProb_pair_eq_sum]
  have hb01 := abs_blockProb_pair_starFamilyLaw_sub_le a ha ht0 ht1 (i := 0) (j := 1) (by decide)
  have hb23 := abs_blockProb_pair_starFamilyLaw_sub_le a ha ht0 ht1 (i := 2) (j := 3) (by decide)
  rw [blockProb_pair] at hb01 hb23
  have hM01 : 0 ≤ slopeMoment a {0, 1} := sum_nonneg fun h _ => prod_nonneg fun i _ => ha h i
  have hM23 : 0 ≤ slopeMoment a {2, 3} := sum_nonneg fun h _ => prod_nonneg fun i _ => ha h i
  calc _ = |(lawProb (starFamilyLaw fun h i => t * a h i) {π | π 0 1 ∧ π 2 3} -
          (t ^ 4 * (slopeMoment a {0, 1} * slopeMoment a {2, 3}) + t ^ 5 * registerCoeff a)) -
        (connProb (starFamilyLaw fun h i => t * a h i) 0 1 *
            connProb (starFamilyLaw fun h i => t * a h i) 2 3 -
          t ^ 2 * slopeMoment a {0, 1} * (t ^ 2 * slopeMoment a {2, 3}))| := by
        rw [pairCov_def]
        ring_nf
    _ ≤ t ^ 6 * Real.exp (slopeGamma a) +
        (|t ^ 2 * slopeMoment a {0, 1}| * (t ^ 4 * Real.exp (slopeGamma a)) +
          |t ^ 2 * slopeMoment a {2, 3}| * (t ^ 4 * Real.exp (slopeGamma a)) +
          t ^ 4 * Real.exp (slopeGamma a) * (t ^ 4 * Real.exp (slopeGamma a))) := by
        refine (abs_sub _ _).trans (add_le_add hS ((abs_mul_sub_mul_le_add _ _ _ _).trans ?_))
        gcongr
    _ = t ^ 6 * ((1 + slopeMoment a {0, 1} + slopeMoment a {2, 3}) * Real.exp (slopeGamma a)) +
        t ^ 8 * (Real.exp (slopeGamma a) * Real.exp (slopeGamma a)) := by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        ring
    _ ≤ t ^ 6 * ((1 + slopeMoment a {0, 1} + slopeMoment a {2, 3}) * Real.exp (slopeGamma a)) +
        t ^ 6 * (Real.exp (slopeGamma a) * Real.exp (slopeGamma a)) := by
        gcongr _ + ?_ * _
        exact pow_le_pow_of_le_one ht0 ht1 (by norm_num)
    _ = _ := by rw [two_mul, Real.exp_add]; ring

end Covariance

end Percolation
