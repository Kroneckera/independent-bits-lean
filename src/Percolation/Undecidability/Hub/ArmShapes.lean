/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Hub.StarCoeff

/-!
# Arms at one or two stars

Outline: `GUIDE.md` §10.4. Source: the hub undecidability theorem, proof §1, catalog
`docs/06-law-spaces-computability-and-undecidability.md`, §6.4.

Families of at most five arms, none alone at its star, have their arms at one or two stars
(`eq_zero_or_singleArms_or_pairArms`); the Möbius coefficients of arms at one or two stars are
alternating sums over the subsets of their arm sets (`starCoeff_singleArms`,
`starCoeff_pairArms`), and the partition of arms at two stars is the join of two blocks
(`hubPartition_pairArms`, with `Setoid.block_sup_block_rel_iff`).
-/

@[expose] public section

open Finset

namespace Percolation

/-! ### Arms at one or two stars -/

section Shapes

variable {T H : Type*}

/-- Arms on the set `X` at the star `h` only. -/
def singleArms [DecidableEq H] (h : H) (X : Finset T) : H → Finset T :=
  Function.update (fun _ => ∅) h X

/-- Arms on the set `X` at the star `h` and on the set `Y` at the star `k`. -/
def pairArms [DecidableEq H] (h : H) (X : Finset T) (k : H) (Y : Finset T) : H → Finset T :=
  Function.update (singleArms h X) k Y

/-- The arm sets of one star, evaluated at a star. -/
theorem singleArms_apply [DecidableEq H] (h : H) (X : Finset T) (x : H) :
    singleArms h X x = if x = h then X else ∅ := by
  simp only [singleArms, Function.update_apply]

/-- The arm sets of two stars, evaluated at a star. -/
theorem pairArms_apply [DecidableEq H] (h k : H) (X Y : Finset T) (x : H) :
    pairArms h X k Y x = if x = k then Y else if x = h then X else ∅ := by
  simp only [pairArms, singleArms, Function.update_apply]

/-- Two stars carrying two arm sets can be listed in either order. -/
theorem pairArms_comm [DecidableEq H] {h k : H} (hne : h ≠ k) (X Y : Finset T) :
    pairArms h X k Y = pairArms k Y h X := by
  funext x
  rw [pairArms_apply, pairArms_apply]
  by_cases hxk : x = k
  · have hxh : ¬x = h := fun e => hne (e.symm.trans hxk)
    rw [ite_eq_left hxk, ite_eq_right hxh, ite_eq_left hxk]
  · by_cases hxh : x = h
    · rw [ite_eq_right hxk, ite_eq_left hxh, ite_eq_left hxh]
    · rw [ite_eq_right hxk, ite_eq_right hxh, ite_eq_right hxh, ite_eq_right hxk]

/-- The product of the slopes over the arms of two stars. -/
theorem prod_pairArms [Fintype H] [DecidableEq H] (a : H → T → ℝ) {h k : H} (hne : h ≠ k)
    (X Y : Finset T) :
    ∏ h', ∏ i ∈ pairArms h X k Y h', a h' i = (∏ i ∈ X, a h i) * ∏ i ∈ Y, a k i := by
  rw [Fintype.prod_eq_mul h k hne]
  · simp [pairArms_apply, hne]
  · intro x hx
    simp [pairArms_apply, hx.1, hx.2]

/-- Two terminals in the arm set of one star are joined. -/
theorem hubPartition_rel_of_mem (φ : H → Finset T) {h : H} {x y : T} (hx : x ∈ φ h)
    (hy : y ∈ φ h) : hubPartition φ x y := by
  unfold hubPartition
  exact le_iSup (fun h => Setoid.block ((φ h : Finset T) : Set T)) h
    (Setoid.block_rel.2 (Or.inr ⟨Finset.mem_coe.2 hx, Finset.mem_coe.2 hy⟩))

/-- If the arm sets vanish off the stars `h` and `k`, the partition is the join of their blocks. -/
private theorem hubPartition_eq_sup_of_eq_empty (φ : H → Finset T) {h k : H}
    (hφ : ∀ h', h' ≠ h → h' ≠ k → φ h' = ∅) :
    hubPartition φ = Setoid.block (φ h : Set T) ⊔ Setoid.block (φ k : Set T) := by
  unfold hubPartition
  refine le_antisymm (iSup_le fun h' => ?_)
    (sup_le (le_iSup (fun h' => Setoid.block (φ h' : Set T)) h)
      (le_iSup (fun h' => Setoid.block (φ h' : Set T)) k))
  by_cases hh : h' = h
  · subst hh
    exact le_sup_left
  by_cases hk : h' = k
  · subst hk
    exact le_sup_right
  · simp only [hφ h' hh hk, Finset.coe_empty, Setoid.block_empty, bot_le]

/-- The partition of the arm sets of two stars is the join of their two blocks. -/
theorem hubPartition_pairArms [DecidableEq H] {h k : H} (hne : h ≠ k) (X Y : Finset T) :
    hubPartition (pairArms h X k Y) = Setoid.block (X : Set T) ⊔ Setoid.block (Y : Set T) := by
  have hh : pairArms h X k Y h = X := by rw [pairArms_apply, ite_eq_right hne, ite_eq_left rfl]
  have hk : pairArms h X k Y k = Y := by rw [pairArms_apply, ite_eq_left rfl]
  rw [hubPartition_eq_sup_of_eq_empty (pairArms h X k Y) (h := h) (k := k)
    (fun h' h1 h2 => by rw [pairArms_apply, ite_eq_right h2, ite_eq_right h1]), hh, hk]

/-- **Shapes of few arms**: a family of at most five arms, none alone at its star, has its arms
at one or two stars. -/
theorem eq_zero_or_singleArms_or_pairArms [Fintype H] [DecidableEq H]
    {U : H → Finset T} (hU : ∀ h, (U h).card ≠ 1)
    (h5 : armCount U ≤ 5) :
    U = (fun _ => ∅) ∨ (∃ h X, 2 ≤ X.card ∧ U = singleArms h X) ∨
      ∃ h k X Y, h ≠ k ∧ 2 ≤ X.card ∧ 2 ≤ Y.card ∧ U = pairArms h X k Y := by
  obtain ⟨s, hs⟩ : ∃ s : Finset H, s = univ.filter (fun h => (U h).card ≠ 0) := ⟨_, rfl⟩
  have hmem : ∀ h, h ∈ s ↔ (U h).card ≠ 0 := fun h => by
    rw [hs, Finset.mem_filter]
    simp
  have hsum : s.card • 2 ≤ armCount U := by
    calc s.card • 2 ≤ ∑ h ∈ s, (U h).card := Finset.card_nsmul_le_sum s _ 2 fun h hh => by
          have h1 := (hmem h).1 hh
          have h2 := hU h
          omega
      _ = ∑ h, (U h).card := by rw [hs, Finset.sum_filter_ne_zero]
      _ = armCount U := rfl
  rw [smul_eq_mul] at hsum
  have hcard : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  have hnot : ∀ k, k ∉ s → U k = ∅ := fun k hk => by
    rw [hmem] at hk
    exact Finset.card_eq_zero.1 (by omega)
  rcases hcard with h0 | h1 | h2
  · left
    rw [Finset.card_eq_zero] at h0
    funext k
    exact hnot k (by simp [h0])
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
    have hUa : 2 ≤ (U a).card := by
      have h1' := (hmem a).1 (by rw [ha]; exact Finset.mem_singleton_self a)
      have := hU a
      omega
    right
    left
    refine ⟨a, U a, hUa, funext fun k => ?_⟩
    rw [singleArms]
    by_cases hk : k = a
    · rw [hk, Function.update_self]
    · rw [Function.update_of_ne hk]
      exact hnot k (by rw [ha]; simpa using hk)
  · obtain ⟨x, y, hxy, hs2⟩ := Finset.card_eq_two.1 h2
    have hx : x ∈ s := by rw [hs2]; simp
    have hy : y ∈ s := by rw [hs2]; simp
    have hUx : 2 ≤ (U x).card := by
      have := (hmem x).1 hx
      have := hU x
      omega
    have hUy : 2 ≤ (U y).card := by
      have := (hmem y).1 hy
      have := hU y
      omega
    right
    right
    refine ⟨x, y, U x, U y, hxy, hUx, hUy, funext fun k => ?_⟩
    simp only [pairArms, singleArms, Function.update_apply]
    split_ifs with h1 h2'
    · rw [h1]
    · rw [h2']
    · exact hnot k (by rw [hs2]; simp [h1, h2'])

/-- The coefficient of arms at one star. -/
theorem starCoeff_singleArms [Fintype H] [DecidableEq H] (F : Setoid T → ℝ) (h : H) (X : Finset T) :
    starCoeff F (singleArms h X) =
      ∑ X' ∈ X.powerset, (-1 : ℝ) ^ (X.card - X'.card) * F (Setoid.block (X' : Set T)) := by
  unfold starCoeff
  have hsupp : ∀ φ ∈ Fintype.piFinset fun h' => (singleArms h X h').powerset,
      ∀ h', h' ≠ h → φ h' = ∅ := by
    intro φ hφ h' hh
    have hsub := Finset.mem_powerset.1 (Fintype.mem_piFinset.1 hφ h')
    rw [singleArms_apply, ite_eq_right hh] at hsub
    exact Finset.subset_empty.1 hsub
  refine Finset.sum_nbij' (fun φ => φ h) (singleArms h) ?_ ?_ ?_ ?_ ?_
  · intro φ hφ
    have hsub := Finset.mem_powerset.1 (Fintype.mem_piFinset.1 hφ h)
    rw [singleArms_apply, ite_eq_left rfl] at hsub
    exact Finset.mem_powerset.2 hsub
  · intro X' hX'
    refine Fintype.mem_piFinset.2 fun h' => ?_
    by_cases hh : h' = h
    · rw [hh, singleArms_apply, singleArms_apply, ite_eq_left rfl, ite_eq_left rfl]
      exact hX'
    · rw [singleArms_apply h X' h', ite_eq_right hh]
      exact Finset.mem_powerset.2 (Finset.empty_subset _)
  · intro φ hφ
    change singleArms h (φ h) = φ
    funext h'
    by_cases hh : h' = h
    · rw [hh, singleArms_apply, ite_eq_left rfl]
    · rw [singleArms_apply, ite_eq_right hh, hsupp φ hφ h' hh]
  · intro X' _
    exact (singleArms_apply h X' h).trans (ite_eq_left rfl)
  · intro φ hφ
    have h0 : ∀ b ∈ (Finset.univ : Finset H), b ≠ h →
        (-1 : ℝ) ^ ((singleArms h X b).card - (φ b).card) = 1 := by
      intro b _ hb
      have hb0 : singleArms h X b = ∅ := by rw [singleArms_apply, ite_eq_right hb]
      simp only [hsupp φ hφ b hb, hb0, Finset.card_empty, Nat.sub_self, pow_zero]
    have hsign : ∏ h', (-1 : ℝ) ^ ((singleArms h X h').card - (φ h').card) =
        (-1 : ℝ) ^ (X.card - (φ h).card) := by
      rw [Finset.prod_eq_single h h0 (fun h1 => absurd (Finset.mem_univ h) h1),
        singleArms_apply, ite_eq_left rfl]
    change (∏ h', (-1 : ℝ) ^ ((singleArms h X h').card - (φ h').card)) * F (hubPartition φ) =
      (-1 : ℝ) ^ (X.card - (φ h).card) * F (Setoid.block (φ h : Set T))
    rw [hsign, hubPartition_eq_sup_of_eq_empty φ (h := h) (k := h)
      (fun h' h1 _ => hsupp φ hφ h' h1), sup_idem]

/-- The coefficient of arms at two stars. -/
theorem starCoeff_pairArms [Fintype H] [DecidableEq H]
    (F : Setoid T → ℝ) {h k : H} (hhk : h ≠ k) (X Y : Finset T) :
    starCoeff F (pairArms h X k Y) =
      ∑ X' ∈ X.powerset, ∑ Y' ∈ Y.powerset, (-1 : ℝ) ^ (X.card - X'.card) *
        (-1 : ℝ) ^ (Y.card - Y'.card) *
          F (Setoid.block (X' : Set T) ⊔ Setoid.block (Y' : Set T)) := by
  unfold starCoeff
  have hL : pairArms h X k Y h = X := by rw [pairArms_apply, ite_eq_right hhk, ite_eq_left rfl]
  have hR : pairArms h X k Y k = Y := by rw [pairArms_apply, ite_eq_left rfl]
  have hsupp : ∀ φ ∈ Fintype.piFinset fun h' => (pairArms h X k Y h').powerset,
      ∀ h', h' ≠ h → h' ≠ k → φ h' = ∅ := by
    intro φ hφ h' h1 h2
    have hsub := Finset.mem_powerset.1 (Fintype.mem_piFinset.1 hφ h')
    rw [pairArms_apply, ite_eq_right h2, ite_eq_right h1] at hsub
    exact Finset.subset_empty.1 hsub
  refine Eq.trans ?_ (Finset.sum_product X.powerset Y.powerset
    (fun p => (-1 : ℝ) ^ (X.card - p.1.card) * (-1 : ℝ) ^ (Y.card - p.2.card) *
      F (Setoid.block (p.1 : Set T) ⊔ Setoid.block (p.2 : Set T))))
  refine Finset.sum_nbij' (fun φ => (φ h, φ k)) (fun p => pairArms h p.1 k p.2) ?_ ?_ ?_ ?_ ?_
  · intro φ hφ
    have h1 := Finset.mem_powerset.1 (Fintype.mem_piFinset.1 hφ h)
    have h2 := Finset.mem_powerset.1 (Fintype.mem_piFinset.1 hφ k)
    rw [hL] at h1
    rw [hR] at h2
    exact Finset.mem_product.2 ⟨Finset.mem_powerset.2 h1, Finset.mem_powerset.2 h2⟩
  · intro p hp
    obtain ⟨hX, hY⟩ := Finset.mem_product.1 hp
    refine Fintype.mem_piFinset.2 fun h' => Finset.mem_powerset.2 ?_
    by_cases h1 : h' = h
    · rw [h1, pairArms_apply, pairArms_apply, ite_eq_right hhk, ite_eq_left rfl,
        ite_eq_right hhk, ite_eq_left rfl]
      exact Finset.mem_powerset.1 hX
    · by_cases h2 : h' = k
      · rw [h2, pairArms_apply, pairArms_apply, ite_eq_left rfl, ite_eq_left rfl]
        exact Finset.mem_powerset.1 hY
      · rw [pairArms_apply h k p.1 p.2 h', ite_eq_right h2, ite_eq_right h1]
        exact Finset.empty_subset _
  · intro φ hφ
    change pairArms h (φ h) k (φ k) = φ
    funext h'
    by_cases h1 : h' = h
    · rw [h1, pairArms_apply h k (φ h) (φ k) h, ite_eq_right hhk, ite_eq_left rfl]
    · by_cases h2 : h' = k
      · rw [h2, pairArms_apply h k (φ h) (φ k) k, ite_eq_left rfl]
      · have hsub := Finset.mem_powerset.1 (Fintype.mem_piFinset.1 hφ h')
        rw [pairArms_apply h k X Y h', ite_eq_right h2, ite_eq_right h1] at hsub
        rw [pairArms_apply h k (φ h) (φ k) h', ite_eq_right h2, ite_eq_right h1]
        exact (Finset.subset_empty.1 hsub).symm
  · intro p _
    refine Prod.ext ?_ ?_
    · change pairArms h p.1 k p.2 h = p.1
      rw [pairArms_apply, ite_eq_right hhk, ite_eq_left rfl]
    · change pairArms h p.1 k p.2 k = p.2
      rw [pairArms_apply, ite_eq_left rfl]
  · intro φ hφ
    have h0 : ∀ c ∈ (Finset.univ : Finset H), c ≠ h ∧ c ≠ k →
        (-1 : ℝ) ^ ((pairArms h X k Y c).card - (φ c).card) = 1 := by
      intro c _ hc
      have hc0 : pairArms h X k Y c = ∅ := by
        rw [pairArms_apply, ite_eq_right hc.2, ite_eq_right hc.1]
      simp only [hsupp φ hφ c hc.1 hc.2, hc0, Finset.card_empty, Nat.sub_self, pow_zero]
    change (∏ h', (-1 : ℝ) ^ ((pairArms h X k Y h').card - (φ h').card)) * F (hubPartition φ) = _
    rw [Finset.prod_eq_mul h k hhk h0 (fun h1 => absurd (Finset.mem_univ h) h1)
      (fun h1 => absurd (Finset.mem_univ k) h1), hL, hR,
      hubPartition_eq_sup_of_eq_empty φ (hsupp φ hφ)]

/-- The join of the blocks of arm sets lies below the block of their union: a terminal without
an arm is alone. -/
theorem hubPartition_le_block_biUnion [DecidableEq T] [Fintype H] (φ : H → Finset T) :
    hubPartition φ ≤ Setoid.block ((univ.biUnion φ : Finset T) : Set T) :=
  iSup_le fun h =>
    Setoid.block_mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem φ (mem_univ h)))

/-- The partition of pairwise disjoint arm sets has these sets as its blocks. -/
theorem hubPartition_rel_iff_of_pairwiseDisjoint {φ : H → Finset T}
    (hφ : Pairwise fun h k => Disjoint (φ h) (φ k)) {x y : T} :
    hubPartition φ x y ↔ x = y ∨ ∃ h, x ∈ φ h ∧ y ∈ φ h :=
  Setoid.iSup_block_rel_iff_of_pairwiseDisjoint fun _ _ hne =>
    Finset.disjoint_coe.2 (hφ hne)

end Shapes

end Percolation
