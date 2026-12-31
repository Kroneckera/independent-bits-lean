/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.LoomisWhitney
public import BernoulliCube.SplittingLaw
public import BernoulliCube.Tools.LinearAlgebra.PartsCount

/-!
# The Loomis–Whitney inequality for disjoint occurrence when open bits are rare

Outline: `GUIDE.md` §15.

Let `A j` be increasing events of independent bits with biases `p i < 1`, with `j` in a set of `K`
elements, and let `L = ∑ i, p i / (1 - p i)`. The Loomis–Whitney inequality for disjoint occurrence
(`BernoulliCube.LoomisWhitney`) compares `P(□ A) ^ (K - 1)` with `∏ j, P(□_{i ≠ j} A i)` up to the
factor `∏ i, (1 - p i)⁻¹ ≤ exp L`. For small `L` the factor `exp ((K + 1 / 4) L ^ 2)` is enough
(`bernProb_boxAll_pow_le_exp_mul_prod`), so there is no loss of the order `L`. For three events:

`P(A □ B □ C) ^ 2 ≤ exp (13 / 4 * L ^ 2) * P(A □ B) * P(A □ C) * P(B □ C)`

(`bernProb_box_box_sq_le_exp_mul`; *Monotone Functions of Independent Bits*). For the generating
functions with nonnegative weights with the sum `L` the factor is `exp ((K + 1 / 4) L ^ 2 - L)`
(`openWeight_boxAll_pow_le_exp_mul_prod`).

## Proof

Let `z` and `z_j` be the weights of the minimal sets for all events and for all events except `A j`.
Take a minimal set `U` for all events, a splitting `σ U`, and one more coordinate `i`. If `i ∉ U`,
then for every `j` the part `σ U j` and the set `(U \ σ U j) ∪ {i}` are a pair of a `j`-th part and
a member for the other events that is not minimal. If `i ∈ U`, this is so for the one `j` with
`i ∈ σ U j`. So one more coordinate is worth more on the right side of the inequality than on the
left side. Different pairs `(U, i)` with the same set `U ∪ {i}` can give the same pair, and
`card_add_card_le_sum_card_image` bounds how often this happens. The factor with which a part counts
is `completionShare`, and the loss is small if the reserve `δ = ∑ j, log z_j - (K - 1) log z` is
small (`sum_add_le_sum_div_add_reserve`). For small `L` the reserve itself pays for the loss.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {A : J → Set (ι → Bool)} {l : ι → ℝ}

/-! ### One more open bit -/

section OneMoreBit

variable {σ : Finset ι → J → Finset ι} {g : J → Finset ι → ℝ}

/-- A minimal set without its `j`-th part and one more coordinate is a member of the disjoint
occurrence of the other events that is not minimal. -/
theorem insert_sdiff_mem_nonminimalSets (hA : ∀ j, IsUpperSet (A j)) {U : Finset ι}
    (hU : U ∈ minimalSets (boxAll A)) {t : J → Finset ι} (ht : t ∈ splittings A U) (j : J) {i : ι}
    (hi : i ∉ U \ t j) :
    insert i (U \ t j) ∈ nonminimalSets (boxAll fun k : {k // k ≠ j} => A k.val) := by
  have h := mem_minimalSets.1 (sdiff_mem_minimalSets hA hU ht j)
  refine mem_nonminimalSets.2 ⟨isUpperSet_boxAll (fun k : {k // k ≠ j} => hA k)
    (monotone_onesPoint (subset_insert i _)) h.prop, fun h' => ?_⟩
  exact hi ((mem_minimalSets.1 h').le_of_le h.prop (subset_insert i _) (mem_insert_self i _))

/-- The coordinates that can be removed from a set such that a minimal set of `A` remains. -/
noncomputable def coverCoords (A : Set (ι → Bool)) (W : Finset ι) : Finset ι :=
  {i ∈ W | W.erase i ∈ minimalSets A}

/-- Membership in the coordinates whose removal leaves a minimal set. -/
theorem mem_coverCoords {A : Set (ι → Bool)} {W : Finset ι} {i : ι} :
    i ∈ coverCoords A W ↔ i ∈ W ∧ W.erase i ∈ minimalSets A :=
  mem_filter

/-- Pairs of a minimal set `U` and a coordinate outside `U` correspond to sets `W = insert i U`
with the coordinate `i`. -/
theorem sum_coverSets_sum_coverCoords (l : ι → ℝ) (A : Set (ι → Bool)) (φ : Finset ι → ℝ) :
    ∑ W ∈ coverSets A, (∏ i ∈ W, l i) * ∑ i ∈ coverCoords A W, φ (W.erase i) =
      ∑ U ∈ minimalSets A, (∏ i ∈ U, l i) * ((∑ i ∈ Uᶜ, l i) * φ U) := by
  simp only [mul_sum, sum_mul]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨p.1.erase p.2, p.2⟩) (fun p => ⟨insert p.2 p.1, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨W, i⟩ h
    simp only [mem_sigma, mem_coverCoords] at h ⊢
    exact ⟨h.2.2, by simp⟩
  · rintro ⟨U, i⟩ h
    simp only [mem_sigma, mem_compl] at h ⊢
    exact ⟨mem_coverSets.2 ⟨U, h.1, i, h.2, rfl⟩,
      mem_coverCoords.2 ⟨mem_insert_self i U, by rw [erase_insert h.2]; exact h.1⟩⟩
  · rintro ⟨W, i⟩ h
    simp only [mem_sigma, mem_coverCoords] at h
    simp only [insert_erase h.2.1]
  · rintro ⟨U, i⟩ h
    simp only [mem_sigma, mem_compl] at h
    simp only [erase_insert h.2]
  · rintro ⟨W, i⟩ h
    simp only [mem_sigma, mem_coverCoords] at h
    simp only [← mul_prod_erase W l h.2.1]
    ring

/-- The pairs of kind `j` with a coordinate inside the minimal set. -/
theorem sum_inside_le (hl : ∀ i, 0 ≤ l i) (hA : ∀ j, IsUpperSet (A j))
    (hσ : ∀ U ∈ minimalSets (boxAll A), σ U ∈ splittings A U) (hg : ∀ j c, 0 ≤ g j c) (j : J) :
    ∑ U ∈ minimalSets (boxAll A), (∏ i ∈ U, l i) * ((∑ i ∈ σ U j, l i) * g j (σ U j)) ≤
      ∑ p ∈ univ ×ˢ nonminimalSets (boxAll fun k : {k // k ≠ j} => A k.val) with
        ¬Disjoint p.1 p.2, (∏ i ∈ p.1, l i) * g j p.1 * ∏ i ∈ p.2, l i := by
  rw [sum_congr rfl fun U _ => by rw [sum_mul, mul_sum], sum_sigma']
  have hsub {U : Finset ι} (hU : U ∈ minimalSets (boxAll A)) : σ U j ⊆ U :=
    subset_of_mem_splittings (hσ U hU) j
  refine sum_le_sum_of_injOn (fun p => (σ p.1 j, insert p.2 (p.1 \ σ p.1 j))) ?_ ?_ ?_ ?_
  · rintro ⟨U, i⟩ h ⟨U', i'⟩ h' heq
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at h h'
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    -- the coordinate is the only common one, and the set is the union
    have hi : i = i' := by
      have : i ∈ insert i' (U' \ σ U' j) := h2 ▸ mem_insert_self i _
      refine (mem_insert.1 this).resolve_right fun hi => (mem_sdiff.1 hi).2 (h1 ▸ h.2)
    have hU {V : Finset ι} {k : ι} (hV : V ∈ minimalSets (boxAll A)) (hk : k ∈ σ V j) :
        σ V j ∪ insert k (V \ σ V j) = V := by
      rw [union_insert, union_sdiff_of_subset (hsub hV), insert_eq_of_mem (hsub hV hk)]
    have : U = U' := by rw [← hU h.1 h.2, ← hU h'.1 h'.2, h2, h1]
    subst this hi
    rfl
  · refine image_subset_iff.2 ?_
    rintro ⟨U, i⟩ h
    simp only [mem_sigma] at h
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, insert_sdiff_mem_nonminimalSets hA h.1
      (hσ U h.1) j fun hi => (mem_sdiff.1 hi).2 h.2⟩, fun hd => ?_⟩
    exact disjoint_left.1 hd h.2 (mem_insert_self i _)
  · rintro ⟨U, i⟩ h
    simp only [mem_sigma] at h
    refine le_of_eq ?_
    simp only [prod_insert fun hi => (mem_sdiff.1 hi).2 h.2, ← prod_sdiff (hsub h.1)]
    ring
  · exact fun p _ _ => mul_nonneg (mul_nonneg (prod_nonneg fun i _ => hl i) (hg _ _))
      (prod_nonneg fun i _ => hl i)

/-- The pairs of kind `j` with a coordinate outside the minimal set. -/
theorem sum_outside_le (hl : ∀ i, 0 ≤ l i) (hA : ∀ j, IsUpperSet (A j))
    (hσ : ∀ U ∈ minimalSets (boxAll A), σ U ∈ splittings A U) (hg : ∀ j c, 0 ≤ g j c) (j : J) :
    ∑ W ∈ coverSets (boxAll A), (∏ i ∈ W, l i) *
        ∑ c ∈ (coverCoords (boxAll A) W).image (fun i => σ (W.erase i) j), g j c ≤
      ∑ p ∈ univ ×ˢ nonminimalSets (boxAll fun k : {k // k ≠ j} => A k.val) with
        Disjoint p.1 p.2, (∏ i ∈ p.1, l i) * g j p.1 * ∏ i ∈ p.2, l i := by
  rw [sum_congr rfl fun W _ => mul_sum _ _ _, sum_sigma']
  -- a part `c` for `W` leaves a member of the other events that is not minimal
  have hc {W c : Finset ι}
      (h : c ∈ (coverCoords (boxAll A) W).image fun i => σ (W.erase i) j) : c ⊆ W ∧
        W \ c ∈ nonminimalSets (boxAll fun k : {k // k ≠ j} => A k.val) := by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 h
    obtain ⟨hiW, hi⟩ := mem_coverCoords.1 hi
    have hsub := subset_of_mem_splittings (hσ _ hi) j
    have hic : i ∉ σ (W.erase i) j := fun h => notMem_erase i W (hsub h)
    refine ⟨hsub.trans (erase_subset i W), ?_⟩
    have := insert_sdiff_mem_nonminimalSets hA hi (hσ _ hi) j (i := i) fun h =>
      notMem_erase i W (mem_sdiff.1 h).1
    rwa [← insert_sdiff_of_notMem _ hic, insert_erase hiW] at this
  refine sum_le_sum_of_injOn (fun p => (p.2, p.1 \ p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨W, c⟩ h ⟨W', c'⟩ h' heq
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at h h'
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    have : W = W' := by
      rw [← union_sdiff_of_subset (hc h.2).1, ← union_sdiff_of_subset (hc h'.2).1]
      exact congrArg₂ (· ∪ ·) h1 h2
    subst this h1
    rfl
  · refine image_subset_iff.2 ?_
    rintro ⟨W, c⟩ h
    simp only [mem_sigma] at h
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, (hc h.2).2⟩, disjoint_sdiff⟩
  · rintro ⟨W, c⟩ h
    simp only [mem_sigma] at h
    refine le_of_eq ?_
    simp only [← prod_sdiff (hc h.2).1]
    ring
  · exact fun p _ _ => mul_nonneg (mul_nonneg (prod_nonneg fun i _ => hl i) (hg _ _))
      (prod_nonneg fun i _ => hl i)

/-- The different parts for one set `W` with one coordinate more than minimal sets. -/
theorem card_add_le_sum_sum_image [Nonempty J]
    (hσ : ∀ U ∈ minimalSets (boxAll A), σ U ∈ splittings A U) (hg1 : ∀ j c, g j c ≤ 1)
    {W : Finset ι} (hW : W ∈ coverSets (boxAll A)) :
    #(coverCoords (boxAll A) W) + (Fintype.card J - 1 : ℝ) -
        ∑ i ∈ coverCoords (boxAll A) W, ∑ j, (1 - g j (σ (W.erase i) j)) ≤
      ∑ j, ∑ c ∈ (coverCoords (boxAll A) W).image (fun i => σ (W.erase i) j), g j c := by
  obtain ⟨U, hU, i, hi, rfl⟩ := mem_coverSets.1 hW
  set W := insert i U
  have hP : (coverCoords (boxAll A) W).Nonempty :=
    ⟨i, mem_coverCoords.2 ⟨mem_insert_self i U, by rwa [erase_insert hi]⟩⟩
  have hs (i) (hi : i ∈ coverCoords (boxAll A) W) :=
    mem_splittings.1 (hσ _ (mem_coverCoords.1 hi).2)
  have h := card_add_card_le_sum_card_image (W := W) (fun i hi => (mem_coverCoords.1 hi).1) hP
    (a := fun i => σ (W.erase i)) (fun i hi => (hs i hi).1) fun i hi => (hs i hi).2.1
  have h' : (#(coverCoords (boxAll A) W) + Fintype.card J : ℝ) ≤
      ∑ j, (#((coverCoords (boxAll A) W).image fun i => σ (W.erase i) j) : ℝ) + 1 := by
    exact_mod_cast h
  have h1 (j : J) : (#((coverCoords (boxAll A) W).image fun i => σ (W.erase i) j) : ℝ) -
      ∑ c ∈ (coverCoords (boxAll A) W).image (fun i => σ (W.erase i) j), g j c ≤
      ∑ i ∈ coverCoords (boxAll A) W, (1 - g j (σ (W.erase i) j)) := by
    rw [← nsmul_one, ← sum_const, ← sum_sub_distrib]
    exact sum_image_le_of_nonneg (f := fun c => 1 - g j c) fun c _ => sub_nonneg.2 (hg1 j c)
  have h2 := sum_le_sum fun j (_ : j ∈ univ) => h1 j
  rw [sum_sub_distrib, sum_comm] at h2
  linarith

/-- **One more bit, for given splittings.** -/
theorem mul_sum_add_le_of_splittings [Nonempty J] (hl : ∀ i, 0 ≤ l i) (hA : ∀ j, IsUpperSet (A j))
    (hσ : ∀ U ∈ minimalSets (boxAll A), σ U ∈ splittings A U) (hg : ∀ j c, 0 ≤ g j c)
    (hg1 : ∀ j c, g j c ≤ 1) :
    minimalWeight l (boxAll A) * ∑ i, l i +
        (Fintype.card J - 1) * ∑ W ∈ coverSets (boxAll A), ∏ i ∈ W, l i ≤
      ∑ j, (∑ c, (∏ i ∈ c, l i) * g j c) *
          ∑ V ∈ nonminimalSets (boxAll fun k : {k // k ≠ j} => A k.val), ∏ i ∈ V, l i +
        (∑ i, l i) *
          ∑ U ∈ minimalSets (boxAll A), (∏ i ∈ U, l i) * ∑ j, (1 - g j (σ U j)) := by
  -- the pairs of kind `j`
  have hj (j : J) := add_le_add (sum_inside_le hl hA hσ hg j) (sum_outside_le hl hA hσ hg j)
  simp only [add_comm (∑ p ∈ _ with ¬_, _), sum_filter_add_sum_filter_not, sum_product,
    ← mul_sum, ← sum_mul] at hj
  refine le_trans ?_ (add_le_add_left (sum_le_sum fun j (_ : j ∈ univ) => hj j) _)
  rw [sum_add_distrib, sum_comm, sum_comm (s := univ) (t := coverSets (boxAll A))]
  simp only [← mul_sum]
  -- the coordinates outside the minimal sets
  have hout : ∑ U ∈ minimalSets (boxAll A), (∏ i ∈ U, l i) * ((∑ i ∈ Uᶜ, l i) *
        (1 - ∑ j, (1 - g j (σ U j)))) +
      (Fintype.card J - 1) * ∑ W ∈ coverSets (boxAll A), ∏ i ∈ W, l i ≤
      ∑ W ∈ coverSets (boxAll A), (∏ i ∈ W, l i) * ∑ j,
        ∑ c ∈ (coverCoords (boxAll A) W).image (fun i => σ (W.erase i) j), g j c := by
    rw [← sum_coverSets_sum_coverCoords l (boxAll A) fun U => 1 - ∑ j, (1 - g j (σ U j)), mul_sum,
      ← sum_add_distrib]
    refine sum_le_sum fun W hW => ?_
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (card_add_le_sum_sum_image hσ hg1 hW)
      (prod_nonneg fun i _ => hl i))
    rw [sum_sub_distrib, sum_const, nsmul_one]
    ring
  -- the coordinates inside the minimal sets
  have hin : ∀ U ∈ minimalSets (boxAll A), (∏ i ∈ U, l i) * ∑ i, l i -
      (∑ i, l i) * ((∏ i ∈ U, l i) * ∑ j, (1 - g j (σ U j))) ≤
      (∏ i ∈ U, l i) * ∑ j, (∑ i ∈ σ U j, l i) * g j (σ U j) +
        (∏ i ∈ U, l i) * ((∑ i ∈ Uᶜ, l i) * (1 - ∑ j, (1 - g j (σ U j)))) := by
    intro U hU
    obtain ⟨hd, hU', -⟩ := mem_splittings.1 (hσ U hU)
    have h1 : ∑ i, l i = ∑ j, ∑ i ∈ σ U j, l i + ∑ i ∈ Uᶜ, l i := by
      rw [← sum_biUnion fun j _ j' _ h => hd h, hU', sum_add_sum_compl]
    have h2 : ∑ j, (∑ i ∈ σ U j, l i) * (1 - g j (σ U j)) ≤
        (∑ j, ∑ i ∈ σ U j, l i) * ∑ j, (1 - g j (σ U j)) := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (hg1 _ _))
      exact single_le_sum (f := fun j => ∑ i ∈ σ U j, l i) (fun j _ => sum_nonneg fun i _ => hl i)
        (mem_univ j)
    have h3 : ∑ j, (∑ i ∈ σ U j, l i) * g j (σ U j) =
        ∑ j, ∑ i ∈ σ U j, l i - ∑ j, (∑ i ∈ σ U j, l i) * (1 - g j (σ U j)) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [mul_left_comm, ← mul_sub, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hl i)
    rw [h3, h1]
    linear_combination h2
  have hin' := sum_le_sum hin
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, ← minimalWeight_def] at hin'
  linarith

omit [DecidableEq J] in
/-- **One more bit.** Let `z` and `z_j` be the weights of the minimal sets for all events and for
all events except `A j`, and let `z_j h_j` be the weight of the other members of the disjoint
occurrence without `A j`. If `K` is the number of events, `L` the sum of the weights of the
coordinates, `z w` the weight of the sets with one coordinate more than a minimal set, and
`δ = ∑ j, log z_j - (K - 1) log z` the reserve, then `∑ j, h_j ≥ L + (K - 1) w - K L δ`. -/
theorem sum_add_le_sum_div_add_reserve (hK : 2 ≤ Fintype.card J) (hl : ∀ i, 0 < l i)
    (hA : ∀ j, IsUpperSet (A j)) (hne : (boxAll A).Nonempty) :
    ∑ i, l i + (Fintype.card J - 1) * ((∑ W ∈ coverSets (boxAll A), ∏ i ∈ W, l i) /
        minimalWeight l (boxAll A)) ≤
      ∑ j, (∑ V ∈ nonminimalSets (boxAll fun k : {k // k ≠ j} => A k.val), ∏ i ∈ V, l i) /
          minimalWeight l (boxAll fun k : {k // k ≠ j} => A k.val) +
        (∑ i, l i) * (Fintype.card J * (∑ j, Real.log (minimalWeight l
          (boxAll fun k : {k // k ≠ j} => A k.val)) -
            (Fintype.card J - 1) * Real.log (minimalWeight l (boxAll A)))) := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hK
  have : Nonempty J := Fintype.card_pos_iff.1 (by lia)
  have hl0 (i) : 0 ≤ l i := (hl i).le
  set z := minimalWeight l (boxAll A) with hz
  set δ := ∑ j, Real.log (minimalWeight l (boxAll fun k : {k // k ≠ j} => A k.val)) -
    (Fintype.card J - 1) * Real.log z with hδ
  have hz0 : 0 < z := minimalWeight_pos hl hne
  have hz' (j) := minimalWeight_pos hl (boxAll_ne_nonempty hne j)
  let F : (J → Finset ι) → ℝ := fun t => ∑ j, (1 - completionShare l A j (t j))
  have hF : ∑ t, splittingLaw l A t * F t ≤ Fintype.card J * δ := by
    simp only [F, mul_sum]
    rw [sum_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_le_sum fun j _ => (sum_splittingLaw_mul_one_sub_le hn hl hA hne j).trans_eq ?_
    rw [hδ, hn]
    push_cast
    ring
  -- a splitting of every minimal set for which `F` is at most the mean
  have hex : ∀ U ∈ minimalSets (boxAll A), ∃ t ∈ splittings A U,
      F t ≤ (∑ t ∈ splittings A U, F t) / #(splittings A U) := fun U hU => by
    have hne := splittings_nonempty_of_mem_minimalSets hA hU
    refine exists_le_of_sum_le hne ?_
    rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hne.card_ne_zero)]
  choose! σ hσ hσF using hex
  have hsel : ∑ U ∈ minimalSets (boxAll A), (∏ i ∈ U, l i) * F (σ U) ≤
      z * (Fintype.card J * δ) := by
    rw [sum_splittingLaw_mul, div_le_iff₀' hz0] at hF
    exact (sum_le_sum fun U hU => mul_le_mul_of_nonneg_left (hσF U hU)
      (prod_nonneg fun i _ => hl0 i)).trans hF
  have h := mul_sum_add_le_of_splittings hl0 hA hσ (completionShare_nonneg hl0 A)
    (completionShare_le_one hl hA)
  have h1 (j) : ∑ c, (∏ i ∈ c, l i) * completionShare l A j c =
      z / minimalWeight l (boxAll fun k : {k // k ≠ j} => A k.val) :=
    eq_div_of_mul_eq (hz' j).ne' (sum_mul_completionShare hl hA hne j)
  simp only [h1, ← hz] at h
  refine le_of_mul_le_mul_left ?_ hz0
  calc _ = z * ∑ i, l i + (Fintype.card J - 1) * ∑ W ∈ coverSets (boxAll A), ∏ i ∈ W, l i := by
        field_simp
    _ ≤ _ := h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hsel
        (sum_nonneg fun i _ => hl0 i)) _)
    _ = _ := by
        rw [mul_add, mul_sum]
        congr 1
        · exact sum_congr rfl fun j _ => by ring
        · ring

end OneMoreBit

/-! ### The numbers -/

/-- For `K ≥ 2`, `0 ≤ L` and `(K + 1 / 4) L ≤ 1` the number `η = e ^ L - 1 - L` satisfies
`(K - 1) η + K / 2 * (L + η) ^ 2 ≤ (K + 1 / 4) L ^ 2`. -/
theorem mul_exp_sub_add_sq_le {K L : ℝ} (hK : 2 ≤ K) (hL0 : 0 ≤ L) (hL : (K + 1 / 4) * L ≤ 1) :
    (K - 1) * (Real.exp L - 1 - L) + K / 2 * (Real.exp L - 1) ^ 2 ≤ (K + 1 / 4) * L ^ 2 := by
  have hL1 : L ≤ 4 / 9 := by nlinarith
  set κ := 1 / 2 + 2 / 9 * L with hκ
  have hη : Real.exp L - 1 - L ≤ κ * L ^ 2 := by
    have h := Real.exp_bound' hL0 (by linarith) (n := 3) (by norm_num)
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at h
    push_cast at h
    rw [hκ]
    linarith
  have hexp : 0 ≤ Real.exp L - 1 := by linarith [Real.add_one_le_exp L]
  have h1 : Real.exp L - 1 ≤ L * (1 + κ * L) := by linarith
  have hκ0 : 0 ≤ κ := by positivity
  have h2 : (K - 1) * κ + K / 2 * (1 + κ * L) ^ 2 ≤ K + 1 / 4 := by
    -- with `x = K L` the difference is linear in `x ≤ 1 - L / 4`
    have hx : K * L ≤ 1 - L / 4 := by linarith
    have h3 : 0 ≤ κ * (1 - L / 4 - K * L) := mul_nonneg hκ0 (by linarith)
    have h4 : 0 ≤ κ ^ 2 * L * (1 - K * L) := by
      refine mul_nonneg (by positivity) (by linarith)
    have h5 : κ * L ^ 2 ≤ 1 / 4 := by nlinarith
    have h6 : K + 1 / 4 - ((K - 1) * κ + K / 2 * (1 + κ * L) ^ 2) =
        κ * (1 - L / 4 - K * L) + κ ^ 2 * L * (1 - K * L) / 2 +
          (1 / 4 - 2 / 9 * (K * L) - κ * L ^ 2 / 9) := by
      rw [hκ]
      ring
    linarith
  calc (K - 1) * (Real.exp L - 1 - L) + K / 2 * (Real.exp L - 1) ^ 2
      ≤ (K - 1) * (κ * L ^ 2) + K / 2 * (L * (1 + κ * L)) ^ 2 := by gcongr; linarith
    _ = ((K - 1) * κ + K / 2 * (1 + κ * L) ^ 2) * L ^ 2 := by ring
    _ ≤ (K + 1 / 4) * L ^ 2 := by gcongr

/-! ### Generating functions -/

section Main

omit [DecidableEq J] in
/-- The inequality with the exponent `(K + 1 / 4) L ^ 2 - L` in logarithmic form, for positive
weights with a small sum. -/
theorem log_openWeight_boxAll_le (hK : 2 ≤ Fintype.card J) (hl : ∀ i, 0 < l i)
    (hL : (Fintype.card J + 1 / 4) * ∑ i, l i ≤ 1) (hA : ∀ j, IsUpperSet (A j))
    (hne : (boxAll A).Nonempty) :
    (Fintype.card J - 1) * Real.log (openWeight l (boxAll A)) + ∑ i, l i ≤
      ∑ j, Real.log (openWeight l (boxAll fun k : {k // k ≠ j} => A k.val)) +
        (Fintype.card J + 1 / 4) * (∑ i, l i) ^ 2 := by
  classical
  have : Nonempty J := Fintype.card_pos_iff.1 (by lia)
  have hl0 (i) : 0 ≤ l i := (hl i).le
  have hK' : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hK
  have hcount := sum_add_le_sum_div_add_reserve hK hl hA hne
  have hnum := mul_exp_sub_add_sq_le hK' (sum_nonneg fun i _ => hl0 i) hL
  set L := ∑ i, l i with hLdef
  set K : ℝ := (Fintype.card J : ℝ) with hKdef
  set z := minimalWeight l (boxAll A) with hz
  have hz0 : 0 < z := minimalWeight_pos hl hne
  have hz' (j) := minimalWeight_pos hl (boxAll_ne_nonempty hne j)
  have hL0 : 0 ≤ L := sum_nonneg fun i _ => hl0 i
  have hW (S : Finset (Finset ι)) : 0 ≤ ∑ U ∈ S, ∏ i ∈ U, l i :=
    sum_nonneg fun U _ => prod_nonneg fun i _ => hl0 i
  have hexp : ∏ i, (1 + l i) ≤ Real.exp L := by
    rw [hLdef, Real.exp_sum]
    exact prod_le_prod₀ (fun i _ => by linarith [hl i]) fun i _ => by
      rw [add_comm]; exact Real.add_one_le_exp _
  set w := (∑ W ∈ coverSets (boxAll A), ∏ i ∈ W, l i) / z with hw
  set h := (∑ U ∈ nonminimalSets (boxAll A), ∏ i ∈ U, l i) / z with hh
  let k : J → ℝ := fun j =>
    (∑ V ∈ nonminimalSets (boxAll fun k : {k // k ≠ j} => A k.val), ∏ i ∈ V, l i) /
      minimalWeight l (boxAll fun k : {k // k ≠ j} => A k.val)
  have h0 : 0 ≤ h := div_nonneg (hW _) hz0.le
  have hk0 (j) : 0 ≤ k j := div_nonneg (hW _) (hz' j).le
  -- the members with several more coordinates
  have hhw : h ≤ w + (Real.exp L - 1 - L) := by
    rw [hh, hw, div_le_iff₀ hz0, add_mul, div_mul_cancel₀ _ hz0.ne', mul_comm _ z]
    exact (sum_nonminimalSets_le_add hl0 _).trans (by gcongr)
  have hk (j) : k j ≤ Real.exp L - 1 := by
    rw [div_le_iff₀' (hz' j)]
    exact (sum_nonminimalSets_le hl0 _).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right hexp 1) (hz' j).le)
  have hZ : Real.log (openWeight l (boxAll A)) = Real.log z + Real.log (1 + h) := by
    rw [← Real.log_mul hz0.ne' (by positivity), mul_add, mul_one, hh, mul_div_cancel₀ _ hz0.ne',
      openWeight_eq_minimalWeight_add]
  have hZ' (j) : Real.log (openWeight l (boxAll fun k : {k // k ≠ j} => A k.val)) =
      Real.log (minimalWeight l (boxAll fun k : {k // k ≠ j} => A k.val)) +
        Real.log (1 + k j) := by
    rw [← Real.log_mul (hz' j).ne' (by linarith [hk0 j]), mul_add, mul_one,
      mul_div_cancel₀ _ (hz' j).ne', openWeight_eq_minimalWeight_add]
  set δ := ∑ j, Real.log (minimalWeight l (boxAll fun k : {k // k ≠ j} => A k.val)) -
    (K - 1) * Real.log z with hδ
  -- the reserve is nonnegative
  have hδ0 : 0 ≤ δ := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hK
    refine (sum_nonneg fun t _ => ?_).trans ((sum_splittingLaw_mul_one_sub_le hn hl hA hne
      (Classical.arbitrary J)).trans_eq ?_)
    · exact mul_nonneg (splittingLaw_nonneg hl0 A t)
        (sub_nonneg.2 (completionShare_le_one hl hA _ _))
    · rw [hδ, hKdef, hn]
      push_cast
      ring
  have hlog : (K - 1) * Real.log (1 + h) ≤ (K - 1) * (w + (Real.exp L - 1 - L)) := by
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hhw) (by linarith)
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + h by linarith)]
  have hlog' (j) : k j - (Real.exp L - 1) ^ 2 / 2 ≤ Real.log (1 + k j) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg (hk0 j))
    have h1 : k j ^ 2 ≤ (Real.exp L - 1) ^ 2 := pow_le_pow_left₀ (hk0 j) (hk j) 2
    rw [le_div_iff₀ (by linarith [hk0 j])]
    have h2 : 0 ≤ ((Real.exp L - 1) ^ 2 - k j ^ 2) * (k j + 2) :=
      mul_nonneg (sub_nonneg.2 h1) (by linarith [hk0 j])
    have h3 : 0 ≤ k j ^ 3 := pow_nonneg (hk0 j) 3
    linarith
  have hsum := sum_le_sum fun j (_ : j ∈ univ) => hlog' j
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← hKdef] at hsum
  have hKL : 0 ≤ (1 - K * L) * δ := mul_nonneg (by linarith) hδ0
  rw [hZ, sum_congr rfl fun j _ => hZ' j, sum_add_distrib]
  change L + (K - 1) * w ≤ ∑ j, k j + L * (K * δ) at hcount
  linarith

omit [DecidableEq J] in
/-- **The Loomis–Whitney inequality for disjoint occurrence, up to second order.** Let `A j` be
increasing events, with `j` in a set of `K ≥ 2` elements, and let the coordinates have nonnegative
weights with the sum `L`. Then the generating functions satisfy
`Z(□ A) ^ (K - 1) ≤ exp ((K + 1 / 4) L ^ 2 - L) * ∏ j, Z(□_{i ≠ j} A i)`. -/
theorem openWeight_boxAll_pow_le_exp_mul_prod (hK : 2 ≤ Fintype.card J) (hl : ∀ i, 0 ≤ l i)
    (hA : ∀ j, IsUpperSet (A j)) :
    openWeight l (boxAll A) ^ (Fintype.card J - 1) ≤
      Real.exp ((Fintype.card J + 1 / 4) * (∑ i, l i) ^ 2 - ∑ i, l i) *
        ∏ j, openWeight l (boxAll fun i : {i // i ≠ j} => A i.val) := by
  classical
  -- positive weights are enough
  wlog hpos : ∀ i, 0 < l i generalizing l
  · have hcont (B : Set (ι → Bool)) : Continuous fun l : ι → ℝ => openWeight l B := by
      simp only [openWeight_eq_sum_finset]
      fun_prop
    have hlim : Filter.Tendsto (fun ε : ℝ => fun i => l i + ε) (nhdsWithin 0 (Set.Ioi 0))
        (nhds l) := by
      have : Continuous fun ε : ℝ => fun i => l i + ε := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto (((hcont _).pow _).continuousAt.tendsto.comp hlim)
      (Continuous.continuousAt (f := fun l : ι → ℝ =>
        Real.exp ((Fintype.card J + 1 / 4) * (∑ i, l i) ^ 2 - ∑ i, l i) *
          ∏ j, openWeight l (boxAll fun i : {i // i ≠ j} => A i.val))
        (by fun_prop) |>.tendsto.comp hlim)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => ?_)
    exact this (fun i => add_nonneg (hl i) (le_of_lt hε)) fun i =>
      add_pos_of_nonneg_of_pos (hl i) hε
  have hP : 0 ≤ ∏ j, openWeight l (boxAll fun i : {i // i ≠ j} => A i.val) :=
    prod_nonneg fun j _ => openWeight_nonneg hl _
  have hL0 : 0 ≤ ∑ i, l i := sum_nonneg fun i _ => hl i
  rcases le_or_gt ((Fintype.card J + 1 / 4) * ∑ i, l i) 1 with hL | hL
  · rcases (boxAll A).eq_empty_or_nonempty with he | hne
    · rw [he, openWeight_apply, sum_eq_zero fun x _ => Set.indicator_of_notMem (by simp) _,
        zero_pow (by lia)]
      exact mul_nonneg (Real.exp_nonneg _) hP
    · have hZ (B : Set (ι → Bool)) (hB : B.Nonempty) : 0 < openWeight l B :=
        (minimalWeight_pos hpos hB).trans_le ((le_add_of_nonneg_right
          (sum_nonneg fun U _ => prod_nonneg fun i _ => hl i)).trans_eq
            (openWeight_eq_minimalWeight_add l B).symm)
      have hZ' (j) := hZ _ (boxAll_ne_nonempty hne j)
      rw [← Real.log_le_log_iff (pow_pos (hZ _ hne) _)
        (mul_pos (Real.exp_pos _) (prod_pos fun j _ => hZ' j)), Real.log_pow,
        Real.log_mul (Real.exp_pos _).ne' (prod_pos fun j _ => hZ' j).ne', Real.log_exp,
        Real.log_prod fun j _ => (hZ' j).ne', Nat.cast_sub (by lia), Nat.cast_one]
      linarith [log_openWeight_boxAll_le hK hpos hL hA hne]
  · refine (openWeight_boxAll_pow_le_prod hl hA).trans (le_mul_of_one_le_left hP ?_)
    rw [Real.one_le_exp_iff, sub_nonneg, sq, ← mul_assoc]
    exact le_mul_of_one_le_left hL0 hL.le

/-! ### Bernoulli products -/

variable {p : ι → ℝ}

omit [DecidableEq J] in
/-- **The Loomis–Whitney inequality for disjoint occurrence when open bits are rare.** Let `A j` be
increasing events of independent bits with biases `p i < 1`, with `j` in a set of `K` elements, and
let `L = ∑ i, p i / (1 - p i)`. Then
`P(□ A) ^ (K - 1) ≤ exp ((K + 1 / 4) L ^ 2) * ∏ j, P(□_{i ≠ j} A i)`. -/
theorem bernProb_boxAll_pow_le_exp_mul_prod (hp : IsBias p) (hp1 : ∀ i, p i ≠ 1)
    (hA : ∀ j, IsUpperSet (A j)) :
    bernProb p (boxAll A) ^ (Fintype.card J - 1) ≤
      Real.exp ((Fintype.card J + 1 / 4) * (∑ i, p i / (1 - p i)) ^ 2) *
        ∏ j, bernProb p (boxAll fun i : {i // i ≠ j} => A i.val) := by
  classical
  have hq (i) : 0 < 1 - p i := sub_pos.2 ((hp i).2.lt_of_ne (hp1 i))
  have hl (i) : 0 ≤ p i / (1 - p i) := div_nonneg (hp i).1 (hq i).le
  rcases Nat.lt_or_ge (Fintype.card J) 2 with hK | hK
  · rw [show Fintype.card J - 1 = 0 by lia, pow_zero]
    have h1 : ∏ j, bernProb p (boxAll fun i : {i // i ≠ j} => A i.val) = 1 := by
      refine prod_eq_one fun j _ => ?_
      have : IsEmpty {i // i ≠ j} :=
        ⟨fun i => i.property (Fintype.card_le_one_iff.1 (by lia) _ _)⟩
      rw [boxAll_of_isEmpty, bernProb_univ]
    rw [h1, mul_one]
    exact Real.one_le_exp (by positivity)
  set l : ι → ℝ := fun i => p i / (1 - p i) with hl'
  set Q := ∏ i, (1 - p i) with hQ
  have hQ0 : 0 < Q := prod_pos fun i _ => hq i
  have hQL : Real.exp (-∑ i, l i) ≤ Q := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hQ0, hQ, ← prod_inv_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun i _ => (inv_pos.2 (hq i)).le) fun i _ => ?_
    have : (1 - p i)⁻¹ = l i + 1 := by
      have := (hq i).ne'
      rw [hl']
      field_simp
      ring
    rw [this]
    exact Real.add_one_le_exp _
  have h := openWeight_boxAll_pow_le_exp_mul_prod hK hl hA
  have hP : 0 ≤ ∏ j, openWeight l (boxAll fun i : {i // i ≠ j} => A i.val) :=
    prod_nonneg fun j _ => openWeight_nonneg hl _
  simp only [bernProb_eq_mul_openWeight hp1, prod_mul_distrib, prod_const, card_univ, mul_pow]
  calc Q ^ (Fintype.card J - 1) * openWeight l (boxAll A) ^ (Fintype.card J - 1)
      ≤ Q ^ (Fintype.card J - 1) *
        (Real.exp ((Fintype.card J + 1 / 4) * (∑ i, l i) ^ 2 - ∑ i, l i) *
          ∏ j, openWeight l (boxAll fun i : {i // i ≠ j} => A i.val)) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hQ0.le _)
    _ ≤ Q ^ (Fintype.card J - 1) * (Real.exp ((Fintype.card J + 1 / 4) * (∑ i, l i) ^ 2) * Q *
          ∏ j, openWeight l (boxAll fun i : {i // i ≠ j} => A i.val)) := by
        rw [sub_eq_add_neg, Real.exp_add]
        gcongr
    _ = _ := by
        obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hK
        rw [hn, Nat.add_succ_sub_one, pow_succ Q (n + 1)]
        ring

/-- **Three different events.** For increasing events `A`, `B`, `C` of independent bits with biases
`p i < 1` and `L = ∑ i, p i / (1 - p i)`,
`P(A □ B □ C) ^ 2 ≤ exp (13 / 4 * L ^ 2) * P(A □ B) * P(A □ C) * P(B □ C)`. -/
theorem bernProb_box_box_sq_le_exp_mul (hp : IsBias p) (hp1 : ∀ i, p i ≠ 1)
    {A B C : Set (ι → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) (hC : IsUpperSet C) :
    bernProb p (boxAll ![A, B, C]) ^ 2 ≤
      Real.exp (13 / 4 * (∑ i, p i / (1 - p i)) ^ 2) *
        (bernProb p (box A B) * bernProb p (box A C) * bernProb p (box B C)) := by
  have h := bernProb_boxAll_pow_le_exp_mul_prod hp hp1 (A := ![A, B, C])
    (Fin.forall_fin_succ.2 ⟨hA, Fin.forall_fin_two.2 ⟨hB, hC⟩⟩)
  have hbox (j : Fin 3) : boxAll (fun i : {i // i ≠ j} => ![A, B, C] i.val) =
      box (![A, B, C] (j.succAbove 0)) (![A, B, C] (j.succAbove 1)) := by
    rw [← boxAll_comp_equiv (finSuccAboveEquiv j), box_eq_boxAll]
    exact congrArg boxAll (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  simp only [hbox, Fin.prod_univ_three, Fintype.card_fin] at h
  refine h.trans_eq ?_
  rw [show ((3 : ℕ) : ℝ) + 1 / 4 = 13 / 4 by norm_num]
  change _ * (bernProb p (box B C) * bernProb p (box A C) * bernProb p (box A B)) = _
  ring

end Main

end BernoulliCube
