/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Tools.Order.Indicator
public import PosetLaws.Laws.Association
public import PosetLaws.Sahi.Orders.Functional

/-!
# Larger events with the same intersection

Let `A j ⊆ B j` be up-sets of a finite poset, one pair for every index `j`, with the same
intersection `⋂ j, A j = ⋂ j, B j`. If Sahi's functionals of the smaller orders are nonnegative for
up-sets, then `Eₙ(B₁, …, Bₙ) ≤ Eₙ(A₁, …, Aₙ)` (`sahi_indicator_anti`): enlarging the events without
changing their intersection does not increase the functional.

* `sahiSum_le_sahiSum_of_mem`: one step, for set functions. If `m` grows only at sets that contain a
  given element `i`, and not at the whole set, then the functional does not increase: by
  `sahiSum_sub_sahiSum` the change is a sum over the blocks `T` of `i`, and the partitions of the
  rest `S \ T` bring a functional of smaller order.
* `sahi_indicator_anti`: enlarge the events one after the other.
* `sahiThree_indicator_anti`: for three events the hypothesis on the smaller orders is association.

See `GUIDE.md` §13.
-/

@[expose] public section

namespace PosetLaws.Sahi

open Finset Nat PosetLaws.Laws

section SetFunctions

variable {ι R : Type*} [DecidableEq ι] [CommRing R] [PartialOrder R] [IsOrderedRing R]
  {m m' : Finset ι → R} {S : Finset ι}

/-- **One step.** Let `m'` agree with `m` at the sets without the element `i` and at the whole set
`S`, and let `m ≤ m'` at the other sets. If the functionals of `m` on the nonempty proper subsets of
`S` are nonnegative, then the functional of `m'` on `S` is at most that of `m`. -/
theorem sahiSum_le_sahiSum_of_mem {i : ι} (hi : i ∈ S) (h : ∀ B ⊆ S, i ∉ B → m' B = m B)
    (hle : ∀ B ⊆ S, i ∈ B → m B ≤ m' B) (hS : m' S = m S)
    (h0 : ∀ B ⊂ S, B.Nonempty → 0 ≤ sahiSum m B) : sahiSum m' S ≤ sahiSum m S := by
  rw [← sub_nonpos, sahiSum_sub_sahiSum hi h, neg_nonpos]
  refine sum_nonneg fun T hT => ?_
  obtain ⟨hTS, hiT⟩ := mem_filter.1 hT
  have hTS' : T ⊆ S := mem_powerset.1 hTS
  by_cases hTe : T = S
  · rw [hTe, hS, sub_self, mul_zero, zero_mul]
  · have hsub : S \ T ⊂ S := sdiff_ssubset hTS' ⟨i, hiT⟩
    have hne : (S \ T).Nonempty := sdiff_nonempty.2 fun hST => hTe (subset_antisymm hTS' hST)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hle T hTS' hiT)))
      (h0 _ hsub hne)

end SetFunctions

section Events

variable {ι P : Type*} [Fintype ι] [DecidableEq ι] [Fintype P] [Preorder P] {ν : P → ℝ}

omit [Preorder P] in
/-- One of the events becomes larger, and the intersection does not change. -/
private theorem sahi_indicator_update_le (hν : ν ∈ simplex P) {A : ι → Set P} {i : ι} {U : Set P}
    (hlt : ∀ S : Finset ι, S.Nonempty → S ≠ univ →
      0 ≤ sahiSum (fun B => mean ν (∏ j ∈ B, (A j).indicator 1)) S)
    (hU : A i ⊆ U) (hinter : ∀ x, x ∈ U → (∀ j ≠ i, x ∈ A j) → x ∈ A i) :
    sahi ν (fun j => (Function.update A i U j).indicator 1) ≤
      sahi ν fun j => (A j).indicator 1 := by
  have hsub : ∀ j, A j ⊆ Function.update A i U j := fun j => by
    obtain rfl | hj := eq_or_ne j i <;> simp [*]
  refine sahiSum_le_sahiSum_of_mem (mem_univ i) (fun B _ hi => ?_) (fun B _ _ => ?_) ?_
    fun B hB hB' => hlt B hB' hB.ne
  · refine congrArg _ (prod_congr rfl fun j hj => ?_)
    simp only [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
  · refine mean_mono hν.1 fun x => ?_
    rw [Finset.prod_apply, Finset.prod_apply]
    exact prod_le_prod₀ (fun j _ => Set.indicator_one_nonneg _ x) fun j _ =>
      Set.indicator_le_indicator_of_subset (hsub j) (fun _ => zero_le_one) x
  · refine congrArg _ (funext fun x => ?_)
    rw [Finset.prod_apply, Finset.prod_apply]
    by_cases hx : ∀ j, x ∈ Function.update A i U j
    · have hA : ∀ j ≠ i, x ∈ A j := fun j hj => by simpa [hj] using hx j
      refine prod_congr rfl fun j _ => ?_
      rw [Set.indicator_of_mem (hx j), Set.indicator_of_mem]
      obtain rfl | hj := eq_or_ne j i
      exacts [hinter x (by simpa using hx j) hA, hA j hj]
    · obtain ⟨j, hj⟩ := not_forall.1 hx
      rw [prod_eq_zero (mem_univ j) (Set.indicator_of_notMem hj _),
        prod_eq_zero (mem_univ j) (Set.indicator_of_notMem (fun h => hj (hsub j h)) _)]

/-- **Larger events with the same intersection.** Let `A j ⊆ B j` be up-sets with
`⋂ j, B j ⊆ ⋂ j, A j`. If the functionals of all smaller orders are nonnegative for up-sets, then
`Eₙ(B₁, …, Bₙ) ≤ Eₙ(A₁, …, Aₙ)`. -/
theorem sahi_indicator_anti (hν : ν ∈ simplex P)
    (hlt : ∀ S : Finset ι, S.Nonempty → S ≠ univ → ∀ A : ι → Set P, (∀ j, IsUpperSet (A j)) →
      0 ≤ sahiSum (fun B => mean ν (∏ j ∈ B, (A j).indicator 1)) S)
    {A B : ι → Set P} (hA : ∀ j, IsUpperSet (A j)) (hB : ∀ j, IsUpperSet (B j))
    (hAB : ∀ j, A j ⊆ B j) (hinter : ⋂ j, B j ⊆ ⋂ j, A j) :
    sahi ν (fun j => (B j).indicator 1) ≤ sahi ν fun j => (A j).indicator 1 := by
  -- enlarge the events with indices in `s`
  have key : ∀ s : Finset ι, sahi ν (fun j => (s.piecewise B A j).indicator 1) ≤
      sahi ν fun j => (A j).indicator 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      refine le_trans ?_ ih
      rw [piecewise_insert]
      refine sahi_indicator_update_le hν (fun S hS hS' => hlt S hS hS' _ fun j => ?_) ?_ ?_
      · by_cases hj : j ∈ s <;> simp [hj, hA, hB]
      · simpa [hi] using hAB i
      · intro x hx hx'
        rw [piecewise_eq_of_notMem _ _ _ hi]
        refine Set.mem_iInter.1 (hinter (Set.mem_iInter.2 fun j => ?_)) i
        by_cases hj : j = i
        · exact hj ▸ hx
        · by_cases hjs : j ∈ s
          · simpa [hjs] using hx' j hj
          · exact hAB j (by simpa [hjs] using hx' j hj)
  simpa using key univ

/-- **Three larger events with the same intersection.** Under an associated law let `A j ⊆ B j` be
up-sets with `⋂ j, B j ⊆ ⋂ j, A j`. Then `E₃(B₀, B₁, B₂) ≤ E₃(A₀, A₁, A₂)`. -/
theorem sahiThree_indicator_anti [DecidableEq P] (hν : ν ∈ simplex P) (ha : IsAssociated ν)
    {A B : Fin 3 → Set P} (hA : ∀ j, IsUpperSet (A j)) (hB : ∀ j, IsUpperSet (B j))
    (hAB : ∀ j, A j ⊆ B j) (hinter : ⋂ j, B j ⊆ ⋂ j, A j) :
    sahiThree ν ((B 0).indicator 1) ((B 1).indicator 1) ((B 2).indicator 1) ≤
      sahiThree ν ((A 0).indicator 1) ((A 1).indicator 1) ((A 2).indicator 1) := by
  have h := sahi_indicator_anti hν (fun S hS hS' C hC => ?_) hA hB hAB hinter
  · rwa [sahi_fin_three, sahi_fin_three] at h
  -- the functionals of the orders one and two
  have h3 : #S < 3 := (card_lt_card (ssubset_univ_iff.2 hS')).trans_eq (card_fin 3)
  obtain h1 | h2 : #S = 1 ∨ #S = 2 := by have := hS.card_pos; omega
  · obtain ⟨i, rfl⟩ := card_eq_one.1 h1
    rw [sahiSum_singleton, prod_singleton]
    exact mean_nonneg hν.1 (Set.indicator_one_nonneg _)
  · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 h2
    rw [sahiSum_pair hij, prod_pair hij, prod_singleton, prod_singleton, sub_nonneg]
    exact (isAssociated_iff_forall_monotone hν.2).1 ha _ _ (hC i).monotone_indicator_one
      (hC j).monotone_indicator_one

end Events

end PosetLaws.Sahi
