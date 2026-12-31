/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Sahi.Orders.Insertion
public import PosetLaws.Sahi.Orders.Permutations
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Independence.Basic

/-!
# Closed families, and Sahi's functionals of random closed families

A family `C` of finite sets is *closed* if the union of any two disjoint members is a member. For a
family `C` and a finite set `S` let `signedCount C S` be the number of permutations of `S` with all
cycles supported on members of `C`, where a permutation with `c` cycles counts with the sign
`(-1)^(c - 1)`; in other words, `signedCount C S = ∑ π ⊆ C, (-1)^(|π| - 1) ∏ B ∈ π, (|B| - 1)!`,
the sum over the partitions of `S` into members of `C` (`signedCount_univ_eq_sum_perm`).

* `signedCount_nonneg`: for a closed family the signed count is nonnegative.
* `sahiSum_measureReal_eq_integral_signedCount`: let `K_S` be events such that `K_S` depends only on
  the independent random elements with indices in `S`. Then Sahi's functional of the numbers
  `P(K_S)` is the mean of the signed count of the random family `{S | K_S occurs}`.
* `sahiSum_nonneg_of_closed`: if moreover `K_S ∩ K_T ⊆ K_{S ∪ T}` for disjoint `S`, `T`, and
  `P(⋂ j ∈ S, A_j) = P(K_S)` for all nonempty `S`, then `Eₙ(A₁, …, Aₙ) ≥ 0`.

The proof is elementary: if a set `S` is a member of the closed family `C`, and `T ⊆ S` is a largest
nonempty subset that is not a member, then `C ∪ {T}` is closed inside `S`, and `signedCount C S =
signedCount (C ∪ {T}) S + (|T| - 1)! * signedCount C (S \ T)` (`signedCount_eq_insert_add`).

The mathematics is in *Monotone Functions of Independent Bits*, the chapter on more than three
increasing functions.
-/

@[expose] public section

namespace PosetLaws.Sahi

open Finset Nat

variable {ι : Type*} [DecidableEq ι]

/-! ### The signed count of a family -/

/-- The number of permutations of `S` whose cycles are supported on members of the family `C`,
counted with the sign `(-1)^(c - 1)`, where `c` is the number of cycles:
`∑ π ⊆ C, (-1)^(|π| - 1) ∏ B ∈ π, (|B| - 1)!`. -/
def signedCount (C : Set (Finset ι)) [DecidablePred (· ∈ C)] (S : Finset ι) : ℤ :=
  ∑ π : Finpartition S with ∀ B ∈ π.parts, B ∈ C,
    (-1) ^ (#π.parts + 1) * ∏ B ∈ π.parts, ((#B - 1)! : ℤ)

/-- The signed count is Sahi's functional of the indicator of the family. -/
theorem signedCount_eq_sahiSum (R : Type*) [CommRing R] (C : Set (Finset ι))
    [DecidablePred (· ∈ C)] (S : Finset ι) :
    (signedCount C S : R) = sahiSum (fun B => if B ∈ C then 1 else 0) S := by
  rw [signedCount, sahiSum, sum_filter]
  push_cast
  refine sum_congr rfl fun π _ => ?_
  rw [prod_mul_distrib, prod_ite_zero]
  split_ifs <;> simp

/-- **The signed count counts permutations**: for a family `C` of subsets of a finite type it is the
number of permutations with all cycles in `C`, fixed points included, and with an odd number of
cycles, minus the number of those with an even number of cycles. -/
theorem signedCount_univ_eq_sum_perm [Fintype ι] (C : Set (Finset ι)) [DecidablePred (· ∈ C)] :
    signedCount C univ = ∑ σ : Equiv.Perm ι with ∀ B ∈ σ.cyclePartition.parts, B ∈ C,
      (-1) ^ (#σ.cyclePartition.parts + 1) := by
  have h := signedCount_eq_sahiSum ℤ C univ
  rw [Int.cast_id, sahiSum_univ_eq_sum_perm] at h
  rw [h, sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  rw [prod_ite_zero, prod_const_one]
  split_ifs <;> simp

/-- If a family is closed inside `S`, then the union of the blocks of a partition of `S` into
members is a member. -/
theorem mem_of_forall_parts_mem {C : Set (Finset ι)} {S : Finset ι} (hS : S.Nonempty)
    (hC : ∀ A ∈ C, ∀ B ∈ C, A ∪ B ⊆ S → Disjoint A B → A ∪ B ∈ C) (π : Finpartition S)
    (hπ : ∀ B ∈ π.parts, B ∈ C) : S ∈ C := by
  have key : ∀ Q : Finset (Finset ι), Q.Nonempty → Q ⊆ π.parts → Q.sup id ∈ C := by
    intro Q hQ
    induction hQ using Finset.Nonempty.cons_induction with
    | singleton B => intro h; simpa using hπ B (singleton_subset_iff.1 h)
    | cons B Q hBQ hQ ih =>
      intro h
      obtain ⟨hB, hQπ⟩ := insert_subset_iff.1 (cons_eq_insert B Q hBQ ▸ h)
      rw [sup_cons]
      refine hC _ (hπ B hB) _ (ih hQπ) (union_subset (π.subset hB) ?_)
        (π.supIndep hQπ hB hBQ)
      exact (sup_mono hQπ).trans π.sup_parts.le
  exact π.sup_parts ▸ key _ (π.parts_nonempty hS.ne_empty) subset_rfl

/-- **Adding one set to a family**: for a nonempty set `T ⊆ S` that is not a member,
`signedCount C S = signedCount (C ∪ {T}) S + (|T| - 1)! * signedCount C (S \ T)`. -/
theorem signedCount_eq_insert_add (C : Set (Finset ι)) [DecidablePred (· ∈ C)] {S T : Finset ι}
    (hT : T.Nonempty) (hTS : T ⊆ S) (hTC : T ∉ C) :
    signedCount C S = signedCount (insert T C) S + (#T - 1)! * signedCount C (S \ T) := by
  obtain ⟨i, hi⟩ := hT
  have h := sahiSum_sub_sahiSum (R := ℤ) (S := S) (hTS hi)
    (m := fun B => if B ∈ C then 1 else 0) (m' := fun B => if B ∈ insert T C then 1 else 0)
    fun B _ hB => by simp [show B ≠ T from fun h => hB (h ▸ hi)]
  rw [sum_eq_single_of_mem T (mem_filter.2 ⟨mem_powerset.2 hTS, hi⟩)] at h
  · simp only [← signedCount_eq_sahiSum, Int.cast_id] at h
    simp only [Set.mem_insert_iff, true_or, ite_true, hTC, ite_false, sub_zero, mul_one] at h
    linear_combination -h
  · intro U _ hU
    simp [hU]

/-- **Closed families have a nonnegative signed count.** It is enough that the family is closed
inside `S`: if `A` and `B` are disjoint members and `A ∪ B ⊆ S`, then `A ∪ B` is a member. -/
theorem signedCount_nonneg {S : Finset ι} (hS : S.Nonempty) (C : Set (Finset ι))
    [DecidablePred (· ∈ C)] (hC : ∀ A ∈ C, ∀ B ∈ C, A ∪ B ⊆ S → Disjoint A B → A ∪ B ∈ C) :
    0 ≤ signedCount C S := by
  induction S using Finset.strongInduction generalizing C with
  | H S ih =>
    -- induction on the number of nonempty subsets of `S` that are not members
    induction hn : #{T ∈ S.powerset | T.Nonempty ∧ T ∉ C} using Nat.strong_induction_on
      generalizing C with
    | _ n ihn =>
      by_cases hSC : S ∈ C
      swap
      · refine (sum_eq_zero fun π hπ => ?_).ge
        exact absurd (mem_of_forall_parts_mem hS hC π (mem_filter.1 hπ).2) hSC
      obtain h0 | hne := ({T ∈ S.powerset | T.Nonempty ∧ T ∉ C}).eq_empty_or_nonempty
      · have : (signedCount C S : ℝ) = sahiSum (fun _ => 1) S := by
          rw [signedCount_eq_sahiSum]
          refine sahiSum_congr fun B hB hB' => ite_eq_left (by_contra fun h => ?_)
          exact notMem_empty B (h0 ▸ mem_filter.2 ⟨mem_powerset.2 hB, hB', h⟩)
        exact_mod_cast this ▸ sahiSum_one_nonneg hS
      obtain ⟨T, hT, hmax⟩ := exists_maximal hne
      obtain ⟨hTS, hT0, hTC⟩ := mem_filter.1 hT
      rw [mem_powerset] at hTS
      have hTS' : T ≠ S := fun h => hTC (h ▸ hSC)
      have hU : ∀ B ∈ C, B.Nonempty → T ∪ B ⊆ S → Disjoint T B → T ∪ B ∈ C := by
        intro B _ hB hTB hd
        by_contra h
        have := hmax (mem_filter.2 ⟨mem_powerset.2 hTB, hT0.mono subset_union_left, h⟩)
          subset_union_left
        exact hB.ne_empty (disjoint_self.1 (hd.mono_left (subset_union_right.trans this)))
      rw [signedCount_eq_insert_add C hT0 hTS hTC]
      refine add_nonneg (ihn _ ?_ _ ?_ rfl) (mul_nonneg (Int.natCast_nonneg _) (ih _ ?_ ?_ C ?_))
      · rw [← hn]
        refine card_lt_card ((ssubset_iff_of_subset fun U hU => ?_).2 ⟨T, hT, by simp⟩)
        simp only [mem_filter, Set.mem_insert_iff, not_or] at hU ⊢
        exact ⟨hU.1, hU.2.1, hU.2.2.2⟩
      · have hins : ∀ B ∈ C, T ∪ B ⊆ S → Disjoint T B → T ∪ B ∈ insert T C := by
          intro B hB hTB hd
          obtain rfl | hB0 := B.eq_empty_or_nonempty
          · simp
          · exact Or.inr (hU B hB hB0 hTB hd)
        rintro A (rfl | hA) B (rfl | hB) hAB hd
        · simp
        · exact hins B hB hAB hd
        · rw [union_comm] at hAB ⊢
          exact hins A hA hAB hd.symm
        · exact Or.inr (hC A hA B hB hAB hd)
      · exact sdiff_ssubset hTS hT0
      · exact sdiff_nonempty.2 fun h => hTS' (hTS.antisymm h)
      · exact fun A hA B hB hAB hd => hC A hA B hB (hAB.trans sdiff_subset) hd

/-! ### Random closed families -/

section Random

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {m : ι → MeasurableSpace Ω}
  {K : Finset ι → Set Ω}

/-- If `K B` depends only on the independent sources with indices in `B`, then the events `K B` for
the blocks `B` of a partition are independent. -/
theorem measureReal_iInter_parts [IsProbabilityMeasure P] (hm : ∀ j, m j ≤ mΩ) (hi : iIndep m P)
    (hK : ∀ B, MeasurableSet[⨆ j ∈ B, m j] (K B)) {S : Finset ι} (π : Finpartition S) :
    P.real (⋂ B ∈ π.parts, K B) = ∏ B ∈ π.parts, P.real (K B) := by
  have key : ∀ Q ⊆ π.parts, MeasurableSet[⨆ j ∈ Q.sup id, m j] (⋂ B ∈ Q, K B) ∧
      P.real (⋂ B ∈ Q, K B) = ∏ B ∈ Q, P.real (K B) := by
    intro Q
    induction Q using Finset.induction_on with
    | empty => intro _; simp
    | insert B Q hBQ ih =>
      intro h
      obtain ⟨hB, hQ⟩ := insert_subset_iff.1 h
      obtain ⟨hQm, hQP⟩ := ih hQ
      rw [set_biInter_insert, sup_insert, prod_insert hBQ]
      refine ⟨MeasurableSet.inter ?_ ?_, ?_⟩
      · exact (biSup_mono fun j hj => mem_union_left _ hj : ⨆ j ∈ B, m j ≤ _) _ (hK B)
      · exact (biSup_mono fun j hj => mem_union_right _ hj : ⨆ j ∈ Q.sup id, m j ≤ _) _ hQm
      · have hd : Disjoint (B : Set ι) (Q.sup id : Finset ι) :=
          disjoint_coe.2 (π.supIndep hQ hB hBQ)
        have := (Indep_iff _ _ _).1 (indep_iSup_of_disjoint hm hi hd) (K B) _ (hK B) hQm
        rw [measureReal_def, this, ENNReal.toReal_mul, ← hQP]
        rfl
  exact (key _ subset_rfl).2

/-- **Sahi's functional as the mean of a signed count.** Let `m j` be independent sources of
randomness, and let `K S` be an event that depends only on the sources with indices in `S`. Then
Sahi's functional of the numbers `P(K S)` is the mean of the signed count of the random family of
all `S` for which `K S` occurs. -/
theorem sahiSum_measureReal_eq_integral_signedCount [IsProbabilityMeasure P] (hm : ∀ j, m j ≤ mΩ)
    (hi : iIndep m P) (hK : ∀ B, MeasurableSet[⨆ j ∈ B, m j] (K B)) (S : Finset ι)
    [∀ ω, DecidablePred (· ∈ {B | ω ∈ K B})] :
    sahiSum (fun B => P.real (K B)) S = ∫ ω, (signedCount {B | ω ∈ K B} S : ℝ) ∂P := by
  have hK' : ∀ B, MeasurableSet (K B) := fun B =>
    (iSup₂_le fun j _ => hm j : ⨆ j ∈ B, m j ≤ mΩ) _ (hK B)
  have hω : ∀ ω, (signedCount {B | ω ∈ K B} S : ℝ) = ∑ π : Finpartition S,
      (-1) ^ (#π.parts + 1) * (∏ B ∈ π.parts, ((#B - 1)! : ℝ)) *
        (⋂ B ∈ π.parts, K B).indicator 1 ω := by
    intro ω
    classical
    rw [signedCount_eq_sahiSum, sahiSum]
    refine sum_congr rfl fun π _ => ?_
    rw [prod_mul_distrib, prod_ite_zero, mul_assoc, Set.indicator_apply]
    simp
  have hint : ∀ π : Finpartition S, MeasurableSet (⋂ B ∈ π.parts, K B) := fun π =>
    π.parts.measurableSet_biInter fun B _ => hK' B
  simp only [hω]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun π _ => ?_
    rw [integral_const_mul, integral_indicator_one (hint π), measureReal_iInter_parts hm hi hK,
      prod_mul_distrib]
    ring
  · exact fun π _ => ((integrable_const (1 : ℝ)).indicator (hint π)).const_mul _

/-- **Random closed families.** Let `K S` be an event that depends only on the independent sources
with indices in `S`, and suppose that `K S ∩ K T ⊆ K (S ∪ T)` for disjoint nonempty `S` and `T`. If
the numbers `a S` are the probabilities of the events `K S`, for instance
`a S = P'(⋂ j ∈ S, A j)` for events `A j` on any probability space, then Sahi's functional of the
numbers `a S` is nonnegative. -/
theorem sahiSum_nonneg_of_closed [IsProbabilityMeasure P] (hm : ∀ j, m j ≤ mΩ) (hi : iIndep m P)
    (hK : ∀ B, MeasurableSet[⨆ j ∈ B, m j] (K B))
    (hc : ∀ A B : Finset ι, A.Nonempty → B.Nonempty → Disjoint A B → K A ∩ K B ⊆ K (A ∪ B))
    {a : Finset ι → ℝ} {S : Finset ι} (hS : S.Nonempty)
    (ha : ∀ B ⊆ S, B.Nonempty → a B = P.real (K B)) : 0 ≤ sahiSum a S := by
  classical
  rw [sahiSum_congr ha, sahiSum_measureReal_eq_integral_signedCount hm hi hK]
  refine integral_nonneg fun ω => ?_
  refine Int.cast_nonneg (signedCount_nonneg hS _ fun A hA B hB _ hd => ?_)
  obtain rfl | hA0 := A.eq_empty_or_nonempty
  · rwa [empty_union]
  obtain rfl | hB0 := B.eq_empty_or_nonempty
  · rwa [union_empty]
  exact hc A B hA0 hB0 hd ⟨hA, hB⟩

end Random

end PosetLaws.Sahi
