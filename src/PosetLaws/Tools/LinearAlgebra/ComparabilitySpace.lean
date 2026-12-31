/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.LinearAlgebra.LeadingPoints
public import PosetLaws.Tools.LinearAlgebra.TriangularIndependent
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Order.Extension.Linear

/-!
# The space of the columns of a comparability matrix

Mathlib-only tool. Outline: GUIDE.md §6.5, the probabilistic toolbox of the display construction.

Let `U` be a set of points of a finite ordered set, and let `comparabilitySpace K U` be the space of
functions that is spanned by the functions `x ↦ 1_{x ≤ y}` with `y ∈ U`. For a set `S` let `V|_S` be
the space of the restrictions of the functions of a space `V` to `S` (`restrictTo V S`).

* `finrank_restrictTo_comparabilitySpace`: on an up-set `A` the functions have exactly `|A ∩ U|`
  degrees of freedom, `dim V|_A = |A ∩ U|`.
* `finrank_restrictTo_comparabilitySpace_le`: let the ordered set be an interval `[b, c]` of the
  Boolean cube, a *face*, let `U` be an up-set of it, and let `oppositeInIcc x` be the opposite
  corner of `x` in this face. On a down-set `D` the dimension of `V|_D` is at most the number of the
  `x ∈ D` whose opposite corner lies in `U`.
* `ncard_opposite_le_and_le`: the leading points of `V`, for any order of reading, form a set `B`
  such that for every up-set `A` of the face the number `|A ∩ B|` lies between the number of the
  `x ∈ A` whose opposite corner lies in `U` and the number `|A ∩ U|`.
-/

@[expose] public section

namespace PosetLaws.Tools

open Module

/-! ### The dimension on an up-set -/

section Order

variable {α : Type*} [PartialOrder α] {K : Type*} [Field K]

/-- The space of functions spanned by the columns `x ↦ 1_{x ≤ y}`, `y ∈ U`, of the comparability
matrix of an ordered set. -/
noncomputable def comparabilitySpace (K : Type*) [Field K] (U : Set α) : Submodule K (α → K) :=
  Submodule.span K ((fun y => (Set.Iic y).indicator 1) '' U)

variable {U A : Set α}

/-- The restrictions of the functions of the comparability space are spanned by the restricted
columns. -/
theorem restrictTo_comparabilitySpace (U A : Set α) :
    restrictTo (comparabilitySpace K U) A =
      Submodule.span K ((fun y => A.domRestrict ((Set.Iic y).indicator (1 : α → K))) '' U) := by
  rw [restrictTo, comparabilitySpace, Submodule.map_span, Set.image_image]
  rfl

/-- **The dimension on an up-set.** On an up-set `A` of a finite ordered set the space spanned by the
functions `x ↦ 1_{x ≤ y}`, `y ∈ U`, has the dimension `|A ∩ U|`. -/
theorem finrank_restrictTo_comparabilitySpace [Finite α] (U : Set α) (hA : IsUpperSet A) :
    finrank K (restrictTo (comparabilitySpace K U) A) = (A ∩ U).ncard := by
  let φ : α → A → K := fun y => A.domRestrict ((Set.Iic y).indicator 1)
  -- the columns outside `A` vanish on `A`
  have hspan : restrictTo (comparabilitySpace K U) A = Submodule.span K (φ '' (A ∩ U)) := by
    rw [restrictTo_comparabilitySpace]
    refine le_antisymm (Submodule.span_le.2 ?_)
      (Submodule.span_mono (Set.image_mono Set.inter_subset_right))
    rintro _ ⟨y, hy, rfl⟩
    by_cases hyA : y ∈ A
    · exact Submodule.subset_span ⟨y, ⟨hyA, hy⟩, rfl⟩
    · have : A.domRestrict ((Set.Iic y).indicator (1 : α → K)) = 0 := funext fun x =>
        Set.indicator_of_notMem (fun h : x.val ≤ y => hyA (hA h x.property)) _
      exact (congrArg (· ∈ Submodule.span K (φ '' (A ∩ U))) this).mpr (zero_mem _)
  have hli : LinearIndepOn K φ (A ∩ U) := by
    classical
    cases nonempty_fintype α
    refine LinearIndependent.of_comp (dotProductEquiv K A).toLinearMap
      (linearIndependent_of_triangular _ (fun x : ↥(A ∩ U) => Pi.single ⟨x, x.property.1⟩ 1)
        (fun x => OrderDual.toDual (toLinearExtension x.val)) (fun x => ?_) fun y x hyx h => ?_)
    · simp [φ]
    · have hle : x.val ≤ y.val := by
        by_contra hle
        exact h (by simp [φ, hle])
      exact OrderDual.toDual_lt_toDual.2 ((toLinearExtension.monotone hle).lt_of_ne fun h =>
        hyx (Subtype.ext h.symm))
  rw [hspan, finrank_span_set_eq_ncard hli.id_image, hli.injOn.ncard_image]

end Order

/-! ### The dimension on a down-set of a face of the cube -/

section Face

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b c : ι → Bool} {K : Type*} [Field K]

/-- The opposite corner of a point `x` of the face `[b, c]` of the Boolean cube: all bits in which
`b` and `c` differ are turned. -/
def oppositeInIcc (x : Set.Icc b c) : Set.Icc b c :=
  ⟨b ⊔ c ⊓ (x : ι → Bool)ᶜ, le_sup_left, sup_le (x.property.1.trans x.property.2) inf_le_left⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The value of the opposite corner. -/
theorem coe_oppositeInIcc (x : Set.Icc b c) :
    (oppositeInIcc x : ι → Bool) = b ⊔ c ⊓ (x : ι → Bool)ᶜ :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The opposite corner of the opposite corner is the point itself. -/
theorem oppositeInIcc_involutive : Function.Involutive (oppositeInIcc (b := b) (c := c)) := by
  rintro ⟨x, hbx, hxc⟩
  refine Subtype.ext (funext fun i => ?_)
  have h1 := hbx i
  have h2 := hxc i
  simp only [coe_oppositeInIcc, Pi.sup_apply, Pi.inf_apply, Pi.compl_apply]
  exact (by decide : ∀ β γ ξ : Bool, β ≤ ξ → ξ ≤ γ → β ⊔ γ ⊓ (β ⊔ γ ⊓ ξᶜ)ᶜ = ξ) _ _ _ h1 h2

/-- Expansion of a column of the comparability matrix: for `x ≤ c` the number `1_{x ≤ y}` is the
alternating sum over the sets `T` of coordinates at which `c` is `1` and `y` is `0` of the numbers
that say whether `x` is `1` on `T`. -/
theorem ite_le_eq_sum_powerset {x y : ι → Bool} (hxc : x ≤ c) :
    (if x ≤ y then (1 : K) else 0) = ∑ T ∈ ({i | c i = true ∧ y i = false} : Finset ι).powerset,
      (-1) ^ T.card * if ∀ i ∈ T, x i = true then 1 else 0 := by
  have h1 : (if x ≤ y then (1 : K) else 0) =
      ∏ i ∈ ({i | c i = true ∧ y i = false} : Finset ι), (1 - if x i = true then 1 else 0) := by
    split_ifs with h
    · refine (Finset.prod_eq_one fun i hi => ?_).symm
      have := h i
      rw [(Finset.mem_filter.1 hi).2.2, Bool.le_iff_imp] at this
      simpa using this
    · obtain ⟨i, hi⟩ := not_forall.1 h
      have hi' : x i = true ∧ y i = false := by cases hx : x i <;> cases hy : y i <;> simp_all
      refine (Finset.prod_eq_zero (i := i) ?_ (by simp [hi'.1])).symm
      have := hxc i
      rw [hi'.1, Bool.le_iff_imp] at this
      exact Finset.mem_filter.2 ⟨Finset.mem_univ i, this rfl, hi'.2⟩
  rw [h1, Finset.prod_sub]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [Finset.prod_const_one, mul_one, Finset.prod_boole]
  congr

/-- **The dimension on a down-set.** Let `U` be an up-set of a face `[b, c]` of the Boolean cube. On
a down-set `D` of the face the space spanned by the functions `x ↦ 1_{x ≤ y}`, `y ∈ U`, has at most
as many dimensions as there are points of `D` whose opposite corner lies in `U`. -/
theorem finrank_restrictTo_comparabilitySpace_le {U D : Set (Set.Icc b c)} (hU : IsUpperSet U)
    (hD : IsLowerSet D) : finrank K (restrictTo (comparabilitySpace K U) D) ≤
      {x ∈ D | oppositeInIcc x ∈ U}.ncard := by
  let χ : Set.Icc b c → D → K := fun z => D.domRestrict ((Set.Ici z).indicator 1)
  have hle : restrictTo (comparabilitySpace K U) D ≤
      Submodule.span K (χ '' {x ∈ D | oppositeInIcc x ∈ U}) := by
    rw [restrictTo_comparabilitySpace, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    -- the corner with the bits in `T` raised
    let r : Finset ι → ι → Bool := fun T => b ⊔ fun i => decide (i ∈ T)
    have hr (T : Finset ι) (x : Set.Icc b c) : r T ≤ x ↔ ∀ i ∈ T, x.val i = true := by
      rw [sup_le_iff, and_iff_right x.property.1]
      refine forall_congr' fun i => ?_
      by_cases hi : i ∈ T <;> simp [hi, Bool.le_iff_imp]
    have hz {T : Finset ι} (hT : T ⊆ ({i | c i = true ∧ y.val i = false} : Finset ι)) :
        r T ∈ Set.Icc b c := by
      refine ⟨le_sup_left, sup_le (y.property.1.trans y.property.2) fun i => ?_⟩
      by_cases hi : i ∈ T
      · simp [(Finset.mem_filter.1 (hT hi)).2.1]
      · simp [hi]
    have hsum : D.domRestrict ((Set.Iic y).indicator (1 : Set.Icc b c → K)) =
        ∑ T ∈ ({i | c i = true ∧ y.val i = false} : Finset ι).powerset.attach,
          ((-1 : K) ^ T.val.card) • χ ⟨r T.val, hz (Finset.mem_powerset.1 T.property)⟩ := by
      funext x
      have h := ite_le_eq_sum_powerset (K := K) (x := x.val.val) (y := y.val) x.val.property.2
      rw [← Finset.sum_attach] at h
      have hr' (T) (hT : r T ∈ Set.Icc b c) : (⟨r T, hT⟩ : Set.Icc b c) ≤ x.val ↔
          ∀ i ∈ T, x.val.val i = true := hr T x.val
      simpa [χ, Set.indicator_apply, Finset.sum_apply, hr'] using h
    change D.domRestrict ((Set.Iic y).indicator (1 : Set.Icc b c → K)) ∈ Submodule.span K _
    rw [hsum]
    refine Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _ ?_
    set z : Set.Icc b c := ⟨r T.val, hz (Finset.mem_powerset.1 T.property)⟩ with hzdef
    by_cases hzD : z ∈ D
    · refine Submodule.subset_span ⟨z, ⟨hzD, hU (fun i => ?_) hy⟩, rfl⟩
      have h1 := y.property.2 i
      rw [coe_oppositeInIcc]
      simp only [hzdef, r, Pi.sup_apply, Pi.inf_apply, Pi.compl_apply]
      by_cases hi : i ∈ T.val
      · simp [(Finset.mem_filter.1 (Finset.mem_powerset.1 T.property hi)).2.2]
      · simp only [hi, decide_false]
        exact (by decide : ∀ β γ ξ : Bool, ξ ≤ γ → ξ ≤ β ⊔ γ ⊓ (β ⊔ false)ᶜ) _ _ _ h1
    · have : χ z = 0 := funext fun x =>
        Set.indicator_of_notMem (fun h : z ≤ x.val => hzD (hD h x.property)) _
      rw [this]
      exact zero_mem _
  refine (Submodule.finrank_mono hle).trans (le_trans ?_ (Set.ncard_image_le (f := χ)))
  exact finrank_span_le_ncard _ (Set.toFinite _)

/-- **One set of points between two numbers.** Let `U` be an up-set of a face `[b, c]` of the
Boolean cube, and let `B` be the set of the leading points of the space spanned by the functions
`x ↦ 1_{x ≤ y}`, `y ∈ U`, for any order of reading. Then every up-set `A` of the face contains at
most `|A ∩ U|` points of `B`, and at least as many as there are points of `A` whose opposite corner
lies in `U`. -/
theorem ncard_opposite_le_and_le {κ : Type*} [LinearOrder κ] {key : Set.Icc b c → κ}
    (hkey : Function.Injective key) {U A : Set (Set.Icc b c)} (hU : IsUpperSet U)
    (hA : IsUpperSet A) :
    {x ∈ A | oppositeInIcc x ∈ U}.ncard ≤
        (A ∩ leadingPoints key (comparabilitySpace K U)).ncard ∧
      (A ∩ leadingPoints key (comparabilitySpace K U)).ncard ≤ (A ∩ U).ncard := by
  set B := leadingPoints key (comparabilitySpace K U)
  have hdisj (P : Set (Set.Icc b c)) : (A ∩ P).ncard + (Aᶜ ∩ P).ncard = P.ncard := by
    rw [Set.inter_comm A, Set.inter_comm Aᶜ, ← Set.sdiff_eq,
      Set.ncard_inter_add_ncard_sdiff_eq_ncard]
  refine ⟨?_, (ncard_inter_leadingPoints_le hkey _ _).trans_eq
    (finrank_restrictTo_comparabilitySpace U hA)⟩
  -- the leading points of the complement of `A`, and of the whole face
  have h1 : (Aᶜ ∩ B).ncard ≤ (Aᶜ ∩ oppositeInIcc ⁻¹' U).ncard :=
    (ncard_inter_leadingPoints_le hkey _ _).trans
      (finrank_restrictTo_comparabilitySpace_le hU hA.compl)
  have h2 : B.ncard = U.ncard := by
    have h := ncard_inter_leadingPoints_eq (S := Set.univ) hkey (comparabilitySpace K U)
      fun _ _ _ _ => Set.mem_univ _
    rwa [finrank_restrictTo_comparabilitySpace U isUpperSet_univ, Set.univ_inter,
      Set.univ_inter] at h
  have h3 : (oppositeInIcc ⁻¹' U).ncard = U.ncard :=
    Set.ncard_preimage_of_injective_subset_range oppositeInIcc_involutive.injective
      fun x _ => oppositeInIcc_involutive.surjective x
  have h4 := hdisj B
  have h5 := hdisj (oppositeInIcc ⁻¹' U)
  change (A ∩ oppositeInIcc ⁻¹' U).ncard ≤ _
  omega

end Face

end PosetLaws.Tools
