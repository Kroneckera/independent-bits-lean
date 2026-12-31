/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.LinearAlgebra.GreedyScan
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Leading points of a space of functions

Mathlib-only tool. Outline: GUIDE.md §6.5, the probabilistic toolbox of the display construction.

Let `V` be a space of functions on a finite set whose points are read in a fixed order. A point `x`
is a *leading point* of `V` if some function of `V` vanishes at all points that are read before `x`,
but not at `x`. These are the pivots of Gaussian elimination.

* `ncard_inter_leadingPoints_le`: a set `S` contains at most `dim V|_S` leading points, where `V|_S`
  is the space of the restrictions of the functions of `V` to `S`.
* `ncard_inter_leadingPoints_eq`: an initial segment `S` of the reading order, for instance the set
  of all points, contains exactly `dim V|_S` leading points.
* `greedyKept_univ_eq_leadingPoints`: for the space spanned by the columns of a matrix the leading
  points are the rows that the greedy scan of the rows keeps.
-/

@[expose] public section

namespace PosetLaws.Tools

open Module

variable {α κ K : Type*} [LinearOrder κ] [Field K]

/-- The space `V|_S` of the restrictions to `S` of the functions of `V`. -/
def restrictTo (V : Submodule K (α → K)) (S : Set α) : Submodule K (S → K) :=
  V.map (LinearMap.funLeft K K ((↑) : S → α))

/-- Membership in the space of restrictions. -/
theorem mem_restrictTo {V : Submodule K (α → K)} {S : Set α} {f : S → K} :
    f ∈ restrictTo V S ↔ ∃ v ∈ V, S.domRestrict v = f :=
  Iff.rfl

/-- The leading points of `V` when the points are read in the order of `key`: some function of `V`
vanishes at all earlier points, but not at the point itself. -/
def leadingPoints (key : α → κ) (V : Submodule K (α → K)) : Set α :=
  {x | ∃ v ∈ V, v x ≠ 0 ∧ ∀ z, key z < key x → v z = 0}

variable [Finite α] {key : α → κ} {V : Submodule K (α → K)} {S : Set α}

/-- **Leading points.** A set `S` contains at most `dim V|_S` leading points of `V`. -/
theorem ncard_inter_leadingPoints_le (hkey : Function.Injective key) (V : Submodule K (α → K))
    (S : Set α) : (S ∩ leadingPoints key V).ncard ≤ finrank K (restrictTo V S) := by
  classical
  have := Fintype.ofFinite α
  choose! w hwV hw hw0 using fun x (hx : x ∈ leadingPoints key V) => hx
  -- the restrictions of the witnesses are independent: look at the first point of a relation
  have hli : LinearIndependent K fun x : ↥(S ∩ leadingPoints key V) =>
      (⟨S.domRestrict (w x), mem_restrictTo.2 ⟨w x, hwV x x.property.2, rfl⟩⟩ :
        restrictTo V S) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra! hne
    obtain ⟨x, hx, hmin⟩ := (Set.toFinite {x | c x ≠ 0}).exists_minimalFor
      (fun x : ↥(S ∩ leadingPoints key V) => key x) _ hne
    refine hx ?_
    have h := congrFun (congrArg Subtype.val hc) ⟨x, x.property.1⟩
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Set.domRestrict_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at h
    rw [Fintype.sum_eq_single x fun z hz => ?_] at h
    · exact (mul_eq_zero.1 h).resolve_right (hw x x.property.2)
    · by_cases hcz : c z = 0
      · rw [hcz, zero_mul]
      · have hlt : key x < key z := lt_of_le_of_ne (le_of_not_gt fun h => h.not_ge (hmin hcz h.le))
          fun h => hz (Subtype.ext (hkey h.symm))
        rw [hw0 z z.property.2 x hlt, mul_zero]
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact hli.fintype_card_le_finrank

/-- **Leading points of an initial segment.** An initial segment `S` of the reading order contains
exactly `dim V|_S` leading points of `V`. -/
theorem ncard_inter_leadingPoints_eq (hkey : Function.Injective key) (V : Submodule K (α → K))
    (hS : ∀ x ∈ S, ∀ z, key z < key x → z ∈ S) :
    (S ∩ leadingPoints key V).ncard = finrank K (restrictTo V S) := by
  classical
  have := Fintype.ofFinite α
  refine (ncard_inter_leadingPoints_le hkey V S).antisymm ?_
  -- a function of `V|_S` that vanishes at the leading points vanishes
  let φ : restrictTo V S →ₗ[K] ↥(S ∩ leadingPoints key V) → K :=
    (LinearMap.funLeft K K fun x : ↥(S ∩ leadingPoints key V) => (⟨x, x.property.1⟩ : S)) ∘ₗ
      (restrictTo V S).subtype
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf⟩ h0
    obtain ⟨v, hv, rfl⟩ := mem_restrictTo.1 hf
    by_contra hne
    have hne' : {x | x ∈ S ∧ v x ≠ 0}.Nonempty := by
      by_contra! hempty
      refine hne (Subtype.ext (funext fun x => ?_))
      by_contra hx
      exact (hempty ▸ ⟨x.property, hx⟩ : (x : α) ∈ (∅ : Set α))
    obtain ⟨x, ⟨hxS, hx⟩, hmin⟩ := (Set.toFinite _).exists_minimalFor key _ hne'
    refine hx (congrFun h0 ⟨x, hxS, v, hv, hx, fun z hz => ?_⟩)
    by_contra hvz
    exact hz.not_ge (hmin ⟨hS x hxS z hz, hvz⟩ hz.le)
  refine (LinearMap.finrank_le_finrank_of_injective hφ).trans_eq ?_
  rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

omit [Finite α] in
/-- The rows of a matrix that the greedy scan keeps are the leading points of the space spanned by
the columns. -/
theorem greedyKept_univ_eq_leadingPoints {β : Type*} [Finite β] (key : α → κ) (v : α → β → K) :
    greedyKept K key v Set.univ =
      leadingPoints key (Submodule.span K (Set.range fun (y : β) (x : α) => v x y)) := by
  classical
  have := Fintype.ofFinite β
  ext x
  simp only [greedyKept, leadingPoints, Set.mem_univ, true_and, Set.mem_ofPred_eq]
  -- the functions of the column space are the functions `x ↦ f (v x)` for linear functionals `f`
  have hcol (u : α → K) : u ∈ Submodule.span K (Set.range fun (y : β) (x : α) => v x y) ↔
      ∃ f : (β → K) →ₗ[K] K, u = fun x => f (v x) := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨∑ y, c y • LinearMap.proj y, funext fun x => ?_⟩
      simp
    · rintro ⟨f, rfl⟩
      refine ⟨fun y => f (Pi.single y 1), funext fun x => ?_⟩
      conv_rhs => rw [← Finset.univ_sum_single (v x), map_sum]
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul',
        smul_eq_mul, mul_one]
  constructor
  · intro hx
    obtain ⟨f, hfx, hf⟩ := Submodule.exists_le_ker_of_notMem hx
    exact ⟨fun x => f (v x), (hcol _).2 ⟨f, rfl⟩, hfx, fun z hz =>
      hf (Submodule.subset_span ⟨z, hz, rfl⟩)⟩
  · rintro ⟨u, hu, hux, hu0⟩ hx
    obtain ⟨f, rfl⟩ := (hcol u).1 hu
    refine hux ?_
    have : Submodule.span K (v '' {z | key z < key x}) ≤ LinearMap.ker f :=
      Submodule.span_le.2 fun _ ⟨z, hz, h⟩ => h ▸ hu0 z hz
    exact this hx

end PosetLaws.Tools
