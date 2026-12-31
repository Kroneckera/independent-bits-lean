/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Equality.ConstantColumn

/-!
# Minimal tops

Let `P` be a minimal set of ones at the top of an increasing map with the two-sided cubic bounds
(`IsMinimalTop`). Without one element `P` has a color
(`CubicBounds.exists_erase_eq_atom`), so the elements of `P` are colored. If all elements of `P`
outside a proper subset `Y` have the color `j`, then `Y` has the color `j`
(`CubicBounds.eq_atom_of_forall_erase`). So the elements of a color other than `i` form a minterm of
the color `i` (`CubicBounds.isMinterm_filter`), and a minimal top with exactly two colors gives a
crossing pair (`CubicBounds.exists_isCrossingPair_of_isMinimalTop`).

See `GUIDE.md` §3.9–§3.12.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset BernoulliCube

variable {k : ℕ} {ι : Type*} [DecidableEq ι] {f : (ι → Bool) → Mk k} {P Y : Finset ι}
  {i j : Fin k}

/-- A **minimal top**: a minimal set of ones for which the map is at the top. -/
def IsMinimalTop (f : (ι → Bool) → Mk k) (P : Finset ι) : Prop :=
  Minimal (fun S => f (onesPoint S) = .top) P

variable [Fintype ι]

/-- A minimal top without one element has a color. -/
theorem CubicBounds.exists_erase_eq_atom (h : CubicBounds f) (hP : IsMinimalTop f P) {e : ι}
    (he : e ∈ P) : ∃ c, f (onesPoint (P.erase e)) = .atom c := by
  cases hv : f (onesPoint (P.erase e)) with
  | bot => exact (h.insert_ne_top hv e (by rw [insert_erase he]; exact hP.prop)).elim
  | atom c => exact ⟨c, rfl⟩
  | top => exact (hP.not_prop_of_lt (erase_ssubset he) hv).elim

/-- If all elements of a minimal top outside a proper subset `Y` have the color `j`, then `Y` has
the color `j`. -/
theorem CubicBounds.eq_atom_of_forall_erase (hf : Monotone f) (h : CubicBounds f)
    (hP : IsMinimalTop f P) (hY : Y ⊂ P)
    (hj : ∀ e ∈ P, e ∉ Y → f (onesPoint (P.erase e)) = .atom j) : f (onesPoint Y) = .atom j := by
  obtain ⟨e, he, heY⟩ := exists_of_ssubset hY
  refine ((le_atom_iff _ j).1 (hj e he heY ▸ hf (monotone_onesPoint
    (subset_erase.2 ⟨hY.subset, heY⟩)))).resolve_left fun hbot => ?_
  refine h.ne_top_of_forall hY.subset hbot (c := j) (fun Z l hYZ hZP hZl => ?_) hP.prop
  have hZ : Z ≠ P := fun hZ => by
    rw [hZ, hP.prop] at hZl
    exact nomatch hZl
  obtain ⟨e, he, heZ⟩ := exists_of_ssubset (hZP.ssubset_of_ne hZ)
  exact (atom_le_atom_iff l j).1 (hZl ▸ hj e he (fun heY => heZ (hYZ heY)) ▸
    hf (monotone_onesPoint (subset_erase.2 ⟨hZP, heZ⟩)))

/-- **The minterms of a minimal top.** If some element of a minimal top `P` has the color `i`, then
the elements of `P` of other colors form a minterm of the color `i`. -/
theorem CubicBounds.isMinterm_filter (hf : Monotone f) (h : CubicBounds f) (hP : IsMinimalTop f P)
    {e : ι} (he : e ∈ P) (hi : f (onesPoint (P.erase e)) = .atom i) :
    f (onesPoint {a ∈ P | f (onesPoint (P.erase a)) ≠ .atom i}) = .atom i ∧
      IsMinterm f {a ∈ P | f (onesPoint (P.erase a)) ≠ .atom i} := by
  have hX : f (onesPoint {a ∈ P | f (onesPoint (P.erase a)) ≠ .atom i}) = .atom i :=
    h.eq_atom_of_forall_erase hf hP (filter_ssubset.2 ⟨e, he, not_not.2 hi⟩) fun a ha haX => by
      simpa [ha] using haX
  refine ⟨hX, minimal_iff_forall_lt.2 ⟨hX.trans_ne (by simp), fun Y hY => not_not.2 ?_⟩⟩
  obtain ⟨a, ha, haY⟩ := exists_of_ssubset hY
  obtain ⟨haP, hai⟩ := mem_filter.1 ha
  obtain ⟨c, hc⟩ := h.exists_erase_eq_atom hP haP
  refine ((le_atom_iff _ i).1 (hX ▸ hf (monotone_onesPoint hY.subset))).resolve_right fun hYi => ?_
  have hle := hc ▸ hf (monotone_onesPoint
    (subset_erase.2 ⟨hY.subset.trans (filter_subset _ P), haY⟩))
  rw [hYi, atom_le_atom_iff] at hle
  exact hai (hle ▸ hc)

/-- **A minimal top of two colors gives a crossing pair.** -/
theorem CubicBounds.exists_isCrossingPair_of_isMinimalTop (hf : Monotone f) (h : CubicBounds f)
    (hP : IsMinimalTop f P) (hij : i ≠ j)
    (hc : ∀ e ∈ P, f (onesPoint (P.erase e)) = .atom i ∨ f (onesPoint (P.erase e)) = .atom j)
    (hi : ∃ e ∈ P, f (onesPoint (P.erase e)) = .atom i)
    (hj : ∃ e ∈ P, f (onesPoint (P.erase e)) = .atom j) :
    ∃ X Y, IsCrossingPair f X Y i j := by
  obtain ⟨a, ha, hai⟩ := hi
  obtain ⟨b, hb, hbj⟩ := hj
  let X : Finset ι := {e ∈ P | f (onesPoint (P.erase e)) ≠ .atom i}
  let Y : Finset ι := {e ∈ P | f (onesPoint (P.erase e)) ≠ .atom j}
  have hXj {e : ι} (he : e ∈ X) : e ∈ P ∧ f (onesPoint (P.erase e)) = .atom j :=
    ⟨(mem_filter.1 he).1, (hc e (mem_filter.1 he).1).resolve_left (mem_filter.1 he).2⟩
  have hYi {e : ι} (he : e ∈ Y) : e ∈ P ∧ f (onesPoint (P.erase e)) = .atom i :=
    ⟨(mem_filter.1 he).1, (hc e (mem_filter.1 he).1).resolve_right (mem_filter.1 he).2⟩
  have hdisj : Disjoint X Y := disjoint_left.2 fun e heX heY => (mem_filter.1 heY).2 (hXj heX).2
  have hunion : X ∪ Y = P := subset_antisymm
    (union_subset (filter_subset _ P) (filter_subset _ P)) fun e he => by
      by_cases hei : f (onesPoint (P.erase e)) = .atom i
      · exact mem_union_right _ (mem_filter.2 ⟨he, by simpa [hei] using hij⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨he, hei⟩)
  refine ⟨X, Y, hij, (h.isMinterm_filter hf hP ha hai).1, (h.isMinterm_filter hf hP hb hbj).1,
    fun d hd => ?_, fun d hd => ?_⟩
  · rw [← erase_eq_of_notMem (disjoint_left.1 hdisj hd), ← erase_union_distrib, hunion]
    exact (hXj hd).2
  · rw [← erase_eq_of_notMem (disjoint_right.1 hdisj hd), ← erase_union_distrib, hunion]
    exact (hYi hd).2

end PosetLaws.Mk
