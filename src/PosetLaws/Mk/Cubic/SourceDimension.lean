/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Cubic.PairRank
public import PosetLaws.Mk.Cubic.SourceSpace

/-!
# The dimension of the source space

Let `f` be a map from the subsets of a finite set to the star `Mₖ`, let `F` be a half-space system
of `k` subspaces of a space of dimension `4 * d` over `ZMod 2`, and let `G i` be the orthogonal
complement of `F i`.

Statement in words (`finrank_sourceSubspace`): the dimension of the source space of a profile `ν` is
`4 * d` times the number of the triples of the profile `ν` whose values are, in this order, of one
of the following kinds:
* a color, `⊥` and `⊤`;
* `⊤` and two colors in increasing order;
* `⊥` and two colors in increasing order;
* three colors in increasing order.

A source with one, two or three colors contributes `4 * d`, `2 * d` or `d` dimensions. The colors of
a source with two colors can have both orders, and four of the six orders of three colors belong to
a source, so in total every set of colors contributes `4 * d` dimensions.
See `GUIDE.md` §§3.5–3.8.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset Module PosetLaws.Tools

variable {k : ℕ} {C L : Type*} [DecidableEq C] [Fintype C] [AddCommGroup L] [Module (ZMod 2) L]
  [FiniteDimensional (ZMod 2) L] {B : LinearMap.BilinForm (ZMod 2) L}
  {F : Fin k → Submodule (ZMod 2) L} {d : ℕ}

/-- The dimension of the space of the values at a source, by the order of the colors. -/
theorem finrank_lowSpace_inf_highSpace (hF : IsHalfSpaceSystem B F d) (x y z : Mk k) :
    finrank (ZMod 2) ↥(if IsSourceValues x y z then
      lowSpace F y ⊓ highSpace (fun i => B.orthogonal (F i)) z else ⊥) =
      4 * d * (if (∃ j, x = .atom j) ∧ y = .bot ∧ z = .top then 1 else 0) +
      2 * d * ((if z = .top ∧ AtomLT x y then 1 else 0) + if z = .top ∧ AtomLT y x then 1 else 0) +
      2 * d * ((if y = .bot ∧ AtomLT x z then 1 else 0) + if y = .bot ∧ AtomLT z x then 1 else 0) +
      d * ((if AtomLT x y ∧ AtomLT y z then 1 else 0) + (if AtomLT y x ∧ AtomLT x z then 1 else 0) +
        (if AtomLT x z ∧ AtomLT z y then 1 else 0) +
          if AtomLT z x ∧ AtomLT x y then 1 else 0) := by
  by_cases h : IsSourceValues x y z
  · rw [ite_eq_left h]
    obtain ⟨j, rfl, hy, hz, hy', hz', hij⟩ := h
    cases y with
    | top => exact (hy' rfl).elim
    | bot =>
      cases z with
      | bot => exact (hz' rfl).elim
      | top =>
        have hW : finrank (ZMod 2) ↥(lowSpace F (.bot : Mk k) ⊓
            highSpace (fun i => B.orthogonal (F i)) .top) = 4 * d := by
          rw [lowSpace, highSpace, inf_top_eq, finrank_top, hF.finrank_eq]
        simp [hW]
      | atom h =>
        have hjh : j ≠ h := fun h' => hz (h' ▸ rfl)
        have hW : finrank (ZMod 2) ↥(lowSpace F (.bot : Mk k) ⊓
            highSpace (fun i => B.orthogonal (F i)) (.atom h)) = 2 * d := by
          rw [lowSpace, highSpace, top_inf_eq, hF.finrank_orthogonal]
        rcases lt_or_gt_of_ne hjh with h' | h' <;> simp [hW, h', lt_asymm h']
    | atom i =>
      have hji : j ≠ i := fun h' => hy (h' ▸ rfl)
      cases z with
      | bot => exact (hz' rfl).elim
      | top =>
        have hW : finrank (ZMod 2) ↥(lowSpace F (.atom i : Mk k) ⊓
            highSpace (fun i => B.orthogonal (F i)) .top) = 2 * d := by
          rw [lowSpace, highSpace, inf_top_eq, hF.finrank_F]
        rcases lt_or_gt_of_ne hji with h' | h' <;> simp [hW, h', lt_asymm h']
      | atom h =>
        obtain ⟨hih, h'⟩ := hij i h rfl rfl
        have hjh : j ≠ h := fun h' => hz (h' ▸ rfl)
        have hW : finrank (ZMod 2) ↥(lowSpace F (.atom i : Mk k) ⊓
            highSpace (fun i => B.orthogonal (F i)) (.atom h)) = d := hF.finrank_inf i h hih
        simp only [hW, atomLT_atom_atom, reduceCtorEq, false_and, ite_false, and_false, mul_zero,
          add_zero, zero_add]
        refine (Nat.mul_one d).symm.trans (congrArg (d * ·) ?_)
        split_ifs <;> omega
  · rw [ite_eq_right h, finrank_bot]
    cases x <;> cases y <;> cases z <;> simp [IsSourceValues] at h ⊢ <;> omega

/-- **The dimension of the source space** of a half-space system. -/
theorem finrank_sourceSubspace (hF : IsHalfSpaceSystem B F d) (f : Finset C → Mk k) (ν : C → ℕ) :
    finrank (ZMod 2) (sourceSubspace F (fun i => B.orthogonal (F i)) f ν) =
      4 * d * (#{s : Triple C | multiplicity s = ν ∧
          (∃ j, f s.1 = .atom j) ∧ f s.2.1 = .bot ∧ f s.2.2 = .top} +
        #{s : Triple C | multiplicity s = ν ∧ f s.1 = .top ∧ AtomLT (f s.2.1) (f s.2.2)} +
        #{s : Triple C | multiplicity s = ν ∧ f s.1 = .bot ∧ AtomLT (f s.2.1) (f s.2.2)} +
        e3Count f ν) := by
  -- the order of the three sets does not matter
  let T (g : Mk k → Mk k → Mk k → ℕ) : ℕ :=
    ∑ s : Triple C with multiplicity s = ν, g (f s.1) (f s.2.1) (f s.2.2)
  have h12 : ∀ g, T (fun x y z => g y x z) = T g := fun g =>
    sum_multiplicity_swap_fst_snd ν fun s => g (f s.1) (f s.2.1) (f s.2.2)
  have h23 : ∀ g, T (fun x y z => g x z y) = T g := fun g =>
    sum_multiplicity_swap_snd_thd ν fun s => g (f s.1) (f s.2.1) (f s.2.2)
  have h231 : ∀ g, T (fun x y z => g y z x) = T g := fun g =>
    (h12 fun x y z => g x z y).trans (h23 g)
  have h312 : ∀ g, T (fun x y z => g z x y) = T g := fun g =>
    (h23 fun x y z => g y x z).trans (h12 g)
  have h321 : ∀ g, T (fun x y z => g z y x) = T g := fun g =>
    (h12 fun x y z => g z x y).trans (h312 g)
  let a (x y z : Mk k) : ℕ := if (∃ j, x = .atom j) ∧ y = .bot ∧ z = .top then 1 else 0
  let b (x y z : Mk k) : ℕ := if x = .top ∧ AtomLT y z then 1 else 0
  let b' (x y z : Mk k) : ℕ := if x = .bot ∧ AtomLT y z then 1 else 0
  let e (x y z : Mk k) : ℕ := if AtomLT x y ∧ AtomLT y z then 1 else 0
  have hT : ∀ (P : Mk k → Mk k → Mk k → Prop) [∀ x y z, Decidable (P x y z)],
      #{s : Triple C | multiplicity s = ν ∧ P (f s.1) (f s.2.1) (f s.2.2)} =
        T fun x y z => if P x y z then 1 else 0 := fun P _ => by
    rw [← filter_filter, card_filter]
  rw [hT fun x y z => (∃ j, x = .atom j) ∧ y = .bot ∧ z = .top,
    hT fun x y z => x = .top ∧ AtomLT y z, hT fun x y z => x = .bot ∧ AtomLT y z, e3Count,
    hT fun x y z => AtomLT x y ∧ AtomLT y z]
  have h : finrank (ZMod 2) (sourceSubspace F (fun i => B.orthogonal (F i)) f ν) =
      T fun x y z => 4 * d * a x y z + 2 * d * (b z x y + b z y x) +
        2 * d * (b' y x z + b' y z x) + d * (e x y z + e y x z + e x z y + e z x y) := by
    rw [sourceSubspace, finrank_pi_univ]
    refine Eq.trans ?_ (sum_filter _ _).symm
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : multiplicity s = ν
    · have h : sourceFiber F (fun i => B.orthogonal (F i)) f ν s =
          if IsSourceValues (f s.1) (f s.2.1) (f s.2.2) then
            lowSpace F (f s.2.1) ⊓ highSpace (fun i => B.orthogonal (F i)) (f s.2.2) else ⊥ := by
        simp only [sourceFiber, hs, true_and]
      rw [ite_eq_left hs, h]
      exact finrank_lowSpace_inf_highSpace hF _ _ _
    · rw [ite_eq_right hs, sourceFiber, ite_eq_right fun h => hs h.1, finrank_bot]
  rw [h]
  simp only [T, sum_add_distrib, ← mul_sum]
  change 4 * d * T a + 2 * d * (T (fun x y z => b z x y) + T fun x y z => b z y x) +
    2 * d * (T (fun x y z => b' y x z) + T fun x y z => b' y z x) +
    d * (T e + T (fun x y z => e y x z) + T (fun x y z => e x z y) + T fun x y z => e z x y) =
      4 * d * (T a + T b + T b' + T e)
  rw [h312 b, h321 b, h12 b', h231 b', h12 e, h23 e, h312 e]
  ring

end PosetLaws.Mk
