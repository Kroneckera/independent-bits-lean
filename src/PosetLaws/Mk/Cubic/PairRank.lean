/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Cubic.PairDimension
public import PosetLaws.Mk.Cubic.TripleOperators

/-!
# Pairs and triples of a profile

The *profile* of two or three subsets of a finite set `C` says for every element in how many of the
sets it lies. Let `f` be a map from the subsets of `C` to the star `Mₖ`.

Definitions:
* `e3Count f ν` is the number of the triples of the profile `ν` with three colors in increasing
  order; these are the coefficients of `e₃`;
* `profileConv f a φ` are the coefficients of the product of the mass of the value `a` and of the
  polynomial with the coefficients `φ`;
* `pairRank F f μ` is the dimension of `pairSubspace` on the face of the profile `μ`.

Statements in words:
* the pairs of a profile with values in `{0, 1, 2}` are the pairs of complements in a face
  (`pairProfile_eq_iff`);
* for an increasing map and a half-space system of subspaces of a space of dimension `4 * d`, the
  number `pairRank F f μ` is at most `4 * d` times `pairH f μ` (`pairRank_add_le`, without
  subtraction);
* a triple of the profile `ν` consists of a set `S ≤ ν` and a pair of the profile `ν - S`
  (`card_filter_multiplicity_eq`), and the order of the three sets does not matter
  (`sum_multiplicity_swap_fst_snd`, `sum_multiplicity_swap_snd_thd`).

See `GUIDE.md` §§3.5–3.8.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset Module PosetLaws.Tools

variable {C : Type*} [DecidableEq C]

/-! ### Profiles -/

/-- The profile of one set: `1` on the set and `0` outside of it. -/
def setProfile (S : Finset C) (c : C) : ℕ := if c ∈ S then 1 else 0

/-- The profile of a triple is the sum of the profile of its first set and of the pair of the other
two. -/
theorem multiplicity_eq_add (s : Triple C) :
    multiplicity s = setProfile s.1 + pairProfile s.2.1 s.2.2 :=
  funext fun _ => add_assoc _ _ _

/-- The profiles of pairs: all values are at most `2`. -/
def IsPairProfile (μ : C → ℕ) : Prop := ∀ c, μ c ≤ 2

/-- The profile of a pair has values at most `2`. -/
theorem isPairProfile_pairProfile (x y : Finset C) : IsPairProfile (pairProfile x y) := fun c => by
  unfold pairProfile
  split_ifs <;> omega

/-- A profile `ν` is the sum of the profile of a set `S` and of `μ` if and only if `S` lies below
`ν` and `μ` is the difference. -/
theorem setProfile_add_eq_iff {S : Finset C} {μ ν : C → ℕ} :
    setProfile S + μ = ν ↔ setProfile S ≤ ν ∧ μ = ν - setProfile S := by
  simp only [funext_iff, Pi.le_def, Pi.add_apply, Pi.sub_apply, ← forall_and]
  exact forall_congr' fun c => by omega

variable [Fintype C]

/-- It is decidable whether a function is the profile of a pair. -/
instance (μ : C → ℕ) : Decidable (IsPairProfile μ) := inferInstanceAs (Decidable (∀ c, μ c ≤ 2))

/-- The least set of the face of a profile: the elements that lie in both sets. -/
def faceLow (μ : C → ℕ) : Finset C := {c | μ c = 2}

/-- The greatest set of the face of a profile: the elements that lie in at least one set. -/
def faceHigh (μ : C → ℕ) : Finset C := {c | 1 ≤ μ c}

omit [DecidableEq C] in
/-- The least set of the face consists of the elements with the value `2`. -/
@[simp] theorem mem_faceLow {μ : C → ℕ} {c : C} : c ∈ faceLow μ ↔ μ c = 2 := by simp [faceLow]

omit [DecidableEq C] in
/-- The greatest set of the face consists of the elements with a positive value. -/
@[simp] theorem mem_faceHigh {μ : C → ℕ} {c : C} : c ∈ faceHigh μ ↔ 1 ≤ μ c := by simp [faceHigh]

/-- The face of a profile. -/
abbrev profileFace (μ : C → ℕ) : Finset (Finset C) := Icc (faceLow μ) (faceHigh μ)

/-- The complement in the face of a profile. -/
abbrev profileCompl (μ : C → ℕ) (x : Finset C) : Finset C := faceCompl (faceLow μ) (faceHigh μ) x

/-- The pairs of a profile are the pairs of complements in its face. -/
theorem pairProfile_eq_iff {x y : Finset C} {μ : C → ℕ} : pairProfile x y = μ ↔
    IsPairProfile μ ∧ x ∈ profileFace μ ∧ y = profileCompl μ x := by
  have key : pairProfile x y = μ ↔ IsPairProfile μ ∧ x ∩ y = faceLow μ ∧ x ∪ y = faceHigh μ := by
    simp only [funext_iff, IsPairProfile, Finset.ext_iff, mem_faceLow, mem_faceHigh, mem_inter,
      mem_union, ← forall_and]
    refine forall_congr' fun c => ?_
    unfold pairProfile
    by_cases hx : c ∈ x <;> by_cases hy : c ∈ y <;> simp [hx, hy] <;> omega
  rw [key, inter_eq_and_union_eq_iff]

/-! ### Sums over the triples of a profile -/

section Sums

variable {M : Type*} [AddCommMonoid M]

/-- The first and the second set of the triples of a profile can be exchanged. -/
theorem sum_multiplicity_swap_fst_snd (ν : C → ℕ) (g : Triple C → M) :
    ∑ s with multiplicity s = ν, g (s.2.1, s.1, s.2.2) = ∑ s with multiplicity s = ν, g s := by
  have h : ∀ s : Triple C, multiplicity (s.2.1, s.1, s.2.2) = multiplicity s := fun s =>
    funext fun c => by simp only [multiplicity]; omega
  refine sum_nbij' (fun s => (s.2.1, s.1, s.2.2)) (fun s => (s.2.1, s.1, s.2.2)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) <;>
  exact fun s hs => by simpa [h s] using hs

/-- The second and the third set of the triples of a profile can be exchanged. -/
theorem sum_multiplicity_swap_snd_thd (ν : C → ℕ) (g : Triple C → M) :
    ∑ s with multiplicity s = ν, g (s.1, s.2.2, s.2.1) = ∑ s with multiplicity s = ν, g s := by
  have h : ∀ s : Triple C, multiplicity (s.1, s.2.2, s.2.1) = multiplicity s := fun s =>
    funext fun c => by simp only [multiplicity]; omega
  refine sum_nbij' (fun s => (s.1, s.2.2, s.2.1)) (fun s => (s.1, s.2.2, s.2.1)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) <;>
  exact fun s hs => by simpa [h s] using hs

/-- The triples of the profile `ν` with a condition on the first set and one on the other two sets,
counted by the first set. -/
theorem card_filter_multiplicity_eq (ν : C → ℕ) (P : Finset C → Prop) [DecidablePred P]
    (Q : Finset C → Finset C → Prop) [DecidableRel Q] :
    #{s : Triple C | multiplicity s = ν ∧ P s.1 ∧ Q s.2.1 s.2.2} =
      ∑ S with P S ∧ setProfile S ≤ ν,
        #{q : Finset C × Finset C | pairProfile q.1 q.2 = ν - setProfile S ∧ Q q.1 q.2} := by
  simp only [card_filter, sum_filter, Fintype.sum_prod_type (α₁ := Finset C)
    (α₂ := Finset C × Finset C)]
  refine sum_congr rfl fun S _ => ?_
  simp only [multiplicity_eq_add, setProfile_add_eq_iff]
  by_cases hS : P S <;> by_cases hν : setProfile S ≤ ν <;> simp [hS, hν]

end Sums

/-! ### Counts and dimensions of a profile -/

variable {k : ℕ}

/-- The coefficient of `e₃` at the profile `ν`: the number of the triples with three colors in
increasing order. -/
def e3Count (f : Finset C → Mk k) (ν : C → ℕ) : ℕ :=
  #{s : Triple C | multiplicity s = ν ∧ AtomLT (f s.1) (f s.2.1) ∧ AtomLT (f s.2.1) (f s.2.2)}

/-- There are no pairs of a function that is not the profile of a pair. -/
theorem card_filter_pairProfile_eq_zero {μ : C → ℕ} (hμ : ¬IsPairProfile μ)
    (Q : Finset C × Finset C → Prop) [DecidablePred Q] :
    #{q : Finset C × Finset C | pairProfile q.1 q.2 = μ ∧ Q q} = 0 :=
  card_eq_zero.2 (filter_eq_empty_iff.2 fun q _ h => hμ (h.1 ▸ isPairProfile_pairProfile q.1 q.2))

/-- `pairColorCount` vanishes outside of the profiles of pairs. -/
theorem pairColorCount_eq_zero (f : Finset C → Mk k) {μ : C → ℕ} (hμ : ¬IsPairProfile μ) :
    pairColorCount f μ = 0 :=
  card_filter_pairProfile_eq_zero hμ _

/-- `pairPoleCount` vanishes outside of the profiles of pairs. -/
theorem pairPoleCount_eq_zero (f : Finset C → Mk k) {μ : C → ℕ} (hμ : ¬IsPairProfile μ) :
    pairPoleCount f μ = 0 :=
  card_filter_pairProfile_eq_zero hμ _

/-- `pairH` vanishes outside of the profiles of pairs. -/
theorem pairH_eq_zero (f : Finset C → Mk k) {μ : C → ℕ} (hμ : ¬IsPairProfile μ) :
    pairH f μ = 0 := by
  rw [pairH, pairPoleCount_eq_zero f hμ, pairColorCount_eq_zero f hμ, sub_self]

/-- The sum of `φ (ν - S)` over the sets `S ≤ ν` with the value `a`. These are the coefficients of
the product of the mass of `a` and of the polynomial with the coefficients `φ`. -/
def profileConv (f : Finset C → Mk k) (a : Mk k) (φ : (C → ℕ) → ℝ) (ν : C → ℕ) : ℝ :=
  ∑ S with f S = a ∧ setProfile S ≤ ν, φ (ν - setProfile S)

/-- The pairs of a profile, counted on its face. -/
theorem card_filter_pairProfile_eq (μ : C → ℕ) (Q : Finset C → Finset C → Prop) [DecidableRel Q] :
    #{q : Finset C × Finset C | pairProfile q.1 q.2 = μ ∧ Q q.1 q.2} =
      if IsPairProfile μ then #{x ∈ profileFace μ | Q x (profileCompl μ x)} else 0 := by
  simp only [pairProfile_eq_iff]
  split_ifs with hμ
  · refine card_nbij' Prod.fst (fun x => (x, profileCompl μ x)) ?_ ?_ ?_ ?_
    · intro q h
      obtain ⟨-, ⟨-, hx, hy⟩, hQ⟩ := mem_filter.1 h
      exact mem_filter.2 ⟨hx, hy ▸ hQ⟩
    · intro x hx
      obtain ⟨hx, hQ⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_univ _, ⟨hμ, hx, rfl⟩, hQ⟩
    · exact fun q h => Prod.ext rfl (mem_filter.1 h).2.1.2.2.symm
    · exact fun _ _ => rfl
  · simp [hμ]

variable {L : Type*} [AddCommGroup L] [Module (ZMod 2) L]

/-- The dimension of the subspace `pairSubspace` on the face of the profile `μ`. -/
noncomputable def pairRank (F : Fin k → Submodule (ZMod 2) L) (f : Finset C → Mk k)
    (μ : C → ℕ) : ℕ :=
  if IsPairProfile μ then finrank (ZMod 2) (pairSubspace F f (faceLow μ) (faceHigh μ)) else 0

/-- The dimension of the enlarged subspace on the face of a profile. -/
theorem finrank_enlargedPairSubspace_profile [FiniteDimensional (ZMod 2) L]
    {B : LinearMap.BilinForm (ZMod 2) L} {F : Fin k → Submodule (ZMod 2) L} {d : ℕ}
    (hF : IsHalfSpaceSystem B F d) {f : Finset C → Mk k} (hf : Monotone f) {μ : C → ℕ}
    (hμ : IsPairProfile μ) :
    finrank (ZMod 2) (enlargedPairSubspace F f (faceLow μ) (faceHigh μ)) =
      pairRank F f μ + 4 * d * pairColorCount f μ := by
  rw [finrank_enlargedPairSubspace hF hf, pairRank, ite_eq_left hμ, pairColorCount,
    card_filter_pairProfile_eq μ fun x y => AtomLT (f x) (f y), ite_eq_left hμ]
  rfl

/-- **The rank and the coefficient of `H`**: the dimension of `pairSubspace` and `4 * d` times the
number of the pairs with two colors in increasing order add up to at most `4 * d` times the number
of the pairs with the values `(⊥, ⊤)`. -/
theorem pairRank_add_le [FiniteDimensional (ZMod 2) L] {B : LinearMap.BilinForm (ZMod 2) L}
    {F : Fin k → Submodule (ZMod 2) L} {d : ℕ} (hF : IsHalfSpaceSystem B F d)
    {f : Finset C → Mk k} (hf : Monotone f) (μ : C → ℕ) :
    pairRank F f μ + 4 * d * pairColorCount f μ ≤ 4 * d * pairPoleCount f μ := by
  rw [pairPoleCount, card_filter_pairProfile_eq μ fun x y => f x = .bot ∧ f y = .top,
    pairColorCount, card_filter_pairProfile_eq μ fun x y => AtomLT (f x) (f y), pairRank]
  split_ifs
  · exact finrank_pairSubspace_add_le hF hf _ _
  · simp

end PosetLaws.Mk
