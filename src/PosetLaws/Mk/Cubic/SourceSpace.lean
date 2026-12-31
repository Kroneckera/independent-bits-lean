/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Cubic.PairSubspace
public import PosetLaws.Mk.Cubic.TripleOperators
public import PosetLaws.Mk.Dual

/-!
# The source space of a profile

Let `f` be an increasing map from the subsets of a finite set `C` to the star `Mₖ`, and let
`ν : C → ℕ` be a profile. A triple `(X, Y, Z)` of the profile `ν` is a *source*
(`IsSourceValues`) if `X` has a color `j`, `Y` does not have the value `⊤`, `Z` does not have the
value `⊥`, both do not have the color `j`, and if `Y` and `Z` have colors `i` and `h`, then `i ≠ h`
and `j` is not the largest of the three colors.

Let `F i` and `G i`, `i = 1, …, k`, be subspaces of a vector space `L` over `ZMod 2`. The *source
space* (`sourceSubspace`) consists of the functions `c` of a triple with values in `L` that vanish
outside of the sources, where `c (X, Y, Z)` lies in `F i` if `Y` has the color `i`, and in `G h` if
`Z` has the color `h`.

Statement in words (`act_dualMatrix_mem_sourceSubspace`): the dual of a function in the source space
of `f`, `F` and `G` lies in the source space of the dual map `X ↦ (f Xᶜ)ᵒᵈ` (`dualMap`), where the
poles are exchanged, with `G` and `F` exchanged and with the profile `3 - ν`.
See `GUIDE.md` §§3.5–3.8.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset OrderDual

variable {k : ℕ} {C L : Type*} [AddCommGroup L] [Module (ZMod 2) L]
  {F G : Fin k → Submodule (ZMod 2) L}

/-! ### Subspaces of the values -/

/-- The subspace of a value of the second set: `L` for `⊥` and `F i` for the color `i`. -/
def lowSpace (F : Fin k → Submodule (ZMod 2) L) : Mk k → Submodule (ZMod 2) L
  | .bot => ⊤
  | .atom i => F i
  | .top => ⊥

/-- The subspace of a value of the third set: `L` for `⊤` and `G i` for the color `i`. -/
def highSpace (G : Fin k → Submodule (ZMod 2) L) : Mk k → Submodule (ZMod 2) L
  | .bot => ⊥
  | .atom i => G i
  | .top => ⊤

/-- A larger value of the second set has a smaller subspace. -/
theorem lowSpace_anti (F : Fin k → Submodule (ZMod 2) L) {x y : Mk k} (h : x ≤ y) :
    lowSpace F y ≤ lowSpace F x := by
  rcases h with rfl | rfl | rfl
  exacts [le_top, bot_le, le_rfl]

/-- A larger value of the third set has a larger subspace. -/
theorem highSpace_mono (G : Fin k → Submodule (ZMod 2) L) {x y : Mk k} (h : x ≤ y) :
    highSpace G x ≤ highSpace G y := by
  rcases h with rfl | rfl | rfl
  exacts [bot_le, le_top, le_rfl]

/-- The order isomorphism with the dual exchanges the subspaces of the second and the third set. -/
@[simp] theorem lowSpace_dualIso (F : Fin k → Submodule (ZMod 2) L) (x : Mk k) :
    lowSpace F (ofDual (dualIso k x)) = highSpace F x := by
  cases x <;> rfl

/-- The order isomorphism with the dual exchanges the subspaces of the third and the second set. -/
@[simp] theorem highSpace_dualIso (F : Fin k → Submodule (ZMod 2) L) (x : Mk k) :
    highSpace F (ofDual (dualIso k x)) = lowSpace F x := by
  cases x <;> rfl

/-- The values `x`, `y`, `z` of the three sets of a source: `x` is a color, `y ≠ ⊤` and `z ≠ ⊥` are
different from `x`, and if `y` and `z` are colors, then they are different and `x` is not the
largest of the three colors. -/
def IsSourceValues (x y z : Mk k) : Prop :=
  ∃ j, x = .atom j ∧ y ≠ .atom j ∧ z ≠ .atom j ∧ y ≠ .top ∧ z ≠ .bot ∧
    ∀ i h, y = .atom i → z = .atom h → i ≠ h ∧ (j < i ∨ j < h)

/-- It is decidable whether three values are those of a source. -/
instance (x y z : Mk k) : Decidable (IsSourceValues x y z) :=
  inferInstanceAs (Decidable (∃ j, x = .atom j ∧ y ≠ .atom j ∧ z ≠ .atom j ∧ y ≠ .top ∧ z ≠ .bot ∧
    ∀ i h, y = .atom i → z = .atom h → i ≠ h ∧ (j < i ∨ j < h)))

/-- A source remains a source if the value of the second set goes down and that of the third set
goes up. -/
theorem IsSourceValues.mono {x y z y' z' : Mk k} (h : IsSourceValues x y z) (hy : y' ≤ y)
    (hz : z ≤ z') : IsSourceValues x y' z' := by
  obtain ⟨j, rfl, h1, h2, h3, h4, h5⟩ := h
  rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
    simp_all [IsSourceValues]

/-- The dual of a source is a source. -/
theorem IsSourceValues.dual {x y z : Mk k} (h : IsSourceValues x y z) :
    IsSourceValues (ofDual (dualIso k x)) (ofDual (dualIso k z)) (ofDual (dualIso k y)) := by
  obtain ⟨j, rfl, h1, h2, h3, h4, h5⟩ := h
  refine ⟨j, rfl, ?_, ?_, ?_, ?_, fun i h hi hh => ?_⟩
  · cases z <;> simp_all
  · cases y <;> simp_all
  · cases z <;> simp_all
  · cases y <;> simp_all
  · cases y <;> cases z <;> simp_all [or_comm, eq_comm]

variable [DecidableEq C] [Fintype C]

/-! ### The source space -/

/-- The subspace for the value at the triple `s` of a function in the source space. -/
def sourceFiber (F G : Fin k → Submodule (ZMod 2) L) (f : Finset C → Mk k) (ν : C → ℕ)
    (s : Triple C) : Submodule (ZMod 2) L :=
  if multiplicity s = ν ∧ IsSourceValues (f s.1) (f s.2.1) (f s.2.2) then
    lowSpace F (f s.2.1) ⊓ highSpace G (f s.2.2) else ⊥

/-- The source space of the profile `ν`. -/
def sourceSubspace (F G : Fin k → Submodule (ZMod 2) L) (f : Finset C → Mk k)
    (ν : C → ℕ) : Submodule (ZMod 2) (Triple C → L) :=
  Submodule.pi Set.univ (sourceFiber F G f ν)

variable {f : Finset C → Mk k} {ν : C → ℕ} {c : Triple C → L}

/-- A function lies in the source space if and only if it vanishes outside of the sources of the
profile and has the values in the given subspaces. -/
theorem mem_sourceSubspace : c ∈ sourceSubspace F G f ν ↔ ∀ s, c s ≠ 0 →
    multiplicity s = ν ∧ IsSourceValues (f s.1) (f s.2.1) (f s.2.2) ∧
      c s ∈ lowSpace F (f s.2.1) ∧ c s ∈ highSpace G (f s.2.2) := by
  simp only [sourceSubspace, Submodule.mem_pi, Set.mem_univ, true_implies, sourceFiber]
  refine forall_congr' fun s => ?_
  split_ifs with h
  · simp only [h, true_and, Submodule.mem_inf]
    refine ⟨fun h _ => h, fun h => ?_⟩
    by_cases hc : c s = 0
    · simp [hc]
    · exact h hc
  · rw [Submodule.mem_bot]
    exact ⟨fun h0 hc => (hc h0).elim,
      fun h' => by_contra fun hc => h ⟨(h' hc).1, (h' hc).2.1⟩⟩

/-! ### Duality -/

/-- The dual of a map into the star: complements before the map, and the poles are exchanged after
it. -/
def dualMap (f : Finset C → Mk k) (X : Finset C) : Mk k := ofDual (dualIso k (f Xᶜ))

/-- The dual of an increasing map is increasing. -/
theorem monotone_dualMap (hf : Monotone f) : Monotone (dualMap f) := fun _ _ h =>
  (dualIso k).monotone (hf (compl_subset_compl.2 h))

/-- The dual map has the value `⊥` where the map has the value `⊤` at the complement. -/
@[simp] theorem dualMap_eq_bot_iff {X : Finset C} : dualMap f X = .bot ↔ f Xᶜ = .top := by
  cases h : f Xᶜ <;> simp [dualMap, h]

/-- The dual map has the value `⊤` where the map has the value `⊥` at the complement. -/
@[simp] theorem dualMap_eq_top_iff {X : Finset C} : dualMap f X = .top ↔ f Xᶜ = .bot := by
  cases h : f Xᶜ <;> simp [dualMap, h]

/-- The dual map has a color where the map has it at the complement. -/
@[simp] theorem dualMap_eq_atom_iff {X : Finset C} {i : Fin k} :
    dualMap f X = .atom i ↔ f Xᶜ = .atom i := by
  cases h : f Xᶜ <;> simp [dualMap, h]

/-- The profile of the complements of the sets of a triple. -/
def dualProfile (ν : C → ℕ) (c : C) : ℕ := 3 - ν c

/-- Complements change the profile of a triple from `ν` to `3 - ν`. -/
theorem multiplicity_flipYZ (t : Triple C) :
    multiplicity t = dualProfile (multiplicity (t.1ᶜ, t.2.2ᶜ, t.2.1ᶜ)) := by
  funext c
  simp only [multiplicity, dualProfile, mem_compl]
  by_cases hX : c ∈ t.1 <;> by_cases hY : c ∈ t.2.1 <;> by_cases hZ : c ∈ t.2.2 <;> simp [*]

/-- **The dual of a function in the source space** lies in the source space of the dual map, with
the two families of subspaces exchanged. -/
theorem act_dualMatrix_mem_sourceSubspace (hf : Monotone f) (hc : c ∈ sourceSubspace F G f ν) :
    act dualMatrix c ∈ sourceSubspace G F (dualMap f) (dualProfile ν) := by
  rw [mem_sourceSubspace] at hc ⊢
  intro t ht
  rw [act_dualMatrix] at ht ⊢
  obtain ⟨s, hs, hcs⟩ := exists_of_act_ne_zero ht
  obtain ⟨h1, h2, h3⟩ := subset_of_pass_one_two_ne_zero hs
  refine ⟨?_, ?_, act_mem fun s hs hcs => ?_, act_mem fun s hs hcs => ?_⟩
  · rw [multiplicity_flipYZ, multiplicity_eq_of_pass_ne_zero hs, (hc s hcs).1]
  · have h := ((hc s hcs).2.1.mono (hf h2) (hf h3)).dual
    rwa [← congrArg f h1] at h
  · rw [dualMap, lowSpace_dualIso]
    exact highSpace_mono G (hf (subset_of_pass_one_two_ne_zero hs).2.2) (hc s hcs).2.2.2
  · rw [dualMap, highSpace_dualIso]
    exact lowSpace_anti F (hf (subset_of_pass_one_two_ne_zero hs).2.1) (hc s hcs).2.2.1

end PosetLaws.Mk
