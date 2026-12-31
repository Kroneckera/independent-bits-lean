/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Cubic.Profiles
public import PosetLaws.Tools.Order.BooleanZeta
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi

/-!
# Pairs of sets on a face, and the subspace of a face

Let `f` be a map from the subsets of a finite set to the star `Mₖ`. The *face* between `D` and `E`
consists of the sets `m` with `D ⊆ m ⊆ E`, and `faceCompl D E m` is the complement of `m` in the
face. So the pairs `(m, faceCompl D E m)` are the pairs of sets with intersection `D` and union `E`.

Fix a vector space `L` over `ZMod 2` and a subspace `F i` of `L` for every color `i`. The set `y` of
the face has the *row* `pairRow f D E y`: at a set `m` with `f m = ⊥` and
`f (faceCompl D E m) = ⊤` it is the number, modulo 2, of the sets `b` with `m ⊆ b ⊆ y` and
`f b = ⊥`. The subspace `pairSubspace F f D E` of the functions with values in `L` is spanned by the
products of the row of `y` with the vectors of `F i`, where `f y = i` and `f (faceCompl D E y) = ⊥`.

Here are the definitions and the elementary facts:
* the space of functions with values in given subspaces (`finrank_pi_univ`) and that of functions
  that vanish outside of a set (`supportSubmodule`, `finrank_supportSubmodule`);
* complements in a face (`faceCompl_faceCompl`, `faceCompl_subset_faceCompl`,
  `inter_eq_iff_subset_faceCompl`).

The dimension of `pairSubspace` is bounded in `Mk/Cubic/PairDimension`.
See `GUIDE.md` §§3.5–3.8.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset Module

/-! ### Functions with values in given subspaces -/

section Support

variable {α L : Type*} [AddCommGroup L] [Module (ZMod 2) L]

/-- The dimension of the space of functions with the value at `a` in `W a` is the sum of the
dimensions of the subspaces `W a`. -/
theorem finrank_pi_univ [Fintype α] [FiniteDimensional (ZMod 2) L]
    (W : α → Submodule (ZMod 2) L) :
    finrank (ZMod 2) (Submodule.pi Set.univ W) = ∑ a, finrank (ZMod 2) (W a) := by
  let e : Submodule.pi Set.univ W ≃ₗ[ZMod 2] ∀ a, W a :=
    { toFun := fun v a => ⟨v.val a, v.property a (Set.mem_univ a)⟩
      invFun := fun w => ⟨fun a => (w a).val, fun a _ => (w a).property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, finrank_pi_fintype]

/-- The functions with values in `L` that vanish outside of `S`. -/
def supportSubmodule (S : Finset α) : Submodule (ZMod 2) (α → L) :=
  Submodule.pi {a | a ∉ S} fun _ => ⊥

/-- Membership in `supportSubmodule`. -/
theorem mem_supportSubmodule {S : Finset α} {v : α → L} :
    v ∈ supportSubmodule S ↔ ∀ a ∉ S, v a = 0 := Iff.rfl

/-- The functions that vanish outside of `S` form a space of dimension `#S * dim L`. -/
theorem finrank_supportSubmodule [Finite α] [FiniteDimensional (ZMod 2) L] (S : Finset α) :
    finrank (ZMod 2) (supportSubmodule (L := L) S) = #S * finrank (ZMod 2) L := by
  classical
  have := Fintype.ofFinite α
  have h : supportSubmodule (L := L) S = Submodule.pi Set.univ fun a => if a ∈ S then ⊤ else ⊥ := by
    ext v
    simp only [mem_supportSubmodule, Submodule.mem_pi, Set.mem_univ, true_implies]
    refine forall_congr' fun a => ?_
    by_cases ha : a ∈ S <;> simp [ha]
  calc finrank (ZMod 2) (supportSubmodule (L := L) S)
      = ∑ a, if a ∈ S then finrank (ZMod 2) L else 0 := by
        rw [h, finrank_pi_univ]
        refine sum_congr rfl fun a _ => ?_
        by_cases ha : a ∈ S
        · rw [ite_eq_left ha, ite_eq_left ha, finrank_top]
        · rw [ite_eq_right ha, ite_eq_right ha, finrank_bot]
    _ = #S * finrank (ZMod 2) L := by rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul]

end Support

/-- The number of sets between `s` and `t`, modulo 2: it is even if `s ≠ t`. -/
theorem natCast_card_Icc_finset {α : Type*} [DecidableEq α] (s t : Finset α) :
    (#(Icc s t) : ZMod 2) = if s = t then 1 else 0 := by
  have h := PosetLaws.Tools.sum_Icc_neg_one_pow_card_sdiff (R := ZMod 2) s t
  simpa only [ZMod.neg_eq_self_mod_two, one_pow, sum_const, nsmul_eq_mul, mul_one] using h

variable {k : ℕ}

/-! ### Values in the star -/

/-- A value that is not the bottom and lies below a color is this color. -/
theorem eq_atom_of_le_atom {x : Mk k} {i : Fin k} (h : x ≤ .atom i) (hx : x ≠ .bot) :
    x = .atom i :=
  ((le_atom_iff x i).1 h).resolve_left hx

/-- A value that is not the top and lies above a color is this color. -/
theorem eq_atom_of_atom_le {x : Mk k} {i : Fin k} (h : .atom i ≤ x) (hx : x ≠ .top) :
    x = .atom i :=
  ((atom_le_iff i x).1 h).resolve_right hx

/-! ### Complements in a face -/

variable {C : Type*} [DecidableEq C]

/-- The complement of `m` in the face between `D` and `E`. -/
def faceCompl (D E m : Finset C) : Finset C := (E \ m) ∪ D

/-- The complement in a face lies in the face. -/
theorem faceCompl_mem_Icc {D E m : Finset C} (hm : m ∈ Icc D E) : faceCompl D E m ∈ Icc D E := by
  rw [mem_Icc] at hm ⊢
  exact ⟨subset_union_right, union_subset sdiff_subset (hm.1.trans hm.2)⟩

/-- The complement of the complement in a face is the set itself. -/
theorem faceCompl_faceCompl {D E m : Finset C} (hm : m ∈ Icc D E) :
    faceCompl D E (faceCompl D E m) = m := by
  rw [mem_Icc] at hm
  ext c
  have h1 := @hm.1 c
  have h2 := @hm.2 c
  simp only [faceCompl, mem_union, mem_sdiff]
  tauto

/-- Complements in a face reverse inclusions. -/
theorem faceCompl_subset_faceCompl (D E : Finset C) {m m' : Finset C} (h : m ⊆ m') :
    faceCompl D E m' ⊆ faceCompl D E m :=
  union_subset_union_left (sdiff_subset_sdiff Subset.rfl h)

/-- Inclusion of complements in a face is the reversed inclusion. -/
theorem faceCompl_subset_faceCompl_iff {D E m m' : Finset C} (hm : m ∈ Icc D E)
    (hm' : m' ∈ Icc D E) : faceCompl D E m' ⊆ faceCompl D E m ↔ m ⊆ m' :=
  ⟨fun h => by
    simpa only [faceCompl_faceCompl hm, faceCompl_faceCompl hm'] using
      faceCompl_subset_faceCompl D E h, faceCompl_subset_faceCompl D E⟩

/-- Two sets of a face meet in its least set if and only if one of them lies in the complement of
the other. -/
theorem inter_eq_iff_subset_faceCompl {D E m y : Finset C} (hm : m ∈ Icc D E)
    (hy : y ∈ Icc D E) : m ∩ y = D ↔ m ⊆ faceCompl D E y := by
  rw [mem_Icc] at hm hy
  simp only [Finset.ext_iff, subset_iff, mem_inter, faceCompl, mem_union, mem_sdiff]
  refine forall_congr' fun c => ?_
  have h1 := @hm.1 c
  have h2 := @hm.2 c
  have h3 := @hy.1 c
  tauto

/-- The pairs of sets with intersection `D` and union `E` are the pairs of complements in the
face. -/
theorem inter_eq_and_union_eq_iff {D E x y : Finset C} :
    x ∩ y = D ∧ x ∪ y = E ↔ x ∈ Icc D E ∧ y = faceCompl D E x := by
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨mem_Icc.2 ⟨inter_subset_left, subset_union_left⟩, ?_⟩
    ext c
    simp only [faceCompl, mem_union, mem_sdiff, mem_inter]
    tauto
  · rintro ⟨hx, rfl⟩
    rw [mem_Icc] at hx
    constructor <;> ext c <;> have h1 := @hx.1 c <;> have h2 := @hx.2 c <;>
      simp only [faceCompl, mem_union, mem_sdiff, mem_inter] <;> tauto

/-! ### The subspace of a face -/

/-- The sets `m` of the face with the value `⊥` whose complement has the value `⊤`. -/
def pairReceivers (f : Finset C → Mk k) (D E : Finset C) : Finset (Finset C) :=
  {m ∈ Icc D E | f m = .bot ∧ f (faceCompl D E m) = .top}

/-- The sets `y` of the face such that the values of `y` and of its complement are two colors in
increasing order. -/
def faceColorPairs (f : Finset C → Mk k) (D E : Finset C) : Finset (Finset C) :=
  {y ∈ Icc D E | AtomLT (f y) (f (faceCompl D E y))}

/-- The row of the set `y` of the face: the number, modulo 2, of the sets `b` with the value `⊥`
between `m` and `y`, for `m` in `pairReceivers`. -/
def pairRow (f : Finset C → Mk k) (D E y m : Finset C) : ZMod 2 :=
  if m ∈ pairReceivers f D E then (#{b ∈ Icc m y | f b = .bot} : ZMod 2) else 0

variable {L : Type*} [AddCommGroup L] [Module (ZMod 2) L]

/-- The product of the row of `y` and a vector of `L`. -/
def pairGen (f : Finset C → Mk k) (D E y : Finset C) : L →ₗ[ZMod 2] Finset C → L :=
  LinearMap.pi fun m => pairRow f D E y m • LinearMap.id

/-- The values of the product of a row and a vector. -/
@[simp] theorem pairGen_apply (f : Finset C → Mk k) (D E y : Finset C) (h : L) (m : Finset C) :
    pairGen f D E y h m = pairRow f D E y m • h := rfl

/-- The subspace `F i` at the color `i`, and `0` at the poles. -/
def colorSpace (F : Fin k → Submodule (ZMod 2) L) : Mk k → Submodule (ZMod 2) L
  | .bot => ⊥
  | .atom i => F i
  | .top => ⊥

/-- The subspace of the face between `D` and `E`: it is spanned by the products of the row of `y`
with the vectors of `F i`, where `f y = i` and the complement of `y` has the value `⊥`. -/
def pairSubspace (F : Fin k → Submodule (ZMod 2) L) (f : Finset C → Mk k) (D E : Finset C) :
    Submodule (ZMod 2) (Finset C → L) :=
  ⨆ y ∈ {y ∈ Icc D E | f (faceCompl D E y) = .bot}, (colorSpace F (f y)).map (pairGen f D E y)

/-- The subspace `pairSubspace` together with the products of the row of `y` with the vectors of
`F i`, where `f y = i` and the complement of `y` has another color. -/
def enlargedPairSubspace (F : Fin k → Submodule (ZMod 2) L) (f : Finset C → Mk k)
    (D E : Finset C) : Submodule (ZMod 2) (Finset C → L) :=
  pairSubspace F f D E ⊔
    ⨆ y ∈ {y ∈ Icc D E | AtomLT (f y) (f (faceCompl D E y)) ∨
      AtomLT (f (faceCompl D E y)) (f y)}, (colorSpace F (f y)).map (pairGen f D E y)

/-- The elements of `enlargedPairSubspace` vanish outside of `pairReceivers`. -/
theorem enlargedPairSubspace_le_supportSubmodule (F : Fin k → Submodule (ZMod 2) L)
    (f : Finset C → Mk k) (D E : Finset C) :
    enlargedPairSubspace F f D E ≤ supportSubmodule (pairReceivers f D E) := by
  have h : ∀ y, (colorSpace F (f y)).map (pairGen f D E y) ≤
      supportSubmodule (pairReceivers f D E) := by
    rintro y _ ⟨h, -, rfl⟩ m hm
    simp [pairRow, show m ∉ pairReceivers f D E from hm]
  exact sup_le (iSup₂_le fun y _ => h y) (iSup₂_le fun y _ => h y)

end PosetLaws.Mk
