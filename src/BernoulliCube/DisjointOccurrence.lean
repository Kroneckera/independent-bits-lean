/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Tactic.FinCases

/-!
# Disjoint occurrence of events

Events on a product `∀ i, α i` occur disjointly at a point when they are forced by disjoint
finite sets of its coordinates. See `GUIDE.md`, section 8.

* `Certifies A K x`: the coordinates of `x` in the finite set `K` alone force the event `A`.
* `boxAll A`: disjoint occurrence of a family of events, with pairwise disjoint certificates. The
  union of the certificates certifies the disjoint occurrence itself (`certifies_boxAll`), so one
  event may be split off from a family (`boxAll_option_subset`). For increasing events this is an
  equality (`boxAll_option_eq_box`); in general the inclusion can be strict.
* `box A B`: disjoint occurrence of two events, usually written `A □ B`; it is contained in
  `A ∩ B` (`box_subset_inter`), symmetric (`box_comm`) and monotone (`box_mono`), and it is the
  case of two events of `boxAll` (`box_eq_boxAll`).
* `boxPow A k`: disjoint occurrence of `k` copies of `A`, decreasing in `k`
  (`boxPow_antitone`).

Disjoint occurrence does not depend on the labels of the events (`boxAll_comp_equiv`) or of the
coordinates (`boxAll_preimage_comp_equiv`), and it passes to preimages under coordinatewise maps
(`preimage_piMap_box_subset`).

For an increasing event on the Boolean cube a certificate needs to show only open coordinates
(`IsUpperSet.certifies_iff`). So increasing events occur disjointly exactly when there are pairwise
disjoint finite sets of open coordinates, each of which is enough for its event
(`IsUpperSet.mem_boxAll_iff`), and disjoint occurrences of increasing events are increasing
(`isUpperSet_boxAll`, `isUpperSet_box`, `isUpperSet_boxPow`).
-/

@[expose] public section

namespace BernoulliCube

variable {κ : Type*} {α : κ → Type*}

/-! ### Certificates -/

/-- The coordinates of `x` in `K` alone force the event `A`: every point that agrees with `x` on
`K` lies in `A`. -/
def Certifies (A : Set (∀ i, α i)) (K : Finset κ) (x : ∀ i, α i) : Prop :=
  ∀ y, (∀ i ∈ K, y i = x i) → y ∈ A

/-- A point with a certificate for `A` lies in `A`. -/
theorem Certifies.mem {A : Set (∀ i, α i)} {K : Finset κ} {x : ∀ i, α i} (h : Certifies A K x) :
    x ∈ A :=
  h x fun _ _ => rfl

/-- A certificate remains one for a larger event and a larger set of coordinates. -/
theorem Certifies.mono {A B : Set (∀ i, α i)} {K L : Finset κ} {x : ∀ i, α i}
    (h : Certifies A K x) (hAB : A ⊆ B) (hKL : K ⊆ L) : Certifies B L x :=
  fun y hy => hAB (h y fun i hi => hy i (hKL hi))

/-! ### Disjoint occurrence -/

/-- Disjoint occurrence of a family of events: pairwise disjoint finite sets of coordinates
certify the events. -/
def boxAll {J : Type*} (A : J → Set (∀ i, α i)) : Set (∀ i, α i) :=
  {x | ∃ K : J → Finset κ, Pairwise (Function.onFun Disjoint K) ∧ ∀ j, Certifies (A j) (K j) x}

/-- Disjoint occurrence of two events. -/
def box (A B : Set (∀ i, α i)) : Set (∀ i, α i) :=
  {x | ∃ K L : Finset κ, Disjoint K L ∧ Certifies A K x ∧ Certifies B L x}

/-- Disjoint occurrence of `k` copies of an event. -/
def boxPow (A : Set (∀ i, α i)) (k : ℕ) : Set (∀ i, α i) :=
  boxAll fun _ : Fin k => A

/-- Membership in the disjoint occurrence of a family. -/
theorem mem_boxAll {J : Type*} {A : J → Set (∀ i, α i)} {x : ∀ i, α i} :
    x ∈ boxAll A ↔ ∃ K : J → Finset κ, Pairwise (Function.onFun Disjoint K) ∧
      ∀ j, Certifies (A j) (K j) x :=
  Iff.rfl

/-- Membership in the disjoint occurrence of two events. -/
theorem mem_box {A B : Set (∀ i, α i)} {x : ∀ i, α i} :
    x ∈ box A B ↔ ∃ K L : Finset κ, Disjoint K L ∧ Certifies A K x ∧ Certifies B L x :=
  Iff.rfl

/-- Events that occur disjointly occur together. -/
theorem box_subset_inter (A B : Set (∀ i, α i)) : box A B ⊆ A ∩ B :=
  fun _ ⟨_, _, _, hA, hB⟩ => ⟨hA.mem, hB.mem⟩

/-- Disjoint occurrence is symmetric. -/
theorem box_comm (A B : Set (∀ i, α i)) : box A B = box B A :=
  Set.ext fun _ => ⟨fun ⟨K, L, h, hA, hB⟩ => ⟨L, K, h.symm, hB, hA⟩,
    fun ⟨K, L, h, hB, hA⟩ => ⟨L, K, h.symm, hA, hB⟩⟩

/-- Disjoint occurrence is monotone in both events. -/
theorem box_mono {A A' B B' : Set (∀ i, α i)} (hA : A ⊆ A') (hB : B ⊆ B') :
    box A B ⊆ box A' B' :=
  fun _ ⟨K, L, h, hK, hL⟩ => ⟨K, L, h, hK.mono hA subset_rfl, hL.mono hB subset_rfl⟩

/-- Disjoint occurrence of two events as disjoint occurrence of a family. -/
theorem box_eq_boxAll (A B : Set (∀ i, α i)) : box A B = boxAll ![A, B] := by
  ext x
  constructor
  · rintro ⟨K, L, h, hA, hB⟩
    refine ⟨![K, L], fun i j hij => ?_, Fin.forall_fin_two.2 ⟨hA, hB⟩⟩
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h, h.symm, absurd rfl hij]
  · rintro ⟨K, hK, h⟩
    exact ⟨K 0, K 1, hK (by decide), h 0, h 1⟩

/-- An empty family of events always occurs disjointly. -/
@[simp]
theorem boxAll_of_isEmpty {J : Type*} [IsEmpty J] (A : J → Set (∀ i, α i)) :
    boxAll A = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩

/-- No copies of an event always occur disjointly. -/
@[simp]
theorem boxPow_zero (A : Set (∀ i, α i)) : boxPow A 0 = Set.univ :=
  boxAll_of_isEmpty _

/-- Any number of copies of the sure event occur disjointly. -/
@[simp]
theorem boxPow_univ (k : ℕ) : boxPow (Set.univ : Set (∀ i, α i)) k = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨fun _ => ∅, fun _ _ _ => Finset.disjoint_empty_left _,
    fun _ _ _ => Set.mem_univ _⟩

/-- On finitely many coordinates, one copy of an event occurs disjointly when the event
occurs. -/
@[simp]
theorem boxPow_one [Finite κ] (A : Set (∀ i, α i)) : boxPow A 1 = A := by
  cases nonempty_fintype κ
  refine Set.Subset.antisymm (fun _ ⟨_, _, h⟩ => (h 0).mem) fun x hx => ?_
  refine ⟨fun _ => Finset.univ, fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ y hy => ?_⟩
  rwa [funext fun i => hy i (Finset.mem_univ i)]

/-- Fewer copies of an event occur disjointly more easily. -/
theorem boxPow_antitone (A : Set (∀ i, α i)) : Antitone (boxPow A) :=
  fun _ _ h _ ⟨K, hK, hA⟩ => ⟨fun j => K (Fin.castLE h j),
    fun _ _ hij => hK fun e => hij (Fin.castLE_injective h e), fun j => hA (Fin.castLE h j)⟩

/-! ### Families of events -/

/-- The union of pairwise disjoint certificates of the members of a finite family certifies their
disjoint occurrence. -/
theorem certifies_boxAll [DecidableEq κ] {J : Type*} [Fintype J] {A : J → Set (∀ i, α i)}
    {K : J → Finset κ} {x : ∀ i, α i} (hK : Pairwise (Function.onFun Disjoint K))
    (h : ∀ j, Certifies (A j) (K j) x) : Certifies (boxAll A) (Finset.univ.biUnion K) x :=
  fun _ hy => ⟨K, hK, fun j z hz => h j z fun i hi =>
    (hz i hi).trans (hy i (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hi⟩))⟩

/-- Disjoint occurrence does not depend on the labels of the events. -/
theorem boxAll_comp_equiv {J J' : Type*} (e : J' ≃ J) (A : J → Set (∀ i, α i)) :
    boxAll (A ∘ e) = boxAll A := by
  ext x
  constructor
  · rintro ⟨K, hK, h⟩
    exact ⟨K ∘ e.symm, hK.comp_of_injective e.symm.injective,
      fun j => by simpa using h (e.symm j)⟩
  · rintro ⟨K, hK, h⟩
    exact ⟨K ∘ e, hK.comp_of_injective e.injective, fun j => h (e j)⟩

/-- If the events of a family occur disjointly, then one of them and the disjoint occurrence of the
others occur disjointly. -/
theorem boxAll_option_subset {J : Type*} [Finite J] (A : Option J → Set (∀ i, α i)) :
    boxAll A ⊆ box (boxAll fun j => A (some j)) (A none) := by
  classical
  cases nonempty_fintype J
  rintro x ⟨K, hK, h⟩
  refine ⟨Finset.univ.biUnion fun j => K (some j), K none, ?_,
    certifies_boxAll (hK.comp_of_injective (Option.some_injective J)) fun j => h _, h none⟩
  exact (Finset.disjoint_biUnion_left _ _ _).2 fun j _ => hK (Option.some_ne_none j)

/-! ### Maps of the coordinates -/

/-- A certificate at the image of `u` under a coordinatewise map is a certificate of the preimage at
`u`. -/
theorem Certifies.preimage_piMap {β : κ → Type*} {A : Set (∀ i, α i)} {K : Finset κ}
    {f : ∀ i, β i → α i} {u : ∀ i, β i} (h : Certifies A K (Pi.map f u)) :
    Certifies (Pi.map f ⁻¹' A) K u :=
  fun _ hv => h _ fun i hi => congrArg (f i) (hv i hi)

/-- The preimages of two events under a coordinatewise map occur disjointly wherever the events
do. -/
theorem preimage_piMap_box_subset {β : κ → Type*} (f : ∀ i, β i → α i) (A B : Set (∀ i, α i)) :
    Pi.map f ⁻¹' box A B ⊆ box (Pi.map f ⁻¹' A) (Pi.map f ⁻¹' B) :=
  fun _ ⟨K, L, hKL, hA, hB⟩ => ⟨K, L, hKL, hA.preimage_piMap, hB.preimage_piMap⟩

/-- Disjoint occurrence does not depend on the labels of the coordinates. -/
theorem boxAll_preimage_comp_equiv {κ' β J : Type*} (e : κ' ≃ κ) (A : J → Set (κ' → β)) :
    (boxAll fun j => {x : κ → β | x ∘ e ∈ A j}) = {x | x ∘ e ∈ boxAll A} := by
  ext x
  constructor
  · rintro ⟨K, hK, h⟩
    refine ⟨fun j => (K j).map e.symm.toEmbedding,
      fun a b hab => (Finset.disjoint_map _).2 (hK hab), fun j z hz => ?_⟩
    have := h j (z ∘ e.symm) fun i hi => by
      simpa using hz (e.symm i) (Finset.mem_map_of_mem _ hi)
    simpa [Function.comp_assoc] using this
  · rintro ⟨K, hK, h⟩
    exact ⟨fun j => (K j).map e.toEmbedding, fun a b hab => (Finset.disjoint_map _).2 (hK hab),
      fun j z hz => h j _ fun i hi => hz (e i) (Finset.mem_map_of_mem _ hi)⟩

/-! ### Increasing events -/

/-- For an increasing event a certificate needs to show only open coordinates: `K` certifies `A`
at `x` when `x`, with all coordinates outside `K` closed, lies in `A`. -/
theorem _root_.IsUpperSet.certifies_iff [DecidableEq κ] {A : Set (κ → Bool)} (hA : IsUpperSet A)
    (K : Finset κ) (x : κ → Bool) :
    Certifies A K x ↔ (fun i => decide (i ∈ K) && x i) ∈ A := by
  refine ⟨fun h => h _ fun i hi => by simp [hi], fun h y hy => hA (fun i => ?_) h⟩
  by_cases hi : i ∈ K
  · simp [hi, hy i hi]
  · simp [hi]

/-- Increasing events occur disjointly exactly when there are pairwise disjoint finite sets of open
coordinates, each of which is enough for its event. -/
theorem _root_.IsUpperSet.mem_boxAll_iff [DecidableEq κ] {J : Type*} {A : J → Set (κ → Bool)}
    (hA : ∀ j, IsUpperSet (A j)) {x : κ → Bool} :
    x ∈ boxAll A ↔ ∃ K : J → Finset κ, Pairwise (Function.onFun Disjoint K) ∧
      ∀ j, (∀ i ∈ K j, x i = true) ∧ (fun i => decide (i ∈ K j)) ∈ A j := by
  rw [mem_boxAll]
  constructor
  · rintro ⟨K, hK, h⟩
    refine ⟨fun j => {i ∈ K j | x i = true}, fun i j hij => Finset.disjoint_filter_filter (hK hij),
      fun j => ⟨fun i hi => (Finset.mem_filter.1 hi).2, ?_⟩⟩
    convert ((hA j).certifies_iff _ _).1 (h j) using 2 with i
    simp [Bool.decide_and]
  · rintro ⟨K, hK, h⟩
    refine ⟨K, hK, fun j => ((hA j).certifies_iff _ _).2 ?_⟩
    convert (h j).2 using 2 with i
    simpa using (h j).1 i

/-- Disjoint occurrence of a family of increasing events is increasing. -/
theorem isUpperSet_boxAll {J : Type*} {A : J → Set (κ → Bool)} (hA : ∀ j, IsUpperSet (A j)) :
    IsUpperSet (boxAll A) := by
  classical
  intro x y hxy hx
  rw [IsUpperSet.mem_boxAll_iff hA] at hx ⊢
  obtain ⟨K, hK, h⟩ := hx
  exact ⟨K, hK, fun j => ⟨fun i hi => Bool.le_iff_imp.1 (hxy i) ((h j).1 i hi), (h j).2⟩⟩

/-- Disjoint occurrence of two increasing events is increasing. -/
theorem isUpperSet_box {A B : Set (κ → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    IsUpperSet (box A B) := by
  rw [box_eq_boxAll]
  exact isUpperSet_boxAll (Fin.forall_fin_two.2 ⟨hA, hB⟩)

/-- Disjoint occurrence of `k` copies of an increasing event is increasing. -/
theorem isUpperSet_boxPow {A : Set (κ → Bool)} (hA : IsUpperSet A) (k : ℕ) :
    IsUpperSet (boxPow A k) :=
  isUpperSet_boxAll fun _ => hA

/-- **Splitting off one event.** For increasing events, the disjoint occurrence of a finite family
is the disjoint occurrence of one of its events and the disjoint occurrence of the others. -/
theorem boxAll_option_eq_box {J : Type*} [Finite J] {A : Option J → Set (κ → Bool)}
    (hA : ∀ j, IsUpperSet (A j)) :
    boxAll A = box (boxAll fun j => A (some j)) (A none) := by
  classical
  refine (boxAll_option_subset A).antisymm fun x hx => ?_
  rw [box_eq_boxAll, IsUpperSet.mem_boxAll_iff
    (Fin.forall_fin_two.2 ⟨isUpperSet_boxAll fun j => hA _, hA none⟩)] at hx
  obtain ⟨K, hK, h⟩ := hx
  have h01 : Disjoint (K 0) (K 1) := hK Fin.zero_ne_one
  -- the ones in `K 0` contain disjoint certificates for the events `A (some j)`
  obtain ⟨L, hL, hL'⟩ := (IsUpperSet.mem_boxAll_iff fun j => hA (some j)).1 (h 0).2
  have hsub : ∀ j, L j ⊆ K 0 := fun j i hi => by simpa using (hL' j).1 i hi
  rw [IsUpperSet.mem_boxAll_iff hA]
  refine ⟨fun j => j.elim (K 1) L, ?_, ?_⟩
  · rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · exact (h01.mono_left (hsub j)).symm
    · exact h01.mono_left (hsub i)
    · exact hL fun e => hij (congrArg some e)
  · rintro (_ | j)
    · exact h 1
    · exact ⟨fun i hi => (h 0).1 i (hsub j hi), (hL' j).2⟩

end BernoulliCube
