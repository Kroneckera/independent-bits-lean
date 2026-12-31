/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Ring
public import Percolation.Tools.Order.SetoidLattice

/-!
# Partitions with prescribed classes of terminals

Mathlib-only tool. Outline: `GUIDE.md` §3.8.

Let `t : T → Z` mark some points of a finite set `Z`, the terminals, and let `τ` be a partition of
`T` with `k` classes. For a partition `π` of `Z` let `ℓ = π.freeCount t` be the number of its
classes without a terminal. We give `N` colours to the classes of `π`, different colours to
different classes. If the colours of the `k` classes with terminals are prescribed, then there are
`(N - k) (N - k - 1) ⋯ (N - k - ℓ + 1)` ways. For `N = 1` this is the number
`colourWeight k ℓ = ∏ i < ℓ, (1 - k - i)`: for `k = 3` it is `(-1) ^ ℓ (ℓ + 1)!`, and for `k = 2` it
is `(-1) ^ ℓ ℓ!`.

* `sum_colourWeight_freeCount`: over all `π` that induce the partition `τ` on the terminals, the
  numbers `colourWeight k (π.freeCount t)` have the sum `1`.
* `sum_colourWeight_freeCount_of_le`: the same is true for the sum over the `π` that are coarser
  than a given partition `σ`, if `σ` joins no terminals of different classes of `τ`.

The proof removes the points that are not terminals one after the other. If a partition of the other
points has `k + ℓ` classes, then the removed point can join one of them or be a class by itself, and
`(k + ℓ) w(ℓ) + w(ℓ + 1) = w(ℓ)` for the weights `w = colourWeight k`.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Setoid

variable {T Z Z' Y : Type*}

/-! ### The number of classes without a terminal -/

/-- The number of classes of a partition of `Z` that contain no terminal `t s`. -/
noncomputable def freeCount (t : T → Z) (π : Setoid Z) : ℕ :=
  (Set.range fun s => (Quotient.mk π (t s)))ᶜ.ncard

/-- The number of classes without a terminal of the partition into the fibres of a function. -/
theorem freeCount_ker (t : T → Z) (f : Z → Y) :
    (ker f).freeCount t = (Set.range f \ Set.range (f ∘ t)).ncard := by
  rw [freeCount, ← Set.ncard_image_of_injective _ (kerLift_injective f),
    Set.image_compl_eq_range_sdiff_image (kerLift_injective f), range_kerLift_eq_range,
    ← Set.range_comp]
  rfl

/-- The number of classes without a terminal does not change under a surjection. -/
theorem freeCount_comap (s : T → Z') {f : Z' → Z} (hf : f.Surjective) (π : Setoid Z) :
    (π.comap f).freeCount s = π.freeCount (f ∘ s) := by
  rw [comap_eq, freeCount_ker, freeCount, Set.compl_eq_univ_sdiff, Set.range_eq_univ.2]
  · rfl
  · exact Quotient.mk''_surjective.comp hf

/-- The classes of `π` are the classes with a terminal, one for every class of the partition of the
terminals, and the free classes. -/
theorem card_quotient_eq_add_freeCount [Finite Z] (t : T → Z) (π : Setoid Z) :
    Nat.card (Quotient π) = Nat.card (Quotient (π.comap t)) + π.freeCount t := by
  rw [Nat.card_congr (comapQuotientEquiv t π), Nat.card_coe_set_eq]
  exact (Set.ncard_add_ncard_compl (Set.range (Quotient.mk'' ∘ t))).symm

/-! ### Insertion of a point into a partition -/

/-- The partition of `Option Z` that extends a partition `π` of `Z`: the new point `none` is a class
by itself, or it joins the class `q`. -/
def insertPoint (π : Setoid Z) : Option (Quotient π) → Setoid (Option Z)
  | none => ker (Option.map (Quotient.mk π))
  | some q => ker fun x : Option Z => x.elim q (Quotient.mk π)

/-- Old points are related as before. -/
theorem insertPoint_some_some (π : Setoid Z) (q : Option (Quotient π)) (x y : Z) :
    π.insertPoint q (some x) (some y) ↔ π x y := by
  cases q
  · exact Option.some_inj.trans Quotient.eq
  · exact Quotient.eq

/-- The new point is related to the old points of its class. -/
theorem insertPoint_none_some (π : Setoid Z) (q : Option (Quotient π)) (x : Z) :
    π.insertPoint q none (some x) ↔ q = some (Quotient.mk π x) := by
  cases q
  · exact iff_of_false (Option.some_ne_none _).symm (Option.some_ne_none _).symm
  · exact Option.some_inj.symm

/-- The extended partition induces the given one on the old points. -/
theorem comap_some_insertPoint (π : Setoid Z) (q : Option (Quotient π)) :
    (π.insertPoint q).comap some = π :=
  Setoid.ext fun x y => π.insertPoint_some_some q x y

/-- Every partition of `Option Z` arises in exactly one way from a partition of `Z` and a place for
the new point. -/
theorem insertPoint_bijective :
    Function.Bijective fun p : Σ π : Setoid Z, Option (Quotient π) => p.1.insertPoint p.2 := by
  constructor
  · rintro ⟨π, q⟩ ⟨π', q'⟩ h
    obtain rfl : π = π' := by
      rw [← π.comap_some_insertPoint q, ← π'.comap_some_insertPoint q']
      exact congrArg (comap some) h
    congr 1
    have hrel (z : Z) : q = some (Quotient.mk π z) ↔ q' = some (Quotient.mk π z) := by
      rw [← insertPoint_none_some, ← insertPoint_none_some]
      exact iff_of_eq (congrArg (fun ρ : Setoid (Option Z) => ρ none (some z)) h)
    rcases q with _ | q
    · rcases q' with _ | q'
      · rfl
      · obtain ⟨z, rfl⟩ := Quotient.exists_rep q'
        exact (hrel z).2 rfl
    · obtain ⟨z, rfl⟩ := Quotient.exists_rep q
      exact ((hrel z).1 rfl).symm
  · intro ρ
    -- the class of the new point
    obtain ⟨q, hq⟩ : ∃ q : Option (Quotient (ρ.comap some)),
        ∀ x, q = some (Quotient.mk _ x) ↔ ρ none (some x) := by
      by_cases h : ∃ z, ρ none (some z)
      · obtain ⟨z, hz⟩ := h
        refine ⟨some (Quotient.mk _ z), fun x => Option.some_inj.trans (Quotient.eq.trans ?_)⟩
        exact ⟨fun h => ρ.trans hz h, fun h => ρ.trans (ρ.symm hz) h⟩
      · exact ⟨none, fun x => iff_of_false (Option.some_ne_none _).symm fun hx => h ⟨x, hx⟩⟩
    refine ⟨⟨ρ.comap some, q⟩, Setoid.ext fun x y => ?_⟩
    rcases x with _ | x <;> rcases y with _ | y
    · exact iff_of_true (Setoid.refl' _ _) (ρ.refl _)
    · exact (insertPoint_none_some _ q y).trans (hq y)
    · exact (Setoid.comm' _).trans (((insertPoint_none_some _ q x).trans (hq x)).trans
        (Setoid.comm' _))
    · exact insertPoint_some_some _ q x y

/-- The number of free classes of the extended partition. -/
theorem freeCount_insertPoint [Finite Z] (t : T → Z) (π : Setoid Z) (q : Option (Quotient π)) :
    (π.insertPoint q).freeCount (some ∘ t) = π.freeCount t + if q = none then 1 else 0 := by
  rcases q with _ | q
  · have h1 : Set.range (Option.map (Quotient.mk π)) = Set.univ :=
      Set.range_eq_univ.2 fun x => by
        rcases x with _ | q
        · exact ⟨none, rfl⟩
        · obtain ⟨z, rfl⟩ := Quotient.exists_rep q
          exact ⟨some z, rfl⟩
    have h2 : Set.univ \ Set.range (Option.map (Quotient.mk π) ∘ some ∘ t) =
        insert none (some '' (Set.range fun s => Quotient.mk π (t s))ᶜ) := by
      ext x
      cases x <;> simp
    rw [insertPoint, freeCount_ker, h1, h2, Set.ncard_insert_of_notMem (by simp),
      Set.ncard_image_of_injective _ (Option.some_injective _)]
    rfl
  · have h1 : Set.range (fun x : Option Z => x.elim q (Quotient.mk π)) = Set.univ :=
      Set.range_eq_univ.2 fun y => (Quotient.exists_rep y).imp' some fun _ h => h
    rw [insertPoint, freeCount_ker, h1, ← Set.compl_eq_univ_sdiff]
    rfl

/-! ### The weights -/

/-- The number of ways to give `ℓ` new classes different colours from `N` colours of which `k` are
used, at `N = 1`: the product of the numbers `1 - k - i` for `i < ℓ`. -/
def colourWeight (k ℓ : ℕ) : ℤ :=
  ∏ i ∈ range ℓ, (1 - k - i : ℤ)

/-- No new class. -/
@[simp]
theorem colourWeight_zero (k : ℕ) : colourWeight k 0 = 1 :=
  rfl

/-- One more class. -/
theorem colourWeight_succ (k ℓ : ℕ) :
    colourWeight k (ℓ + 1) = colourWeight k ℓ * (1 - k - ℓ) :=
  prod_range_succ _ _

/-- With two prescribed colours the weight is `(-1) ^ ℓ * ℓ!`. -/
theorem colourWeight_two (ℓ : ℕ) : colourWeight 2 ℓ = (-1) ^ ℓ * ℓ.factorial := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [colourWeight_succ, ih, Nat.factorial_succ]
    push_cast
    ring

/-- With three prescribed colours the weight is `(-1) ^ ℓ * (ℓ + 1)!`. -/
theorem colourWeight_three (ℓ : ℕ) : colourWeight 3 ℓ = (-1) ^ ℓ * (ℓ + 1).factorial := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [colourWeight_succ, ih, Nat.factorial_succ (ℓ + 1)]
    push_cast
    ring

/-- **The weights of the partitions with prescribed classes of terminals.** Let `t` mark some points
of a finite set `Z`, and let `τ` be a partition of the terminals with `k` classes such that equal
points belong to the same class. Then the weights `colourWeight k ℓ`, where `ℓ` is the number of
classes without a terminal, have the sum `1` over all partitions of `Z` that induce `τ`. -/
theorem sum_colourWeight_freeCount [Finite Z] (t : T → Z) {τ : Setoid T} (h : ker t ≤ τ) :
    ∑ π : Setoid Z with π.comap t = τ,
      colourWeight (Nat.card (Quotient τ)) (π.freeCount t) = 1 := by
  classical
  induction hn : (Set.range t)ᶜ.ncard generalizing Z with
  | zero =>
    -- all points are terminals, and `τ` determines the partition
    have ht : t.Surjective := by
      rw [← Set.range_eq_univ, ← Set.compl_empty_iff]
      exact (Set.ncard_eq_zero (Set.toFinite _)).1 hn
    let g := Function.surjInv ht
    have hg (z : Z) : t (g z) = z := Function.surjInv_eq ht z
    have hgt (s : T) : τ (g (t s)) s := h (hg (t s))
    have h1 : (τ.comap g).comap t = τ := Setoid.ext fun s s' =>
      ⟨fun h => τ.trans (τ.symm (hgt s)) (τ.trans h (hgt s')),
        fun h => τ.trans (hgt s) (τ.trans h (τ.symm (hgt s')))⟩
    rw [sum_eq_single_of_mem (τ.comap g) (mem_filter.2 ⟨mem_univ _, h1⟩) fun π hπ hne => ?_]
    · rw [freeCount, Set.compl_empty_iff.2, Set.ncard_empty, colourWeight_zero]
      exact Set.range_eq_univ.2 (Quotient.mk_surjective.comp ht)
    · refine absurd (Setoid.ext fun x y => ?_) hne
      rw [← (mem_filter.1 hπ).2]
      change π x y ↔ π (t (g x)) (t (g y))
      rw [hg, hg]
  | succ n ih =>
    -- remove a point `z` that is not a terminal
    obtain ⟨z, hz⟩ : (Set.range t)ᶜ.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    let t' : T → {x // x ≠ z} := fun s => ⟨t s, fun h => hz ⟨s, h⟩⟩
    let e : Option {x // x ≠ z} ≃ Z := Equiv.optionSubtypeNe z
    have he : e ∘ some ∘ t' = t := rfl
    have hn' : (Set.range t')ᶜ.ncard = n := by
      have hins : (Set.range t)ᶜ = insert z (Subtype.val '' (Set.range t')ᶜ) := by
        ext x
        by_cases hx : x = z
        · subst hx
          simpa using hz
        · simp [hx, t', Subtype.ext_iff]
      rw [hins, Set.ncard_insert_of_notMem (by simp),
        Set.ncard_image_of_injective _ Subtype.val_injective] at hn
      exact Nat.succ_injective hn
    have hih := ih t' (fun s s' hs => h (congrArg Subtype.val hs)) hn'
    rw [← hih, sum_filter, sum_filter]
    have hbij : Function.Bijective fun π : Setoid Z => π.comap e := by
      refine ⟨fun π π' h => Setoid.ext fun x y => ?_, fun ρ => ⟨ρ.comap e.symm, ?_⟩⟩
      · obtain ⟨x, rfl⟩ := e.surjective x
        obtain ⟨y, rfl⟩ := e.surjective y
        exact iff_of_eq (congrArg (fun ρ : Setoid (Option {x // x ≠ z}) => ρ x y) h)
      · refine Setoid.ext fun x y => ?_
        change ρ (e.symm (e x)) (e.symm (e y)) ↔ ρ x y
        rw [e.symm_apply_apply, e.symm_apply_apply]
    rw [Fintype.sum_bijective _ hbij _ (fun ρ : Setoid (Option {x // x ≠ z}) =>
      if ρ.comap (some ∘ t') = τ then
        colourWeight (Nat.card (Quotient τ)) (ρ.freeCount (some ∘ t')) else 0) fun π => by
          rw [freeCount_comap _ e.surjective, he]
          rfl]
    have := fun π : Setoid {x // x ≠ z} => Fintype.ofFinite (Quotient π)
    rw [← insertPoint_bijective.sum_comp, Fintype.sum_sigma]
    refine sum_congr rfl fun π _ => ?_
    have hc (q : Option (Quotient π)) : (π.insertPoint q).comap (some ∘ t') = π.comap t' :=
      congrArg (comap t') (π.comap_some_insertPoint q)
    simp only [hc, freeCount_insertPoint]
    split_ifs with hπ
    · rw [Fintype.sum_option, sum_congr rfl fun q _ => by rw [ite_eq_right (Option.some_ne_none q)],
        sum_const, card_univ, ← Nat.card_eq_fintype_card, card_quotient_eq_add_freeCount t' π, hπ,
        ite_eq_left rfl, add_zero, colourWeight_succ, nsmul_eq_mul]
      push_cast
      ring
    · exact sum_const_zero

open Classical in
/-- **The weights of the coarser partitions.** Let `σ` be a partition of `Z` that joins no terminals
of different classes of `τ`. Then the weights have the sum `1` over all partitions of `Z` that are
coarser than `σ` and induce `τ` on the terminals. -/
theorem sum_colourWeight_freeCount_of_le [Finite Z] (t : T → Z) {τ : Setoid T} {σ : Setoid Z}
    (h : σ.comap t ≤ τ) :
    ∑ π : Setoid Z with σ ≤ π ∧ π.comap t = τ,
      colourWeight (Nat.card (Quotient τ)) (π.freeCount t) = 1 := by
  have hk := sum_colourWeight_freeCount (Quotient.mk σ ∘ t) (τ := τ) fun s s' hs =>
    h (show σ (t s) (t s') from Quotient.exact (ker_def.1 hs))
  refine Eq.trans (Eq.symm ?_) hk
  -- the partitions that are coarser than `σ` are the partitions of the classes of `σ`
  refine sum_nbij (fun ρ => ρ.comap (Quotient.mk σ)) (fun ρ hρ => ?_) (fun ρ _ ρ' _ hρ => ?_)
    (fun π hπ => ?_) fun ρ _ => ?_
  · refine mem_filter.2 ⟨mem_univ _, fun x y hxy => ?_, (mem_filter.1 hρ).2⟩
    exact (congrArg (ρ (Quotient.mk σ x)) (Quotient.sound hxy)).mp (ρ.refl _)
  · refine Setoid.ext fun x y => ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep x
    obtain ⟨y, rfl⟩ := Quotient.exists_rep y
    exact iff_of_eq (congrArg (fun ρ : Setoid Z => ρ x y) hρ)
  · obtain ⟨hσ, hπ⟩ := (mem_filter.1 hπ).2
    have hcomap : (ker (Quotient.lift (Quotient.mk π) fun _ _ hxy =>
        Quotient.sound (hσ hxy) : Quotient σ → Quotient π)).comap (Quotient.mk σ) = π :=
      Setoid.ext fun x y => Quotient.eq
    exact ⟨_, mem_filter.2 ⟨mem_univ _, (congrArg (comap t) hcomap).trans hπ⟩, hcomap⟩
  · rw [freeCount_comap _ Quotient.mk_surjective]

end Setoid
