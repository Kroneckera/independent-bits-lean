/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Passes

/-!
# Passes acting on functions of triples

The matrices modulo 2 of `Mk/Passes`, indexed by the triples of subsets of a finite set, act from
the right on the functions of a triple with values in a vector space `L` over `ZMod 2`:
`act M c t = ∑ s, M s t • c s`.

Statements in words:
* the value `act M c t` lies in a subspace as soon as `c s` does for all `s` with `M s t ≠ 0` and
  `c s ≠ 0` (`act_mem`), and conversely a pass into the first set can be undone by induction on the
  first set (`mem_of_act_pass_zero_mem`);
* to exchange two sets and to take complements is again a move that acts on every bit
  (`act_flipYZMatrix`, `act_flipXZMatrix`). The *dual* of a function is obtained by a pass from the
  second set to the third one and the move `(X, Y, Z) ↦ (Xᶜ, Zᶜ, Yᶜ)` (`dualMatrix`), and arrows of
  the dual function are given by arrows of the function
  (`arrowMatrix_mul_dualArrowMatrix_mul_flipXZMatrix`);
* which sets contain one another along a pass (`subset_of_pass_one_zero_ne_zero` and the following
  statements).

See `GUIDE.md` §§3.5–3.8.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset Matrix

variable {C : Type*}

/-- Triples of subsets of `C`. -/
abbrev Triple (C : Type*) := Finset C × Finset C × Finset C

/-! ### The action of a matrix on functions of a triple -/

section Projection

variable {L : Type*} [AddCommGroup L] [Module (ZMod 2) L]

/-- The projection to the functions that vanish outside of the triples with the property `P`. -/
def projOn (P : Triple C → Prop) [DecidablePred P] : (Triple C → L) →ₗ[ZMod 2] Triple C → L :=
  LinearMap.pi fun s => if P s then LinearMap.proj s else 0

/-- The values of the projection. -/
@[simp] theorem projOn_apply (P : Triple C → Prop) [DecidablePred P] (c : Triple C → L)
    (s : Triple C) : projOn P c s = if P s then c s else 0 := by
  by_cases h : P s <;> simp [projOn, h]

end Projection

section Act

variable [Fintype C] {L : Type*} [AddCommGroup L] [Module (ZMod 2) L]

/-- The action of a matrix from the right on the functions of a triple with values in `L`. -/
def act (M : TripleMatrix C) : (Triple C → L) →ₗ[ZMod 2] Triple C → L :=
  LinearMap.pi fun t => ∑ s, M s t • LinearMap.proj s

/-- The values of the action of a matrix. -/
theorem act_apply (M : TripleMatrix C) (c : Triple C → L) (t : Triple C) :
    act M c t = ∑ s, M s t • c s := by
  simp [act]

/-- The identity matrix acts as the identity. -/
@[simp] theorem act_one [DecidableEq C] (c : Triple C → L) : act (1 : TripleMatrix C) c = c := by
  ext t
  simp [act_apply, Matrix.one_apply]

/-- A product of matrices acts by its factors one after the other, the left one first. -/
theorem act_mul (M N : TripleMatrix C) (c : Triple C → L) : act (M * N) c = act N (act M c) := by
  ext t
  simp only [act_apply, Matrix.mul_apply, sum_smul, smul_sum, mul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun u _ => smul_comm _ _ _

/-- The value of `act M c` at `t` lies in a subspace that contains the values of `c` at all `s` with
`M s t ≠ 0`. -/
theorem act_mem {M : TripleMatrix C} {c : Triple C → L} {t : Triple C} {W : Submodule (ZMod 2) L}
    (h : ∀ s, M s t ≠ 0 → c s ≠ 0 → c s ∈ W) : act M c t ∈ W := by
  rw [act_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  by_cases hs : M s t = 0
  · simp [hs]
  by_cases hc : c s = 0
  · simp [hc]
  exact Submodule.smul_mem _ _ (h s hs hc)

/-- A nonzero value of `act M c` comes from a nonzero value of `c`. -/
theorem exists_of_act_ne_zero {M : TripleMatrix C} {c : Triple C → L} {t : Triple C}
    (h : act M c t ≠ 0) : ∃ s, M s t ≠ 0 ∧ c s ≠ 0 := by
  by_contra! hs
  exact h ((Submodule.mem_bot _).1 (act_mem fun s h1 h2 => (h2 (hs s h1)).elim))

/-- The action of a move whose table is a bijection of the memberships. -/
theorem act_bitwise_of_involutive [DecidableEq C] {g : Bool × Bool × Bool → Bool × Bool × Bool}
    {e : Triple C → Triple C} (he : Function.Involutive e)
    (hg : ∀ s c, memberships (e s) c = g (memberships s c)) (c : Triple C → L) (t : Triple C) :
    act (bitwise (.of fun x y => if y = g x then 1 else 0)) c t = c (e t) := by
  have h : ∀ s, (bitwise (.of fun x y => if y = g x then 1 else 0) : TripleMatrix C) s t =
      if s = e t then 1 else 0 := fun s => by
    refine (bitwise_apply_of_eq_ite (r := fun x y => y = g x) (fun _ _ => rfl) s t).trans
      (if_congr ?_ rfl rfl)
    simp only [← hg]
    exact ⟨fun h => by rw [tripleEquiv.injective (funext h), he], fun h c => by rw [h, he]⟩
  simp [act_apply, h]

end Act

variable [DecidableEq C] [Fintype C]

/-! ### Exchanges with complements, and the dual -/

/-- The one-bit table of the move `(X, Y, Z) ↦ (Xᶜ, Zᶜ, Yᶜ)`. -/
def flipYZSite : Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) (ZMod 2) :=
  .of fun x y => if y = (!x.1, !x.2.2, !x.2.1) then 1 else 0

/-- The one-bit table of the move `(X, Y, Z) ↦ (Zᶜ, Yᶜ, Xᶜ)`. -/
def flipXZSite : Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) (ZMod 2) :=
  .of fun x y => if y = (!x.2.2, !x.2.1, !x.1) then 1 else 0

/-- The matrix of the move `(X, Y, Z) ↦ (Xᶜ, Zᶜ, Yᶜ)`. -/
def flipYZMatrix : TripleMatrix C := bitwise flipYZSite

/-- The matrix of the move `(X, Y, Z) ↦ (Zᶜ, Yᶜ, Xᶜ)`. -/
def flipXZMatrix : TripleMatrix C := bitwise flipXZSite

/-- The matrix of the dual: a pass from the second set to the third one, and then the move
`(X, Y, Z) ↦ (Xᶜ, Zᶜ, Yᶜ)`. -/
def dualMatrix : TripleMatrix C := pass 1 2 * flipYZMatrix

/-- A pass from the second set to the first one, and then one from the third set to the second
one. -/
def dualArrowMatrix : TripleMatrix C := pass 1 0 * pass 2 1

section Flip

variable {L : Type*} [AddCommGroup L] [Module (ZMod 2) L]

/-- The action of the move `(X, Y, Z) ↦ (Xᶜ, Zᶜ, Yᶜ)`. -/
theorem act_flipYZMatrix (c : Triple C → L) (t : Triple C) :
    act flipYZMatrix c t = c (t.1ᶜ, t.2.2ᶜ, t.2.1ᶜ) :=
  act_bitwise_of_involutive (e := fun t => (t.1ᶜ, t.2.2ᶜ, t.2.1ᶜ)) (fun t => by simp)
    (fun s c => by simp [memberships]) c t

/-- The action of the move `(X, Y, Z) ↦ (Zᶜ, Yᶜ, Xᶜ)`. -/
theorem act_flipXZMatrix (c : Triple C → L) (t : Triple C) :
    act flipXZMatrix c t = c (t.2.2ᶜ, t.2.1ᶜ, t.1ᶜ) :=
  act_bitwise_of_involutive (e := fun t => (t.2.2ᶜ, t.2.1ᶜ, t.1ᶜ)) (fun t => by simp)
    (fun s c => by simp [memberships]) c t

/-- The dual of a function in terms of a pass from the second set to the third one. -/
theorem act_dualMatrix (c : Triple C → L) (t : Triple C) :
    act dualMatrix c t = act (pass 1 2) c (t.1ᶜ, t.2.2ᶜ, t.2.1ᶜ) := by
  rw [dualMatrix, act_mul, act_flipYZMatrix]

end Flip

/-- **Arrows and the dual**: an arrow of the dual is a move that starts with an arrow. -/
theorem arrowMatrix_mul_dualArrowMatrix_mul_flipXZMatrix :
    arrowMatrix (C := C) * dualArrowMatrix * flipXZMatrix = dualMatrix * arrowMatrix := by
  have key : passSite 0 1 * passSite 1 2 * (passSite 1 0 * passSite 2 1) * flipXZSite =
      passSite 1 2 * flipYZSite * (passSite 0 1 * passSite 1 2) := by
    decide +kernel
  simp only [arrowMatrix, dualArrowMatrix, flipXZMatrix, dualMatrix, flipYZMatrix, pass,
    ← bitwise_mul, key]

/-- Two passes into the third set, and then an arrow, are a pass from the first set to the second
one. -/
theorem pass_mul_pass_mul_arrowMatrix :
    pass (C := C) 0 2 * pass 1 2 * arrowMatrix = pass 0 1 := by
  have key : passSite 0 2 * passSite 1 2 * (passSite 0 1 * passSite 1 2) = passSite 0 1 := by
    decide +kernel
  simp only [arrowMatrix, pass, ← bitwise_mul, key]

/-- The two passes into the third set, done twice, do nothing. -/
theorem pass_mul_pass_mul_self :
    pass (C := C) 0 2 * pass 1 2 * (pass 0 2 * pass 1 2) = 1 := by
  have key : passSite 0 2 * passSite 1 2 * (passSite 0 2 * passSite 1 2) = 1 := by
    decide +kernel
  simp only [pass, ← bitwise_mul, key, bitwise_one]

/-! ### Inclusions along a move -/

/-- Along the matrix of `dualArrowMatrix` the first set only gains bits and the third set only loses
bits. -/
theorem subset_of_dualArrowMatrix_ne_zero {s t : Triple C} (h : dualArrowMatrix s t ≠ 0) :
    s.1 ⊆ t.1 ∧ t.2.2 ⊆ s.2.2 := by
  have key : ∀ x y, (passSite 1 0 * passSite 2 1) x y ≠ 0 → (x.1 → y.1) ∧ (y.2.2 → x.2.2) := by
    decide +kernel
  rw [dualArrowMatrix, pass, pass, ← bitwise_mul] at h
  have h := fun c => key _ _ (apply_ne_zero_of_bitwise_ne_zero h c)
  simp only [memberships, decide_eq_true_eq] at h
  exact ⟨fun c => (h c).1, fun c => (h c).2⟩

/-- A pass from the second set to the first one, and then an arrow, put the second set into the
first one. -/
theorem subset_of_pass_mul_arrowMatrix_ne_zero {s t : Triple C}
    (h : (pass 1 0 * arrowMatrix : TripleMatrix C) s t ≠ 0) : s.2.1 ⊆ t.1 := by
  have key : ∀ x y, (passSite 1 0 * (passSite 0 1 * passSite 1 2)) x y ≠ 0 → (x.2.1 → y.1) := by
    decide +kernel
  rw [arrowMatrix, pass, pass, pass, ← bitwise_mul, ← bitwise_mul] at h
  intro c hc
  simpa [memberships] using
    key _ _ (apply_ne_zero_of_bitwise_ne_zero h c) (by simpa [memberships] using hc)

/-- The entries of a pass from the second set to the first one. -/
theorem pass_one_zero_apply (s t : Triple C) :
    pass 1 0 s t = if s.1 ∩ s.2.1 = t.1 ∩ t.2.1 ∧ s.1 ∪ s.2.1 = t.1 ∪ t.2.1 ∧ t.2.1 ⊆ s.2.1 ∧
      s.2.2 = t.2.2 then 1 else 0 := by
  have key : ∀ z : (Bool × Bool × Bool) × Bool × Bool × Bool, passSite 1 0 z.1 z.2 =
      if (z.1.1 && z.1.2.1) = (z.2.1 && z.2.2.1) ∧ (z.1.1 || z.1.2.1) = (z.2.1 || z.2.2.1) ∧
        (z.2.2.1 → z.1.2.1) ∧ z.1.2.2 = z.2.2.2 then 1 else 0 := by
    decide +kernel
  rw [pass, bitwise_apply_of_eq_ite fun x y => key (x, y)]
  refine if_congr ?_ rfl rfl
  simp only [memberships, ← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, decide_eq_true_eq,
    forall_and, Finset.ext_iff, subset_iff, mem_inter, mem_union]

/-- Along a pass from the second set to the first one, the first set only gains bits, the second set
only loses bits, and the third set does not change. -/
theorem subset_of_pass_one_zero_ne_zero {s t : Triple C} (h : pass 1 0 s t ≠ 0) :
    s.1 ⊆ t.1 ∧ t.2.1 ⊆ s.2.1 ∧ t.2.2 = s.2.2 := by
  have key : ∀ z : (Bool × Bool × Bool) × Bool × Bool × Bool, passSite 1 0 z.1 z.2 ≠ 0 →
      (z.1.1 → z.2.1) ∧ (z.2.2.1 → z.1.2.1) ∧ z.2.2.2 = z.1.2.2 := by
    decide +kernel
  have h := fun c => key (_, _) (apply_ne_zero_of_bitwise_ne_zero h c)
  simp only [decide_eq_true_eq, decide_eq_decide] at h
  exact ⟨fun c => (h c).1, fun c => (h c).2.1, Finset.ext fun c => (h c).2.2⟩

/-- Along a pass from the third set to the first one, the first set only gains bits, the third set
only loses bits, and the second set does not change. -/
theorem subset_of_pass_two_zero_ne_zero {s t : Triple C} (h : pass 2 0 s t ≠ 0) :
    s.1 ⊆ t.1 ∧ t.2.1 = s.2.1 ∧ t.2.2 ⊆ s.2.2 := by
  have key : ∀ z : (Bool × Bool × Bool) × Bool × Bool × Bool, passSite 2 0 z.1 z.2 ≠ 0 →
      (z.1.1 → z.2.1) ∧ z.2.2.1 = z.1.2.1 ∧ (z.2.2.2 → z.1.2.2) := by
    decide +kernel
  have h := fun c => key (_, _) (apply_ne_zero_of_bitwise_ne_zero h c)
  simp only [decide_eq_true_eq, decide_eq_decide] at h
  exact ⟨fun c => (h c).1, Finset.ext fun c => (h c).2.1, fun c => (h c).2.2⟩

/-- Along a pass from the second set to the third one, the first set does not change, the second set
only loses bits, and the third set only gains bits. -/
theorem subset_of_pass_one_two_ne_zero {s t : Triple C} (h : pass 1 2 s t ≠ 0) :
    t.1 = s.1 ∧ t.2.1 ⊆ s.2.1 ∧ s.2.2 ⊆ t.2.2 := by
  have key : ∀ z : (Bool × Bool × Bool) × Bool × Bool × Bool, passSite 1 2 z.1 z.2 ≠ 0 →
      z.2.1 = z.1.1 ∧ (z.2.2.1 → z.1.2.1) ∧ (z.1.2.2 → z.2.2.2) := by
    decide +kernel
  have h := fun c => key (_, _) (apply_ne_zero_of_bitwise_ne_zero h c)
  simp only [decide_eq_true_eq, decide_eq_decide] at h
  exact ⟨Finset.ext fun c => (h c).1, fun c => (h c).2.1, fun c => (h c).2.2⟩

/-- A pass into the first set enlarges it, or changes nothing. -/
theorem eq_or_ssubset_of_pass_zero_ne_zero {i : Fin 3} {s t : Triple C} (h : pass i 0 s t ≠ 0) :
    s = t ∨ s.1 ⊂ t.1 := by
  have key : ∀ (i : Fin 3) (z : (Bool × Bool × Bool) × Bool × Bool × Bool),
      passSite i 0 z.1 z.2 ≠ 0 → (z.1.1 → z.2.1) ∧ (z.1.1 = z.2.1 → z.1 = z.2) := by
    decide +kernel
  have h := fun c => key i (_, _) (apply_ne_zero_of_bitwise_ne_zero h c)
  refine or_iff_not_imp_right.2 fun hss => tripleEquiv.injective (funext fun c => (h c).2 ?_)
  have hsub : s.1 ⊆ t.1 := fun c hc => by simpa [memberships] using (h c).1 (by simpa [memberships])
  have h1 : s.1 = t.1 := by
    by_contra hne
    exact hss (hsub.ssubset_of_ne hne)
  simp only [h1]

/-- A pass does not change the profile. -/
theorem multiplicity_eq_of_pass_ne_zero {i j : Fin 3} {s t : Triple C} (h : pass i j s t ≠ 0) :
    multiplicity t = multiplicity s := by
  have key : ∀ (i j : Fin 3) (z : (Bool × Bool × Bool) × Bool × Bool × Bool),
      passSite i j z.1 z.2 ≠ 0 →
      ((if z.2.1 then 1 else 0) + (if z.2.2.1 then 1 else 0) + if z.2.2.2 then 1 else 0 : ℕ) =
      (if z.1.1 then 1 else 0) + (if z.1.2.1 then 1 else 0) + if z.1.2.2 then 1 else 0 := by
    decide +kernel
  funext c
  simpa [multiplicity, memberships] using key i j (_, _) (apply_ne_zero_of_bitwise_ne_zero h c)

/-- A pass may change nothing. -/
theorem pass_apply_self (i j : Fin 3) (s : Triple C) : pass i j s s = 1 := by
  have key : ∀ (i j : Fin 3) (x : Bool × Bool × Bool), passSite i j x x = 1 := by decide +kernel
  simp [pass, bitwise, key]

/-! ### Undoing a pass into the first set -/

/-- **Undoing a pass into the first set.** Let `P` be a property of triples that is inherited by all
`s` with `c s ≠ 0` from which a pass leads to a triple with the property. If the values of
`act (pass i 0) c` at the triples with the property lie in a subspace, then the values of `c` do. -/
theorem mem_of_act_pass_zero_mem {L : Type*} [AddCommGroup L] [Module (ZMod 2) L] {i : Fin 3}
    {c : Triple C → L} {W : Submodule (ZMod 2) L} {P : Triple C → Prop}
    (hP : ∀ s t, P t → pass i 0 s t ≠ 0 → c s ≠ 0 → P s)
    (h : ∀ t, P t → act (pass i 0) c t ∈ W) (t : Triple C) (ht : P t) : c t ∈ W := by
  induction hn : #t.1 using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    have h1 := h t ht
    rw [act_apply, ← add_sum_erase _ _ (mem_univ t), pass_apply_self, one_smul] at h1
    refine (Submodule.add_mem_iff_left _ (Submodule.sum_mem _ fun s hs => ?_)).1 h1
    by_cases hp : pass i 0 s t = 0
    · simp [hp]
    by_cases hc : c s = 0
    · simp [hc]
    exact Submodule.smul_mem _ _ (ih _ (hn ▸ card_lt_card
      ((eq_or_ssubset_of_pass_zero_ne_zero hp).resolve_left (ne_of_mem_erase hs))) s
      (hP s t ht hp hc) rfl)

end PosetLaws.Mk
