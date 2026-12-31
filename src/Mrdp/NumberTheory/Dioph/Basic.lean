/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.NumberTheory.Dioph

/-!
# Basic API for Diophantine sets

Supplements to `Mathlib.NumberTheory.Dioph` used throughout the project.

* `Poly.exists_finset_eq`: a polynomial depends on finitely many of its variables.
* `Dioph.exists_poly_fin`: a Diophantine set has a defining polynomial with finitely many
  witnesses, indexed by `Fin m`.
* `Dioph.iInter`: a finite intersection of Diophantine sets is Diophantine.
* `Dioph.dioph_comp_finite`, `Dioph.diophFn_comp_finite`: substitution of finitely many
  Diophantine functions into a Diophantine set or function. Mathlib states these for `Vector3`.
* `Dioph.diophFn_comp_cons`, `Dioph.diophFn_comp_cons₂`: substitution of one Diophantine
  function for the variable `none`, or of two for `none` and `some none`.
* `Dioph.diophPFun_comp_finite`: the graph of a composition of partial functions.

These are the closure properties of the "language of Diophantine predicates" used implicitly in
M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §4.
-/

@[expose] public section

universe u

local infixr:67 " ::ₒ " => Option.elim'
local infixr:65 " ⊗ " => Sum.elim

namespace Poly

/-- A polynomial depends on only finitely many of its variables. -/
theorem exists_finset_eq {α : Type u} (p : Poly α) :
    ∃ s : Finset α, ∀ v w : α → ℕ, (∀ i ∈ s, v i = w i) → p v = p w := by
  classical
  refine Poly.induction (C := fun p => ∃ s : Finset α, ∀ v w : α → ℕ,
    (∀ i ∈ s, v i = w i) → p v = p w) ?_ ?_ ?_ ?_ p
  · intro i
    refine ⟨{i}, fun v w h => ?_⟩
    simp only [Poly.proj_apply]
    rw [h i (Finset.mem_singleton_self i)]
  · intro n
    exact ⟨∅, fun v w _ => by simp⟩
  · rintro f g ⟨sf, hf⟩ ⟨sg, hg⟩
    refine ⟨sf ∪ sg, fun v w h => ?_⟩
    simp only [sub_apply]
    rw [hf v w (fun i hi => h i (Finset.mem_union_left _ hi)),
      hg v w (fun i hi => h i (Finset.mem_union_right _ hi))]
  · rintro f g ⟨sf, hf⟩ ⟨sg, hg⟩
    refine ⟨sf ∪ sg, fun v w h => ?_⟩
    simp only [mul_apply]
    rw [hf v w (fun i hi => h i (Finset.mem_union_left _ hi)),
      hg v w (fun i hi => h i (Finset.mem_union_right _ hi))]

end Poly

namespace Dioph

/-- A Diophantine set has a defining polynomial with finitely many witnesses. -/
theorem exists_poly_fin {α : Type u} {S : Set (α → ℕ)} (d : Dioph S) :
    ∃ (m : ℕ) (p : Poly (α ⊕ Fin m)), ∀ v, v ∈ S ↔ ∃ t, p (v ⊗ t) = 0 := by
  classical
  obtain ⟨β, p, hp⟩ := d
  obtain ⟨s, hs⟩ := p.exists_finset_eq
  let s' : Finset β := s.preimage Sum.inr Sum.inr_injective.injOn
  let e := s'.equivFin
  let g : β → Fin (s'.card + 1) := fun b =>
    if hb : b ∈ s' then (e ⟨b, hb⟩).castSucc else Fin.last _
  have hg : ∀ b (hb : b ∈ s'), g b = (e ⟨b, hb⟩).castSucc := fun b hb => by simp [g, hb]
  refine ⟨s'.card + 1, Poly.map (Sum.map id g) p, fun v => ?_⟩
  have key : ∀ t' : Fin (s'.card + 1) → ℕ,
      Poly.map (Sum.map id g) p (v ⊗ t') = p (v ⊗ (t' ∘ g)) := by
    intro t'
    rw [Poly.map_apply, Sum.elim_comp_map, Function.comp_id]
  constructor
  · intro hv
    obtain ⟨t, ht⟩ := (hp v).1 hv
    obtain ⟨t', ht'⟩ : ∃ t' : Fin (s'.card + 1) → ℕ,
        ∀ x : Fin s'.card, t' x.castSucc = t (e.symm x) :=
      ⟨fun j => if h : (j : ℕ) < s'.card then t (e.symm ⟨j, h⟩) else 0, fun x => by simp⟩
    refine ⟨t', ?_⟩
    rw [key]
    have agree : ∀ i ∈ s, (v ⊗ (t' ∘ g)) i = (v ⊗ t) i := by
      intro i hi
      rcases i with a | b
      · rfl
      · have hb : b ∈ s' := Finset.mem_preimage.2 hi
        change t' (g b) = t b
        rw [hg b hb, ht']
        simp
    rw [hs _ _ agree]
    exact ht
  · rintro ⟨t', ht'⟩
    rw [key] at ht'
    exact (hp v).2 ⟨t' ∘ g, ht'⟩

variable {α : Type}

/-- A finite intersection of Diophantine sets is Diophantine. -/
theorem iInter {ι : Type*} [Finite ι] {S : ι → Set (α → ℕ)} (d : ∀ i, Dioph (S i)) :
    Dioph (⋂ i, S i) := by
  classical
  have := Fintype.ofFinite ι
  refine Dioph.ext (DiophList.forall ((Finset.univ : Finset ι).toList.map S) ?_) ?_
  · refine List.forall_iff_forall_mem.2 fun T hT => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hT
    exact d i
  · intro v
    change List.Forall (fun T : Set (α → ℕ) => v ∈ T)
      ((Finset.univ : Finset ι).toList.map S) ↔ v ∈ ⋂ i, S i
    rw [List.forall_iff_forall_mem, Set.mem_iInter]
    constructor
    · intro h i
      exact h _ (List.mem_map.2 ⟨i, Finset.mem_toList.2 (Finset.mem_univ i), rfl⟩)
    · intro h T hT
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hT
      exact h i

/-- Substituting finitely many Diophantine functions into a Diophantine set gives a Diophantine
set. -/
theorem dioph_comp_finite {ι : Type} [Finite ι] {S : Set (ι → ℕ)} (d : Dioph S)
    {f : ι → (α → ℕ) → ℕ} (df : ∀ i, DiophFn (f i)) : Dioph {v | (fun i => f i v) ∈ S} := by
  have hT : Dioph ((⋂ i, {u : α ⊕ ι → ℕ | u (Sum.inr i) = f i (u ∘ Sum.inl)}) ∩
      {u : α ⊕ ι → ℕ | u ∘ Sum.inr ∈ S}) :=
    (Dioph.iInter fun i => eq_dioph (proj_dioph (Sum.inr i)) (reindex_diophFn Sum.inl (df i))).inter
      (reindex_dioph _ Sum.inr d)
  have hset : {v : α → ℕ | (fun i => f i v) ∈ S} =
      {v : α → ℕ | ∃ z : ι → ℕ, v ⊗ z ∈ (⋂ i, {u : α ⊕ ι → ℕ | u (Sum.inr i) = f i (u ∘ Sum.inl)}) ∩
        {u : α ⊕ ι → ℕ | u ∘ Sum.inr ∈ S}} := by
    ext v
    constructor
    · intro h
      exact ⟨fun i => f i v, Set.mem_inter (Set.mem_iInter.2 fun i => rfl) h⟩
    · rintro ⟨z, hz⟩
      obtain ⟨hz1, hz2⟩ := hz
      have hz' : z = fun i => f i v := funext fun i => Set.mem_iInter.1 hz1 i
      subst hz'
      exact hz2
  rw [hset]
  exact ex_dioph hT

/-- Substituting finitely many Diophantine functions into a Diophantine function gives a
Diophantine function. -/
theorem diophFn_comp_finite {ι : Type} [Finite ι] {g : (ι → ℕ) → ℕ} (dg : DiophFn g)
    {f : ι → (α → ℕ) → ℕ} (df : ∀ i, DiophFn (f i)) : DiophFn fun v => g fun i => f i v := by
  have hF : ∀ o : Option ι, DiophFn fun w : Option α → ℕ =>
      Option.elim o (w none) (fun i => f i (w ∘ some)) := by
    intro o
    cases o with
    | none => exact proj_dioph none
    | some i => exact reindex_diophFn some (df i)
  exact Dioph.ext (dioph_comp_finite (S := {u : Option ι → ℕ | g (u ∘ some) = u none})
    dg hF) (fun w => Iff.rfl)

/-- Substituting a Diophantine function for the variable `none` of a Diophantine function gives
a Diophantine function. -/
theorem diophFn_comp_cons {g : (Option α → ℕ) → ℕ} (dg : DiophFn g) {f : (α → ℕ) → ℕ}
    (df : DiophFn f) : DiophFn fun v => g (f v ::ₒ v) := by
  let σ : Option (Option α) → Option (Option α) := fun x => match x with
    | none => some none
    | some none => none
    | some (some a) => some (some a)
  have hS : Dioph {u : Option (Option α) → ℕ |
      u ∘ σ ∈ {u : Option (Option α) → ℕ | g (u ∘ some) = u none}} :=
    reindex_dioph _ σ dg
  refine Dioph.ext (diophFn_comp1 hS (reindex_diophFn some df)) (fun w => ?_)
  change g (((f (w ∘ some) ::ₒ w) ∘ σ) ∘ some) = ((f (w ∘ some) ::ₒ w) ∘ σ) none ↔
    g (f (w ∘ some) ::ₒ (w ∘ some)) = w none
  have e1 : ((f (w ∘ some) ::ₒ w) ∘ σ) ∘ some = f (w ∘ some) ::ₒ (w ∘ some) := by
    funext a
    cases a with
    | none => rfl
    | some b => rfl
  have e2 : ((f (w ∘ some) ::ₒ w) ∘ σ) none = w none := rfl
  rw [e1, e2]

/-- Substituting two Diophantine functions for the variables `none` and `some none`, and a
renaming `σ` for the others, into a Diophantine function gives a Diophantine function. -/
theorem diophFn_comp_cons₂ {β : Type} {g : (Option (Option α) → ℕ) → ℕ} (dg : DiophFn g)
    {a b : (β → ℕ) → ℕ} (da : DiophFn a) (db : DiophFn b) (σ : α → β) :
    DiophFn fun r => g (a r ::ₒ b r ::ₒ (r ∘ σ)) := by
  have h1 : DiophFn fun s : Option (Option β) → ℕ => g (s ∘ Option.map (Option.map σ)) :=
    reindex_diophFn _ dg
  have h3 := diophFn_comp_cons (diophFn_comp_cons h1 (reindex_diophFn some da)) db
  convert h3 using 2 with r
  congr 1
  funext o
  rcases o with _ | _ | _ <;> rfl

/-- The graph of a composition of Diophantine partial functions, with finitely many inner
functions, is Diophantine. -/
theorem diophPFun_comp_finite {ι : Type} [Finite ι] {g : (ι → ℕ) →. ℕ} (dg : DiophPFun g)
    {f : ι → (α → ℕ) →. ℕ} (df : ∀ i, DiophPFun (f i)) :
    Dioph {w : Option α → ℕ | ∃ z : ι → ℕ, (∀ i, z i ∈ f i (w ∘ some)) ∧ w none ∈ g z} := by
  have hT : Dioph ((⋂ i, {u : Option α ⊕ ι → ℕ | u ∘ (fun x : Option α => match x with
      | none => Sum.inr i
      | some a => Sum.inl (some a)) ∈
        {w : Option α → ℕ | (w ∘ some, w none) ∈ (f i).graph}}) ∩
      {u : Option α ⊕ ι → ℕ | u ∘ (fun x : Option ι => match x with
        | none => Sum.inl none
        | some i => Sum.inr i) ∈ {w : Option ι → ℕ | (w ∘ some, w none) ∈ g.graph}}) :=
    (Dioph.iInter fun i => reindex_dioph _
      (fun x : Option α => match x with
        | none => Sum.inr i
        | some a => Sum.inl (some a)) (df i)).inter
      (reindex_dioph _ (fun x : Option ι => match x with
        | none => Sum.inl none
        | some i => Sum.inr i) dg)
  refine Dioph.ext (ex_dioph hT) (fun w => ?_)
  constructor
  · rintro ⟨z, h1, h2⟩
    exact ⟨z, fun i => Set.mem_iInter.1 h1 i, h2⟩
  · rintro ⟨z, hz1, hz2⟩
    exact ⟨z, Set.mem_iInter.2 fun i => hz1 i, hz2⟩

end Dioph
