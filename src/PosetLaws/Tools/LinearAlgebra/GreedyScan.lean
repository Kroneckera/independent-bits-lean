/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The greedy scan of a finite family of vectors

Mathlib-only tool, over every field. Outline: GUIDE.md §6.5, the probabilistic toolbox of the
display construction.

Statement in words: scan a family `v` of vectors indexed by a finite set `s`, in the order of a
key into a linear order, and keep an index when its vector lies outside the span of the vectors
of all earlier indices of `s`. Every vector of the family lies in the span of the kept vectors
not after it, and for an injective key the kept vectors are linearly independent. Hence on an
initial segment of `s` the kept indices are at least as many as any linearly independent
subfamily, and a linear functional vanishing on the kept vectors vanishes on the whole family.
A linearly independent family of functions supported in a set `S` has at most `|S|` members.
-/

@[expose] public section

namespace PosetLaws.Tools

open Submodule

variable (K : Type*) {α κ M : Type*} [Field K] [LinearOrder κ] [AddCommGroup M] [Module K M]

/-- The indices of `s` kept by the greedy scan of `v` in the order of `key`: those whose vector
is outside the span of the vectors of all earlier indices of `s`. -/
def greedyKept (key : α → κ) (v : α → M) (s : Set α) : Set α :=
  {x | x ∈ s ∧ v x ∉ span K (v '' {z | z ∈ s ∧ key z < key x})}

theorem greedyKept_subset (key : α → κ) (v : α → M) (s : Set α) : greedyKept K key v s ⊆ s :=
  fun _ h => h.1

variable {K} [Finite α] {key : α → κ} {v : α → M} {s : Set α}

/-- Every vector of the family lies in the span of the kept vectors not after it. -/
theorem mem_span_greedyKept {x : α} (hx : x ∈ s) :
    v x ∈ span K (v '' (greedyKept K key v s ∩ {z | key z ≤ key x})) := by
  have hwf : WellFounded (fun z x : α => key z < key x) := by
    have : IsTrans α (fun z x : α => key z < key x) := ⟨fun _ _ _ h1 h2 => lt_trans h1 h2⟩
    have : Std.Irrefl (fun z x : α => key z < key x) := ⟨fun _ h => lt_irrefl _ h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  revert hx
  induction x using hwf.induction with
  | _ x ih =>
    intro hx
    by_cases hK : v x ∈ span K (v '' {z | z ∈ s ∧ key z < key x})
    · have hmono : span K (v '' {z | z ∈ s ∧ key z < key x}) ≤
          span K (v '' (greedyKept K key v s ∩ {z | key z ≤ key x})) := by
        rw [span_le]
        rintro _ ⟨z, ⟨hzs, hzl⟩, rfl⟩
        have hz := ih z hzl hzs
        have hincl : greedyKept K key v s ∩ {w | key w ≤ key z} ⊆
            greedyKept K key v s ∩ {w | key w ≤ key x} :=
          fun w hw => ⟨hw.1, le_trans (show key w ≤ key z from hw.2) hzl.le⟩
        exact span_mono (Set.image_mono hincl) hz
      exact hmono hK
    · exact subset_span (Set.mem_image_of_mem v ⟨⟨hx, hK⟩, le_refl _⟩)

/-- For an injective key the kept vectors are linearly independent. -/
theorem linearIndepOn_greedyKept (hkey : Function.Injective key) :
    LinearIndepOn K v (greedyKept K key v s) := by
  classical
  have main : ∀ F : Finset α, (↑F : Set α) ⊆ greedyKept K key v s →
      LinearIndepOn K v (↑F : Set α) := by
    intro F
    induction F using Finset.induction_on_max_value key with
    | empty =>
      intro _
      simp
    | insert a F haF hmax ih =>
      intro h
      have haK : a ∈ greedyKept K key v s := h (by simp)
      have hFK : (↑F : Set α) ⊆ greedyKept K key v s := fun z hz => h (by simp [hz])
      have haF' : a ∉ (↑F : Set α) := by simpa using haF
      have hnot : v a ∉ span K (v '' (↑F : Set α)) := by
        intro hmem
        apply haK.2
        have hle : span K (v '' (↑F : Set α)) ≤
            span K (v '' {z | z ∈ s ∧ key z < key a}) := by
          rw [span_le]
          rintro _ ⟨z, hz, rfl⟩
          have hzK : z ∈ greedyKept K key v s := hFK hz
          have hzne : z ≠ a := fun e => haF' (e ▸ hz)
          exact subset_span (Set.mem_image_of_mem v
            ⟨hzK.1, lt_of_le_of_ne (hmax z hz) (fun e => hzne (hkey e))⟩)
        exact hle hmem
      rw [Finset.coe_insert, linearIndepOn_insert haF']
      exact ⟨ih hFK, hnot⟩
  have hfin := main (Set.toFinite (greedyKept K key v s)).toFinset
  rw [Set.Finite.coe_toFinset] at hfin
  exact hfin (subset_refl _)

/-- On an initial segment `t` of `s`, the kept indices are at least as many as the members of any
linearly independent subfamily of `t`. -/
theorem ncard_le_ncard_greedyKept_inter (hkey : Function.Injective key) {t R : Set α}
    (hinit : ∀ x ∈ t, ∀ z ∈ s, key z < key x → z ∈ t) (hts : t ⊆ s) (hRt : R ⊆ t)
    (hR : LinearIndepOn K v R) : R.ncard ≤ (greedyKept K key v s ∩ t).ncard := by
  have hsub : span K (v '' R) ≤ span K (v '' (greedyKept K key v s ∩ t)) := by
    rw [span_le]
    rintro _ ⟨x, hxR, rfl⟩
    have hxt : x ∈ t := hRt hxR
    have hmem : v x ∈ span K (v '' (greedyKept K key v s ∩ {z | key z ≤ key x})) :=
      mem_span_greedyKept (hts hxt)
    have hincl : greedyKept K key v s ∩ {z | key z ≤ key x} ⊆ greedyKept K key v s ∩ t := by
      rintro z ⟨hzK, hzle⟩
      have hzle' : key z ≤ key x := hzle
      refine ⟨hzK, ?_⟩
      rcases hzle'.lt_or_eq with hlt | heq
      · exact hinit x hxt z hzK.1 hlt
      · rw [hkey heq]
        exact hxt
    exact span_mono (Set.image_mono hincl) hmem
  have hK' : LinearIndepOn K v (greedyKept K key v s ∩ t) :=
    (linearIndepOn_greedyKept hkey).mono Set.inter_subset_left
  have : Module.Finite K (span K (v '' (greedyKept K key v s ∩ t))) :=
    Module.Finite.span_of_finite K (Set.toFinite _)
  have h1 := Submodule.finrank_mono hsub
  rw [finrank_span_set_eq_ncard hR.id_image, hR.injOn.ncard_image,
    finrank_span_set_eq_ncard hK'.id_image, hK'.injOn.ncard_image] at h1
  exact h1

/-- A linear functional vanishing on the kept vectors vanishes on the whole family. -/
theorem eq_zero_of_forall_greedyKept (ℓ : M →ₗ[K] K)
    (hℓ : ∀ x ∈ greedyKept K key v s, ℓ (v x) = 0) {x : α} (hx : x ∈ s) : ℓ (v x) = 0 := by
  have hle : span K (v '' (greedyKept K key v s ∩ {z | key z ≤ key x})) ≤ LinearMap.ker ℓ := by
    rw [span_le]
    rintro _ ⟨z, hz, rfl⟩
    exact hℓ z hz.1
  exact hle (mem_span_greedyKept hx)

/-- A linearly independent family of functions supported in `S` has at most `|S|` members. -/
theorem ncard_le_ncard_of_linearIndepOn_support {β : Type*} [Finite β] {u : α → β → K}
    {A : Set α} {S : Set β} (hu : LinearIndepOn K u A) (hS : ∀ x ∈ A, ∀ y ∉ S, u x y = 0) :
    A.ncard ≤ S.ncard := by
  classical
  have hvan0 : span K (u '' A) ≤
      LinearMap.ker (LinearMap.funLeft K K (Subtype.val : (↥(Sᶜ : Set β)) → β)) := by
    rw [span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact LinearMap.mem_ker.2 (funext fun y => hS x hx y y.property)
  have hvan : ∀ g ∈ span K (u '' A), ∀ y ∉ S, g y = 0 := fun g hg y hy =>
    congrFun (LinearMap.mem_ker.1 (hvan0 hg)) ⟨y, hy⟩
  have hinj : Set.InjOn (LinearMap.funLeft K K (Subtype.val : S → β))
      (span K (u '' A)) := by
    intro g hg h hh hgh
    funext y
    by_cases hy : y ∈ S
    · exact congrFun hgh ⟨y, hy⟩
    · rw [hvan g hg y hy, hvan h hh y hy]
  have hli := hu.map_injOn _ hinj
  have : Fintype A := (Set.toFinite A).fintype
  have : Fintype S := (Set.toFinite S).fintype
  have h1 := hli.linearIndependent.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have hA : A.ncard = Fintype.card A := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hS' : S.ncard = Fintype.card S := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [hA, hS']
  exact h1

end PosetLaws.Tools
