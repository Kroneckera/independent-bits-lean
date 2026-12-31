/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Compactness.FairBudget
public import PosetLaws.Undecidability.Compactness.Net

/-!
# The closure of the finite image laws on a face of the simplex

Outline: GUIDE.md §7.7.

Statement in words: let `S ⊆ P` carry the induced order. A vector `v` on `P` vanishing off `S`
lies in `U(P)` iff its restriction to `S` lies in `U(S)`
(`mem_closure_iff_restrict_mem_closure`). One direction is the push-forward along the monotone
inclusion `S → P` (`pushMass_subtype_val`). For the other, the fair budget
(`exists_monotone_tvDist_le`) gives monotone maps `Cube N → P` with values in the support of
`v`, hence in `S`, whose fair laws approach `v`; read in `S` they are finite image laws of `S`
approaching the restriction at the same distance (`tvDist_restrict`,
`tvDist_fairImageLaw_subtype_val`), so the restriction lies in `U(S)`
(`mem_closure_of_forall_tvDist_le`). Applying the fair budget on the support itself gives it
with the support size in place of `|P|` (`exists_monotone_tvDist_le_card_support`).
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws

namespace PosetLaws.Undecidability

/-! ### Total variation and the closure -/

section Face

variable {P : Type*} (S : Finset P)

/-! ### Restriction to a face -/

/-- For a vector `v` vanishing off `S` and a map `g` into `S`, the total variation from the fair
law of `g` read in `P` to `v` is that from the fair law of `g` to the restriction of `v`. -/
theorem tvDist_fairImageLaw_subtype_val [Fintype P] [DecidableEq P] {N : ℕ} (g : Cube N → S)
    {v : P → ℝ} (hv : ∀ a ∉ S, v a = 0) :
    tvDist (fairImageLaw fun ω => (g ω : P)) v = tvDist (fairImageLaw g) fun a : S => v a := by
  have h0 : ∀ a ∉ S, fairImageLaw (fun ω => (g ω : P)) a = 0 := fun a ha => by
    rw [fairImageLaw, filter_false_of_mem fun ω _ (h : (g ω : P) = a) => ha (h ▸ (g ω).property),
      card_empty, Nat.cast_zero, zero_div]
  rw [← tvDist_restrict S h0 hv]
  congr 1
  funext a
  simp only [fairImageLaw, Subtype.ext_iff]

/-! ### The closure on a face -/

variable [PartialOrder P] [MeasurableSpace P]

/-- A vector vanishing off `S` whose restriction lies in `U(S)` lies in `U(P)`. -/
theorem mem_closure_of_restrict_mem_closure {v : P → ℝ} (hv : ∀ a ∉ S, v a = 0)
    (h : (fun a : S => v a) ∈ closure (finiteImageLaws S)) :
    v ∈ closure (finiteImageLaws P) := by
  classical
  exact pushMass_subtype_val S hv ▸ pushMass_mem_closure (Subtype.val_monotone _) h

/-- The restriction to `S` of a law of `U(P)` vanishing off `S` lies in `U(S)`. -/
theorem restrict_mem_closure [Finite P] {v : P → ℝ} (hv : ∀ a ∉ S, v a = 0)
    (h : v ∈ closure (finiteImageLaws P)) :
    (fun a : S => v a) ∈ closure (finiteImageLaws S) := by
  classical
  cases nonempty_fintype P
  refine mem_closure_of_forall_tvDist_le fun k => ?_
  obtain ⟨f, hf, hfv, hd⟩ := exists_monotone_tvDist_le h (two_pow_le_netDim (Fintype.card P) k)
  let g : Cube (netDim (Fintype.card P) k) → S := fun ω =>
    ⟨f ω, by_contra fun hω => hfv ω (hv _ hω)⟩
  refine ⟨fairImageLaw g, fairImageLaw_mem_finiteImageLaws fun ω ω' hω => hf hω, ?_⟩
  rw [← tvDist_fairImageLaw_subtype_val S g hv]
  exact hd.trans (netDim_bound _ k)

/-- **The closure on a face**: a vector vanishing off `S` lies in `U(P)` iff its
restriction lies in `U(S)`. -/
theorem mem_closure_iff_restrict_mem_closure [Finite P] {v : P → ℝ} (hv : ∀ a ∉ S, v a = 0) :
    v ∈ closure (finiteImageLaws P) ↔ (fun a : S => v a) ∈ closure (finiteImageLaws S) :=
  ⟨restrict_mem_closure S hv, mem_closure_of_restrict_mem_closure S hv⟩

end Face

/-! ### The budget on the support -/

/-- **A fair image within the radius of the support**: the fair budget of
`exists_monotone_tvDist_le` with the support size `s` of `v` in place of `|P|`. -/
theorem exists_monotone_tvDist_le_card_support {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] [MeasurableSpace P] {v : P → ℝ} (hv : v ∈ closure (finiteImageLaws P)) {N : ℕ}
    (hN : 2 ^ (#{a | v a ≠ 0} + 1) ≤ N) :
    ∃ f : Cube N → P, Monotone f ∧ (∀ ω, v (f ω) ≠ 0) ∧
      tvDist (fairImageLaw f) v ≤
        #{a | v a ≠ 0} * √(2 * (#{a | v a ≠ 0} + 1)) *
          (N : ℝ) ^ (-(1 : ℝ) / (#{a | v a ≠ 0} + 1)) := by
  set S : Finset P := {a | v a ≠ 0} with hS
  have hvS : ∀ a ∉ S, v a = 0 := fun a ha => by
    simpa only [hS, mem_filter, mem_univ, true_and, not_not] using ha
  have hcard : Fintype.card S = #S := Fintype.card_coe S
  obtain ⟨g, hg, hgv, hd⟩ :=
    exists_monotone_tvDist_le (restrict_mem_closure S hvS hv) (N := N) (hcard ▸ hN)
  refine ⟨fun ω => (g ω : P), (Subtype.val_monotone _).comp hg, hgv, ?_⟩
  rw [tvDist_fairImageLaw_subtype_val S g hvS]
  rw [hcard] at hd
  exact hd

end PosetLaws.Undecidability
