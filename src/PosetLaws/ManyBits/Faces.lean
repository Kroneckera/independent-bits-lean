/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Covariance
public import PosetLaws.Undecidability.Compactness.Faces
public import PosetLaws.Laws.PushForward

/-!
# Exact laws on a part of the ordered set

Let `F_m(P)` be the set of the laws of increasing maps of `m` independent bits into the poset `P`
(`finiteImageLawsDim P m`). The biases of the bits may be taken strictly between `0` and `1`
(`exists_fullSupport_of_mem_finiteImageLawsDim`); then every value of the map has positive mass. So
a law that vanishes outside of a set `S ⊆ P` does not become cheaper in the larger poset: it lies
in `F_m(P)` if and only if its restriction to `S` lies in `F_m(S)`
(`mem_finiteImageLawsDim_iff_restrict`). For the laws of any number of bits this is
`mem_finiteImageLaws_iff_restrict`, and for their limits `mem_closure_iff_restrict_mem_closure`.

Source: *Monotone Functions of Independent Bits*, the chapter on the number of bits.
-/

@[expose] public section

namespace PosetLaws.ManyBits

open Finset BernoulliCube PosetLaws.Laws

variable {P : Type*} [PartialOrder P] [MeasurableSpace P] {m : ℕ}

/-- **Exact laws on a face**: a vector that vanishes outside of `S` is the law of an increasing map
of `m` independent bits into `P` if and only if its restriction to `S` is the law of an increasing
map of `m` independent bits into `S`. -/
theorem mem_finiteImageLawsDim_iff_restrict (S : Finset P) {ν : P → ℝ} (hν : ∀ a ∉ S, ν a = 0) :
    ν ∈ finiteImageLawsDim P m ↔ (fun a : S => ν a) ∈ finiteImageLawsDim S m := by
  classical
  constructor
  · intro h
    obtain ⟨p, f, hp, hf, rfl⟩ := exists_fullSupport_of_mem_finiteImageLawsDim h
    have hS (x : Fin m → Bool) : f x ∈ S :=
      by_contra fun hx => (readingLaw_eq_zero_iff hp).1 (hν _ hx) x rfl
    refine mem_finiteImageLawsDim_iff_readingLaw.2
      ⟨p, fun x => ⟨f x, hS x⟩, hp.isBias, fun x y hxy => hf hxy, funext fun a => ?_⟩
    simp only [readingLaw, Subtype.ext_iff]
  · intro h
    exact pushMass_subtype_val S hν ▸ pushMass_mem_finiteImageLawsDim (Subtype.val_monotone _) h

/-- The same without a bound for the number of bits: a vector that vanishes outside of `S` is an
image law on `P` if and only if its restriction to `S` is an image law on `S`. -/
theorem mem_finiteImageLaws_iff_restrict (S : Finset P) {ν : P → ℝ} (hν : ∀ a ∉ S, ν a = 0) :
    ν ∈ finiteImageLaws P ↔ (fun a : S => ν a) ∈ finiteImageLaws S := by
  simp only [finiteImageLaws_eq_iUnion, Set.mem_iUnion, mem_finiteImageLawsDim_iff_restrict S hν]

end PosetLaws.ManyBits
