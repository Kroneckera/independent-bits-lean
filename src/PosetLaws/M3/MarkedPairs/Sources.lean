/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.M3.MarkedPairs.Tests

/-!
# Strict triples, red and green sources fit together into the receivers

Let `f` be an increasing map from the subsets of a finite set to the star `M₃`, with the red and
the green pairs of `M3/MarkedPairs/Marks`.

Statement in words (`exists_injective_isArrow_sources`): there is an injective map along arrows from
the strict triples, the red sources and the green sources *together* to the receivers, the triples
with values `⊥` at the first place and `⊤` at the third. An arrow does not change the profile
(`Mk.IsArrow.multiplicity_eq`), so this holds on every profile.

The proof: the rows of the strict triples are independent on the receivers
(`Mk.linearIndepOn_arrowRow_strict`), and the red and the green sources have tests from which the
sources before them read `0` (`exists_red_test`, `exists_green_test`).
The mathematics is in *Monotone Functions of Independent Bits*, the chapter on proofs by counting.
-/

@[expose] public section

namespace PosetLaws.M3

open Finset PosetLaws.Mk PosetLaws.Tools

variable {C : Type*} [DecidableEq C] {f : Finset C → Mk 3} {κ : Type*} [LinearOrder κ]
  {key : Finset C × Finset C → κ}

/-- The rows of all three families of sources are linearly independent on the receivers. -/
theorem linearIndepOn_arrowRow_sources [Fintype C] (hf : Monotone f)
    (hkey : Function.Injective key) :
    LinearIndepOn (ZMod 2) (arrowRow f)
      {s | IsStrictTriple f s ∨ IsRedSource key f s ∨ IsGreenSource key f s} := by
  choose! ψ hψ1 hψ2 hψ3 using fun r (hr : IsRedSource key f r) => exists_red_test hf hkey hr
  choose! χ hχ1 hχ2 using fun r (hr : IsGreenSource key f r) => exists_green_test hf hr
  rw [show {s | IsStrictTriple f s ∨ IsRedSource key f s ∨ IsGreenSource key f s} =
    {s | IsStrictTriple f s} ∪ {s | IsRedSource key f s} ∪ {s | IsGreenSource key f s} from
      Set.ext fun _ => or_assoc.symm]
  refine linearIndepOn_union_of_tests (linearIndepOn_union_of_tests
    (linearIndepOn_arrowRow_strict hf) ψ (fun s => OrderDual.toDual #s.2.1)
    (fun s hs r hr => hψ2 r hr s hs) (fun r hr => by rw [hψ1 r hr]; exact one_ne_zero)
    fun s hs r hr hne h => card_lt_card (hψ3 r hr s hs hne h)) χ (fun _ => 0)
    (fun s hs r hr => ?_) (fun r hr => by rw [hχ1 r hr]; exact one_ne_zero)
    fun s hs r hr hne h => absurd (hχ2 r hr s (.inr (.inr hs)) hne) h
  rcases hs with hs | hs
  · refine hχ2 r hr s (.inl hs) ?_
    rintro rfl
    have h : f s.1 = .top := hr.2.1.1
    exact Nat.not_lt_zero _ (h ▸ hs.1 : rowIndex (f s.2.2) < rowIndex (.top : Mk 3))
  · refine hχ2 r hr s (.inr (.inl hs)) ?_
    rintro rfl
    exact absurd (hr.2.1.1.symm.trans hs.2.1.2) (by simp)

/-- **Marked pairs, counted.** Let `f` be increasing from the subsets of a finite set to `M₃`, and
mark its pairs in the order of an injective `key`. The strict triples, the red sources and the green
sources together can be sent one to one along arrows to triples with `f X = ⊥` and `f Z = ⊤`. -/
theorem exists_injective_isArrow_sources [Finite C] (hf : Monotone f)
    (hkey : Function.Injective key) :
    ∃ α : {s // IsStrictTriple f s ∨ IsRedSource key f s ∨ IsGreenSource key f s} →
        {t : Finset C × Finset C × Finset C // f t.1 = .bot ∧ f t.2.2 = .top},
      Function.Injective α ∧ ∀ s, IsArrow s.val (α s).val := by
  have := Fintype.ofFinite C
  obtain ⟨α, hα, h⟩ :=
    BernoulliCube.exists_injective_apply_ne_zero (linearIndepOn_arrowRow_sources hf hkey)
  have h := fun s => ite_ne_right_iff.1 (h s)
  exact ⟨fun s => ⟨α s, (h s).1⟩, fun s s' hs => hα (congrArg Subtype.val hs),
    fun s => isArrow_of_arrowMatrix_ne_zero (h s).2⟩

end PosetLaws.M3
