/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Reading

/-!
# Push-forward of image laws

An increasing map `g : P → Q` carries the image laws of `m` bits on `P` to image laws of `m` bits on
`Q` (`pushMass_mem_finiteImageLawsDim`), and the limits of image laws to limits of image laws
(`pushMass_mem_closure`). So an order isomorphism identifies the sets of the image laws and their
closures (`comp_orderIso_mem_finiteImageLawsDim_iff`, `comp_orderIso_mem_closure_iff`). Point masses
are image laws (`pi_single_mem_finiteImageLaws`), and push-forwards and products of probability
vectors are probability vectors (`pushMass_mem_simplex`, `prod_mem_simplex`).
-/

@[expose] public section

open BernoulliCube Finset

namespace PosetLaws.Laws

/-! ### Probability vectors -/

/-- A push-forward of a probability vector is a probability vector. -/
theorem pushMass_mem_simplex {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] {κ : Q → ℝ}
    (hκ : κ ∈ simplex Q) (φ : Q → P) : pushMass φ κ ∈ simplex P :=
  ⟨fun _ => sum_nonneg fun a _ => hκ.1 a, (sum_pushMass φ κ).trans hκ.2⟩

/-- The product of laws is a law. -/
theorem prod_mem_simplex {κ : Type*} [Fintype κ] [DecidableEq κ] {α : κ → Type*}
    [∀ i, Fintype (α i)] {w : ∀ i, α i → ℝ} (hw : ∀ i, w i ∈ simplex (α i)) :
    (fun k : ∀ i, α i => ∏ i, w i (k i)) ∈ simplex (∀ i, α i) :=
  ⟨fun k => prod_nonneg fun i _ => (hw i).1 _, by
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun i _ => (hw i).2⟩

/-! ### Increasing maps -/

section Push

variable {P Q : Type*} [PartialOrder P] [MeasurableSpace P] [PartialOrder Q] [MeasurableSpace Q]

/-- An increasing map pushes `F_m(P)` forward into `F_m(Q)`. -/
theorem pushMass_mem_finiteImageLawsDim [Fintype P] [DecidableEq Q] {m : ℕ} {g : P → Q}
    (hg : Monotone g) {ν : P → ℝ} (hν : ν ∈ finiteImageLawsDim P m) :
    pushMass g ν ∈ finiteImageLawsDim Q m := by
  classical
  obtain ⟨p, f, hp, hf, rfl⟩ := mem_finiteImageLawsDim_iff_readingLaw.1 hν
  rw [pushMass_readingLaw]
  exact mem_finiteImageLawsDim_iff_readingLaw.2 ⟨p, g ∘ f, hp, hg.comp hf, rfl⟩

/-- An increasing map pushes finite image laws forward to finite image laws. -/
theorem pushMass_mem_finiteImageLaws [Fintype P] [DecidableEq Q] {g : P → Q} (hg : Monotone g)
    {ν : P → ℝ} (hν : ν ∈ finiteImageLaws P) : pushMass g ν ∈ finiteImageLaws Q := by
  rw [finiteImageLaws_eq_iUnion, Set.mem_iUnion] at hν ⊢
  exact hν.imp fun _ h => pushMass_mem_finiteImageLawsDim hg h

/-- An increasing map pushes the closure of the finite image laws into the closure. -/
theorem pushMass_mem_closure [Fintype P] [DecidableEq Q] {g : P → Q} (hg : Monotone g) {ν : P → ℝ}
    (hν : ν ∈ closure (finiteImageLaws P)) : pushMass g ν ∈ closure (finiteImageLaws Q) :=
  map_mem_closure (continuous_pushMass g) hν fun _ h => pushMass_mem_finiteImageLaws hg h

omit [PartialOrder P] [MeasurableSpace P] [PartialOrder Q] [MeasurableSpace Q] in
/-- The push-forward along an order isomorphism is the precomposition with its inverse. -/
theorem pushMass_orderIso [LE P] [LE Q] [Fintype P] [DecidableEq Q] (φ : P ≃o Q) (μ : P → ℝ) :
    pushMass φ μ = μ ∘ φ.symm :=
  pushMass_equiv φ.toEquiv μ

/-- Precomposition with an order isomorphism sends `F_m(Q)` into `F_m(P)`. -/
theorem comp_orderIso_mem_finiteImageLawsDim [Finite Q] {m : ℕ} (φ : P ≃o Q) {ν : Q → ℝ}
    (hν : ν ∈ finiteImageLawsDim Q m) : ν ∘ φ ∈ finiteImageLawsDim P m := by
  classical
  cases nonempty_fintype Q
  simpa only [pushMass_orderIso, OrderIso.symm_symm] using
    pushMass_mem_finiteImageLawsDim φ.symm.monotone hν

/-- Precomposition with an order isomorphism identifies `F_m(Q)` with `F_m(P)`. -/
theorem comp_orderIso_mem_finiteImageLawsDim_iff [Finite P] [Finite Q] {m : ℕ} (φ : P ≃o Q)
    {ν : Q → ℝ} : ν ∘ φ ∈ finiteImageLawsDim P m ↔ ν ∈ finiteImageLawsDim Q m := by
  refine ⟨fun h => ?_, comp_orderIso_mem_finiteImageLawsDim φ⟩
  simpa [Function.comp_def] using comp_orderIso_mem_finiteImageLawsDim φ.symm h

/-- Precomposition with an order isomorphism sends finite image laws to finite image laws. -/
theorem comp_orderIso_mem_finiteImageLaws [Finite Q] (φ : P ≃o Q) {ν : Q → ℝ}
    (hν : ν ∈ finiteImageLaws Q) : ν ∘ φ ∈ finiteImageLaws P := by
  rw [finiteImageLaws_eq_iUnion, Set.mem_iUnion] at hν ⊢
  exact hν.imp fun _ h => comp_orderIso_mem_finiteImageLawsDim φ h

/-- Precomposition with an order isomorphism identifies the closures of the finite image laws. -/
theorem comp_orderIso_mem_closure_iff [Finite P] [Finite Q] (φ : P ≃o Q) {ν : Q → ℝ} :
    ν ∘ φ ∈ closure (finiteImageLaws P) ↔ ν ∈ closure (finiteImageLaws Q) := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype Q
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [pushMass_orderIso, Function.comp_def] using pushMass_mem_closure φ.monotone h
  · simpa only [pushMass_orderIso, OrderIso.symm_symm] using pushMass_mem_closure φ.symm.monotone h

end Push

/-! ### Point masses -/

/-- The point mass at a value is a finite image law. -/
theorem pi_single_mem_finiteImageLaws {P : Type*} [PartialOrder P] [MeasurableSpace P]
    [DecidableEq P] (v : P) : (Pi.single v 1 : P → ℝ) ∈ finiteImageLaws P := by
  have h := readingLaw_mem_finiteImageLaws (p := fun i : Fin 0 => (0 : ℝ)) (fun i => i.elim0)
    (monotone_const (c := v))
  rwa [readingLaw_const, show (fun w => if v = w then (1 : ℝ) else 0) = Pi.single v 1 from
    funext fun w => by simp [Pi.single_apply, eq_comm]] at h

end PosetLaws.Laws
