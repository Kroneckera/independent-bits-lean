/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Reading

/-!
# Product laws

The product `(μ ⊗ ν)(a, b) = μ a · ν b` of two mass vectors is `prodLaw μ ν`.

* The law of a pair of maps of disjoint blocks of independent bits is the product of their laws
  (`readingLaw_prodMap`). So the product of a law in `F_m(P)` and a law in `F_n(Q)` lies in
  `F_{m+n}(P × Q)` (`prodLaw_mem_finiteImageLawsDim`), and the product of two limits of image laws
  is a limit of image laws (`prodLaw_mem_closure`).
* The first marginal of a product with a probability vector is the first factor
  (`pushMass_fst_prodLaw`).
* The product weight of biases in `[0, 1]` is an image law of the cube
  (`bernWeight_mem_finiteImageLaws`).
-/

@[expose] public section

namespace PosetLaws.Laws

open Finset BernoulliCube

variable {P Q : Type*}

/-- The product `(μ ⊗ ν)(a, b) = μ a · ν b` of two mass vectors. -/
def prodLaw (μ : P → ℝ) (ν : Q → ℝ) (x : P × Q) : ℝ := μ x.1 * ν x.2

/-- The product law at a pair is the product of the masses. -/
@[simp]
theorem prodLaw_apply (μ : P → ℝ) (ν : Q → ℝ) (a : P) (b : Q) :
    prodLaw μ ν (a, b) = μ a * ν b := rfl

/-- The product is jointly continuous in the two factors. -/
theorem continuous_prodLaw :
    Continuous fun μν : (P → ℝ) × (Q → ℝ) => prodLaw μν.1 μν.2 := by
  unfold prodLaw
  exact continuous_pi fun x =>
    ((continuous_apply x.1).comp continuous_fst).mul ((continuous_apply x.2).comp continuous_snd)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The law of a pair of readings of disjoint blocks of independent bits is the product of the two
reading laws. -/
theorem readingLaw_prodMap [DecidableEq P] [DecidableEq Q] (p : ι → ℝ) (q : κ → ℝ)
    (f : (ι → Bool) → P) (g : (κ → Bool) → Q) :
    readingLaw (Sum.elim p q) (fun x => (f (x ∘ Sum.inl), g (x ∘ Sum.inr))) =
      prodLaw (readingLaw p f) (readingLaw q g) := by
  funext ⟨a, b⟩
  change bernExp (Sum.elim p q)
      (fun x => if (f (x ∘ Sum.inl), g (x ∘ Sum.inr)) = (a, b) then (1 : ℝ) else 0) =
    readingLaw p f a * readingLaw q g b
  have h1 : ∀ x : ι → Bool, bernExp q (fun z => if (f x, g z) = (a, b) then (1 : ℝ) else 0)
      = if f x = a then readingLaw q g b else 0 := by
    intro x
    by_cases h : f x = a
    · simp only [h, true_and, Prod.mk.injEq, ite_true, readingLaw]
    · simp [h, bernExp]
  have h2 : ∀ x : ι → Bool, (if f x = a then readingLaw q g b else 0)
      = readingLaw q g b * (if f x = a then 1 else 0) := by
    intro x
    split_ifs <;> ring
  rw [bernExp_sumElim]
  change bernExp p (fun x => bernExp q (fun z => if (f x, g z) = (a, b) then (1 : ℝ) else 0)) =
    readingLaw p f a * readingLaw q g b
  simp only [h1, h2, bernExp_const_mul]
  rw [mul_comm]
  rfl

/-- The first marginal of a product is the first factor times the total mass of the second. -/
theorem pushMass_fst_prodLaw [Fintype P] [Fintype Q] [DecidableEq P] (μ : P → ℝ) (ν : Q → ℝ) :
    pushMass Prod.fst (prodLaw μ ν) = (∑ b, ν b) • μ := by
  funext a
  simp only [pushMass, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [prodLaw_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum, mul_comm]

variable [PartialOrder P] [MeasurableSpace P] [PartialOrder Q] [MeasurableSpace Q]

/-- The product of a law of `m` bits and a law of `n` bits is a law of `m + n` bits. -/
theorem prodLaw_mem_finiteImageLawsDim {m n : ℕ} {μ : P → ℝ} {ν : Q → ℝ}
    (hμ : μ ∈ finiteImageLawsDim P m) (hν : ν ∈ finiteImageLawsDim Q n) :
    prodLaw μ ν ∈ finiteImageLawsDim (P × Q) (m + n) := by
  classical
  obtain ⟨p, f, hp, hf, rfl⟩ := mem_finiteImageLawsDim_iff_readingLaw.1 hμ
  obtain ⟨q, g, hq, hg, rfl⟩ := mem_finiteImageLawsDim_iff_readingLaw.1 hν
  rw [← readingLaw_prodMap]
  exact readingLaw_mem_finiteImageLawsDim (hp.sumElim hq)
    (fun x y hxy => Prod.mk_le_mk.2 ⟨hf fun i => hxy (Sum.inl i), hg fun j => hxy (Sum.inr j)⟩)
    (by simp)

/-- The product of two finite image laws is a finite image law of the product poset. -/
theorem prodLaw_mem_finiteImageLaws {μ : P → ℝ} {ν : Q → ℝ} (hμ : μ ∈ finiteImageLaws P)
    (hν : ν ∈ finiteImageLaws Q) : prodLaw μ ν ∈ finiteImageLaws (P × Q) := by
  rw [finiteImageLaws_eq_iUnion, Set.mem_iUnion] at hμ hν
  obtain ⟨m, hμ⟩ := hμ
  obtain ⟨n, hν⟩ := hν
  exact finiteImageLawsDim_subset _ (prodLaw_mem_finiteImageLawsDim hμ hν)

/-- The product of two laws of the closures of the finite image laws lies in the closure. -/
theorem prodLaw_mem_closure {μ : P → ℝ} {ν : Q → ℝ} (hμ : μ ∈ closure (finiteImageLaws P))
    (hν : ν ∈ closure (finiteImageLaws Q)) :
    prodLaw μ ν ∈ closure (finiteImageLaws (P × Q)) :=
  map_mem_closure₂ continuous_prodLaw hμ hν fun _ ha _ hb => prodLaw_mem_finiteImageLaws ha hb

/-- The product weight of biases in `[0, 1]` is a finite image law of the cube
`ι → Bool`. -/
theorem bernWeight_mem_finiteImageLaws {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : IsBias p) : bernWeight p ∈ finiteImageLaws (ι → Bool) := by
  classical
  have h : bernWeight p = readingLaw p id :=
    funext fun v => (bernExp_ite_eq _ v).symm
  rw [h]
  exact readingLaw_mem_finiteImageLaws hp monotone_id

end PosetLaws.Laws
