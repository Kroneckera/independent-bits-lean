/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Hub.StarPresentation
public import Percolation.Undecidability.Site.Laws

/-!
# Witnesses: registers and independent leaves

Outline: `GUIDE.md` §10.6 and §10.7. Catalog:
`docs/06-law-spaces-computability-and-undecidability.md`,
Theorems 6.3 and 6.4.

The terminals of a test are `ν` registers with the terminals `R`, a root and leaves `Λ`, that is
`(Fin ν × R) ⊕ Option Λ`. On every set of terminals `T` with an embedding `ι` of them there is a
law `witnessLaw ι q ρ` under which the leaves are joined to the root independently with the
probabilities `q`, the register `i` has the law `ρ i`, everything is independent, and no other two
terminals are joined:

* `lawComap_witnessLaw_leaves`, `lawComap_witnessLaw_register`: the traces are `leafLaw q` and
  `ρ i`;
* `lawProb_witnessLaw_inter`: the leaves and a register are independent;
* `lawProb_witnessLaw_eq_zero`: no block meets two groups;
* `witnessLaw_mem_hubLaws`, `witnessLaw_mem_siteLaws`: it is a hub law, a site law, if the laws
  `ρ i` are.
-/

@[expose] public section

open scoped Percolation.Partitions

namespace Percolation

universe u

/-! ### The groups of terminals -/

section Groups

variable (ν : ℕ) (R Λ : Type u)

/-- The terminals of the groups: the root and the leaves for `none`, a register for `some i`. -/
def WitnessGroup : Option (Fin ν) → Type u
  | none => Option Λ
  | some _ => R

instance [Finite R] [Finite Λ] : ∀ γ, Finite (WitnessGroup ν R Λ γ)
  | none => inferInstanceAs (Finite (Option Λ))
  | some _ => inferInstanceAs (Finite R)

variable {ν R Λ} {T : Type*} (ι : (Fin ν × R) ⊕ Option Λ ↪ T)

/-- The embeddings of the groups into `T`. -/
def witnessMap : (γ : Option (Fin ν)) → WitnessGroup ν R Λ γ → T
  | none => fun c => ι (.inr c)
  | some i => fun a => ι (.inl (i, a))

/-- The groups are disjoint. -/
theorem witnessMap_injective :
    Function.Injective fun p : Σ γ, WitnessGroup ν R Λ γ => witnessMap ι p.1 p.2 := by
  rintro ⟨_ | i, a⟩ ⟨_ | j, b⟩ h <;> cases ι.injective h <;> rfl

end Groups

/-! ### The law of a witness -/

section Law

variable {ν : ℕ} {R Λ : Type u} [Finite R] [Fintype Λ] [DecidableEq Λ] {T : Type*} [Finite T]
  (ι : (Fin ν × R) ⊕ Option Λ ↪ T) (q : Λ → ℝ) (ρ : Fin ν → Setoid R → ℝ)

/-- The laws of the groups: independent leaves, and the laws `ρ i` of the registers. -/
noncomputable def witnessGroupLaw : (γ : Option (Fin ν)) → Setoid (WitnessGroup ν R Λ γ) → ℝ
  | none => leafLaw q
  | some i => ρ i

/-- **The law of a witness**: independent leaves with the probabilities `q`, and independent
registers with the laws `ρ i`. -/
noncomputable def witnessLaw : Setoid T → ℝ :=
  jointLaw (witnessMap ι) (witnessGroupLaw q ρ)

/-- No block of a witness meets two groups, or a group and a further terminal. -/
theorem lawProb_witnessLaw_eq_zero {A : Set (Setoid T)} (hA : ∀ π ∈ A, ∃ k l, π k l ∧ k ≠ l ∧
    ∀ γ, k ∈ Set.range (witnessMap ι γ) → l ∉ Set.range (witnessMap ι γ)) :
    lawProb (witnessLaw ι q ρ) A = 0 :=
  lawProb_jointLaw_eq_zero _ (witnessMap_injective ι) hA

variable {ρ}

section

variable (hρ : ∀ i, ∑ σ, ρ i σ = 1)
include hρ

private theorem sum_witnessGroupLaw : ∀ γ, ∑ σ, witnessGroupLaw q ρ γ σ = 1
  | none => sum_leafLaw q
  | some i => hρ i

/-- The total mass of a witness is one. -/
theorem sum_witnessLaw : ∑ π, witnessLaw ι q ρ π = 1 :=
  sum_jointLaw (sum_witnessGroupLaw q hρ)

/-- The trace of a witness on the root and the leaves. -/
theorem lawComap_witnessLaw_leaves :
    lawComap (fun c => ι (.inr c)) (witnessLaw ι q ρ) = leafLaw q :=
  lawComap_jointLaw (witnessMap_injective ι) (sum_witnessGroupLaw q hρ) none

/-- The trace of a witness on a register. -/
theorem lawComap_witnessLaw_register (i : Fin ν) :
    lawComap (fun a => ι (.inl (i, a))) (witnessLaw ι q ρ) = ρ i :=
  lawComap_jointLaw (witnessMap_injective ι) (sum_witnessGroupLaw q hρ) (some i)

/-- The leaves and a register are independent under a witness. -/
theorem lawProb_witnessLaw_inter (F : Set (Setoid (Option Λ))) (i : Fin ν) (E : Set (Setoid R)) :
    lawProb (witnessLaw ι q ρ) ({π | π.comap (fun c => ι (.inr c)) ∈ F} ∩
      {π | π.comap (fun a => ι (.inl (i, a))) ∈ E}) = lawProb (leafLaw q) F * lawProb (ρ i) E :=
  lawProb_jointLaw_inter (witnessMap_injective ι) (sum_witnessGroupLaw q hρ)
    (Option.some_ne_none i).symm F E

end

variable {q}

omit [Finite T] in
/-- A witness with hub laws on the registers is a hub law. -/
theorem witnessLaw_mem_hubLaws (hq : ∀ l, q l ∈ Set.Icc (0 : ℝ) 1) (hρ : ∀ i, ρ i ∈ hubLaws R) :
    witnessLaw ι q ρ ∈ hubLaws T :=
  jointLaw_mem_hubLaws _ fun
    | none => leafLaw_mem_hubLaws hq
    | some i => hρ i

/-- A witness with site laws on the registers is a site law. -/
theorem witnessLaw_mem_siteLaws (hq : ∀ l, q l ∈ Set.Icc (0 : ℝ) 1) (hρ : ∀ i, ρ i ∈ siteLaws R) :
    witnessLaw ι q ρ ∈ siteLaws T :=
  jointLaw_mem_siteLaws _ fun
    | none => leafLaw_mem_siteLaws hq
    | some i => hρ i

end Law

end Percolation
