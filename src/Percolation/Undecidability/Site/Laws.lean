/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.GroupProduct
public import Percolation.Undecidability.Hub.StarPresentation

/-!
# The class of the site laws

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

Site percolation and hyperedge percolation have the same laws of the partition of a finite set of
terminals (`siteLaws_eq_hyperLaws`), so the operations on networks act on the site laws. They are
nonnegative (`nonneg_of_mem_siteLaws`), and their closure lies in the closure of the finite image
laws (`closure_siteLaws_subset_closure_finiteImageLaws`). The class is closed under

* traces and images (`lawComap_mem_siteLaws`, `lawMap_mem_siteLaws`), and its closure is closed
  under traces, too (`lawComap_mem_closure_siteLaws`);
* independent products over colour classes and over disjoint sets of terminals
  (`groupProduct_mem_siteLaws`, `jointLaw_mem_siteLaws`).

One star with a sure arm at the root joins leaves to a root independently with prescribed
probabilities (`leafLaw_mem_siteLaws`).
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation

/-! ### Traces and images -/

section Maps

variable {T T' : Type*} [Finite T] [Finite T']

/-- The trace of a site law is a site law. -/
theorem lawComap_mem_siteLaws (f : T' → T) {μ : Setoid T → ℝ} (hμ : μ ∈ siteLaws T) :
    lawComap f μ ∈ siteLaws T' := by
  rw [siteLaws_eq_hyperLaws] at hμ ⊢
  exact lawComap_mem_hyperLaws f hμ

/-- The closure of the site laws is closed under traces. -/
theorem lawComap_mem_closure_siteLaws (f : T' → T) {μ : Setoid T → ℝ}
    (hμ : μ ∈ closure (siteLaws T)) : lawComap f μ ∈ closure (siteLaws T') :=
  map_mem_closure (continuous_lawComap f) hμ fun _ h => lawComap_mem_siteLaws f h

/-- The image of a site law is a site law. -/
theorem lawMap_mem_siteLaws (f : T → T') {μ : Setoid T → ℝ} (hμ : μ ∈ siteLaws T) :
    lawMap f μ ∈ siteLaws T' := by
  rw [siteLaws_eq_hyperLaws] at hμ ⊢
  exact lawMap_mem_hyperLaws f hμ

omit [Finite T] in
/-- Site laws are nonnegative. -/
theorem nonneg_of_mem_siteLaws {μ : Setoid T → ℝ} (hμ : μ ∈ siteLaws T) (π : Setoid T) :
    0 ≤ μ π := by
  obtain ⟨h, A, p, hp, rfl⟩ := hμ
  exact siteLaw_nonneg A hp π

/-- The masses of a site law add up to one. -/
theorem sum_eq_one_of_mem_siteLaws {μ : Setoid T → ℝ} (hμ : μ ∈ siteLaws T) : ∑ π, μ π = 1 := by
  obtain ⟨h, A, p, -, rfl⟩ := hμ
  exact sum_siteLaw_eq_one A p

/-- The site laws lie in the closure of the laws of increasing readings. -/
theorem closure_siteLaws_subset_closure_finiteImageLaws (T : Type*) [Finite T] :
    closure (siteLaws T) ⊆ closure (finiteImageLaws (Setoid T)) := by
  rw [siteLaws_eq_hyperLaws]
  exact closure_mono (hyperLaws_subset_finiteImageLaws T)

end Maps

/-! ### Independent products -/

section Products

variable {T G : Type*} [Finite T] [Fintype G]

/-- **Independent groups**: independent site laws of the colour classes give a site law. -/
theorem groupProduct_mem_siteLaws {g : T → G} {ν : (γ : G) → Setoid {i // g i = γ} → ℝ}
    (hν : ∀ γ, ν γ ∈ siteLaws {i // g i = γ}) : groupProduct g ν ∈ siteLaws T := by
  classical
  simp only [siteLaws_eq_hyperLaws] at hν ⊢
  choose h m N p hp hνeq using hν
  rw [show ν = _ from funext hνeq, ← Network.termLaw_ofFibers N fun e => p e.1 e.2]
  exact Network.termLaw_mem_hyperLaws _ _ fun e => hp e.1 e.2

/-- Independent site laws on disjoint sets of terminals give a site law. -/
theorem jointLaw_mem_siteLaws {S : G → Type*} [∀ γ, Finite (S γ)] (f : (γ : G) → S γ → T)
    {ν : (γ : G) → Setoid (S γ) → ℝ} (hν : ∀ γ, ν γ ∈ siteLaws (S γ)) :
    jointLaw f ν ∈ siteLaws T :=
  lawMap_mem_siteLaws _ (groupProduct_mem_siteLaws fun γ => lawComap_mem_siteLaws _ (hν γ))

end Products

/-- Independent leaves have a site law. -/
theorem leafLaw_mem_siteLaws {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q : Λ → ℝ}
    (hq : ∀ l, q l ∈ Set.Icc (0 : ℝ) 1) : leafLaw q ∈ siteLaws (Option Λ) := by
  rw [siteLaws_eq_hyperLaws]
  exact bondLaws_subset_hyperLaws _ (hubLaws_subset_bondLaws _ (leafLaw_mem_hubLaws hq))

end Percolation
