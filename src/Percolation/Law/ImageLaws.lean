/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Reading
public import Percolation.Law.Transform

/-!
# Terminal-partition laws are finite image laws

Outline: `GUIDE.md` §3.4.

A finite image law on a finite poset `P` is the law of a monotone function of finitely many
independent bits with values in `P`. The terminal partition of a network is a monotone function of
the configuration with values in the lattice `Setoid T`, so the results of the library `PosetLaws`
on finite image laws apply to percolation.

* `Network.termLaw_eq_readingLaw`: a terminal law is the law of the reading `G.termPartition t`.
* `hyperLaws_subset_finiteImageLaws` and `bondLaws_subset_finiteImageLaws`: the laws of hyperedge
  networks and of bond networks are finite image laws on `Setoid T`.
* `bondClosure_subset_closure_finiteImageLaws`: the closed law space lies in the closure of the
  finite image laws.
* `lawMap_mem_finiteImageLaws`: finite image laws are closed under the image of the terminals.
* `coinLaw_mem_finiteImageLaws`: the law of one random bit with two comparable values.
-/

@[expose] public section

open BernoulliCube PosetLaws.Laws
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation

namespace Network

variable {V E T : Type*} [Fintype E] [DecidableEq E] (G : Network V E)

/-- A terminal law is the law of the reading `G.termPartition t` of independent bits. -/
theorem termLaw_eq_readingLaw (t : T → V) (p : E → ℝ) :
    G.termLaw t p = readingLaw p (G.termPartition t) :=
  funext fun π => (bernExp_ite_one p fun ω => G.termPartition t ω = π).symm

/-- A terminal law is a finite image law. -/
theorem termLaw_mem_finiteImageLaws (t : T → V) {p : E → ℝ} (hp : IsBias p) :
    G.termLaw t p ∈ finiteImageLaws (Setoid T) := by
  rw [termLaw_eq_readingLaw]
  exact readingLaw_mem_finiteImageLaws hp (G.monotone_termPartition t)

end Network

/-- Laws of hyperedge networks are finite image laws. -/
theorem hyperLaws_subset_finiteImageLaws (T : Type*) :
    hyperLaws T ⊆ finiteImageLaws (Setoid T) := by
  rintro _ ⟨h, m, G, p, hp, rfl⟩
  exact G.termLaw_mem_finiteImageLaws _ hp

/-- Laws of bond networks are finite image laws. -/
theorem bondLaws_subset_finiteImageLaws (T : Type*) :
    bondLaws T ⊆ finiteImageLaws (Setoid T) :=
  (bondLaws_subset_hyperLaws T).trans (hyperLaws_subset_finiteImageLaws T)

/-- The closed law space lies in the closure of the finite image laws. -/
theorem bondClosure_subset_closure_finiteImageLaws (T : Type*) :
    bondClosure T ⊆ closure (finiteImageLaws (Setoid T)) :=
  closure_mono (bondLaws_subset_finiteImageLaws T)

/-- **Finite image laws are closed under the image of the terminals**: if `μ` is a finite image law
on `Setoid T`, so is the law of the image partition `σ.map f` on `Setoid T'`, because
`σ ↦ σ.map f` is monotone. -/
theorem lawMap_mem_finiteImageLaws {T T' : Type*} [Finite T] (f : T → T')
    {μ : Setoid T → ℝ} (hμ : μ ∈ finiteImageLaws (Setoid T)) :
    lawMap f μ ∈ finiteImageLaws (Setoid T') := by
  classical
  obtain ⟨n, p, g, hp, hg, rfl⟩ := exists_fullSupport_reading hμ
  rw [lawMap_eq_pushMass, pushMass_readingLaw]
  exact readingLaw_mem_finiteImageLaws hp.isBias ((Setoid.map_monotone f).comp hg)

/-- **One random bit**: if `x ≤ y`, the law with the values `x` and `y` is the law of an increasing
function of one bit. -/
theorem coinLaw_mem_finiteImageLaws {P : Type*} [DecidableEq P] [PartialOrder P]
    [MeasurableSpace P] {t : ℝ} (ht : t ∈ Set.Icc 0 1) {x y : P} (h : x ≤ y) :
    coinLaw t x y ∈ finiteImageLaws P := by
  let f : (Fin 1 → Bool) → P := fun ω => if ω 0 then y else x
  have hf : Monotone f := fun ω η hωη => by
    have h0 : ω 0 = true → η 0 = true := Bool.le_iff_imp.1 (hωη 0)
    by_cases hω : ω 0 = true
    · simp [f, hω, h0 hω]
    · by_cases hη : η 0 = true <;> simp [f, hω, hη, h]
  have hlaw : readingLaw (fun _ => t) f = coinLaw t x y := by
    funext z
    rw [readingLaw, bernExp_split _ _ 0]
    simp only [f, Function.update_self, ite_true, Bool.false_eq_true, ite_false, bernExp_const,
      coinLaw, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, eq_comm (a := z)]
    exact add_comm _ _
  exact hlaw ▸ readingLaw_mem_finiteImageLaws (fun _ => ht) hf

end Percolation
