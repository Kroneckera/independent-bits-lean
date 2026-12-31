/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Planar.Intersection

/-!
# The dual configuration

Outline: `GUIDE.md` §12.15a.

A dual bond is open when the bond of `ℤ²` that it crosses is closed. The dual of percolation with
the bias `p` is percolation with the bias `1 - p`. An open crossing of a rectangle from left to
right excludes an open dual crossing from below to above
(`Percolation.Lattice.Planar.Intersection`). The converse is proved in
`Percolation.Lattice.Planar.Dichotomy`.

* `Lattice.dualConfig`, `Lattice.measurePreserving_dualConfig`: the dual configuration and its law.
* `Lattice.notMem_planeHorizCross_of_dualConfig`: the two crossings exclude each other.
-/

@[expose] public section

open BernoulliCube MeasureTheory SimpleGraph

namespace Percolation.Lattice

variable {x₀ y₀ : ℤ} {W l : ℕ} {ω : Bond 2 → Bool}

/-- The dual configuration: a dual bond is open when the bond that it crosses is closed. -/
def dualConfig (ω : Bond 2 → Bool) : Bond 2 → Bool := fun e => !ω (dualBond.symm e)

/-- The state of the dual bond of `e`. -/
@[simp]
theorem dualConfig_dualBond (ω : Bond 2 → Bool) (e : Bond 2) :
    dualConfig ω (dualBond e) = !ω e := by
  simp [dualConfig]

/-- Negation of the bits turns the Bernoulli law with bias `p` into the one with bias `1 - p`. -/
private theorem map_not_bernoulli (p : unitInterval) :
    (ProbabilityTheory.bernoulliMeasure true false p).map Bool.not =
      ProbabilityTheory.bernoulliMeasure true false (unitInterval.symm p) := by
  rw [ProbabilityTheory.map_bernoulliMeasure]
  simp only [Bool.not_true, Bool.not_false, ProbabilityTheory.bernoulliMeasure_def,
    unitInterval.symm_symm, add_comm]

/-- The dual of percolation with the bias `p` is percolation with the bias `1 - p`. -/
theorem measurePreserving_dualConfig (p : unitInterval) :
    MeasurePreserving dualConfig (law 2 p) (law 2 (unitInterval.symm p)) := by
  have h1 : MeasurePreserving (fun ω : Bond 2 → Bool => ω ∘ dualBond.symm) (law 2 p) (law 2 p) :=
    measurePreserving_bernMeasure_comp (fun _ => p) dualBond.symm.injective
  have h2 : MeasurePreserving (fun (ω : Bond 2 → Bool) (e : Bond 2) => !(ω e))
      (law 2 p) (law 2 (unitInterval.symm p)) := by
    refine ⟨by fun_prop, ?_⟩
    simp only [law_def, bernMeasure_def]
    rw [Measure.infinitePi_map_pi
      (fun _ : Bond 2 => ProbabilityTheory.bernoulliMeasure true false p)
      (f := fun (_ : Bond 2) => Bool.not) (fun _ => measurable_of_finite Bool.not)]
    congr 1
    funext _
    exact map_not_bernoulli p
  exact h2.comp h1

/-- An open horizontal crossing excludes an open dual vertical crossing. -/
theorem notMem_planeHorizCross_of_dualConfig
    (h : dualConfig ω ∈ planeVertCross x₀ (y₀ - 1) W (l + 1)) :
    ω ∉ planeHorizCross x₀ y₀ (W + 1) l := by
  intro hω
  obtain ⟨u, v, w, hu, hv, hwS, hwo⟩ := mem_planeHorizCross_iff.1 hω
  obtain ⟨f, g, w', hf, hg, hw'S, hw'o⟩ := mem_planeVertCross_iff.1 h
  obtain ⟨e, he, he'⟩ := exists_bondEdge_dualBond_mem w w'
    (fun z hz => by
      have := mem_planeRect.1 (hw'S z hz)
      rw [hu, hv]
      omega)
    (fun t ht => by
      have := mem_planeRect.1 (hwS t ht)
      rw [hf]
      omega)
    (fun t ht => by
      have := mem_planeRect.1 (hwS t ht)
      rw [hg]
      omega)
  have h1 := hwo e he
  have h2 := hw'o (dualBond e) he'
  rw [dualConfig_dualBond] at h2
  simp [h1] at h2

end Percolation.Lattice
