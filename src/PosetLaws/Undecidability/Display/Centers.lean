/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.CubeNumbering
public import PosetLaws.Undecidability.Display.Gluing
public import Mathlib.Data.List.GetD

/-!
# Display systems by a search

`Displays.exists_isDisplaySystem_of_prime` finds the centers of a display system by the pigeonhole
principle. Here the same centers are the result of a program: `displayCenters p d L` runs through
the pairs of residues modulo `p` until it finds a pair `κ` for which at least `L` tag patterns with
`d / 2` ones have the sum `κ.1` and the sum of squares `κ.2` of the positions of their ones, and it
returns the list of these patterns. By the pigeonhole principle the search succeeds if `p` is an odd
prime, `4 ≤ d ≤ p` and `p² L ≤ C(d, d/2)`; then the first `L` patterns of the list are the centers
of a display system (`isDisplaySystem_displayCenters`).
-/

@[expose] public section

namespace PosetLaws.Undecidability.Displays

open Finset BernoulliCube

/-- The set of the ones of a tag pattern. -/
def ones {d : ℕ} (b : Cube d) : Finset (Fin d) := {i | b i = true}

@[simp]
theorem onesPoint_ones {d : ℕ} (b : Cube d) : onesPoint (ones b) = b := by
  funext i
  simp [onesPoint, ones]

@[simp]
theorem ones_onesPoint {d : ℕ} (A : Finset (Fin d)) : ones (onesPoint A) = A := by
  ext i
  simp [onesPoint, ones]

/-- The tag patterns with `d / 2` ones such that the positions of the ones have the sum `κ.1` and
the sum of squares `κ.2` modulo `p`, in the order of their numbers. -/
def codeClass (p d : ℕ) (κ : ZMod p × ZMod p) : List (Cube d) :=
  (cubeList d).filter fun b =>
    #(ones b) = d / 2 ∧ sumSqCode (fun i : Fin d => ((i : ℕ) : ZMod p)) (ones b) = κ

/-- The first pair `κ` of residues modulo `p` for which `codeClass p d κ` has at least `L`
members. -/
def largeCode (p d L : ℕ) : ZMod p × ZMod p :=
  (((List.range p ×ˢ List.range p).map fun x => ((x.1 : ZMod p), (x.2 : ZMod p))).find?
    fun κ => L ≤ (codeClass p d κ).length).getD (0, 0)

/-- The centers of a display system on `d` tags, found by a search. -/
def displayCenters (p d L : ℕ) : List (Cube d) :=
  codeClass p d (largeCode p d L)

variable {p d L : ℕ}

theorem mem_codeClass {κ : ZMod p × ZMod p} {b : Cube d} : b ∈ codeClass p d κ ↔
    #(ones b) = d / 2 ∧ sumSqCode (fun i : Fin d => ((i : ℕ) : ZMod p)) (ones b) = κ := by
  simp [codeClass]

/-- If `p² L ≤ C(d, d/2)`, the search finds a class with at least `L` members. -/
theorem le_length_displayCenters [NeZero p] (hL : p ^ 2 * L ≤ d.choose (d / 2)) :
    L ≤ (displayCenters p d L).length := by
  obtain ⟨κ, hκ⟩ := exists_le_card_sumSqCode (fun i : Fin d => ((i : ℕ) : ZMod p)) (s := d / 2)
    (M := L) (by rwa [ZMod.card, Fintype.card_fin])
  have hlen : L ≤ (codeClass p d κ).length := by
    refine hκ.trans ?_
    rw [codeClass, ← List.toFinset_card_of_nodup ((nodup_cubeList d).filter _)]
    refine card_le_card_of_injOn onesPoint (fun A hA => ?_) fun A _ B _ h => ?_
    · simpa [mem_powersetCard] using hA
    · simpa using congrArg ones h
  have hmem : κ ∈ (List.range p ×ˢ List.range p).map fun x => ((x.1 : ZMod p), (x.2 : ZMod p)) :=
    List.mem_map.2 ⟨(κ.1.val, κ.2.val), by simp [ZMod.val_lt], by simp⟩
  unfold displayCenters largeCode
  cases h : ((List.range p ×ˢ List.range p).map fun x => ((x.1 : ZMod p), (x.2 : ZMod p))).find?
      fun κ => L ≤ (codeClass p d κ).length with
  | none => exact absurd hlen (by simpa using List.find?_eq_none.1 h κ hmem)
  | some κ' => simpa using List.find?_some h

/-- **Display systems by a search.** If `p` is an odd prime, `4 ≤ d ≤ p` and `p² L ≤ C(d, d/2)`,
the first `L` patterns of `displayCenters p d L` are the centers of a display system. -/
theorem isDisplaySystem_displayCenters [Fact p.Prime] (hp2 : p ≠ 2) (h4 : 4 ≤ d) (hdp : d ≤ p)
    (hL : p ^ 2 * L ≤ d.choose (d / 2)) :
    IsDisplaySystem fun k : Fin L => (displayCenters p d L).getD k ⊥ := by
  have hlen := le_length_displayCenters hL
  have hr : Function.Injective fun i : Fin d => ((i : ℕ) : ZMod p) := fun i j h => Fin.ext <| by
    simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le hdp),
      ZMod.val_natCast_of_lt (j.isLt.trans_le hdp)] using congrArg ZMod.val h
  have hget : ∀ k : Fin L, (displayCenters p d L).getD k ⊥ =
      (displayCenters p d L)[(k : ℕ)]'(k.isLt.trans_le hlen) := fun k =>
    List.getD_eq_getElem _ _ _
  have hmem : ∀ k : Fin L, #(ones ((displayCenters p d L).getD k ⊥)) = d / 2 ∧
      sumSqCode (fun i : Fin d => ((i : ℕ) : ZMod p)) (ones ((displayCenters p d L).getD k ⊥)) =
        largeCode p d L := fun k => by
    rw [hget]
    exact mem_codeClass.1 (List.getElem_mem _)
  simpa using isDisplaySystem_of_sumSqCode hp2 hr h4
    (A := fun k : Fin L => ones ((displayCenters p d L).getD k ⊥)) (fun i j h => by
      have h' := congrArg onesPoint h
      simp only [onesPoint_ones, hget] at h'
      exact Fin.ext (((nodup_cubeList d).filter _).getElem_inj_iff.1 h'))
    (fun k => (hmem k).1) fun k => (hmem k).2

end PosetLaws.Undecidability.Displays
