/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Step.Monitor
public import Percolation.Undecidability.Pair.Bond.Step.Subst
public import Percolation.Undecidability.Pair.Bond.Step.Sound.Main
public import Percolation.Undecidability.Pair.Bond.Step.Complete.Main

/-!
# Elimination of one prescribed marginal

The chart is tested on an exact face. Two additional monitors remove the zero constraints.
See `GUIDE.md` §10, bond pair probabilities.
-/

@[expose] public section

open PosetLaws
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation.BondPair

/-- A primitive recursive step eliminates the leading marginal in favour of two smaller ones.
Its degree bound is uniform in the input coefficients. -/
theorem exists_arityStep (G : StepGeom) (D : ℕ) :
    ∃ (D' : ℕ) (F : PolyList (MargVar G.msIn) → PolyList (MargVar G.msOut)),
      Primrec F ∧ ∀ P, P.degree ≤ D → (F P).degree ≤ D' ∧
        (IsPosSomewhere G.msOut (F P) ↔ IsPosSomewhere G.msIn P) := by
  obtain ⟨T⟩ := exists_stepTemplate G
  obtain ⟨ε, C, hε, hC, hs⟩ := T.exists_step_sound
  obtain ⟨D₁, F, E, k, hF, hk, he, hf⟩ := T.exists_chart_compiler hε D
  have he₀ (μ : G.PreLaw) : T.pathError μ ≤ E.eval (evalMarg G.msPre μ) := by
    rw [he]
    exact le_mul_of_one_le_left (T.pathError_nonneg _) (Nat.one_le_cast.mpr hk)
  obtain ⟨D₂, M, hM, hm⟩ := G.exists_monitor D₁ E
    (fun μ _ => (T.pathError_nonneg μ).trans (he₀ μ)) C hC
  refine ⟨D₂, M ∘ F, hM.comp hF, fun P hd => ?_⟩
  obtain ⟨hd', ht⟩ := hf P hd
  obtain ⟨hdeg, h₁, h₂⟩ := hm (F P) hd'
  refine ⟨hdeg, ?_, ?_⟩
  · intro hp
    have hb (μ) (hμ : μ ∈ bondLaws (Fin G.n₀)) (h : 0 < (F P).eval (evalMarg G.msPre μ)) :=
      (hs D P hd μ hμ ((ht μ hμ).mp h)).1.trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (he₀ μ)) hC.le)
    obtain ⟨μ, hμ, hz, h⟩ := h₁ hb hp
    exact ⟨_, lawComap_mem_bondLaws G.oldEmb hμ, (hs D P hd μ hμ ((ht μ hμ).mp h)).2 hz⟩
  · intro hp
    obtain ⟨μ, hμ, hz, h⟩ := T.step_complete ε D hp
    exact h₂ ⟨μ, hμ, by rw [he, hz, mul_zero], (ht μ hμ).mpr h⟩

end Percolation.BondPair
