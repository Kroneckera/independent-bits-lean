/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.SmallDefinable.Encoding
public import Percolation.Undecidability.Definability.PositivePrimitive

/-!
# Defining the integers with the laws of site networks

See `GUIDE.md` §10. An embedding of the two terminals for each of the eighteen ports
transports the reciprocal spectrum to any larger finite set.
-/

@[expose] public section

open Percolation.SmallDefinable.SiteRuler36Formula
open scoped Percolation.Partitions

namespace Percolation

variable {T : Type*} [Finite T] {V : Set (Setoid T → ℝ)}

/-- The positive integral reciprocals are definable from any intermediate set of site laws. -/
theorem isDefinableFrom_inv_natCast_siteLaws (hT : 36 ≤ Nat.card T)
    (h₁ : siteLaws T ⊆ V) (h₂ : V ⊆ closure (siteLaws T)) :
    IsDefinableFrom V {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = (k : ℝ)⁻¹} := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_fin_of_le_natCard hT
  have h : Fintype.card (Fin 18 × Bool) = 36 := by simp
  let ι := (Fintype.equivFinOfCardEq h).toEmbedding.trans f
  exact ⟨spectrum ι, holds_spectrum_iff ι h₁ h₂⟩

/-- On at least 36 terminals every intermediate set of site laws defines the integers. -/
theorem isDefinableFrom_intCast_siteLaws (hT : 36 ≤ Nat.card T)
    (h₁ : siteLaws T ⊆ V) (h₂ : V ⊆ closure (siteLaws T)) :
    IsDefinableFrom V (Set.range ((↑) : ℤ → ℝ)) :=
  (isDefinableFrom_inv_natCast_siteLaws hT h₁ h₂).intCast

/-- No intermediate set of site laws on at least 36 terminals is semialgebraic. -/
theorem not_isSemialgebraicSet_of_siteLaws_subset (hT : 36 ≤ Nat.card T)
    (h₁ : siteLaws T ⊆ V) (h₂ : V ⊆ closure (siteLaws T)) : ¬IsSemialgebraicSet ℝ V :=
  (isDefinableFrom_inv_natCast_siteLaws hT h₁ h₂).not_isSemialgebraicSet

/-- Validity for all assignments in the expanded ordered real field is undecidable. -/
theorem not_computablePred_setFormula_holds_siteLaws (hT : 36 ≤ Nat.card T)
    (h₁ : siteLaws T ⊆ V) (h₂ : V ⊆ closure (siteLaws T)) :
    ¬ComputablePred fun φ : SetFormula => ∀ env : ℕ → ℝ, φ.Holds V env :=
  (isDefinableFrom_inv_natCast_siteLaws hT h₁ h₂).not_computablePred_holds

end Percolation
