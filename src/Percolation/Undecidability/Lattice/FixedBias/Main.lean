/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.NineUnknowns
public import Percolation.Lattice.Subcritical.Expansion.Main
public import Percolation.Undecidability.Lattice.FixedBias.MixedRuler.Main
public import Percolation.Undecidability.Lattice.FixedBias.Packed.Main
public import Percolation.Undecidability.Reduction.Equations
public import Percolation.Undecidability.Syntax.PairLabels

/-!
# From the kernel compilers to fixed-bias reductions

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open PosetLaws

namespace Percolation.Lattice

/-- The lattice label condition agrees with the condition for general pair polynomials. -/
theorem usesLabels_iff_pairLabels {N : ℕ} {G : PolyList (ℕ × ℕ)} :
    Lattice.UsesLabels N G ↔ Percolation.UsesLabels N G := Iff.rfl

/-- The value assigned to a pair by a translation-invariant kernel. -/
theorem pairReadingK_apply {d : ℕ} (K : Site d → ℝ) (x : ℕ → Site d) (i j : ℕ) :
    pairReadingK K x (i, j) = K (x j - x i) := rfl

/-- The bond reading at an ordered pair. -/
theorem pairReading_apply {d : ℕ} (p : unitInterval) (x : ℕ → Site d) (i j : ℕ) :
    pairReading p x (i, j) = twoPoint p (x i) (x j) := rfl

/-- A diagonal label reads one, independently of the placement. -/
@[simp] theorem pairReading_self {d : ℕ} (p : unitInterval) (x : ℕ → Site d) (i : ℕ) :
    pairReading p x (i, i) = 1 := twoPoint_self p (x i)

/-- Validity is nonnegativity at every placement. -/
theorem valid_iff {d : ℕ} {p : unitInterval} {G : PolyList (ℕ × ℕ)} :
    Valid d p G ↔ ∀ x : ℕ → Site d, 0 ≤ G.eval (pairReading p x) := Iff.rfl

/-- Kernel readings at the bond kernel coincide with bond readings. -/
theorem pairReadingK_twoPoint {d : ℕ} (p : unitInterval) (x : ℕ → Site d) :
    pairReadingK (twoPoint p 0) x = pairReading p x := by
  funext e
  exact (twoPoint_eq_zero_sub p _ _).symm

/-- Failure of validity is witnessed by a strictly negative kernel reading. -/
theorem not_valid_iff_exists_pairReadingK {d : ℕ} {p : unitInterval} {G : PolyList (ℕ × ℕ)} :
    ¬Valid d p G ↔ ∃ x : ℕ → Site d, G.eval (pairReadingK (twoPoint p 0) x) < 0 := by
  simp only [Valid, not_forall, not_le, pairReadingK_twoPoint]

namespace FixedBias

/-- The mixed ruler gives a degree bound independent of the kernel. -/
theorem exists_mixedRuler_compiler {d b g : ℕ} {p : unitInterval} (hd : 2 ≤ d) (hb : 1 ≤ b)
    (hp : 0 < p) (hpc : p < criticalBias d) :
    ∃ F : PolyList ℕ → PolyList (ℕ × ℕ), Computable F ∧
      ∀ P : PolyList ℕ, P.UsesOnly {i | i < b} → P.degree ≤ g →
        UsesLabels (b + 4) (F P) ∧ (F P).degree ≤ b + 2 * max g 3 + 4 ∧
          (¬Valid d p (F P) ↔ P.HasPosRoot) := by
  obtain ⟨E, -⟩ := bondKernelExpansion hd hp hpc
  simp only [not_valid_iff_exists_pairReadingK]
  exact MixedRuler.exists_compiler hd E hb

/-- The packed construction uses rank three in dimension three and rank two elsewhere. -/
theorem exists_packed_encoding {d : ℕ} {p : unitInterval} (hd : 2 ≤ d)
    (hp : 0 < p) (hpc : p < criticalBias d) :
    ∃ D, EncodesEquations (if d = 2 then 10 else if d = 3 then 11 else 12) D
      fun G => ¬Valid d p G := by
  obtain ⟨E, -⟩ := bondKernelExpansion hd hp hpc
  obtain ⟨g, Q, hQ, h⟩ := PolyList.exists_computable_nine_unknowns
  obtain ⟨D, F, hF, hFQ⟩ := Packed.exists_compiler hd E (by decide : 1 ≤ 9) (Nat.succ_pos g)
  refine ⟨D, F ∘ Q, hF.comp hQ, fun P => ?_⟩
  obtain ⟨hb, hg, hP⟩ := h P
  obtain ⟨hlabels, hdeg, he⟩ := hFQ _ hb (Nat.le_succ_of_le hg)
  exact ⟨hlabels, hdeg, not_valid_iff_exists_pairReadingK.trans (he.trans hP)⟩

end FixedBias
end Percolation.Lattice

namespace Percolation

open Percolation.Lattice

/-- Reductions at each positive subcritical bias. -/
theorem fixedBiasPairReduction : FixedBiasPairReduction :=
  ⟨fun _ _ _ _ hd hb hp hpc => FixedBias.exists_mixedRuler_compiler hd hb hp hpc,
    fun _ _ hd hp hpc => FixedBias.exists_packed_encoding hd hp hpc⟩

/-- Thirteen labels with a degree bound independent of both dimension and bias. -/
theorem encodesEquations_thirteen : ∃ D₀, ∀ (d : ℕ) (p : unitInterval), 2 ≤ d → 0 < p →
    p < criticalBias d → EncodesEquations 13 D₀ fun G => ¬Valid d p G := by
  obtain ⟨g, Q, hQ, h⟩ := PolyList.exists_computable_nine_unknowns
  refine ⟨9 + 2 * max g 3 + 4, fun d p hd hp hpc => ?_⟩
  obtain ⟨F, hF, hFQ⟩ := fixedBiasPairReduction.1 d 9 g p hd (by decide) hp hpc
  refine ⟨F ∘ Q, hF.comp hQ, fun P => ?_⟩
  obtain ⟨hb, hg, hP⟩ := h P
  obtain ⟨hlabels, hdeg, he⟩ := hFQ _ hb hg
  exact ⟨hlabels, hdeg, he.trans hP⟩

/-- Explicit joint bounds from the universal pair of degree four in 58 unknowns. -/
theorem encodesEquations_sixtyTwo_seventy {d : ℕ} {p : unitInterval} (hd : 2 ≤ d)
    (hp : 0 < p) (hpc : p < criticalBias d) :
    EncodesEquations 62 70 fun G => ¬Valid d p G := by
  obtain ⟨F, hF, h⟩ := fixedBiasPairReduction.1 d 58 4 p hd (by decide) hp hpc
  obtain ⟨Q, hQ, hbound, hroot⟩ := equationsUniversal_fiftyEight _ Nat.Partrec.Code.rePred_haltSet
  obtain ⟨c, hc, hhalt⟩ := PolyList.rePred_hasPosRoot.manyOneReducible_haltSet
  refine ⟨F ∘ Q ∘ c, hF.comp (hQ.comp hc), fun P => ?_⟩
  obtain ⟨hb, hg⟩ := hbound (c P)
  obtain ⟨hlabels, hdeg, he⟩ := h _ hb hg
  exact ⟨hlabels, hdeg, he.trans ((hhalt P).trans (hroot _)).symm⟩

end Percolation
