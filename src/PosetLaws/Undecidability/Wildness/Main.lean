/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Combinatorics.CentralBinom
public import PosetLaws.Undecidability.FourPortPrice.Representation
public import PosetLaws.Undecidability.Wildness.Approximation
public import PosetLaws.Undecidability.Wildness.Converse
public import PosetLaws.Undecidability.Wildness.Decoder
public import PosetLaws.Undecidability.Wildness.FiftyFive
public import PosetLaws.Undecidability.Wildness.Reading
public import PosetLaws.Undecidability.Wildness.Sampler
public import PosetLaws.Undecidability.Wildness.TableRE

/-!
# The fixed-quadratic readers

One fixed rational quadratic on the laws of a Boolean cube reads all effectively open sets and all
partial computable functions (the statements are in `Wildness/Statements`, the outline in GUIDE.md
§11).

* `generalReader`: every representation of the tuples of the fixed table and every admissible
  dimension `d` give a fixed-quadratic reader on `B_(d+15)`. The dilated cap sampler gives an
  objective with `ReaderData` (`exists_readerData`), and the readers prove their statements from
  these data (`ReaderData.isFixedQuadraticReader`).
* The tuples of the fixed table are computably enumerable (`rePred_mem_tableTuples_fixedTable`), so
  they have a representation (`FourPortPrice.exists_representation`), and some dimension is
  admissible for it by the central binomial bound: `fixedQuadraticReader`. With Jones's universal
  pair `(58, 4)` the dimension `40` is admissible: `fixedQuadraticReaderFiftyFive`.
* `dilatedExcessReading` is the part of the statements on the two caps.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Wildness FourPortPrice GateMachine

/-- An objective with reader data for the fixed table is a fixed-quadratic reader with
`τ = 2^(-d-2)` and `M = 131076`. -/
theorem Wildness.ReaderData.isFixedQuadraticReader {d : ℕ} {f : MvPolynomial (Cube (d + 15)) ℚ}
    {c ξ : ℚ} {C K : ℝ} {S : ℕ → Record → ℕ} (hR : ReaderData fixedTable d f c ξ C K S) :
    IsFixedQuadraticReader (d + 15) ((2 : ℝ) ^ (-(d + 2 : ℤ))) 131076 f c :=
  ⟨hR.totalDegree_le, hR.pos, hR.capMax_zero, hR.capSup_eq, hR.baselineFlat, hR.positiveLoci,
    hR.approximation, hR.approximationConverse, hR.exists_reading,
    oneCapDecoder (by norm_num) hR.pos⟩

/-- **The general reader.** For every representation `E₀` of the tuples of the fixed table and
every dimension `d` admissible for the price program of the charged representation of `E₀`, there
are a rational quadratic `f` in the atom masses of `B_(d+15)` and a rational `c` satisfying the
statements of the fixed-quadratic reader with `τ = 2^(-d-2)` and `M = 131076`. -/
theorem generalReader {E₀ : Representation} (hE₀ : E₀.Represents (tableTuples fixedTable)) {d : ℕ}
    (hd : AdmissibleDim d E₀.charge.priceDisplays) :
    ∃ (f : MvPolynomial (Cube (d + 15)) ℚ) (c : ℚ),
      IsFixedQuadraticReader (d + 15) ((2 : ℝ) ^ (-(d + 2 : ℤ))) 131076 f c := by
  obtain ⟨f, c, ξ, C, K, hR⟩ := exists_readerData hE₀ hd
  exact ⟨f, c, hR.isFixedQuadraticReader⟩

/-- **One fixed quadratic reads all effectively open sets and all partial computable functions**:
for some `d`, on `B_(d+15)`. -/
theorem fixedQuadraticReader : FixedQuadraticReader := by
  obtain ⟨E, hE⟩ := exists_representation rePred_mem_tableTuples_fixedTable
  obtain ⟨d, hd⟩ := Nat.exists_even_four_mul_sq_mul_le_choose E.charge.priceDisplays
  exact ⟨d, generalReader hE hd⟩

/-- **One fixed quadratic on 55 output bits reads all effectively open sets and all partial
computable functions**: `m = 55`, `τ = 2^(-42)`, `M = 131076`. -/
theorem fixedQuadraticReaderFiftyFive : FixedQuadraticReaderFiftyFive := by
  obtain ⟨E, hE, hd⟩ := exists_representation_admissibleDim_forty rePred_mem_tableTuples_fixedTable
  have h := generalReader hE hd
  rwa [show (2 : ℝ) ^ (-(((40 : ℕ) : ℤ) + 2)) = 2 ^ (-42 : ℤ) by norm_num] at h

/-- **The dilated excess of one fixed quadratic reads all partial computable functions** at two
caps. -/
theorem dilatedExcessReading : DilatedExcessReading := by
  obtain ⟨d, f, c, h⟩ := fixedQuadraticReader
  exact ⟨d, f, h.totalDegree_le, h.capMax_zero, h.capSup_eq, h.baseline,
    h.reading.imp fun _ h => h.1⟩

end PosetLaws.Undecidability
