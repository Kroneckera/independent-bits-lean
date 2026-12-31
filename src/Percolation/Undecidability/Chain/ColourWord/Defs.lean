/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Increments
public import Percolation.Tools.Analysis.MidpointQuantization.Stability
public import Percolation.Tools.Combinatorics.WordCode.Integer

/-!
# Midpoint and colour tests on the serial face

See `GUIDE.md` §10. The midpoint test is common to both reductions. The colour test adds
primitive contrasts and the total capacity of three channels. Its eight nonconstant moment
coordinates use the binomial change of origin from cell midpoints to integer indices.
-/

@[expose] public section

namespace Percolation.BondChain

open Finset WordCode

/-- Sort a triple of distinct probe labels, preserving its unordered middle block. -/
theorem exists_sorted_triple {i j l : Fin 4} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ a b c : Fin 4, a < b ∧ b < c ∧ ({i, j, l} : Finset (Fin 4)) = {a, b, c} := by
  have place (a b c : Fin 4) (hab : a < b) (hac : a ≠ c) (hbc : b ≠ c) :
      ∃ u v w : Fin 4, u < v ∧ v < w ∧ ({a, b, c} : Finset (Fin 4)) = {u, v, w} := by
    rcases lt_or_gt_of_ne hbc with h | h
    · exact ⟨a, b, c, hab, h, rfl⟩
    rw [show ({b, c} : Finset (Fin 4)) = {c, b} from pair_comm _ _]
    rcases lt_or_gt_of_ne hac with h' | h'
    · exact ⟨a, c, b, h', h, rfl⟩
    · exact ⟨c, a, b, h', hab, insert_comm ..⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact place i j l h hil hjl
  · rw [insert_comm i j]
    exact place j i l h hjl hil

/-- Center and rescale the weighted increments of one profile to read an index moment. -/
noncomputable def scalarColourMoment (x : Fin 4 → ℝ → ℝ) (s : ℝ) (j : Fin 4) (r : ℕ) : ℝ :=
  (6 / s ^ 3) * ∑ d ∈ Finset.range (r + 1),
    ((Nat.choose r d : ℕ) : ℝ) * (-1 / 2 : ℝ) ^ (r - d) * s ^ (-(d : ℤ)) *
      (weightedInc x j (avoidSubset j d) - midpointWeightedInc d s)

/-- Nine-coordinate network word reading `ẑ(μ, s) = (1 / s, (N̂_{1, r}), (N̂_{2, r}))`, matching
the coordinate order of `WordCode.wordReadings`. -/
noncomputable def netWordReadings (μ : Setoid (Fin 8) → ℝ) (s : ℝ) : Fin 9 → ℝ
  | ⟨0, _⟩ => 1 / s
  | ⟨1, _⟩ => netColourMoment μ s 1 0
  | ⟨2, _⟩ => netColourMoment μ s 1 1
  | ⟨3, _⟩ => netColourMoment μ s 1 2
  | ⟨4, _⟩ => netColourMoment μ s 1 3
  | ⟨5, _⟩ => netColourMoment μ s 2 0
  | ⟨6, _⟩ => netColourMoment μ s 2 1
  | ⟨7, _⟩ => netColourMoment μ s 2 2
  | ⟨8, _⟩ => netColourMoment μ s 2 3

/-- Common discrepancies of the mixed first moments and the middle triples. -/
noncomputable def midpointResiduals (μ : Setoid (Fin 8) → ℝ) (s : ℝ) : List ℝ :=
  baseResidualList μ ++
  ((Finset.univ : Finset (Finset (Fin 4))).filter Finset.Nonempty).toList.map
    (fun B => leftRow μ B - midpointMoment B.card s) ++
  (((Finset.univ : Finset (Fin 4)).product
    ((Finset.univ : Finset (Fin 4)).product Finset.univ)).filter
    (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)).toList.map
    (fun t => middleRow μ {t.1, t.2.1, t.2.2} - targetD 3 s)

/-- Discrepancies of the three-colour test. -/
noncomputable def colourWordResiduals (μ : Setoid (Fin 8) → ℝ) (s : ℝ) : List ℝ :=
  midpointResiduals μ s ++
  (((Finset.univ : Finset (Fin 4)).product
    ((Finset.univ : Finset (Fin 4)).product Finset.univ)).filter
    (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 < t.2.2)).toList.map
    (fun t => contrastRow μ t.1 t.2.1 t.2.2) ++
  [screenRow μ 0 ∅ ∅ - targetD 1 s,
   screenRow μ 1 ∅ ∅ + screenRow μ 2 ∅ ∅ + screenRow μ 3 ∅ ∅ -
     (3 * targetD 1 s + s ^ 2 / 2 - s ^ 3 / 3)]

namespace ColourWord

/-- Midpoint of the cell with index `l`. -/
noncomputable def center {k : ℕ} (l : Fin k) : ℝ := ((l.val : ℝ) + 1 / 2) / k

/-- The midpoint lies in the unit interval. -/
theorem center_mem {k : ℕ} (l : Fin k) : center l ∈ Set.Icc (0 : ℝ) 1 := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt l.isLt)
  have h : (l.val : ℝ) + 1 ≤ k := by exact_mod_cast l.isLt
  exact ⟨by unfold center; positivity, (div_le_one hk).mpr (by linarith only [h])⟩

/-- The maximal ordered increment allowed by the two neighbouring cell means. -/
noncomputable def capacity {k : ℕ} (l : Fin k) : ℝ := (wordWeight k l.val : ℝ) / (6 * k)

/-- The contribution of cell `l` to channel `j` in the word `w`. -/
noncomputable def signal {k : ℕ} (w : Fin k → ℕ) (j : Fin 4) (l : Fin k) : ℝ :=
  if w l = j.val + 1 then capacity l else 0

/-- The excess over the uniform midpoint increment predicted by a word. -/
noncomputable def excess {k : ℕ} (w : Fin k → ℕ) (j : Fin 4) (d : ℕ) : ℝ :=
  (∑ l, signal w j l * center l ^ d) / (k : ℝ) ^ 2

/-- At degree zero the midpoint increment is the unweighted target. -/
@[simp] theorem midpointWeightedInc_zero (s : ℝ) : midpointWeightedInc 0 s = targetD 1 s := by
  rw [midpointWeightedInc, midpointMoment_zero, midpointMoment_two, targetD]
  ring

variable {k : ℕ}

/-- The left allowance is halved at the initial boundary. -/
noncomputable def leftSpan (l : Fin k) : ℝ := if l.val = 0 then 1 / (2 * k) else 1 / k

/-- The right allowance is halved at the final boundary. -/
noncomputable def rightSpan (l : Fin k) : ℝ := if l.val + 1 = k then 1 / (2 * k) else 1 / k

/-- Number of the six pieces at the lower height. -/
def splitAt (l : Fin k) : ℕ := if l.val = 0 then 4 else if l.val + 1 = k then 2 else 3

/-- Value of a channel on one of the six equal subintervals. -/
noncomputable def height (w : Fin k → ℕ) (l : Fin k) (i : Fin 4) (p : Fin 6) : ℝ :=
  if w l = i.val + 1 then
    if p.val < splitAt l then center l - leftSpan l else center l + rightSpan l
  else center l

end ColourWord

/-- The six-piece equal-grid array for a colour word. -/
noncomputable def colourWordGrid {k : ℕ} (w : Fin k → ℕ) (i : Fin 4) (r : Fin (6 * k)) : ℝ :=
  ColourWord.height w ⟨r.val / 6, by omega⟩ i ⟨r.val % 6, by omega⟩

end Percolation.BondChain
