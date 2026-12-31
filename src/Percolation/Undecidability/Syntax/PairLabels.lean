/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Primrec.List
public import PosetLaws.Syntax.PolyList
public import Percolation.Law.Probability.Defs

/-!
# Pair labels and padded readings

See `GUIDE.md` §10. Uniform algorithms on variable numbers of terminals use natural-number
labels. A polynomial supported on the upper triangle has a canonical finite relabelling.
-/

@[expose] public section

open PosetLaws
open scoped Percolation.Partitions

namespace Percolation

/-- Increasing pairs of labels strictly below `n`. -/
def labelPairs (n : ℕ) : Set (ℕ × ℕ) := {e | e.1 < e.2 ∧ e.2 < n}

/-- The inequalities characterizing an admissible pair. -/
@[simp] theorem mem_labelPairs {n : ℕ} {e : ℕ × ℕ} :
    e ∈ labelPairs n ↔ e.1 < e.2 ∧ e.2 < n := Iff.rfl

/-- All variables of `Q` are increasing pairs of labels below `n`. -/
def UsesLabels (n : ℕ) (Q : PolyList (ℕ × ℕ)) : Prop := Q.UsesOnly (labelPairs n)

/-- Check the two inequalities on every factor of every monomial. -/
theorem usesLabels_iff {n : ℕ} {Q : PolyList (ℕ × ℕ)} :
    UsesLabels n Q ↔ ∀ t ∈ Q, ∀ e ∈ t.2, e.1 < e.2 ∧ e.2 < n := Iff.rfl

/-- Increasing the label budget preserves admissibility. -/
theorem UsesLabels.mono {m n : ℕ} {Q : PolyList (ℕ × ℕ)} (h : m ≤ n) (hQ : UsesLabels m Q) :
    UsesLabels n Q := fun t ht e he =>
  ⟨(hQ t ht e he).1, (hQ t ht e he).2.trans_le h⟩

/-- `UsesLabels` is primitive recursive in `(n, Q)`. -/
theorem primrecPred_usesLabels :
    PrimrecPred fun x : ℕ × PolyList (ℕ × ℕ) => UsesLabels x.1 x.2 := by
  have he : PrimrecRel fun (e : ℕ × ℕ) (n : ℕ) => e.1 < e.2 ∧ e.2 < n :=
    (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)).and
      (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have ht : PrimrecRel fun (t : ℤ × List (ℕ × ℕ)) (n : ℕ) => ∀ e ∈ t.2, e.1 < e.2 ∧ e.2 < n :=
    he.forall_mem_list.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact ht.forall_mem_list.comp Primrec.snd Primrec.fst


/-- The pair connection probabilities of a law `μ` on `Fin n`, extended by `0` outside
`{0, …, n - 1}²`. -/
noncomputable def pairConn {n : ℕ} (μ : Setoid (Fin n) → ℝ) (e : ℕ × ℕ) : ℝ :=
  if h : e.1 < n ∧ e.2 < n then connProb μ ⟨e.1, h.1⟩ ⟨e.2, h.2⟩ else 0

/-- Unfolding of `pairConn` on valid indices. -/
theorem pairConn_of_lt {n : ℕ} (μ : Setoid (Fin n) → ℝ) {i j : ℕ} (hi : i < n) (hj : j < n) :
    pairConn μ (i, j) = connProb μ ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [pairConn, hi, hj]

/-- `pairConn` is continuous in the law. -/
theorem continuous_pairConn {n : ℕ} (e : ℕ × ℕ) :
    Continuous fun μ : Setoid (Fin n) → ℝ => pairConn μ e := by
  unfold pairConn
  split_ifs
  · exact continuous_connProb _ _
  · exact continuous_const

/-- Map a pair of natural numbers to a pair of residues. -/
def toFinPair (n : ℕ) [NeZero n] (e : ℕ × ℕ) : Fin n × Fin n :=
  (Fin.ofNat n e.1, Fin.ofNat n e.2)

/-- Converting labels to a fixed nonempty finite alphabet is primitive recursive. -/
theorem primrec_toFinPair (n : ℕ) [NeZero n] : Primrec (toFinPair n) := by
  have h : Primrec fun k : ℕ => Fin.ofNat n k :=
    Primrec.fin_val_iff.1 ((Primrec.nat_mod.comp Primrec.id (Primrec.const n)).of_eq fun k => rfl)
  exact (h.comp Primrec.fst).pair (h.comp Primrec.snd)

/-- On admissible pairs, converting to finite labels preserves the two values. -/
theorem toFinPair_of_mem {n : ℕ} [NeZero n] {e : ℕ × ℕ} (h : e ∈ labelPairs n) :
    toFinPair n e = (⟨e.1, h.1.trans h.2⟩, ⟨e.2, h.2⟩) := by
  simp [toFinPair, Fin.ofNat, Nat.mod_eq_of_lt (h.1.trans h.2), Nat.mod_eq_of_lt h.2]

end Percolation
