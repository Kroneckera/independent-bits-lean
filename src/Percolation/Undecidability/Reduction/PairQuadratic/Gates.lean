/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.List.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Percolation.Undecidability.Syntax.PairLabels

/-!
# Multiplication gates indexed by sorted monomials

Enumerate multisets of strictly increasing terminal pairs, grouped by degree.
Every monomial has a canonical representative, including repeated factors.
See `GUIDE.md` §10, quadratic inequalities in pair probabilities.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws
open scoped Percolation.Partitions

namespace Percolation

local notation "sortedPairs" => List.insertionSort (fun a b : ℕ × ℕ => toLex a ≤ toLex b)

/-- Test whether `e` can precede the head of `m` in lexicographic order. -/
def canPrepend (e : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | b :: _ => decide (toLex e ≤ toLex b)

/-- The list of all off-diagonal pairs `(i, j)` with `i < j < n`, in lexicographic order. -/
def offDiagPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter (fun j => decide (i < j))).map fun j => (i, j)

/-- One step extending nondecreasing lists of pairs by prepending a pair `≤` the head. -/
def extendNondecPairs (pairs : List (ℕ × ℕ)) (prev : List (List (ℕ × ℕ))) :
    List (List (ℕ × ℕ)) :=
  pairs.flatMap fun e =>
    (prev.filter (canPrepend e)).map fun m => e :: m

/-- All nondecreasing lists of length `k` drawn from `pairs`. -/
def nondecPairs (pairs : List (ℕ × ℕ)) : ℕ → List (List (ℕ × ℕ))
  | 0 => [[]]
  | k + 1 => extendNondecPairs pairs (nondecPairs pairs k)

/-- All multiplication gates for degree `2, …, D` on `n` labels. -/
def allPairGates (n D : ℕ) : List (List (ℕ × ℕ)) :=
  (List.range (D - 1)).flatMap fun s => nondecPairs (offDiagPairs n) (s + 2)

/-- The total number of labels produced by the degree-two pair compiler:
`n + 3 + 2 * (allPairGates n D).length`. -/
def pairQuadraticLabels (n D : ℕ) : ℕ :=
  n + 3 + 2 * (allPairGates n D).length

/-- The number of off-diagonal pairs is `n.choose 2`. -/
theorem length_offDiagPairs (n : ℕ) : (offDiagPairs n).length = n.choose 2 := by
  have hcount : ∀ i m : ℕ,
      ((List.range m).filter (fun j => decide (i < j))).length = m - (i + 1) := by
    intro i m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      have h1 : ([m].filter (fun j => decide (i < j))).length = if i < m then 1 else 0 := by
        split_ifs with h <;> simp [h]
      rw [h1]
      split_ifs <;> omega
  have hrefl : ∑ j ∈ Finset.range n, (n - 1 - j) = ∑ j ∈ Finset.range n, j :=
    Finset.sum_range_reflect (fun i => i) n
  have h2 : ∑ i ∈ Finset.range n, (n - (i + 1)) = ∑ i ∈ Finset.range n, i := by
    rw [← hrefl]
    apply Finset.sum_congr rfl
    intro i _
    omega
  unfold offDiagPairs
  rw [List.length_flatMap]
  simp only [List.length_map, hcount]
  change (∑ i ∈ Finset.range n, (n - (i + 1))) = _
  rw [h2, Finset.sum_range_id, Nat.choose_two_right]

/-- Membership in a gate level records its length, label range and ordering. -/
theorem mem_nondecPairs {pairs : List (ℕ × ℕ)} {k : ℕ} {m : List (ℕ × ℕ)} :
    m ∈ nondecPairs pairs k ↔ m.length = k ∧ (∀ x ∈ m, x ∈ pairs) ∧
      m.Pairwise (fun a b => toLex a ≤ toLex b) := by
  induction k generalizing m with
  | zero => cases m <;> simp [nondecPairs]
  | succ k ih =>
    cases m with
    | nil => simp [nondecPairs, extendNondecPairs]
    | cons e m =>
      simp only [nondecPairs, extendNondecPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.cons.injEq, exists_eq_right_right, ih,
        List.length_cons, Nat.succ.injEq, List.pairwise_cons, List.forall_mem_cons]
      have h : m.Pairwise (fun a b => toLex a ≤ toLex b) →
          (canPrepend e m = true ↔ ∀ b ∈ m, toLex e ≤ toLex b) := by
        cases m with
        | nil => simp [canPrepend]
        | cons b l =>
          intro hb
          simp only [canPrepend, decide_eq_true_eq, List.forall_mem_cons]
          exact ⟨fun he => ⟨he, fun a ha => he.trans ((List.pairwise_cons.mp hb).1 a ha)⟩,
            And.left⟩
      grind

private theorem extend_cons (e : ℕ × ℕ) (ps : List (ℕ × ℕ)) (L : List (List (ℕ × ℕ))) :
    extendNondecPairs (e :: ps) L =
      (L.filter (canPrepend e)).map (e :: ·) ++ extendNondecPairs ps L := by
  rw [extendNondecPairs, List.flatMap_cons]; rfl

private theorem extend_tail {e : ℕ × ℕ} {ps : List (ℕ × ℕ)}
    (h : ∀ x ∈ ps, toLex e < toLex x) (k : ℕ) :
    extendNondecPairs ps (nondecPairs (e :: ps) k) = extendNondecPairs ps (nondecPairs ps k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [nondecPairs, extend_cons, ih, ← nondecPairs]
    unfold extendNondecPairs
    refine List.flatMap_congr fun x hx => ?_
    rw [List.filter_append, List.filter_eq_nil_iff.mpr ?_, List.nil_append]
    intro a ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    simp [canPrepend, not_le.mpr (h x hx)]

private theorem length_nondecPairs_succ_cons (e : ℕ × ℕ) (ps : List (ℕ × ℕ))
    (h : ∀ x ∈ ps, toLex e < toLex x) (k : ℕ) :
    (nondecPairs (e :: ps) (k + 1)).length =
      (nondecPairs (e :: ps) k).length + (nondecPairs ps (k + 1)).length := by
  have hf : ((nondecPairs (e :: ps) k).filter (canPrepend e)) = nondecPairs (e :: ps) k := by
    refine List.filter_eq_self.mpr fun m hm => ?_
    cases m with
    | nil => rfl
    | cons a t =>
      have ha := (mem_nondecPairs.mp hm).2.1 a List.mem_cons_self
      rw [canPrepend, decide_eq_true_eq]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le_rfl
      · exact (h a ha).le
  rw [nondecPairs, extend_cons, hf, List.length_append, List.length_map, extend_tail h, nondecPairs]

/-- Counting nondecreasing lists over a strictly increasing list of pairs of length `m`:
level `k` has `(m + k - 1).choose k` entries. -/
private theorem length_nondecPairs :
    ∀ pairs : List (ℕ × ℕ), pairs.Pairwise (fun a b => toLex a < toLex b) →
      ∀ k, (nondecPairs pairs k).length = (pairs.length + k - 1).choose k := by
  intro pairs
  induction pairs with
  | nil =>
    intro _ k
    cases k with
    | zero => rfl
    | succ k =>
      rw [nondecPairs]
      simp only [extendNondecPairs, List.flatMap_nil, List.length_nil]
      have hlt : (0 + (k + 1) - 1) < k + 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]
  | cons e ps ih =>
    intro hs
    have hlt : ∀ x ∈ ps, toLex e < toLex x :=
      (List.pairwise_cons.1 hs).1
    have hps := ih (List.pairwise_cons.1 hs).2
    have key : ∀ k, (nondecPairs (e :: ps) k).length = (ps.length + k).choose k := by
      intro k
      induction k with
      | zero => simp [nondecPairs]
      | succ k ihk =>
        rw [length_nondecPairs_succ_cons e ps hlt k, ihk, hps (k + 1)]
        have h1 : ps.length + (k + 1) - 1 = ps.length + k := by omega
        rw [h1, show ps.length + (k + 1) = (ps.length + k) + 1 by omega, Nat.choose_succ_succ']
    intro k
    have hl : (e :: ps).length + k - 1 = ps.length + k := by
      simp only [List.length_cons]
      omega
    rw [hl]
    exact key k


private theorem pairwise_offDiagPairs (n : ℕ) :
    (offDiagPairs n).Pairwise (fun a b => toLex a < toLex b) := by
  rw [offDiagPairs, List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ (List.Pairwise.sublist List.filter_sublist
      (List.pairwise_lt_range (n := n)))
    intro a b hab
    exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, hab⟩)
  · refine List.Pairwise.imp ?_ (List.pairwise_lt_range (n := n))
    intro i j hij x hx y hy
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
    exact Prod.Lex.toLex_lt_toLex.mpr (.inl hij)

/-- Number of sorted monomials of a given degree, including degree zero. -/
theorem length_nondecPairs_offDiag (n k : ℕ) :
    (nondecPairs (offDiagPairs n) k).length = (n.choose 2 + k - 1).choose k := by
  rw [length_nondecPairs _ (pairwise_offDiagPairs n), length_offDiagPairs]

/-- Exact label count formula `n + 3 + 2 * ∑_{j ∈ Icc 2 D} (n.choose 2 + j - 1).choose j`. -/
theorem pairQuadraticLabels_eq (n D : ℕ) :
    pairQuadraticLabels n D =
      n + 3 + 2 * ∑ j ∈ Finset.Icc 2 D, (n.choose 2 + j - 1).choose j := by
  unfold pairQuadraticLabels allPairGates
  congr 2
  rw [List.length_flatMap]
  change (∑ s ∈ Finset.range (D - 1), (nondecPairs (offDiagPairs n) (s + 2)).length) = _
  simp only [length_nondecPairs_offDiag]
  refine Finset.sum_bij (fun s _ => s + 2) ?_ (fun _ _ _ _ _ => by omega) ?_ (fun _ _ => rfl)
  · intro s hs; rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨j - 2, Finset.mem_range.mpr (by omega), by omega⟩

/-- Membership in the ordered alphabet. -/
@[simp] theorem mem_offDiagPairs {n : ℕ} (e : ℕ × ℕ) :
    e ∈ offDiagPairs n ↔ e.1 < e.2 ∧ e.2 < n := by
  simp only [offDiagPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i, -, j, ⟨hj, hij⟩, rfl⟩
    exact ⟨hij, hj⟩
  · rintro ⟨h1, h2⟩
    exact ⟨e.1, by omega, e.2, ⟨h2, h1⟩, rfl⟩


/-- Every sorted monomial of a supported degree occurs in the gate table. -/
theorem sortedPairs_mem_allPairGates {n D : ℕ} {l : List (ℕ × ℕ)}
    (hl : ∀ e ∈ l, e.1 < e.2 ∧ e.2 < n) (h2 : 2 ≤ l.length) (hD : l.length ≤ D) :
    sortedPairs l ∈ allPairGates n D := by
  let r := fun a b : ℕ × ℕ => toLex a ≤ toLex b
  let _ : Std.Total r := ⟨fun a b => le_total (toLex a) (toLex b)⟩
  let _ : IsTrans _ r := ⟨fun _ _ _ => le_trans⟩
  refine List.mem_flatMap.mpr ⟨l.length - 2, List.mem_range.mpr (by omega),
    mem_nondecPairs.mpr ⟨by rw [List.length_insertionSort]; omega, fun e he => ?_,
      List.pairwise_insertionSort r l⟩⟩
  exact (mem_offDiagPairs e).mpr (hl e ((List.mem_insertionSort _).mp he))

/-- Every gate has between `2` and `D` factors, all of them off-diagonal pairs of `n` labels. -/
theorem mem_allPairGates_bounds {n D : ℕ} {g : List (ℕ × ℕ)}
    (hg : g ∈ allPairGates n D) :
    2 ≤ g.length ∧ g.length ≤ D ∧ ∀ e ∈ g, e.1 < e.2 ∧ e.2 < n := by
  unfold allPairGates at hg
  obtain ⟨s, hs, hg⟩ := List.mem_flatMap.1 hg
  rw [List.mem_range] at hs
  obtain ⟨hlen, hp, -⟩ := mem_nondecPairs.mp hg
  exact ⟨by omega, by omega, fun e he => (mem_offDiagPairs e).mp (hp e he)⟩

end Percolation
