/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.OpenRank.Basic
public import Percolation.Influence.Clock.Scan.PrefixExhaust
public import Percolation.Tools.Probability.HybridExpLaw
public import Percolation.Tools.Probability.MarkedPoisson.MinMark

/-!
# A component scan on the occupation cube

The choice of each bond depends only on previous occupancy answers. The marks determine
how much of the queried intervals was read, but not which intervals were queried. We store
these two parts separately. The component rank counts initial classes, not vertices.
See `GUIDE.md` §11.6, rank payment on the ordinary clock.
-/

@[expose] public section

open BernoulliCube Finset ProbabilityTheory

namespace Percolation.Influence.BondExponent

open Clock

/-- Rank cutoff for the small-component estimate. -/
noncomputable def bKStar : ℕ := ⌈(5 / 100 : ℝ) ^ 2 * Real.exp 20⌉₊

/-- The discovery cap is positive. -/
theorem bKStar_pos : 0 < bKStar := Nat.ceil_pos.mpr (by positivity)

/-- The ceiling adds less than one to the unrounded cutoff. -/
theorem bKStar_lt : (bKStar : ℝ) < (5 / 100 : ℝ) ^ 2 * Real.exp 20 + 1 :=
  Nat.ceil_lt_add_one (by positivity)

variable {V E : Type*} [Fintype V]

namespace Scan

/-- Outcome before assigning lengths to the queried intervals. -/
structure Trace (V E : Type*) where
  /-- The final reached set. -/
  reached : Finset V
  /-- Number of occupied edges read. -/
  hits : ℕ
  /-- Edges queried, excluding the edges already processed at entry. -/
  queried : Finset E

variable (G : Network V E) (eqv : Setoid V) [Fintype E] [DecidableEq E]

open Classical in
/-- First unread boundary edge in the fixed enumeration of the edge type. -/
noncomputable def nextEdge (S : Finset V) (D : Finset E) : Option E :=
  let A := univ.filter fun e => e ∉ D ∧ (∃ x ∈ G.members e, x ∈ S) ∧
    (∃ y ∈ G.members e, y ∉ S)
  if h : A.Nonempty then some (A.exists_min_image (Fintype.equivFin E) h).choose else none

omit [Fintype V] in
/-- A selected edge is fresh and crosses the boundary. -/
theorem nextEdge_some {S : Finset V} {D : Finset E} {e : E} (he : nextEdge G S D = some e) :
    e ∉ D ∧ (∃ x ∈ G.members e, x ∈ S) ∧ (∃ y ∈ G.members e, y ∉ S) := by
  classical
  unfold nextEdge at he
  dsimp only at he
  split at he
  · rename_i h
    cases Option.some.inj he
    exact (mem_filter.mp (exists_min_image _ (Fintype.equivFin E) h).choose_spec.1).2
  · contradiction

omit [Fintype V] in
/-- If the rule stops, every unread incident edge lies entirely inside the reached set. -/
theorem nextEdge_none {S : Finset V} {D : Finset E} (h : nextEdge G S D = none) {e : E}
    (he : e ∉ D) (hi : ∃ x ∈ G.members e, x ∈ S) : G.members e ⊆ S := by
  classical
  intro y hy
  by_contra hn
  unfold nextEdge at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i ha
    exact ha ⟨e, mem_filter.mpr ⟨mem_univ _, he, hi, y, hy, hn⟩⟩

open Classical in
/-- Read at most `n` further edges, stopping also at the `k`-th discovery. -/
noncomputable def run (ω : E → Bool) : ℕ → ℕ → Finset V → Finset E → Trace V E
  | 0, _, S, _ => ⟨S, 0, ∅⟩
  | _ + 1, 0, S, _ => ⟨S, 0, ∅⟩
  | n + 1, k + 1, S, D =>
    match nextEdge G S D with
    | none => ⟨S, 0, ∅⟩
    | some e =>
      if ω e then
        let z := run ω n k (scanExpand G eqv S e) (insert e D)
        ⟨z.reached, z.hits + 1, insert e z.queried⟩
      else
        let z := run ω n (k + 1) S (insert e D)
        ⟨z.reached, z.hits, insert e z.queried⟩

open Classical in
/-- Start with one initial class and enough fuel to examine every edge once. -/
noncomputable def search (ω : E → Bool) (v : V) (k : ℕ) : Trace V E :=
  run G eqv ω (Fintype.card E) k (univ.filter fun w => eqv v w) ∅

/-- The length read up to the first arrival, or the whole length if there is none.
The lower clipping extends the formula to arbitrary real inputs outside the mark cube. -/
noncomputable def length (r : E → ℝ) (w : List (E × ℝ)) (Q : Finset E) : ℝ :=
  ∑ e ∈ Q, r e * max 0 (wordMinMark e w)

/-- The scanned length is between zero and the total intensity. -/
theorem length_mem {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (w : List (E × ℝ))
    (Q : Finset E) : length r w Q ∈ Set.Icc 0 (∑ e, r e) := by
  refine ⟨sum_nonneg fun e _ => mul_nonneg (hr e) (le_max_left ..), ?_⟩
  exact (sum_le_sum fun e (_ : e ∈ Q) => mul_le_of_le_one_right (hr e)
    (max_le zero_le_one (wordMinMark_le_one e w))).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ Q) fun e _ _ => hr e)

end Scan

variable [DecidableEq E] (G : Network V E) (eqv : Setoid V) {m : ℕ}

open Classical in
/-- Rank of the component of `v`, in units of initial classes. -/
noncomputable def bondCompRank (π : Fin m → E) (v : V) : ℕ :=
  scanEqvClassCard eqv (univ.filter fun w => (eqv ⊔ G.conn (occupied π)) v w) - 1

open Classical in
/-- Component rank as a count of representatives. -/
theorem bondCompRank_eq_card (π : Fin m → E) (v : V) :
    bondCompRank G eqv π v = #{q : Quotient eqv | (eqv ⊔ G.conn (occupied π)) v q.out} - 1 := by
  simp [bondCompRank, scanEqvClassCard]

open Classical in
/-- The cardinality in original vertices, before contraction. -/
noncomputable def bondCompCard (π : Fin m → E) (v : V) : ℕ :=
  #{w : V | (eqv ⊔ G.conn (occupied π)) v w}

open Classical in
/-- Every component contains its starting vertex. -/
theorem bondCompCard_pos (π : Fin m → E) (v : V) : 0 < bondCompCard G eqv π v :=
  card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, (eqv ⊔ G.conn (occupied π)).refl' _⟩⟩

/-- The component contains neither distinguished vertex. -/
def bondCompNonterm (a b : V) (π : Fin m → E) (v : V) : Prop :=
  ¬(eqv ⊔ G.conn (occupied π)) v a ∧ ¬(eqv ⊔ G.conn (occupied π)) v b

omit [Fintype V] in
/-- A component is nonterminal precisely when both terminal tests fail. -/
theorem bondCompNonterm_iff (a b : V) (π : Fin m → E) (v : V) :
    bondCompNonterm G eqv a b π v ↔
      ¬(eqv ⊔ G.conn (occupied π)) v a ∧ ¬(eqv ⊔ G.conn (occupied π)) v b := Iff.rfl

open Classical in
private theorem sum_fraction_fibers {A B : Type*} [Fintype A] [Finite B] (p : A → B)
    (hp : Function.Surjective p) (y : A → ℕ)
    (hy : ∀ a, y a = #{i | p i = p a} - 1) :
    ∑ a, (y a : ℝ) / (y a + 1 : ℝ) = ((Nat.card A - Nat.card B : ℕ) : ℝ) := by
  let := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.cast_sub (Fintype.card_le_of_surjective p hp)]
  have h : ∑ a, (1 : ℝ) / (y a + 1 : ℝ) = Fintype.card B := by
    rw [← sum_fiberwise univ p]
    suffices ∀ b, ∑ a with p a = b, (1 : ℝ) / (y a + 1 : ℝ) = 1 by
      simp_rw [this, sum_const, card_univ, nsmul_eq_mul, mul_one]
    intro b
    obtain ⟨a, ha⟩ := hp b
    have hn : 0 < #{i | p i = b} := card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
    have hne : (#{i | p i = b} : ℝ) ≠ 0 := by positivity
    rw [sum_congr rfl (g := fun _ => (1 : ℝ) / (#{i | p i = b} : ℝ)) (fun i hi => by
      rw [hy, (mem_filter.mp hi).2, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]),
      sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_self hne]
  rw [← h, ← show ∑ _ : A, (1 : ℝ) = Fintype.card A by simp, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [one_sub_div (by positivity : (y i + 1 : ℝ) ≠ 0), add_sub_cancel_right]

open Classical in
/-- Dividing each rank by its number of initial classes counts it exactly once. -/
theorem sum_bondCompRank_div_eq_openRank (π : Fin m → E) :
    letI := Classical.decRel eqv.r
    ∑ q : Quotient eqv, (bondCompRank G eqv π q.out : ℝ) / (bondCompRank G eqv π q.out + 1 : ℝ) =
      (openRank G eqv (occupied π) : ℝ) := by
  let P := eqv ⊔ G.conn (occupied π)
  let p : Quotient eqv → Quotient P := fun q => Quotient.mk P q.out
  have hp : Function.Surjective p := by
    intro q
    refine ⟨Quotient.mk eqv q.out, ?_⟩
    exact (Quotient.sound ((le_sup_left : eqv ≤ P) (Quotient.mk_out q.out))).trans q.out_eq
  rw [openRank_eq_card]
  refine sum_fraction_fibers p hp (fun q => bondCompRank G eqv π q.out) fun q => ?_
  rw [bondCompRank_eq_card]
  congr 2
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact (Quotient.eq (r := P)).symm.trans eq_comm

open Classical in
/-- At most twice the open rank many initial classes belong to nontrivial components. -/
theorem sum_bondCompRank_pos_le_two_mul_openRank (π : Fin m → E) :
    letI := Classical.decRel eqv.r
    (∑ q : Quotient eqv, if 1 ≤ bondCompRank G eqv π q.out then (1 : ℝ) else 0) ≤
      2 * (openRank G eqv (occupied π) : ℝ) := by
  rw [← sum_bondCompRank_div_eq_openRank, mul_sum]
  refine sum_le_sum fun q _ => ?_
  set y := bondCompRank G eqv π q.out
  split
  · rename_i h
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul, two_mul]
    exact add_le_add le_rfl (by exact_mod_cast h)
  · positivity

variable [Fintype E]

/-- Total length of the full component scan, stopping at the first mark on each queried edge. -/
noncomputable def bondScanRate (r : E → ℝ) (π : Fin m → E) (s : Fin m → ℝ) (v : V) : ℝ :=
  Scan.length r (List.ofFn fun i => (π i, s i))
    (Scan.search G eqv (occupied π) v (Fintype.card E)).queried

/-- Deterministic bounds, including for zero rates and marks outside the unit cube. -/
theorem bondScanRate_mem_Icc {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (π : Fin m → E)
    (s : Fin m → ℝ) (v : V) : bondScanRate G eqv r π s v ∈ Set.Icc 0 (∑ e, r e) :=
  Scan.length_mem hr _ _

/-- Component likelihood for changing the intensity by a factor `1 - t`. -/
noncomputable def bondScanLikelihood (r : E → ℝ) (π : Fin m → E) (s : Fin m → ℝ)
    (v : V) (t : ℝ) : ℝ :=
  prefixLikelihood t (bondScanRate G eqv r π s v) (bondCompRank G eqv π v)

/-- Exponential form of the component likelihood. -/
theorem bondScanLikelihood_def (r : E → ℝ) (π : Fin m → E) (s : Fin m → ℝ) (v : V) (t : ℝ) :
    bondScanLikelihood G eqv r π s v t =
      Real.exp (t * bondScanRate G eqv r π s v) * (1 - t) ^ bondCompRank G eqv π v := rfl

end Percolation.Influence.BondExponent
