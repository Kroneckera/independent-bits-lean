/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.JoinTrace
public import Percolation.Undecidability.Enumeration.PairViolation
public import Percolation.Undecidability.Decidable.PairValidity.Affine
public import Percolation.Undecidability.Decidable.PairValidity.Homogeneous

/-!
# The decidable boundary for pair probabilities

See `GUIDE.md` §10. Canonical pair coordinates give the two decision procedures.
One weak edge witnesses the obstruction from a negative linear coefficient.
-/

@[expose] public section

open PosetLaws BernoulliCube
open scoped Percolation.Partitions

namespace Percolation

/-- Both uniform decision procedures hold for any family containing all bond laws. -/
theorem pairValidityDecidable : PairValidityDecidable := fun _ h₁ h₂ =>
  ⟨computablePred_affine_pairValidity h₁ h₂, computablePred_homogeneous_pairValidity h₁ h₂⟩

private theorem homogeneous_orderedPair {n d : ℕ} (Q : PolyList (Fin n × Fin n)) :
    (UsesLabels n (Q.relabel orderedPair) ∧ (Q.relabel orderedPair).IsHomogeneous d) ↔
      ∀ t ∈ Q, (∀ e ∈ t.2, e.1 ≠ e.2) ∧ t.2.length = d := by
  constructor
  · rintro ⟨hL, hH⟩ t ht
    have hm : (t.1, t.2.map orderedPair) ∈ Q.relabel orderedPair := List.mem_map_of_mem ht
    refine ⟨fun e he => ?_, ?_⟩
    · exact (orderedPair_mem_labelPairs e).1 (hL _ hm _ (List.mem_map_of_mem he))
    · simpa using hH _ hm
  · intro h
    refine ⟨fun t' ht' a ha => ?_, fun t' ht' => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
      change a ∈ t.2.map orderedPair at ha
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      exact (orderedPair_mem_labelPairs e).2 ((h t ht).1 e he)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
      simpa using (h t ht).2

private theorem valid_orderedPair {n : ℕ} {X : Set (Fin n × Fin n → ℝ)}
    (h₁ : bondPairLaws (Fin n) ⊆ X) (h₂ : X ⊆ closure (bondPairLaws (Fin n)))
    (Q : PolyList (Fin n × Fin n)) :
    (∀ μ ∈ bondLaws (Fin n), 0 ≤ (Q.relabel orderedPair).eval (pairConn μ)) ↔
      ∀ x ∈ X, 0 ≤ Q.eval x := by
  have key := exists_mem_neg_iff_of_pairLaws (K := bondLaws (Fin n)) h₁ h₂ Q
  simp only [eval_orderedPair]
  constructor
  · intro h x hx
    by_contra hlt
    obtain ⟨μ, hμ, hneg⟩ := key.1 ⟨x, hx, not_le.1 hlt⟩
    exact not_le.2 hneg (h μ hμ)
  · intro h μ hμ
    by_contra hlt
    obtain ⟨x, hx, hneg⟩ := key.2 ⟨μ, hμ, not_le.1 hlt⟩
    exact not_le.2 hneg (h x hx)

/-- Decidability on the two boundaries, in the same matrix coordinates as the reductions. -/
theorem bondPairQuadratic_boundary (n : ℕ) {X : Set (Fin n × Fin n → ℝ)}
    (h₁ : bondPairLaws (Fin n) ⊆ X) (h₂ : X ⊆ closure (bondPairLaws (Fin n))) :
    (ComputablePred fun Q : PolyList (Fin n × Fin n) => Q.degree ≤ 1 ∧ ∀ x ∈ X, 0 ≤ Q.eval x) ∧
    ComputablePred fun Q : PolyList (Fin n × Fin n) =>
      (∀ t ∈ Q, (∀ e ∈ t.2, e.1 ≠ e.2) ∧ t.2.length = 2) ∧ ∀ x ∈ X, 0 ≤ Q.eval x := by
  obtain ⟨ha, hh⟩ := pairValidityDecidable (fun m => bondLaws (Fin m)) (fun _ => subset_rfl)
    (fun _ => (bondLaws_subset_bondClosure _).trans bondClosure_subset_simplex)
  have hp := (PolyList.primrec_relabel (Primrec.dom_finite (orderedPair (n := n)))).to_comp
  constructor
  · refine (ha.comp ((Computable.const n).pair hp)).of_eq fun Q => ?_
    exact and_congr (by rw [PolyList.degree_relabel]) (valid_orderedPair h₁ h₂ Q)
  · refine (hh.comp ((Computable.const (n, 2)).pair hp)).of_eq fun Q => ?_
    rw [← and_assoc]
    exact and_congr (homogeneous_orderedPair Q) (valid_orderedPair h₁ h₂ Q)

private theorem single_edge_entry {n : ℕ} {i j a b : Fin n} (hab : a ≠ b) (r : ℝ) :
    connMatrix (hyperedgeLaw {i, j} r) (a, b) =
      if (a, b) = (i, j) ∨ (a, b) = (j, i) then r else 0 := by
  classical
  have hbot : ¬ (⊥ : Setoid (Fin n)) a b := by
    simpa using hab
  have hm : (Setoid.block (({i, j} : Finset (Fin n)) : Set (Fin n)) : Setoid (Fin n)) a b ↔
      (a, b) = (i, j) ∨ (a, b) = (j, i) := by
    simp only [Setoid.block_rel, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    grind
  simp only [connMatrix, connProb_def, lawProb_hyperedgeLaw, Set.mem_ofPred_eq, hbot, hm,
    ite_false, add_zero]

/-- One monomial of a polynomial in the entries of a single-hyperedge law: separate the linear
and quadratic coefficients. -/
private theorem monomial_single_edge {n : ℕ} {i j : Fin n} (t : ℤ × List (Fin n × Fin n))
    (ht : (∀ e ∈ t.2, e.1 ≠ e.2) ∧ (t.2.length = 1 ∨ t.2.length = 2)) :
    ∃ c : ℝ, ∀ r : ℝ, (t.1 : ℝ) * (t.2.map (connMatrix (hyperedgeLaw {i, j} r))).prod =
      r * ((if t.2 = [(i, j)] ∨ t.2 = [(j, i)] then (t.1 : ℝ) else 0) + c * r) := by
  obtain ⟨hne, hlen⟩ := ht
  obtain ⟨c0, l⟩ := t
  rcases l with _ | ⟨⟨a, b⟩, _ | ⟨⟨a', b'⟩, _ | ⟨e3, l⟩⟩⟩
  · simp at hlen
  · have hab : a ≠ b := hne (a, b) (by simp)
    refine ⟨0, fun r => ?_⟩
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      single_edge_entry hab r, List.cons.injEq, and_true, zero_mul, add_zero]
    split_ifs <;> first | (exfalso; tauto) | ring
  · have hab : a ≠ b := hne (a, b) (by simp)
    have hab' : a' ≠ b' := hne (a', b') (by simp)
    refine ⟨if ((a, b) = (i, j) ∨ (a, b) = (j, i)) ∧ ((a', b') = (i, j) ∨ (a', b') = (j, i))
      then (c0 : ℝ) else 0, fun r => ?_⟩
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      single_edge_entry hab r, single_edge_entry hab' r, List.cons.injEq, List.cons_ne_nil,
      and_false, or_false, ite_false, zero_add]
    split_ifs <;> first | (exfalso; tauto) | ring
  · simp at hlen

private theorem eval_single_edge {n : ℕ} (Q : PolyList (Fin n × Fin n))
    (hQ : ∀ t ∈ Q, (∀ e ∈ t.2, e.1 ≠ e.2) ∧ (t.2.length = 1 ∨ t.2.length = 2))
    (i j : Fin n) : ∃ c : ℝ, ∀ r : ℝ,
      Q.eval (connMatrix (hyperedgeLaw {i, j} r)) = r *
        ((((Q.filter fun t => t.2 = [(i, j)] ∨ t.2 = [(j, i)]).map Prod.fst).sum : ℤ) + c * r) := by
  induction Q with
  | nil => exact ⟨0, fun r => by simp [PolyList.eval]⟩
  | cons t Q ih =>
    obtain ⟨c₁, hc₁⟩ := monomial_single_edge (i := i) (j := j) t (hQ t (by simp))
    obtain ⟨c₂, hc₂⟩ := ih (fun s hs => hQ s (List.mem_cons_of_mem _ hs))
    refine ⟨c₁ + c₂, fun r => ?_⟩
    rw [PolyList.eval_cons, hc₁ r, hc₂ r, List.filter_cons]
    by_cases hp : t.2 = [(i, j)] ∨ t.2 = [(j, i)]
    · simp only [hp, decide_true, ite_true, List.map_cons, List.sum_cons, Int.cast_add]
      ring
    · simp only [hp, decide_false, Bool.false_eq_true, ite_false]
      ring

private theorem exists_small_neg {a : ℝ} (ha : a < 0) (c : ℝ) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, r * (a + c * r) < 0 := by
  set r := min 1 ((-a) / (2 * (|c| + 1))) with hr_def
  have hpos : 0 < (-a) / (2 * (|c| + 1)) := div_pos (by linarith) (by positivity)
  have hr0 : 0 < r := lt_min one_pos hpos
  have hr1 : r ≤ 1 := min_le_left _ _
  have hr2 : r ≤ (-a) / (2 * (|c| + 1)) := min_le_right _ _
  have hr3 : r * (2 * (|c| + 1)) ≤ -a := by
    rwa [le_div_iff₀ (by positivity)] at hr2
  have hc : c * r ≤ |c| * r := mul_le_mul_of_nonneg_right (le_abs_self c) hr0.le
  refine ⟨r, ⟨hr0.le, hr1⟩, mul_neg_of_pos_of_neg hr0 ?_⟩
  linarith only [ha, hc, hr3, hr0]

/-- A negative aggregate linear coefficient in either orientation forces a violation. -/
theorem exists_bondPairLaws_eval_neg_of_linear_neg {n : ℕ} (Q : PolyList (Fin n × Fin n))
    (hQ : ∀ t ∈ Q, (∀ e ∈ t.2, e.1 ≠ e.2) ∧ (t.2.length = 1 ∨ t.2.length = 2))
    {i j : Fin n} (hij : i ≠ j)
    (h : ((Q.filter fun t => t.2 = [(i, j)] ∨ t.2 = [(j, i)]).map Prod.fst).sum < 0) :
    ∃ x ∈ bondPairLaws (Fin n), Q.eval x < 0 := by
  obtain ⟨c, hc⟩ := eval_single_edge Q hQ i j
  have ha : (((Q.filter fun t => t.2 = [(i, j)] ∨ t.2 = [(j, i)]).map Prod.fst).sum : ℝ) < 0 :=
    by exact_mod_cast h
  obtain ⟨r, hr, hneg⟩ := exists_small_neg ha c
  refine ⟨_, ⟨_, hyperedgeLaw_mem_bondLaws {i, j} hr (by simp [hij]), rfl⟩, ?_⟩
  rwa [hc]

end Percolation
