/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Definability.PositivePrimitive
public import Percolation.Undecidability.Enumeration.Violation
public import Percolation.Undecidability.Pair.Statements
public import Percolation.Undecidability.Syntax.LawProbPoly
public import Percolation.Law.TransformClasses

/-!
# Enumerating violations on pair matrices

See `GUIDE.md` §10. Polynomial substitution transfers enumeration from the partition law
to its pair matrix. For arbitrarily numbered variables the readings are extended by zero.
-/

@[expose] public section

open PosetLaws
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation

/-- The entry of the connection matrix at a pair of labels. -/
@[simp] theorem connMatrix_apply {T : Type*} [Finite T] (μ : Setoid T → ℝ) (i j : T) :
    connMatrix μ (i, j) = connProb μ i j := rfl

/-- The connection matrix is continuous in the law. -/
theorem continuous_connMatrix {T : Type*} [Finite T] :
    Continuous (connMatrix : (Setoid T → ℝ) → T × T → ℝ) :=
  continuous_pi fun e => continuous_connProb e.1 e.2

/-- For relatively compact classes of laws, taking pair matrices commutes with closure. -/
theorem closure_pairLaws {T : Type*} [Finite T] {K : Set (Setoid T → ℝ)}
    (hK : IsCompact (closure K)) : closure (pairLaws K) = pairLaws (closure K) :=
  subset_antisymm
    (closure_minimal (Set.image_mono subset_closure) (hK.image continuous_connMatrix).isClosed)
    (image_closure_subset_closure_image continuous_connMatrix)

/-- Closure of the pair matrices of bond networks. -/
theorem closure_bondPairLaws (T : Type*) [Finite T] :
    closure (bondPairLaws T) = connMatrix '' bondClosure T :=
  closure_pairLaws (isCompact_closure_of_subset_hyperLaws (bondLaws_subset_hyperLaws T))

/-- A set of matrices lies between the pair laws and their closure exactly when it is the image of a
set of laws between the bond laws and their closure. -/
theorem exists_image_connMatrix_eq_iff {T : Type*} [Finite T] {X : Set (T × T → ℝ)} :
    (∃ V : Set (Setoid T → ℝ), bondLaws T ⊆ V ∧ V ⊆ bondClosure T ∧ connMatrix '' V = X) ↔
      bondPairLaws T ⊆ X ∧ X ⊆ closure (bondPairLaws T) := by
  constructor
  · rintro ⟨V, h₁, h₂, rfl⟩
    exact ⟨Set.image_mono h₁, closure_bondPairLaws T ▸ Set.image_mono h₂⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨bondClosure T ∩ connMatrix ⁻¹' X,
      fun μ hμ => ⟨bondLaws_subset_bondClosure T hμ, h₁ ⟨μ, hμ, rfl⟩⟩, Set.inter_subset_left, ?_⟩
    rw [Set.image_inter_preimage, ← closure_bondPairLaws, Set.inter_eq_right.2 h₂]

/-- Strict violation on an intermediate set can be tested on the original laws. -/
theorem exists_mem_neg_iff_of_pairLaws {n : ℕ} {K : Set (Setoid (Fin n) → ℝ)}
    {X : Set (Fin n × Fin n → ℝ)} (h₁ : pairLaws K ⊆ X) (h₂ : X ⊆ closure (pairLaws K))
    (Q : PolyList (Fin n × Fin n)) :
    (∃ x ∈ X, Q.eval x < 0) ↔ ∃ μ ∈ K, Q.eval (connMatrix μ) < 0 := by
  rw [exists_mem_lt_zero_iff_of_subset_closure Q.continuous_eval h₁ h₂]
  exact Set.exists_mem_image

/-- On supported polynomials finite relabelling agrees with the padded reading. -/
theorem eval_relabel_toFinPair {n : ℕ} [NeZero n] {Q : PolyList (ℕ × ℕ)} (hQ : UsesLabels n Q)
    (μ : Setoid (Fin n) → ℝ) :
    (Q.relabel (toFinPair n)).eval (connMatrix μ) = Q.eval (pairConn μ) := by
  rw [PolyList.eval_relabel]
  refine PolyList.UsesOnly.eval_congr hQ fun e he => ?_
  rw [Function.comp_apply, toFinPair_of_mem he, connMatrix_apply]
  exact (pairConn_of_lt μ (he.1.trans he.2) he.2).symm

/-- Substitution of event polynomials preserves enumerability of strict violations. -/
theorem rePred_exists_mem_pairLaws_eval_neg {n : ℕ} {K : Set (Setoid (Fin n) → ℝ)}
    (hK : REPred fun Q : PolyList (Setoid (Fin n)) => ∃ μ ∈ K, Q.eval μ < 0) :
    REPred fun Q : PolyList (Fin n × Fin n) => ∃ x ∈ pairLaws K, Q.eval x < 0 := by
  let τ : Fin n × Fin n → PolyList (Setoid (Fin n)) := fun e => lawProbPoly {π | π e.1 e.2}
  have hτ : Primrec fun Q : PolyList (Fin n × Fin n) => Q.subst τ :=
    PolyList.primrec_subst (τ := fun _ => τ) ((Primrec.dom_finite τ).comp Primrec.snd) Primrec.id
  refine (hK.comp hτ.to_comp).of_eq fun Q => ?_
  rw [pairLaws, Set.exists_mem_image]
  refine exists_congr fun μ => and_congr_right fun _ => ?_
  rw [PolyList.eval_subst]
  simp only [τ, eval_lawProbPoly]
  rfl

/-- Strict violations on site pair matrices are computably enumerable. -/
theorem rePred_exists_mem_sitePairLaws_eval_neg (n : ℕ) :
    REPred fun Q : PolyList (Fin n × Fin n) => ∃ x ∈ sitePairLaws (Fin n), Q.eval x < 0 :=
  rePred_exists_mem_pairLaws_eval_neg (rePred_exists_mem_siteLaws_eval_neg n)

private noncomputable def pairToPartPoly (n : ℕ) (e : ℕ × ℕ) : PolyList (Setoid (Fin n)) :=
  if h : e.1 < n ∧ e.2 < n then
    lawProbPoly {π : Setoid (Fin n) | π ⟨e.1, h.1⟩ ⟨e.2, h.2⟩}
  else []

/-- `pairToPartPoly n` is primitive recursive via finite lookup table (`List.getD`). -/
private theorem primrec_pairToPartPoly (n : ℕ) : Primrec (pairToPartPoly n) := by
  let tbl : List (List (PolyList (Setoid (Fin n)))) :=
    (List.range n).map fun i => (List.range n).map fun j => pairToPartPoly n (i, j)
  have htbl : ∀ e : ℕ × ℕ, (tbl.getD e.1 []).getD e.2 [] = pairToPartPoly n e := by
    intro ⟨i, j⟩
    by_cases hi : i < n
    · have hrow : tbl.getD i [] = (List.range n).map fun k => pairToPartPoly n (i, k) := by
        have hlen : i < tbl.length := by simp [tbl, hi]
        rw [List.getD_eq_getElem _ _ hlen]
        simp [tbl]
      rw [hrow]
      by_cases hj : j < n
      · have hcol : j < ((List.range n).map fun k => pairToPartPoly n (i, k)).length := by
          simp [hj]
        rw [List.getD_eq_getElem _ _ hcol]
        simp
      · rw [List.getD_eq_default _ _ (by simp; omega)]
        simp [pairToPartPoly, hj]
    · have hrow : tbl.getD i [] = [] :=
        List.getD_eq_default _ _ (by simp [tbl]; omega)
      rw [hrow, List.getD_nil]
      simp [pairToPartPoly, hi]
  have hget1 : Primrec fun e : ℕ × ℕ => tbl.getD e.1 [] :=
    (Primrec.list_getD ([] : List (PolyList (Setoid (Fin n))))).comp (Primrec.const tbl) Primrec.fst
  have hget2 : Primrec fun e : ℕ × ℕ => (tbl.getD e.1 []).getD e.2 [] :=
    (Primrec.list_getD ([] : PolyList (Setoid (Fin n)))).comp hget1 Primrec.snd
  exact hget2.of_eq htbl

/-- Strict violations of padded pair inequalities on the closure of rank-bounded laws are c.e. -/
theorem rePred_exists_mem_closure_rankLaws_pairConn_neg (n k : ℕ) :
    REPred fun Q : PolyList (ℕ × ℕ) =>
      ∃ μ ∈ closure (rankLaws (Fin n) k), Q.eval (pairConn μ) < 0 := by
  have hsub : Primrec fun Q : PolyList (ℕ × ℕ) => Q.subst (pairToPartPoly n) :=
    PolyList.primrec_subst ((primrec_pairToPartPoly n).comp Primrec.snd) Primrec.id
  refine ((rePred_exists_mem_closure_rankLaws_eval_neg n k).preimage hsub.to_comp).of_eq
    fun Q => ?_
  refine exists_congr fun μ => and_congr_right fun _ => ?_
  rw [PolyList.eval_subst]
  suffices (fun e => (pairToPartPoly n e).eval μ) = pairConn μ by rw [this]
  funext e
  simp only [pairToPartPoly, pairConn]
  split_ifs <;> simp [connProb_def]

/-- Strict violation on the closure of bond laws is c.e. -/
theorem rePred_exists_mem_bondClosure_pairConn_neg (n : ℕ) :
    REPred fun Q : PolyList (ℕ × ℕ) => ∃ μ ∈ bondClosure (Fin n), Q.eval (pairConn μ) < 0 := by
  simpa only [rankLaws_two, bondClosure] using
    rePred_exists_mem_closure_rankLaws_pairConn_neg n 2

/-- Read a matrix entry in the orientation with nondecreasing indices. -/
def orderedPair {n : ℕ} (e : Fin n × Fin n) : ℕ × ℕ :=
  if e.1 ≤ e.2 then (e.1.val, e.2.val) else (e.2.val, e.1.val)

/-- Symmetry of connection probabilities permits ordering every input variable. -/
theorem eval_orderedPair {n : ℕ} (Q : PolyList (Fin n × Fin n)) (μ : Setoid (Fin n) → ℝ) :
    (Q.relabel orderedPair).eval (pairConn μ) = Q.eval (connMatrix μ) := by
  rw [PolyList.eval_relabel]
  refine congrArg Q.eval (funext fun e => ?_)
  rw [Function.comp_apply]
  unfold orderedPair
  split_ifs with h
  · exact pairConn_of_lt μ e.1.isLt e.2.isLt
  · rw [pairConn_of_lt μ e.2.isLt e.1.isLt]
    exact connProb_comm μ e.2 e.1

/-- An ordered pair of distinct labels is an increasing pair below `n`. -/
theorem orderedPair_mem_labelPairs {n : ℕ} (e : Fin n × Fin n) :
    orderedPair e ∈ labelPairs n ↔ e.1 ≠ e.2 := by
  have h1 := e.1.isLt
  have h2 := e.2.isLt
  unfold orderedPair
  split_ifs with h
  · simp only [mem_labelPairs, ne_eq, Fin.ext_iff, Fin.le_def] at h ⊢
    omega
  · simp only [mem_labelPairs, ne_eq, Fin.ext_iff, Fin.le_def, not_le] at h ⊢
    omega

end Percolation
