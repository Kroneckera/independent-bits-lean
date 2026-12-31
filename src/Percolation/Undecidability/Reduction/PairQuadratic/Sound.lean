/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Reduction.PairQuadratic.GateError
public import Percolation.Law.JoinTrace
public import Percolation.Law.Separation
public import Percolation.Undecidability.Decidable.PairValidity.Homogeneous

/-!
# Soundness of the quadratic pair compiler

Harris gives nonnegative gate slacks. A negative compiled value forces a negative
value of the input polynomial on the trace.
See `GUIDE.md` §10, quadratic inequalities in pair probabilities.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws
open scoped Percolation.Partitions

namespace Percolation

open PosetLaws.Laws PairQuadratic

/-- For any law in `closure (finiteImageLaws (Setoid T))` and any three terminals `c, a, b`,
Harris's inequality gives `P_{ca} * P_{cb} ≤ P_{ab}`. -/
theorem connProb_mul_le_connProb {T : Type*} [Finite T] {μ : Setoid T → ℝ}
    (hμ : μ ∈ closure (finiteImageLaws (Setoid T))) (c a b : T) :
    connProb μ c a * connProb μ c b ≤ connProb μ a b := by
  have h1 := lawProb_mul_le_lawProb_inter hμ (Setoid.isUpperSet_setOf_rel c a)
    (Setoid.isUpperSet_setOf_rel c b)
  refine h1.trans (lawProb_mono (PosetLaws.Laws.nonneg_of_mem_closure hμ) fun π hπ => ?_)
  exact π.trans' (π.symm' hπ.1) hπ.2

/-- A nonnegative list sum dominates each of its entries. -/
private theorem le_sum_map_of_mem {α : Type*} (l : List α) (f : α → ℝ) {a : α} (ha : a ∈ l)
    (hf : ∀ b ∈ l, 0 ≤ f b) : f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · have hrest : 0 ≤ (l.map f).sum := by
        apply List.sum_nonneg
        intro y hy
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
        exact hf c (List.mem_cons_of_mem _ hc)
      linarith
    · have h1 := ih ha' fun c hc => hf c (List.mem_cons_of_mem _ hc)
      have h2 := hf b List.mem_cons_self
      linarith

/-- Subtraction under a coefficient-weighted sum. -/
private theorem sum_map_mul_sub (Q : PolyList (ℕ × ℕ)) (f g : ℤ × List (ℕ × ℕ) → ℝ) :
    (Q.map fun t => (t.1 : ℝ) * (f t - g t)).sum =
      (Q.map fun t => (t.1 : ℝ) * f t).sum - (Q.map fun t => (t.1 : ℝ) * g t).sum := by
  induction Q with
  | nil => simp
  | cons t Q ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring


private theorem input_error {n D : ℕ} {Q : PolyList (ℕ × ℕ)} (hL : UsesLabels n Q)
    (hdeg : Q.degree ≤ D) {x : ℕ × ℕ → ℝ} (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    {v H : ℝ} (hv : 0 < v) (hH : 0 < H) (hD : 1 ≤ (D : ℝ))
    (ht : H * (1 - x (0, n + 1)) < v)
    (hmono : ∀ k : ℕ, ∀ m : List (ℕ × ℕ), m.length = k + 1 → k + 1 ≤ D →
      (∀ e ∈ m, e.1 < e.2 ∧ e.2 < n) →
      H * |x (gateOutPair n (allPairGates n D) m) - (m.map x).prod| ≤ 3 * k * v) :
    Q.eval x ≤ (Q.map fun t => (t.1 : ℝ) * x (gateOutPair n (allPairGates n D) t.2)).sum +
      Q.coeffSum * (3 * (D : ℝ) * v / H) := by
  have hQbound : ∀ t' ∈ Q, |x (gateOutPair n (allPairGates n D) t'.2) -
      (t'.2.map x).prod| ≤ 3 * (D : ℝ) * v / H := by
    intro t' ht'
    have hlen := PolyList.degree_le_iff.mp hdeg t' ht'
    rw [le_div_iff₀ hH, mul_comm]
    rcases Nat.eq_zero_or_pos t'.2.length with h0 | hpos
    · have hnil := List.eq_nil_of_length_eq_zero h0
      rw [hnil, gateOutPair_nil, List.map_nil, List.prod_nil, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hx _).2)]
      exact ht.le.trans (le_mul_of_one_le_left hv.le (by linarith only [hD]))
    · obtain ⟨k, hk⟩ : ∃ k, t'.2.length = k + 1 := ⟨t'.2.length - 1, by omega⟩
      have hmk := hmono k t'.2 hk (by omega) (fun e he => hL t' ht' e he)
      have hkD : (k : ℝ) ≤ D := by exact_mod_cast (by omega : k ≤ D)
      exact hmk.trans (mul_le_mul_of_nonneg_right (by gcongr) hv.le)
  have hsum_bound := Q.abs_sum_mul_le_coeffSum
    (fun t' => x (gateOutPair n (allPairGates n D) t'.2) - (t'.2.map x).prod)
    (B := 3 * (D : ℝ) * v / H) hQbound
  rw [sum_map_mul_sub] at hsum_bound
  unfold PolyList.eval
  linarith only [(abs_le.mp hsum_bound).1]

private theorem negative_of_gate_slack {n D : ℕ} (hD : 1 ≤ D) {Q : PolyList (ℕ × ℕ)}
    (hL : UsesLabels n Q) (hdeg : Q.degree ≤ D) {x : ℕ × ℕ → ℝ}
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hslack : ∀ i < (allPairGates n D).length,
      0 ≤ x (n + 3 + 2 * i, n + 3 + 2 * i + 1) -
        x (0, n + 3 + 2 * i) * x (0, n + 3 + 2 * i + 1))
    (hneg : (pairQuadraticPoly n D Q).eval x < 0) : Q.eval x < 0 := by
  let C : ℝ := Q.coeffSum
  let H := 10 * ((D : ℝ) + 1)
  let S := 1 + C
  let v := x (0, n)
  have hD' : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have hH : 20 ≤ H := by unfold H; linarith only [hD']
  have hS : 0 < S := by unfold S C; positivity
  have hg (i) (hi : i < (allPairGates n D).length) : 0 ≤ pqGate n D C x i :=
    mul_nonneg (sq_nonneg _) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hslack i hi))
  have hgs : 0 ≤ ((List.range (allPairGates n D).length).map (pqGate n D C x)).sum := by
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact hg i (List.mem_range.mp hi)
  rw [eval_pairQuadraticPoly] at hneg
  obtain ⟨hv, hsum, ht, hval⟩ := negative_budget hH hS (hx (0, n)) (hx (0, n + 1))
    (hx (0, n + 2)).1 hgs hneg
  have hH₂ : 2 ≤ H := by linarith only [hH]
  have hb (i : ℕ) (hi : i < (allPairGates n D).length) :=
    gate_budget hS hH₂ (hx (0, n)) (hslack i hi)
      (a := x (0, n + 3 + 2 * i) - x (gateOutPair n (allPairGates n D)
        (((allPairGates n D).getD i []).take 1)))
      (b := x (0, n + 3 + 2 * i + 1) - x (gateOutPair n (allPairGates n D)
        (((allPairGates n D).getD i []).drop 1)))
      ((le_sum_map_of_mem _ (pqGate n D C x) (List.mem_range.mpr hi)
        (fun j hj => hg j (List.mem_range.mp hj))).trans_lt hsum)
  have hm := monomial_error (n := n) (D := D) (v := v) x hx hH₂
    (fun i hi => (hb i hi).1) (fun i hi => (hb i hi).2.1) (fun i hi => (hb i hi).2.2)
  exact final_neg_of_bounds hD' rfl rfl (Nat.cast_nonneg _) hv hval
    (input_error hL hdeg hx hv (by linarith only [hH]) hD' ht hm)

/-- **Soundness of the degree-two pair compiler.** If `pairQuadraticPoly n D Q` is negative at a
law `μ` in `closure (finiteImageLaws (Setoid (Fin (pairQuadraticLabels n D))))`, then `Q` is
negative at the restriction of `μ` to the first `n` terminals. -/
theorem eval_pairConn_neg_of_pairQuadraticPoly_neg {n D : ℕ} (hD : 1 ≤ D)
    {Q : PolyList (ℕ × ℕ)} (hL : UsesLabels n Q) (hdeg : Q.degree ≤ D)
    {μ : Setoid (Fin (pairQuadraticLabels n D)) → ℝ}
    (hμ : μ ∈ closure (finiteImageLaws (Setoid (Fin (pairQuadraticLabels n D)))))
    (hneg : (pairQuadraticPoly n D Q).eval (pairConn μ) < 0) :
    Q.eval (pairConn (lawComap (Fin.castLE (show n ≤ pairQuadraticLabels n D by
      unfold pairQuadraticLabels; omega)) μ)) < 0 := by
  classical
  have heq : Q.eval (pairConn (lawComap (Fin.castLE (show n ≤ pairQuadraticLabels n D by
      unfold pairQuadraticLabels; omega)) μ)) = Q.eval (pairConn μ) := by
    apply PolyList.UsesOnly.eval_congr hL
    rintro ⟨i, j⟩ ⟨hi, hj⟩
    have hn : n ≤ pairQuadraticLabels n D := by unfold pairQuadraticLabels; omega
    rw [pairConn_of_lt _ (hi.trans hj) hj,
      pairConn_of_lt μ ((hi.trans hj).trans_le hn) (hj.trans_le hn), connProb_lawComap]
    rfl
  rw [heq]
  refine negative_of_gate_slack hD hL hdeg
    (pairConn_mem_Icc (closure_finiteImageLaws_subset_simplex hμ)) ?_ hneg
  intro i hi
  have ha : n + 3 + 2 * i < pairQuadraticLabels n D := by unfold pairQuadraticLabels; omega
  have hb : n + 3 + 2 * i + 1 < pairQuadraticLabels n D := by unfold pairQuadraticLabels; omega
  have h0 : 0 < pairQuadraticLabels n D := by omega
  rw [pairConn_of_lt μ ha hb, pairConn_of_lt μ h0 ha, pairConn_of_lt μ h0 hb]
  exact sub_nonneg.mpr (connProb_mul_le_connProb hμ _ _ _)

end Percolation
