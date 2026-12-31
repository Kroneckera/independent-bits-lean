/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.NumberTheory.Dioph.RelationCombining
public import Mrdp.RingTheory.MvPolynomial.WeightedDegree

/-!
# The degree of the relation-combining polynomial after substitution

The relation-combining polynomial `M_q(A₀, …, A_{q−1}, S, T, R, n)` of Matijasevič and Robinson
(`Dioph.relationCombiningPoly`) is the product, over the `2 ^ q` sign vectors `ε`, of
`S²n + T² − S²(2R − 1)(T² + W^q + ∑ ε_i a_i W^i)` with `W = 1 + ∑ a_i⁴`, read as a polynomial in
`A_i = a_i²`. This file bounds the total degree of `M_q` after a substitution: if the `A_i` become
polynomials of degree at most `2a` and `S, T, R, n` polynomials of degree at most `s, t, r, e`,
the result has total degree at most `2 ^ q · max (2s + e) (2s + r + max (2t) (4qa))`
(`Dioph.totalDegree_aeval_relationCombiningPoly_le`).

The bound is the weighted degree of the product with weights `a` on the square roots `a_i`
(`Dioph.weightedTotalDegree_relationCombiningProdPoly_le`), transferred to `M_q` through
`MvPolynomial.squareVars`, which doubles the exponents of the `a_i`.

This is the degree count behind Jones's universal pairs with few unknowns (J. P. Jones, *Universal
Diophantine equation*, J. Symbolic Logic 47 (1982), §3, p. 563, and Theorem 4).
-/

@[expose] public section

open MvPolynomial

namespace Dioph

/-- The weights of the variables `a₀, …, a_{q−1}, S, T, R, n` of
`Dioph.relationCombiningProdPoly q`: `a` on each square root, `s, t, r, e` on `S, T, R, n`. -/
def relationCombiningWeight (q a s t r e : ℕ) : Fin (q + 4) → ℕ :=
  Fin.append (fun _ : Fin q => a) ![s, t, r, e]

section Weighted

variable {σ : Type*} (w : σ → ℕ) {p p' : MvPolynomial σ ℤ} {m m' : ℕ}

private theorem wdeg_add (h : weightedTotalDegree w p ≤ m) (h' : weightedTotalDegree w p' ≤ m') :
    weightedTotalDegree w (p + p') ≤ max m m' :=
  (weightedTotalDegree_add_le w p p').trans (max_le_max h h')

private theorem wdeg_sub (h : weightedTotalDegree w p ≤ m) (h' : weightedTotalDegree w p' ≤ m') :
    weightedTotalDegree w (p - p') ≤ max m m' :=
  (weightedTotalDegree_sub_le w p p').trans (max_le_max h h')

private theorem wdeg_mul (h : weightedTotalDegree w p ≤ m) (h' : weightedTotalDegree w p' ≤ m') :
    weightedTotalDegree w (p * p') ≤ m + m' :=
  (weightedTotalDegree_mul_le w p p').trans (add_le_add h h')

private theorem wdeg_pow (n : ℕ) (h : weightedTotalDegree w p ≤ m) :
    weightedTotalDegree w (p ^ n) ≤ n * m :=
  (weightedTotalDegree_pow_le w p n).trans (Nat.mul_le_mul_left n h)

private theorem wdeg_X (i : σ) : weightedTotalDegree w (X i : MvPolynomial σ ℤ) ≤ w i :=
  weightedTotalDegree_X_le w i

private theorem wdeg_ofNat (k : ℕ) [k.AtLeastTwo] :
    weightedTotalDegree w (OfNat.ofNat k : MvPolynomial σ ℤ) ≤ 0 := by
  rw [← map_ofNat C k, weightedTotalDegree_C]

private theorem wdeg_one : weightedTotalDegree w (1 : MvPolynomial σ ℤ) ≤ 0 :=
  (weightedTotalDegree_one_right w).le

private theorem wdeg_intCast (k : ℤ) :
    weightedTotalDegree w (k : MvPolynomial σ ℤ) ≤ 0 := by
  rw [← map_intCast (C : ℤ →+* MvPolynomial σ ℤ) k, weightedTotalDegree_C]

end Weighted

/-- **The weighted degree of the product.** With weights `a` on the square roots and `s, t, r, e`
on `S, T, R, n`, the product `relationCombiningProdPoly q` has weighted degree at most
`2 ^ q · max (2s + e) (2s + r + max (2t) (4qa))`. -/
theorem weightedTotalDegree_relationCombiningProdPoly_le (q a s t r e : ℕ) :
    weightedTotalDegree (relationCombiningWeight q a s t r e) (relationCombiningProdPoly q) ≤
      2 ^ q * max (2 * s + e) (2 * s + r + max (2 * t) (4 * q * a)) := by
  set w := relationCombiningWeight q a s t r e
  have ha : ∀ i : Fin q, weightedTotalDegree w (X (Fin.castAdd 4 i) : MvPolynomial _ ℤ) ≤ a :=
    fun i => (wdeg_X w _).trans (by simp [w, relationCombiningWeight])
  have hS : weightedTotalDegree w (X (Fin.natAdd q 0) : MvPolynomial _ ℤ) ≤ s :=
    (wdeg_X w _).trans (by simp [w, relationCombiningWeight])
  have hT : weightedTotalDegree w (X (Fin.natAdd q 1) : MvPolynomial _ ℤ) ≤ t :=
    (wdeg_X w _).trans (by simp [w, relationCombiningWeight])
  have hR : weightedTotalDegree w (X (Fin.natAdd q 2) : MvPolynomial _ ℤ) ≤ r :=
    (wdeg_X w _).trans (by simp [w, relationCombiningWeight])
  have hn : weightedTotalDegree w (X (Fin.natAdd q 3) : MvPolynomial _ ℤ) ≤ e :=
    (wdeg_X w _).trans (by simp [w, relationCombiningWeight])
  have hW : weightedTotalDegree w
      (1 + ∑ j : Fin q, (X (Fin.castAdd 4 j) : MvPolynomial _ ℤ) ^ 4) ≤ 4 * a := by
    refine (weightedTotalDegree_add_le w _ _).trans
      (max_le (by simp [weightedTotalDegree_one_right]) ?_)
    exact weightedTotalDegree_sum_le w _ _ fun j _ => (wdeg_pow w 4 (ha j)).trans le_rfl
  have hWq : weightedTotalDegree w
      ((1 + ∑ j : Fin q, (X (Fin.castAdd 4 j) : MvPolynomial _ ℤ) ^ 4) ^ q) ≤ 4 * q * a :=
    (wdeg_pow w q hW).trans (le_of_eq (by ring))
  have hsum : ∀ ε : Fin q → ℤˣ, weightedTotalDegree w
      (∑ i : Fin q, (((ε i : ℤ) : MvPolynomial _ ℤ)) * X (Fin.castAdd 4 i) *
        (1 + ∑ j : Fin q, (X (Fin.castAdd 4 j) : MvPolynomial _ ℤ) ^ 4) ^ (i : ℕ)) ≤
      4 * q * a := by
    intro ε
    refine weightedTotalDegree_sum_le w _ _ fun i _ => ?_
    refine (wdeg_mul w (wdeg_mul w (wdeg_intCast w _) (ha i)) (wdeg_pow w _ hW)).trans ?_
    have hi : (i : ℕ) + 1 ≤ q := i.isLt
    have : (i : ℕ) * (4 * a) + a ≤ 4 * q * a := by nlinarith
    omega
  rw [relationCombiningProdPoly, relationCombiningProd]
  refine (weightedTotalDegree_prod_le w _ _ (d := fun _ =>
    max (2 * s + e) (2 * s + r + max (2 * t) (4 * q * a))) fun ε _ => ?_).trans ?_
  · generalize 4 * q * a = K at hWq hsum ⊢
    refine le_trans (b := ?B) ?_ ?_
    case B => exact max (max (2 * s + e) (2 * t)) (2 * s + max r 0 + max (max (2 * t) K) K)
    · refine wdeg_sub w (wdeg_add w (wdeg_mul w (wdeg_pow w 2 hS) hn) (wdeg_pow w 2 hT))
        (wdeg_mul w (wdeg_mul w (wdeg_pow w 2 hS) ?_) (wdeg_add w (wdeg_add w (wdeg_pow w 2 hT)
          hWq) (hsum ε)))
      exact (wdeg_sub w (wdeg_mul w (wdeg_ofNat w 2) hR) (wdeg_one w)).trans (by simp)
    · simp only [max_le_iff, le_max_iff]
      omega
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_units_int,
      Fintype.card_fin, smul_eq_mul]

/-- **Degree of the relation-combining polynomial after substitution.** If the substituted `A_i`
have total degree at most `2a` and `S, T, R, n` at most `s, t, r, e`, then
`M_q(A, S, T, R, n)` has total degree at most `2 ^ q · max (2s + e) (2s + r + max (2t) (4qa))`. -/
theorem totalDegree_aeval_relationCombiningPoly_le {σ : Type*} {q : ℕ}
    (f : Fin (q + 4) → MvPolynomial σ ℤ) {a s t r e : ℕ}
    (hA : ∀ i : Fin q, (f (Fin.castAdd 4 i)).totalDegree ≤ 2 * a)
    (hS : (f (Fin.natAdd q 0)).totalDegree ≤ s) (hT : (f (Fin.natAdd q 1)).totalDegree ≤ t)
    (hR : (f (Fin.natAdd q 2)).totalDegree ≤ r) (hn : (f (Fin.natAdd q 3)).totalDegree ≤ e) :
    (aeval f (relationCombiningPoly q)).totalDegree ≤
      2 ^ q * max (2 * s + e) (2 * s + r + max (2 * t) (4 * q * a)) := by
  have hw : ∀ i, (f i).totalDegree ≤
      (fun i : Fin (q + 4) => if i ∈ {i : Fin (q + 4) | (i : ℕ) < q}
        then 2 * relationCombiningWeight q a s t r e i
        else relationCombiningWeight q a s t r e i) i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · simpa [relationCombiningWeight] using hA j
    · fin_cases k <;> simpa [relationCombiningWeight]
  refine (totalDegree_aeval_le_weightedTotalDegree f _ hw _).trans ?_
  refine (weightedTotalDegree_le_weightedTotalDegree_squareVars _ _ _).trans ?_
  rw [relationCombiningPoly, (exists_squareVars_eq_relationCombiningProdPoly q).choose_spec]
  exact weightedTotalDegree_relationCombiningProdPoly_le q a s t r e

end Dioph
