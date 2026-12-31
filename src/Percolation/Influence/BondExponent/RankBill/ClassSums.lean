/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.RankBill.ComponentWeight

/-!
# Summation over initial classes

The sum of the enlarged payments has exactly the expected open rank at the thinned rates.
The integrated deficit is bounded before averaging over placements. See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open Real (exp exp_pos)

namespace Percolation.Influence.BondExponent.RankBill

variable {V E : Type*} [Fintype V] (eqv : Setoid V)

open Classical in
/-- Sum one scan observable per initial class, using its chosen representative. -/
noncomputable def classSum (F : V → ℝ → ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → ℝ)
    (L : ℝ) (n : ℕ) (π : Fin n → E) (s : Fin n → ℝ) : ℝ :=
  ∑ q : Quotient eqv, F q.out L n π s

open Classical in
/-- Expansion over the representatives of the parent partition. -/
theorem classSum_apply (F : V → ℝ → ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → ℝ)
    (L : ℝ) (n : ℕ) (π : Fin n → E) (s : Fin n → ℝ) :
    classSum eqv F L n π s = ∑ q : Quotient eqv, F q.out L n π s := rfl

open Classical in
/-- Class summation preserves joint measurability and uniform boundedness. -/
theorem classSum_bound {F : V → ℝ → ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → ℝ} {C : ℝ}
    (h : ∀ v, AgeBound (F v) C) (hc : 0 ≤ C) :
    AgeBound (classSum eqv F) (Fintype.card (Quotient eqv) * C) :=
  AgeBound.sum (f := fun q : Quotient eqv => F q.out) (fun q => h q.out) hc

private theorem balance_sum {ι : Type*} [Fintype ι] (d L : ℝ) (x y z : ι → ℝ) :
    balance d L (∑ i, x i) (∑ i, y i) (∑ i, z i) = ∑ i, balance d L (x i) (y i) (z i) := by
  by_cases h : L ≤ d <;> simp only [balance_eq, h, ↓reduceIte, sum_add_distrib, sum_const_zero,
    mul_sum]

variable [Fintype E] [DecidableEq E] (G : Network V E) (a b : V) {r : E → ℝ}

/-- The summed balance costs at most one tail allowance per unit of open rank. -/
theorem integral_classSum_balance_le (hr : ∀ e, 0 ≤ r e) {Z : ℝ} (hZ : bZStar ≤ Z)
    (n : ℕ) (π : Fin n → E) (s : Fin n → ℝ) :
    (∫ L in Set.Ioi bL0, bDens L * balance (bondLongCutoff Z) L
      (classSum eqv (fun v => charge G eqv a b r v (bKStar ≤ ·)) L n π s)
      (classSum eqv (credit G eqv a b r) L n π s)
      (classSum eqv (payment G eqv r) L n π s)) ≤
        1 / 10000 * (openRank G eqv (occupied π) : ℝ) := by
  classical
  simp_rw [classSum_apply, balance_sum, mul_sum]
  rw [integral_finsetSum, ← sum_bondCompRank_div_eq_openRank, mul_sum]
  · exact sum_le_sum fun q _ => integral_class_balance_le G eqv a b q.out hr hZ π s
  · intro q _
    exact ((charge_bound G eqv a b q.out hr (bKStar ≤ ·)).balance
      (credit_bound G eqv a b q.out hr) (payment_bound G eqv q.out hr) _).integrable π s

variable {G}

private theorem payment_mean (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) (v : V) {L : ℝ}
    (hL : L ∈ Set.Ioi bL0) :
    markedPoissonExp r (fun n π s _ => payment G eqv r v L n π s) =
      markedPoissonExp (fun e => (1 - 120 * exp (-L)) * r e)
        (fun _ π _ _ => share (bondCompRank G eqv π v)) := by
  classical
  let f := fun S : Finset V => share (Clock.scanEqvClassCard eqv S - 1)
  have ht := tilt_lt_one hL (le_refl (120 : ℝ))
  exact (markedPoissonExp_bondScanLikelihood_eq hG eqv hr v (by positivity) ht
    (f := f) (fun _ => (share_mem _).1)).trans
      (markedPoissonExp_occupied _ (fun ω => f (univ.filter fun w => (eqv ⊔ G.conn ω) v w))).symm

/-- The complete payment sum has the law of the rank at reduced intensity, in expectation. -/
theorem mean_classSum_payment (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) {L : ℝ}
    (hL : L ∈ Set.Ioi bL0) :
    markedPoissonExp r (fun n π s _ => classSum eqv (payment G eqv r) L n π s) =
      expOpenRank G eqv (fun e => (1 - 120 * exp (-L)) * r e) := by
  classical
  let p := fun e => (1 - 120 * exp (-L)) * r e
  have hp : ∀ e, 0 ≤ p e := fun e => mul_nonneg
    (sub_nonneg.mpr (tilt_lt_one hL le_rfl).le) (hr e)
  let f := fun q : Quotient eqv => payment G eqv r q.out L
  let g := fun (q : Quotient eqv) (n : ℕ) (π : Fin n → E) (_ : Fin n → ℝ) =>
    share (bondCompRank G eqv π q.out)
  simp only [classSum_apply]
  rw [markedPoissonExp_sum_s hr univ (f := f)
    (fun q _ => (payment_bound G eqv q.out hr).bound L hL)
    (fun q _ n π => ((payment_bound G eqv q.out hr).meas n π).comp
      (measurable_const.prodMk measurable_id))]
  refine (sum_congr rfl (g := fun q => markedPoissonExp p (fun n π s _ => g q n π s))
    (fun q _ => payment_mean eqv hG hr q.out hL)).trans ?_
  rw [← markedPoissonExp_sum_s hp univ (f := g) (C := 1) (fun q _ n π _ => by
    rw [abs_of_nonneg (share_mem _).1]; exact (share_mem _).2) (fun _ _ _ _ => measurable_const)]
  simp only [g, share_eq, sum_bondCompRank_div_eq_openRank]
  exact markedPoissonExp_occupied p (fun ω => (openRank G eqv ω : ℝ))

end Percolation.Influence.BondExponent.RankBill
