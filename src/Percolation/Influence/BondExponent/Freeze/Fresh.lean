/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Freeze.StepSplit

/-!
# Freshness at a decreasing-mark bond freeze

Conditionally on the disclosure and all preceding freeze times, the full occupancy is obtained
by adjoining independent Bernoulli bits at the residual Poisson rates. The integral identity
also applies to zero rates, loops and arbitrary initial partitions. See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.BondExponent

open FreezeStep

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Network V E) (eqv : Setoid V) (a b : V) {r : E → ℝ} {L : ℝ}

/-- Weighted freshness of the residual occupation for a finite adapted weight. A uniform
bound on the weight is unnecessary for the nonnegative integral. -/
theorem poissonLIntegral_wbFreeze_fresh (hr : ∀ e, 0 ≤ r e) (hL : 0 ≤ L)
    {g : List (E × ℝ) → ℝ≥0∞} (hg : Adapted G eqv a b L g)
    {Ψ : (E → Bool) → (E → Bool) → ℝ} (hΨ : ∀ X Y, 0 ≤ Ψ X Y) :
    (poissonLIntegral r fun w => g w * ENNReal.ofReal
      (bernExp (rateBias fun e => wbFreezeTime G eqv a b L w e * r e)
        fun ω => Ψ (wbExposed G eqv a b L w) (wbExposed G eqv a b L w ⊔ ω))) =
    poissonLIntegral r fun w => g w * ENNReal.ofReal
      (Ψ (wbExposed G eqv a b L w) (wordOccupied w)) := by
  let I (S : Finset E) := poissonLIntegral r fun w =>
    g w * ENNReal.ofReal (test Ψ G eqv a b r L S w)
  have h (S : Finset E) : I S = I ∅ := by
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert e S he ih => exact (integral_insert hg hr hL hΨ he).symm.trans ih
  simpa only [I, test_empty, test_univ] using h univ

private theorem marked_test_eq (hr : ∀ e, 0 ≤ r e) {g : List (E × ℝ) → ℝ} {B : ℝ}
    (hg0 : ∀ w, 0 ≤ g w) (hgB : ∀ w, g w ≤ B)
    (hgm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun u : Fin m → ℝ => g (List.ofFn fun k => (π k, u k)))
    {Ψ : (E → Bool) → (E → Bool) → ℝ} (hΨ : ∀ X Y, 0 ≤ Ψ X Y) (S : Finset E) :
    (markedPoissonExp r fun _ π _ mark =>
      let w := List.ofFn fun k => (π k, mark k)
      g w * test Ψ G eqv a b r L S w) =
    (poissonLIntegral r fun w => ENNReal.ofReal (g w) *
      ENNReal.ofReal (test Ψ G eqv a b r L S w)).toReal := by
  let C := ∑ X, ∑ Y, Ψ X Y
  have hC : ∀ X Y, Ψ X Y ∈ Set.Icc 0 C := fun X Y => ⟨hΨ X Y,
    (single_le_sum (fun Y _ => hΨ X Y) (mem_univ Y)).trans
      (single_le_sum (fun X _ => sum_nonneg fun Y _ => hΨ X Y) (mem_univ X))⟩
  have hB := (hg0 []).trans (hgB [])
  have hC0 : 0 ≤ C := sum_nonneg fun X _ => sum_nonneg fun Y _ => hΨ X Y
  have ht := test_mem G eqv a b L hr hC S
  simp_rw [← ENNReal.ofReal_mul (hg0 _)]
  exact markedPoissonExp_eq_toReal_poissonLIntegral hr
    (F := fun w => g w * test Ψ G eqv a b r L S w) (mul_nonneg hB hC0)
    (fun w => mul_nonneg (hg0 w) (ht w).1)
    (fun w => mul_le_mul (hgB w) (ht w).2 (ht w).1 hB)
    (fun m π => (hgm m π).mul (measurable_test_append Ψ G eqv a b r L S [] π))

/-- Weighted freshness for the disclosure `mark ≥ T_e(L)`. For every bounded nonnegative
weight determined by the times at ages `l ≤ L` and the exposed bits, adding an independent
residual configuration at rates `T_e(L) * r e` has the same joint test as full occupancy. -/
theorem markedPoissonExp_wbFreeze_fresh (hr : ∀ e, 0 ≤ r e) (hL : 0 ≤ L)
    {g : List (E × ℝ) → ℝ} {B : ℝ} (hg0 : ∀ w, 0 ≤ g w) (hgB : ∀ w, g w ≤ B)
    (hg_dep : ∀ w z, (∀ l ≤ L, wbFreezeTime G eqv a b l w = wbFreezeTime G eqv a b l z) →
      wbExposed G eqv a b L w = wbExposed G eqv a b L z → g w = g z)
    (hg_meas : ∀ (m : ℕ) (w : List (E × ℝ)) (π : Fin m → E),
      Measurable fun u : Fin m → ℝ => g (w ++ List.ofFn fun k => (π k, u k)))
    {Ψ : (E → Bool) → (E → Bool) → ℝ} (hΨ : ∀ X Y, 0 ≤ Ψ X Y) :
    (markedPoissonExp r fun _ π _ mark =>
      let w := List.ofFn fun k => (π k, mark k)
      g w * bernExp (rateBias fun e => wbFreezeTime G eqv a b L w e * r e)
        (fun ω => Ψ (wbExposed G eqv a b L w) (wbExposed G eqv a b L w ⊔ ω))) =
    markedPoissonExp r fun _ π _ mark =>
      let w := List.ofFn fun k => (π k, mark k)
      g w * Ψ (wbExposed G eqv a b L w) (occupied π) := by
  have hg : Adapted G eqv a b L (fun w => ENNReal.ofReal (g w)) :=
    ⟨fun _ => ENNReal.ofReal_ne_top,
      fun w z ht hx _ => congrArg ENNReal.ofReal (hg_dep w z ht hx),
      fun m w π => (hg_meas m w π).ennreal_ofReal⟩
  have bridge := marked_test_eq G eqv a b (L := L) hr hg0 hgB (fun m => hg_meas m []) hΨ
  have left := bridge univ
  have right := bridge ∅
  simp only [test_univ] at left
  simp only [test_empty, wordOccupied_ofFn] at right
  exact left.trans ((congrArg ENNReal.toReal
    (poissonLIntegral_wbFreeze_fresh G eqv a b hr hL hg hΨ)).trans right.symm)

/-- Without a weight or a separate disclosure test, completing the freeze recovers the
original Bernoulli law. -/
theorem markedPoissonExp_wbFreeze_fresh_const (hr : ∀ e, 0 ≤ r e) (hL : 0 ≤ L)
    {Φ : (E → Bool) → ℝ} (hΦ : ∀ ω, 0 ≤ Φ ω) :
    (markedPoissonExp r fun _ π _ mark =>
      let w := List.ofFn fun k => (π k, mark k)
      bernExp (rateBias fun e => wbFreezeTime G eqv a b L w e * r e)
        (fun ω => Φ (wbExposed G eqv a b L w ⊔ ω))) = bernExp (rateBias r) Φ := by
  have h := markedPoissonExp_wbFreeze_fresh G eqv a b hr hL
    (g := fun _ => 1) (B := 1) (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => measurable_const) (Ψ := fun _ => Φ) (fun _ => hΦ)
  simp only [one_mul] at h
  exact h.trans (markedPoissonExp_occupied r Φ)

end Percolation.Influence.BondExponent
