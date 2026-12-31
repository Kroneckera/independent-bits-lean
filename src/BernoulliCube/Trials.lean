/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.StoppingLaw

/-!
# Sequential trials

See `GUIDE.md`, section 20. In a sequence of trials the history of the trial `k` is a stopping set
`Q k`. The success event `A k` and the loss of the trial are arbitrary, and the selector `χ k ≥ 0`
is known from the history. `sum_bernExp_trials_le`: if, given every history, the mean loss on the
success event is at most `c P(A k) + e` whenever `P(A k) ≥ θ`, then the expected loss of the
selected trials is at most `c` times the expected number of their successes, plus `Λ θ + e` for
every selected trial, `Λ` a bound for the loss.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Sequential trials.** Let the histories `Q k`, `k < n`, be stopping sets, the selectors
`χ k ≥ 0` be known from them, and the losses `loss k` lie in `[0, Λ]`. If, given every history
`Q k x`, the trial `k` has `E[1_{A k} loss k] ≤ c P(A k) + e` whenever `P(A k) ≥ θ`, then
`∑_k E[1_{A k} loss k χ k] ≤ c ∑_k E[1_{A k} χ k] + (Λ θ + e) ∑_k E χ k`. -/
theorem sum_bernExp_trials_le {p : ι → ℝ} (hp : IsBias p) (n : ℕ)
    (Q : ℕ → (ι → Bool) → Finset ι) (hQ : ∀ k < n, IsStoppingSet (Q k))
    (A : ℕ → Set (ι → Bool)) (loss χ : ℕ → (ι → Bool) → ℝ) {c e θ Λ : ℝ} (hc : 0 ≤ c)
    (he : 0 ≤ e) (hθ : 0 ≤ θ) (hloss : ∀ k < n, ∀ x, 0 ≤ loss k x ∧ loss k x ≤ Λ)
    (hχ : ∀ k < n, ∀ x, 0 ≤ χ k x)
    (hχQ : ∀ k < n, ∀ x y, χ k ((Q k x).piecewise x y) = χ k x)
    (h : ∀ k < n, ∀ x, θ ≤ condOn p (Q k x) ((A k).indicator 1) x →
      condOn p (Q k x) (fun y => (A k).indicator 1 y * loss k y) x ≤
        c * condOn p (Q k x) ((A k).indicator 1) x + e) :
    ∑ k ∈ range n, bernExp p (fun x => (A k).indicator 1 x * loss k x * χ k x) ≤
      c * ∑ k ∈ range n, bernExp p (fun x => (A k).indicator 1 x * χ k x) +
        (Λ * θ + e) * ∑ k ∈ range n, bernExp p (χ k) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  have hk := mem_range.1 hk
  have hΛ : 0 ≤ Λ := (hloss k hk ⊥).1.trans (hloss k hk ⊥).2
  have hA : ∀ y, 0 ≤ (A k).indicator (1 : (ι → Bool) → ℝ) y :=
    Set.indicator_one_nonneg (A k)
  -- the bound given the history, also when the success is unlikely
  have key : ∀ x, condOn p (Q k x) (fun y => (A k).indicator 1 y * loss k y) x ≤
      c * condOn p (Q k x) ((A k).indicator 1) x + (Λ * θ + e) := fun x => by
    rcases le_or_gt θ (condOn p (Q k x) ((A k).indicator 1) x) with hx | hx
    · linarith [h k hk x hx, mul_nonneg hΛ hθ]
    · have h0 : 0 ≤ condOn p (Q k x) ((A k).indicator 1) x := bernExp_nonneg hp fun y => hA _
      calc condOn p (Q k x) (fun y => (A k).indicator 1 y * loss k y) x
          ≤ Λ * condOn p (Q k x) ((A k).indicator 1) x := by
            rw [condOn_apply, condOn_apply, ← bernExp_const_mul]
            exact bernExp_mono hp fun y => (mul_le_mul_of_nonneg_left (hloss k hk _).2
              (hA _)).trans_eq (mul_comm _ _)
        _ ≤ Λ * θ := mul_le_mul_of_nonneg_left hx.le hΛ
        _ ≤ c * condOn p (Q k x) ((A k).indicator 1) x + (Λ * θ + e) := by
            linarith [mul_nonneg hc h0]
  rw [(hQ k hk).bernExp_mul p (fun y => (A k).indicator 1 y * loss k y) (hχQ k hk),
    (hQ k hk).bernExp_mul p ((A k).indicator 1) (hχQ k hk), ← bernExp_const_mul,
    ← bernExp_const_mul, ← bernExp_add]
  refine bernExp_mono hp fun x => ?_
  calc _ ≤ (c * condOn p (Q k x) ((A k).indicator 1) x + (Λ * θ + e)) * χ k x :=
        mul_le_mul_of_nonneg_right (key x) (hχ k hk x)
    _ = _ := by ring

end BernoulliCube
