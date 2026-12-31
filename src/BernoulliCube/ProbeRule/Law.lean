/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Coordinate
public import BernoulliCube.ProbeRule.Basic

/-!
# Probe rules: the law of the transcript

Each answer of a probe rule is fresh given the past, so means along the answers are computed one
probe at a time. The functions `f j`, `g j` of the `j`-th answer may depend on the step `j`; after
the rule has stopped a step contributes a constant. See `GUIDE.md`, section 20.

* `bernProb_history_eq`: a transcript has the product of the weights of its answers as probability.
* `bernExp_sum_answer`: the mean of a sum along the answers; `bernExp_sum_answer_sq` is the second
  moment of a sum of centered terms.
* `bernExp_prod_answer_le`: the mean of a product along the answers is at most the product of the
  bounds for the means of the factors.
* `bernExp_openCount`: the mean number of open answers.
-/

@[expose] public section

open Finset

namespace BernoulliCube.ProbeRule

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ProbeRule ι)

/-- **The law of the transcript**: the first `k` probes of `x` are those of a random word with
the product of the weights of their answers as probability. -/
theorem bernProb_history_eq (p : ι → ℝ) (k : ℕ) (x : ι → Bool) :
    bernProb p {y | r.history k y = r.history k x} =
      ∏ i ∈ r.prefixSet k x, if x i then p i else 1 - p i := by
  simp only [r.history_eq_iff, bernProb_forall_mem_eq]

/-- **Sums along the answers.** The mean of a sum of functions of the answers is the mean of the
sum of their means over the bit of each probed coordinate. -/
theorem bernExp_sum_answer (p : ι → ℝ) (k : ℕ) (f : ℕ → ι × Bool → ℝ) :
    bernExp p (fun x => ∑ j ∈ range k, (r.answer j x).elim 0 (f j)) =
      bernExp p fun x => ∑ j ∈ range k, (r.answer j x).elim 0 fun a =>
        p a.1 * f j (a.1, true) + (1 - p a.1) * f j (a.1, false) := by
  induction k generalizing r f with
  | zero => simp
  | succ k ih =>
    rcases hn : r.next [] with _ | i
    · simp [answer_of_next_eq_none r hn]
    · -- the first probe is `i`; the later answers on `update x i b` are those of `shift (i, b)`
      conv_lhs => rw [bernExp_split p _ i]
      conv_rhs => rw [bernExp_split p _ i]
      simp only [r.sum_range_succ_answer_update hn fun _ => (0 : ℝ), bernExp_add, bernExp_const,
        ih (r.shift (i, _)) fun j => f (j + 1)]
      ring

/-- A sum of centered functions of the answers has mean zero. -/
theorem bernExp_sum_answer_eq_zero {p : ι → ℝ} (k : ℕ) {f : ℕ → ι × Bool → ℝ}
    (hf : ∀ j i, p i * f j (i, true) + (1 - p i) * f j (i, false) = 0) :
    bernExp p (fun x => ∑ j ∈ range k, (r.answer j x).elim 0 (f j)) = 0 := by
  rw [bernExp_sum_answer]
  refine (bernExp_congr p fun x => sum_eq_zero fun j _ => ?_).trans (bernExp_const p 0)
  cases r.answer j x <;> simp [hf]

/-- **The second moment of a sum of centered functions of the answers** is the mean of the sum of
their second moments: the cross terms vanish, since each answer is fresh given the past. -/
theorem bernExp_sum_answer_sq {p : ι → ℝ} (k : ℕ) {f : ℕ → ι × Bool → ℝ}
    (hf : ∀ j i, p i * f j (i, true) + (1 - p i) * f j (i, false) = 0) :
    bernExp p (fun x => (∑ j ∈ range k, (r.answer j x).elim 0 (f j)) ^ 2) =
      bernExp p fun x => ∑ j ∈ range k, (r.answer j x).elim 0 fun a =>
        p a.1 * f j (a.1, true) ^ 2 + (1 - p a.1) * f j (a.1, false) ^ 2 := by
  induction k generalizing r f with
  | zero => simp
  | succ k ih =>
    rcases hn : r.next [] with _ | i
    · simp [answer_of_next_eq_none r hn]
    · have hf' : ∀ j i, p i * f (j + 1) (i, true) + (1 - p i) * f (j + 1) (i, false) = 0 :=
        fun j => hf (j + 1)
      conv_lhs => rw [bernExp_split p _ i]
      conv_rhs => rw [bernExp_split p _ i]
      simp only [r.sum_range_succ_answer_update hn fun _ => (0 : ℝ), add_sq, bernExp_add,
        bernExp_const, bernExp_const_mul, bernExp_sum_answer_eq_zero _ k hf', ih _ hf']
      ring

/-- **Products along the answers**, bounded one probe at a time. Let the factor of the step `j` be
`g j` of its answer, and `c j` after the rule has stopped. If `ρ j ≥ c j` bounds the mean of `g j`
over the bit of every coordinate read by the rule, then the mean of the product of the first `k`
factors is at most `∏ ρ j`. -/
theorem bernExp_prod_answer_le {p : ι → ℝ} (hp : IsBias p) (k : ℕ) {g : ℕ → ι × Bool → ℝ}
    {c ρ : ℕ → ℝ} (hg : ∀ j a, 0 ≤ g j a) (hc : ∀ j, 0 ≤ c j) (hcρ : ∀ j, c j ≤ ρ j)
    (hgρ : ∀ j i, r.Reads i → p i * g j (i, true) + (1 - p i) * g j (i, false) ≤ ρ j) :
    bernExp p (fun x => ∏ j ∈ range k, (r.answer j x).elim (c j) (g j)) ≤
      ∏ j ∈ range k, ρ j := by
  induction k generalizing r g c ρ with
  | zero => simp [bernExp_const]
  | succ k ih =>
    rcases hn : r.next [] with _ | i
    · simp only [answer_of_next_eq_none r hn, Option.elim_none, bernExp_const]
      exact prod_le_prod₀ (fun j _ => hc j) fun j _ => hcρ j
    · have hP : 0 ≤ ∏ j ∈ range k, ρ (j + 1) := prod_nonneg fun j _ => (hc _).trans (hcρ _)
      have hrec : ∀ b, bernExp p (fun x => ∏ j ∈ range (k + 1),
          (r.answer j (Function.update x i b)).elim (c j) (g j)) ≤
            g 0 (i, b) * ∏ j ∈ range k, ρ (j + 1) := fun b => by
        simp only [r.prod_range_succ_answer_update hn c, bernExp_const_mul]
        exact mul_le_mul_of_nonneg_left (ih (r.shift (i, b)) (fun j => hg (j + 1))
          (fun j => hc (j + 1)) (fun j => hcρ (j + 1))
          fun j i' h => hgρ (j + 1) i' h.of_shift) (hg 0 _)
      calc _ ≤ p i * (g 0 (i, true) * ∏ j ∈ range k, ρ (j + 1)) +
            (1 - p i) * (g 0 (i, false) * ∏ j ∈ range k, ρ (j + 1)) := by
            rw [bernExp_split p _ i]
            exact add_le_add (mul_le_mul_of_nonneg_left (hrec true) (hp i).1)
              (mul_le_mul_of_nonneg_left (hrec false) (sub_nonneg.2 (hp i).2))
        _ = (p i * g 0 (i, true) + (1 - p i) * g 0 (i, false)) * ∏ j ∈ range k, ρ (j + 1) := by
            ring
        _ ≤ ρ 0 * ∏ j ∈ range k, ρ (j + 1) :=
            mul_le_mul_of_nonneg_right (hgρ 0 i ⟨[], hn⟩) hP
        _ = ∏ j ∈ range (k + 1), ρ j := by rw [prod_range_succ', mul_comm]

/-- The mean number of open answers is the mean sum of the biases of the probed coordinates. -/
theorem bernExp_openCount (p : ι → ℝ) (k : ℕ) :
    bernExp p (fun x => (r.openCount k x : ℝ)) =
      bernExp p fun x => ∑ i ∈ r.prefixSet k x, p i := by
  simp only [openCount_eq_sum, r.sum_prefixSet_eq_sum_answer (fun a => p a.1)]
  rw [r.bernExp_sum_answer p k fun _ a => bitInd a.2]
  simp

/-- At a common bias `u` the mean number of open answers is `u` times the mean number of
probes. -/
theorem bernExp_openCount_const (u : ℝ) (k : ℕ) :
    bernExp (fun _ => u) (fun x => (r.openCount k x : ℝ)) =
      u * bernExp (fun _ => u) fun x => (r.probeCount k x : ℝ) := by
  simp only [bernExp_openCount, sum_const, card_prefixSet, nsmul_eq_mul, mul_comm _ u,
    bernExp_const_mul]

end BernoulliCube.ProbeRule
