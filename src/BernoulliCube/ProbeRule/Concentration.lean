/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Concentration
public import BernoulliCube.ProbeRule.Score

/-!
# Concentration along probe rules

See `GUIDE.md`, section 20.

* `ProbeRule.bernExp_exp_sum_answer_le`: **Azuma's inequality along a rule**. A sum of centered
  functions `f j` of the answers with `|f j| ≤ c j` has `E e^{∑ⱼ f j} ≤ e^{∑ⱼ (c j) ^ 2 / 2}`;
  `ProbeRule.bernExp_exp_sum_score_le` is the form for weighted sums of scores.
* `ProbeRule.bernProb_openCount_lt_le_exp_mul`: **the Chernoff bound for prefixes** with a parameter
  `ξ ≥ 0`. When every coordinate read by the rule has bias at least `u`, the event that `k` probes
  are made with fewer than `s` open answers has probability at most
  `e ^ (ξ s) (1 - u (1 - e ^ (-ξ))) ^ k`. For `ξ = 1` this is `e ^ s (1 - u + u / e) ^ k`
  (`ProbeRule.bernProb_openCount_lt_le`), hence at most `e ^ (s - (1 - 1 / e) k u)`
  (`ProbeRule.bernProb_openCount_lt_le_exp`).
-/

@[expose] public section

open Finset Real

namespace BernoulliCube

/-- **Hoeffding's lemma for two values**: a centered variable with values `y₁` (probability `t`)
and `y₀`, bounded by `K`, has `E e^Y ≤ e^{K ^ 2 / 2}`. -/
private theorem mean_exp_le_exp_sq {t y₁ y₀ K : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hy : t * y₁ + (1 - t) * y₀ = 0) (h₁ : |y₁| ≤ K) (h₀ : |y₀| ≤ K) :
    t * exp y₁ + (1 - t) * exp y₀ ≤ exp (K ^ 2 / 2) := by
  have h := bernExp_exp_mul_le (ι := Unit) (p := fun _ => t) (fun _ => ⟨ht0, ht1⟩)
    (Y := fun x => if x () then y₁ else y₀) (K := K) (fun x => by split_ifs <;> assumption)
    ((bernExp_comp_apply _ () fun b => if b then y₁ else y₀).trans (by simpa using hy)) 1
  rw [bernExp_comp_apply _ () fun b => exp (1 * if b then y₁ else y₀)] at h
  simpa using h

namespace ProbeRule

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ProbeRule ι) {p : ι → ℝ}

/-! ### Adapted sums -/

/-- **Azuma's inequality along a rule**: if the function `f j` of the `j`-th answer is centered and
bounded by `c j` at every coordinate read by the rule, then
`E e^{∑ⱼ f j} ≤ e^{∑ⱼ (c j) ^ 2 / 2}`. -/
theorem bernExp_exp_sum_answer_le (hp : IsBias p) (k : ℕ) {f : ℕ → ι × Bool → ℝ} {c : ℕ → ℝ}
    (hf : ∀ j i, r.Reads i → p i * f j (i, true) + (1 - p i) * f j (i, false) = 0)
    (hc : ∀ j i b, r.Reads i → |f j (i, b)| ≤ c j) :
    bernExp p (fun x => exp (∑ j ∈ range k, (r.answer j x).elim 0 (f j))) ≤
      exp (∑ j ∈ range k, c j ^ 2 / 2) := by
  have hpt : ∀ x, exp (∑ j ∈ range k, (r.answer j x).elim 0 (f j)) =
      ∏ j ∈ range k, (r.answer j x).elim 1 fun a => exp (f j a) := fun x => by
    rw [exp_sum]
    exact prod_congr rfl fun j _ => by cases r.answer j x <;> simp
  simp only [hpt, exp_sum]
  exact r.bernExp_prod_answer_le hp k (fun _ _ => (exp_pos _).le) (fun _ => zero_le_one)
    (fun j => one_le_exp (by positivity)) fun j i hi =>
      mean_exp_le_exp_sq (hp i).1 (hp i).2 (hf j i hi) (hc j i _ hi) (hc j i _ hi)

/-- **Sub-Gaussian score sums.** If the scores of the coordinates read by a rule are bounded by
`K`, then for deterministic weights `aⱼ` the score sum of the first `k` probes satisfies
`E e^{z ∑ⱼ aⱼ Yⱼ} ≤ e^{K ^ 2 z ^ 2 / 2 · ∑ⱼ aⱼ ^ 2}`. -/
theorem bernExp_exp_sum_score_le (hp : IsBias p) {K : ℝ}
    (hK : ∀ i b, r.Reads i → |probeScore p (i, b)| ≤ K) (k : ℕ) (a : ℕ → ℝ) (z : ℝ) :
    bernExp p (fun x => exp (z * ∑ j ∈ range k, a j * r.score p j x)) ≤
      exp (K ^ 2 * z ^ 2 / 2 * ∑ j ∈ range k, a j ^ 2) := by
  have h := r.bernExp_exp_sum_answer_le hp k (f := fun j b => z * a j * probeScore p b)
    (c := fun j => |z * a j| * K)
    (fun j i _ => by linear_combination z * a j * mean_probeScore p i)
    fun j i b hi => by rw [abs_mul]; gcongr; exact hK i b hi
  have hS : ∀ x, ∑ j ∈ range k, (r.answer j x).elim 0 (fun b => z * a j * probeScore p b) =
      z * ∑ j ∈ range k, a j * r.score p j x := fun x => by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [← mul_score, mul_assoc]
  simp only [hS] at h
  refine h.trans_eq (congrArg exp ?_)
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [mul_pow, sq_abs]; ring

/-! ### Chernoff bounds for prefixes -/

/-- **The Chernoff bound for prefixes with a free parameter** `ξ ≥ 0`: when every coordinate read by
the rule has bias at least `u ≤ 1`, `k` probes are made with fewer than `s` open answers with
probability at most `e ^ (ξ s) (1 - u (1 - e ^ (-ξ))) ^ k`. -/
theorem bernProb_openCount_lt_le_exp_mul (hp : IsBias p) {u : ℝ} (hu1 : u ≤ 1)
    (hu : ∀ i, r.Reads i → u ≤ p i) {ξ : ℝ} (hξ : 0 ≤ ξ) (k : ℕ) (s : ℝ) :
    bernProb p {x | r.probeCount k x = k ∧ (r.openCount k x : ℝ) < s} ≤
      exp (ξ * s) * (1 - u * (1 - exp (-ξ))) ^ k := by
  have hq0 := (exp_pos (-ξ)).le
  have hq : 0 ≤ 1 - exp (-ξ) := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 hξ))
  have hρ : 0 ≤ 1 - u * (1 - exp (-ξ)) := by linarith [mul_le_mul_of_nonneg_right hu1 hq]
  -- the product of the factors `e ^ (-ξ bit)`, `0` after the rule has stopped
  have hmain := r.bernExp_prod_answer_le hp k (g := fun _ a => exp (-(ξ * bitInd a.2)))
    (c := fun _ => 0) (ρ := fun _ => 1 - u * (1 - exp (-ξ))) (fun _ _ => (exp_pos _).le)
    (fun _ => le_rfl) (fun _ => hρ) fun _ i hi => by
      have h := mul_le_mul_of_nonneg_right (hu i hi) hq
      simp only [bitInd_true, bitInd_false, mul_one, mul_zero, neg_zero, exp_zero]
      linarith
  rw [prod_const, card_range] at hmain
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmain (exp_pos (ξ * s)).le)
  rw [← bernExp_const_mul, bernProb_def]
  refine bernExp_mono hp fun x => ?_
  by_cases hx : r.probeCount k x = k ∧ (r.openCount k x : ℝ) < s
  · rw [Set.indicator_of_mem (by exact hx), Pi.one_apply, r.prod_answer_elim, hx.1, Nat.sub_self,
      pow_zero, mul_one, ← exp_sum, sum_neg_distrib, ← mul_sum,
      r.sum_prefixSet_eq_sum_answer fun a => bitInd a.2, ← openCount_eq_sum, ← exp_add]
    exact one_le_exp (by linarith [mul_le_mul_of_nonneg_left hx.2.le hξ])
  · rw [Set.indicator_of_notMem (by exact hx)]
    exact mul_nonneg (exp_pos _).le (prod_nonneg fun j _ => by
      cases r.answer j x <;> simp [exp_nonneg])

/-- **The Chernoff bound for prefixes** at `ξ = 1`: when every coordinate read by the rule has bias
at least `u ≤ 1`, `k` probes are made with fewer than `s` open answers with probability at most
`e ^ s (1 - u + u / e) ^ k`. -/
theorem bernProb_openCount_lt_le (hp : IsBias p) {u : ℝ} (hu1 : u ≤ 1)
    (hu : ∀ i, r.Reads i → u ≤ p i) (k : ℕ) (s : ℝ) :
    bernProb p {x | r.probeCount k x = k ∧ (r.openCount k x : ℝ) < s} ≤
      exp s * (1 - u + u / exp 1) ^ k := by
  have h := r.bernProb_openCount_lt_le_exp_mul hp hu1 hu zero_le_one k s
  rwa [one_mul, exp_neg, show 1 - u * (1 - (exp 1)⁻¹) = 1 - u + u / exp 1 by ring] at h

/-- **The Chernoff bound for prefixes**, exponential form: when every coordinate read by the rule
has bias at least `u`, `k` probes are made with fewer than `s` open answers with probability at most
`e ^ (s - (1 - 1 / e) k u)`. -/
theorem bernProb_openCount_lt_le_exp (hp : IsBias p) {u : ℝ} (hu : ∀ i, r.Reads i → u ≤ p i)
    (k : ℕ) (s : ℝ) :
    bernProb p {x | r.probeCount k x = k ∧ (r.openCount k x : ℝ) < s} ≤
      exp (s - (1 - exp (-1)) * (k * u)) := by
  rcases le_or_gt u 1 with hu1 | hu1
  · rw [sub_eq_add_neg, exp_add]
    exact (r.bernProb_openCount_lt_le hp hu1 hu k s).trans
      (mul_le_mul_of_nonneg_left (one_sub_add_div_exp_one_pow_le hu1 k) (exp_pos s).le)
  · -- a rule that reads a coordinate has `u ≤ 1`, so `r` makes no probe
    have h0 : ∀ x, r.probeCount k x = 0 := fun x => List.length_eq_zero_iff.2 <|
      List.eq_nil_iff_forall_not_mem.2 fun a ha => hu1.not_ge <|
        (hu a.1 (r.reads_of_mem_history ha)).trans (hp a.1).2
    rcases k.eq_zero_or_pos with rfl | hk
    · simpa using r.bernProb_openCount_lt_le hp zero_le_one (fun i _ => (hp i).1) 0 s
    · simp only [h0, hk.ne, false_and, Set.ofPred_false, bernProb_empty]
      exact (exp_pos _).le

end ProbeRule

end BernoulliCube
