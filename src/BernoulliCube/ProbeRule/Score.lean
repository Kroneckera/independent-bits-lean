/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ProbeRule.Law
public import BernoulliCube.Russo
public import BernoulliCube.StoppingSetInfluence

/-!
# Probe scores and the derivative of an event decided by a probe rule

The score of an answer `(i, xᵢ)` is `(xᵢ - pᵢ) / (pᵢ (1 - pᵢ))`. It is centered with second moment
`(pᵢ (1 - pᵢ))⁻¹`, and the influence of `i` is the covariance with the score of `i`. For a function
decided by the first `k` probes of a rule the unprobed coordinates do not contribute, so its
derivative in a common bias is its mean against the sum of the scores of the probes. See `GUIDE.md`,
section 20.

* `probeScore p a`: the score of the answer `a`; `ProbeRule.score r p j x` is the score of the
  `j`-th probe, `0` after the rule has stopped.
* `influence_eq_bernExp_mul_probeScore`: `Iᵢ(f) = E[f · scoreᵢ]`.
* `ProbeRule.sum_influence_eq_bernExp_mul_sum_score`, `ProbeRule.hasDerivAt_bernExp_eq_score`:
  **the score identity** `d/du E_u F = E_u[F ∑ⱼ Yⱼ]`.
* `ProbeRule.bernExp_sum_mul_score_sq`: `E(∑ⱼ aⱼ Yⱼ) ^ 2 = E ∑ⱼ aⱼ ^ 2 (pᵢⱼ (1 - pᵢⱼ))⁻¹`.
* `ProbeRule.abs_deriv_bernProb_le`: `|d/du P_u(A)| ≤ √(P_u(A) E_u J / (u (1 - u)))` for an event
  `A` decided by the first `k` probes, `J` the number of probes.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*}

/-! ### The score of an answer -/

/-- The score `(xᵢ - pᵢ) / (pᵢ (1 - pᵢ))` of the answer `a = (i, xᵢ)`; it is `0` when
`pᵢ (1 - pᵢ) = 0`. -/
noncomputable def probeScore (p : ι → ℝ) (a : ι × Bool) : ℝ :=
  (bitInd a.2 - p a.1) / (p a.1 * (1 - p a.1))

/-- The score of an open answer is `1 / pᵢ`. -/
theorem probeScore_true (p : ι → ℝ) {i : ι} (h1 : p i ≠ 1) :
    probeScore p (i, true) = (p i)⁻¹ := by
  rw [probeScore, bitInd_true, div_mul_cancel_right₀ (sub_ne_zero.2 h1.symm)]

/-- The score of a closed answer is `-1 / (1 - pᵢ)`. -/
theorem probeScore_false (p : ι → ℝ) {i : ι} (h0 : p i ≠ 0) :
    probeScore p (i, false) = -(1 - p i)⁻¹ := by
  rw [probeScore, bitInd_false, zero_sub, neg_div, div_mul_cancel_left₀ h0]

/-- **Scores are centered.** -/
theorem mean_probeScore (p : ι → ℝ) (i : ι) :
    p i * probeScore p (i, true) + (1 - p i) * probeScore p (i, false) = 0 := by
  simp only [probeScore, bitInd_true, bitInd_false]
  ring

/-- **The second moment of a score** is `(pᵢ (1 - pᵢ))⁻¹`. -/
theorem mean_probeScore_sq (p : ι → ℝ) (i : ι) :
    p i * probeScore p (i, true) ^ 2 + (1 - p i) * probeScore p (i, false) ^ 2 =
      (p i * (1 - p i))⁻¹ := by
  by_cases h : p i * (1 - p i) = 0
  · simp [probeScore, h]
  · obtain ⟨h0, h1⟩ := mul_ne_zero_iff.1 h
    simp only [probeScore, bitInd_true, bitInd_false]
    field_simp
    ring

/-- Scores are bounded by `K` when `1 / pᵢ ≤ K` and `1 / (1 - pᵢ) ≤ K`. -/
theorem abs_probeScore_le {p : ι → ℝ} {i : ι} {K : ℝ} (h0 : 0 < p i) (h1 : p i < 1)
    (hK0 : (p i)⁻¹ ≤ K) (hK1 : (1 - p i)⁻¹ ≤ K) (b : Bool) : |probeScore p (i, b)| ≤ K := by
  cases b with
  | true => rwa [probeScore_true p h1.ne, abs_of_pos (inv_pos.2 h0)]
  | false => rwa [probeScore_false p h0.ne', abs_neg, abs_of_pos (inv_pos.2 (sub_pos.2 h1))]

/-- The score of the `j`-th probe of `r` on `x` under the biases `p`, `0` once `r` has
stopped. -/
noncomputable def ProbeRule.score (r : ProbeRule ι) (p : ι → ℝ) (j : ℕ) (x : ι → Bool) : ℝ :=
  (r.answer j x).elim 0 (probeScore p)

/-- A multiple of the score of a probe, as a function of the answer. -/
theorem ProbeRule.mul_score (r : ProbeRule ι) (p : ι → ℝ) (c : ℝ) (j : ℕ) (x : ι → Bool) :
    c * r.score p j x = (r.answer j x).elim 0 fun a => c * probeScore p a := by
  unfold ProbeRule.score
  cases r.answer j x <;> simp

/-- The score of a probe is bounded by a bound for the scores of the coordinates read by the
rule. -/
theorem ProbeRule.abs_score_le (r : ProbeRule ι) {p : ι → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ i b, r.Reads i → |probeScore p (i, b)| ≤ K) (j : ℕ) (x : ι → Bool) :
    |r.score p j x| ≤ K := by
  unfold ProbeRule.score
  cases h : r.answer j x with
  | none => simpa using hK0
  | some a => exact hK a.1 a.2 (r.reads_of_answer_eq_some h)

/-! ### Scores and influences -/

variable [Fintype ι] [DecidableEq ι]

/-- **The influence of `i` as a covariance with the score of `i`**: for `pᵢ ∉ {0, 1}`,
`Iᵢ(f) = E[f · (xᵢ - pᵢ) / (pᵢ (1 - pᵢ))]`. -/
theorem influence_eq_bernExp_mul_probeScore (p : ι → ℝ) (f : (ι → Bool) → ℝ) {i : ι}
    (h0 : p i ≠ 0) (h1 : p i ≠ 1) :
    influence p f i = bernExp p fun x => f x * probeScore p (i, x i) := by
  have h1' : 1 - p i ≠ 0 := sub_ne_zero.2 h1.symm
  rw [influence_eq_sub]
  conv_rhs => rw [bernExp_split p _ i]
  simp only [Function.update_self, probeScore_true p h1, probeScore_false p h0, mul_comm (f _),
    bernExp_const_mul]
  field_simp
  ring

namespace ProbeRule

variable (r : ProbeRule ι)

/-- **Unprobed coordinates have no influence on the mean**: for `F` decided by the first `k`
probes, the influence of `i` is the mean of `F` times the score of `i` on the event that `i` is
probed. -/
theorem influence_eq_bernExp_mul_ite (p : ι → ℝ) (k : ℕ) {F : (ι → Bool) → ℝ}
    (hF : ∀ x y, r.history k x = r.history k y → F x = F y) {i : ι} (h0 : p i ≠ 0)
    (h1 : p i ≠ 1) :
    influence p F i =
      bernExp p fun x => F x * if i ∈ r.prefixSet k x then probeScore p (i, x i) else 0 := by
  have h := bernExp_mul_ite_centered p (r.isStoppingSet_prefixSet k)
    (fun x y hxy => hF y x (r.history_eq_iff.2 fun j hj => (hxy j hj).symm)) i
  rw [influence_eq_bernExp_mul_probeScore p F h0 h1]
  simp only [probeScore, ← mul_div_assoc, bernExp_div_const, ← h]
  rw [← bernExp_div_const]
  exact bernExp_congr p fun x => by split_ifs <;> ring

/-- **The score identity**: for biases off `{0, 1}` and `F` decided by the first `k` probes, the
total influence is the mean of `F` times the sum of the probe scores. -/
theorem sum_influence_eq_bernExp_mul_sum_score {p : ι → ℝ} (hp : ∀ i, p i ≠ 0 ∧ p i ≠ 1)
    (k : ℕ) {F : (ι → Bool) → ℝ} (hF : ∀ x y, r.history k x = r.history k y → F x = F y) :
    ∑ i, influence p F i = bernExp p fun x => F x * ∑ j ∈ range k, r.score p j x := by
  rw [sum_congr rfl fun i _ => r.influence_eq_bernExp_mul_ite p k hF (hp i).1 (hp i).2,
    ← bernExp_finset_sum]
  refine bernExp_congr p fun x => ?_
  rw [← mul_sum, sum_ite_mem, univ_inter, r.sum_prefixSet_eq_sum_answer (probeScore p)]
  rfl

/-- **The score identity for the derivative**: at a common bias `u ∈ (0, 1)`, for `F` decided by
the first `k` probes, `d/du E_u F = E_u[F ∑ⱼ Yⱼ]`. -/
theorem hasDerivAt_bernExp_eq_score (k : ℕ) {F : (ι → Bool) → ℝ}
    (hF : ∀ x y, r.history k x = r.history k y → F x = F y) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    HasDerivAt (fun v => bernExp (fun _ => v) F)
      (bernExp (fun _ => u) fun x => F x * ∑ j ∈ range k, r.score (fun _ => u) j x) u :=
  (hasDerivAt_bernExp_const F u).congr_deriv
    (r.sum_influence_eq_bernExp_mul_sum_score (fun _ => ⟨h0.ne', h1.ne⟩) k hF)

/-- **The second moment of a weighted score sum**: the cross terms vanish and each probe
contributes `aⱼ ^ 2 (pᵢ (1 - pᵢ))⁻¹`. -/
theorem bernExp_sum_mul_score_sq (p : ι → ℝ) (k : ℕ) (a : ℕ → ℝ) :
    bernExp p (fun x => (∑ j ∈ range k, a j * r.score p j x) ^ 2) =
      bernExp p fun x => ∑ j ∈ range k,
        (r.answer j x).elim 0 fun b => a j ^ 2 * (p b.1 * (1 - p b.1))⁻¹ := by
  simp only [mul_score]
  rw [r.bernExp_sum_answer_sq k fun j i => by linear_combination a j * mean_probeScore p i]
  refine bernExp_congr p fun x => sum_congr rfl fun j _ => ?_
  cases r.answer j x with
  | none => rfl
  | some b => simp only [Option.elim_some, ← mean_probeScore_sq]; ring

/-- **The derivative bound**: for `A` decided by the first `k` probes and `u ∈ (0, 1)`,
`|d/du P_u(A)| ≤ √(P_u(A) E_u J / (u (1 - u)))`, `J` the number of probes. -/
theorem abs_deriv_bernProb_le (k : ℕ) {A : Set (ι → Bool)}
    (hA : ∀ x y, r.history k x = r.history k y → (x ∈ A ↔ y ∈ A)) {u : ℝ} (h0 : 0 < u)
    (h1 : u < 1) :
    |deriv (fun v => bernProb (fun _ => v) A) u| ≤
      √(bernProb (fun _ => u) A *
        bernExp (fun _ => u) (fun x => (r.probeCount k x : ℝ)) / (u * (1 - u))) := by
  have hp : IsBias fun _ : ι => u := fun _ => ⟨h0.le, h1.le⟩
  have h := abs_sum_influence_le_of_stoppingSet hp (r.isStoppingSet_prefixSet k) (B := univ)
    (fun _ _ => rfl) h0 h1 (A := A)
    fun x y hxy => hA y x (r.history_eq_iff.2 fun j hj => (hxy j hj).symm)
  simp only [inter_univ, card_prefixSet] at h
  have hd : deriv (fun v => bernProb (fun _ => v) A) u = _ :=
    (hasDerivAt_bernExp_const (A.indicator 1) u).deriv
  rw [hd, mul_div_assoc, Real.sqrt_mul (bernProb_nonneg hp A)]
  refine h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  exact mul_le_of_le_one_right (bernProb_nonneg hp A) (bernProb_le_one hp _)

end ProbeRule

end BernoulliCube
