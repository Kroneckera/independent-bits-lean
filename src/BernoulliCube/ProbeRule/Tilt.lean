/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.LowerBias
public import BernoulliCube.ProbeRule.Score
public import BernoulliCube.StoppingLaw
public import BernoulliCube.Tools.Analysis.ExpBounds

/-!
# Tilted prefixes: the hybrid word and its likelihood ratio

Lower the biases from `p` to `p' ≤ p` on the first `k` probes of a probe rule only. The resulting
law has the density `L_k = ∏_{j < k} w_{p'}(answer j) / w_p(answer j)` with respect to the law of
bias `p`. It is realized by the monotone coupling: for `x` of bias `p'` and an independent `y` of
bias `tiltBias p' p`, the *hybrid word* is `x` on the first `k` probes of the rule read on `x`, and
`x ⊔ y` elsewhere. See `GUIDE.md`, section 20.

* `answerRatio p' p a`: the ratio of the weights of an answer, `1 - (pᵢ - p'ᵢ) · score`.
* `ProbeRule.hybrid`, with `history_hybrid`: the hybrid has the first `k` probes of the lower word.
* `ProbeRule.lr`: the likelihood ratio `L_k`. `ProbeRule.bernExp_hybrid`:
  `E[F(hybrid)] = E_p[L_k F]`; `ProbeRule.bernExp_eq_bernExp_lr_mul`: `E_{p'} F = E_p[L_k F]` for
  `F` decided by the first `k` probes.
* `ProbeRule.bernExp_lr_pow_le`: `E_p[L_k ^ q] ≤ ρ ^ k` when `ρ` bounds the `q`-th moment of the
  ratio of the weights of every answer. The case `q = 2` gives `P_{p'}(A) ≤ √((1 + ρ) ^ k P_p(A))`
  for `A` decided by the first `k` probes, when `(pᵢ - p'ᵢ) ^ 2 / (pᵢ (1 - pᵢ)) ≤ ρ`
  (`ProbeRule.bernProb_le_sqrt_pow_mul`).
* `ProbeRule.one_sub_lr_le`: `1 - L_k` is at most a multiple of the score sum plus a square term.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} {p' p : ι → ℝ}

/-! ### The ratio of the weights of an answer -/

/-- The ratio of the weights of the answer `a = (i, b)` under the biases `p'` and `p`. -/
noncomputable def answerRatio (p' p : ι → ℝ) (a : ι × Bool) : ℝ :=
  if a.2 then p' a.1 / p a.1 else (1 - p' a.1) / (1 - p a.1)

/-- The ratio of the weights is `1 - (pᵢ - p'ᵢ)` times the score of the answer. -/
theorem answerRatio_eq_one_sub (p' p : ι → ℝ) {i : ι} (h0 : p i ≠ 0) (h1 : p i ≠ 1) (b : Bool) :
    answerRatio p' p (i, b) = 1 - (p i - p' i) * probeScore p (i, b) := by
  have h1' : 1 - p i ≠ 0 := sub_ne_zero.2 h1.symm
  cases b
  · rw [answerRatio, probeScore_false p h0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    field_simp
    ring
  · rw [answerRatio, probeScore_true p h1]
    simp only [↓reduceIte]
    field_simp
    ring

namespace IsLowerBias

/-- The ratios of the weights are nonnegative. -/
theorem answerRatio_nonneg (h : IsLowerBias p' p) (a : ι × Bool) : 0 ≤ answerRatio p' p a := by
  unfold answerRatio
  split_ifs
  · exact div_nonneg (h.isBias_left _).1 (h.isBias_right _).1
  · exact div_nonneg (sub_nonneg.2 (h.isBias_left _).2) (sub_nonneg.2 (h.isBias_right _).2)

/-- The weight of an answer under the lower bias is its weight times the ratio. -/
theorem mul_answerRatio (h : IsLowerBias p' p) (i : ι) (b : Bool) :
    (if b then p i else 1 - p i) * answerRatio p' p (i, b) = if b then p' i else 1 - p' i := by
  obtain ⟨h0, hle, hlt⟩ := h i
  cases b
  · simp only [answerRatio, Bool.false_eq_true, ↓reduceIte]
    exact mul_div_cancel₀ _ (sub_pos.2 hlt).ne'
  · simp only [answerRatio, ↓reduceIte]
    exact mul_div_cancel_of_imp' fun hp => le_antisymm (hp ▸ hle) h0

/-- **The second moment of the ratio of the weights**: `1 + (pᵢ - p'ᵢ) ^ 2 / (pᵢ (1 - pᵢ))`. -/
theorem mean_answerRatio_sq (h : IsLowerBias p' p) (i : ι) :
    p i * answerRatio p' p (i, true) ^ 2 + (1 - p i) * answerRatio p' p (i, false) ^ 2 =
      1 + (p i - p' i) ^ 2 / (p i * (1 - p i)) := by
  obtain ⟨h0, hle, hlt⟩ := h i
  have h1 : 1 - p i ≠ 0 := (sub_pos.2 hlt).ne'
  simp only [answerRatio, Bool.false_eq_true, ↓reduceIte]
  rcases (h0.trans hle).eq_or_lt with hz | hpos
  · simp [← hz, le_antisymm (hz ▸ hle) h0]
  · field_simp
    ring

/-- The weight of a word with the lower biases on `J` is its weight times the ratios on `J`. -/
theorem bernWeight_piecewise [Fintype ι] [DecidableEq ι] (h : IsLowerBias p' p) (J : Finset ι)
    (ω : ι → Bool) :
    bernWeight (J.piecewise p' p) ω = bernWeight p ω * ∏ i ∈ J, answerRatio p' p (i, ω i) := by
  unfold bernWeight
  rw [← prod_mul_prod_compl J, ← prod_mul_prod_compl J fun i => if ω i then p i else 1 - p i,
    mul_right_comm, ← prod_mul_distrib]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [piecewise_eq_of_mem _ _ _ hi, h.mul_answerRatio]
  · exact prod_congr rfl fun i hi => by rw [piecewise_eq_of_notMem _ _ _ (mem_compl.1 hi)]

end IsLowerBias

/-! ### The hybrid word -/

namespace ProbeRule

variable (r : ProbeRule ι)

section Hybrid

variable [DecidableEq ι]

/-- The hybrid word: the lower word `x` on the first `k` probes of `r` read on `x`, and the base
word `x ⊔ y` elsewhere. -/
def hybrid (k : ℕ) (x y : ι → Bool) : ι → Bool :=
  (r.prefixSet k x).piecewise x (x ⊔ y)

/-- The hybrid word lies above the lower word. -/
theorem le_hybrid (k : ℕ) (x y : ι → Bool) : x ≤ r.hybrid k x y :=
  le_piecewise_of_le_of_le _ le_rfl le_sup_left

/-- The hybrid word lies below the base word. -/
theorem hybrid_le (k : ℕ) (x y : ι → Bool) : r.hybrid k x y ≤ x ⊔ y :=
  piecewise_le_of_le_of_le _ le_sup_left le_rfl

/-- On the first `k` probes the hybrid word is the lower word. -/
theorem hybrid_of_mem {k : ℕ} {x : ι → Bool} {i : ι} (hi : i ∈ r.prefixSet k x) (y : ι → Bool) :
    r.hybrid k x y i = x i :=
  piecewise_eq_of_mem _ _ _ hi

/-- Off the first `k` probes the hybrid word is the base word. -/
theorem hybrid_of_notMem {k : ℕ} {x : ι → Bool} {i : ι} (hi : i ∉ r.prefixSet k x)
    (y : ι → Bool) : r.hybrid k x y i = (x ⊔ y) i :=
  piecewise_eq_of_notMem _ _ _ hi

/-- **The hybrid word has the first `k` probes of the lower word**, with the same answers. -/
@[simp]
theorem history_hybrid (k : ℕ) (x y : ι → Bool) : r.history k (r.hybrid k x y) = r.history k x :=
  (history_eq_iff (r := r)).2 fun _ hi => r.hybrid_of_mem hi y

/-- The hybrid word has the probe count of the lower word. -/
@[simp]
theorem probeCount_hybrid (k : ℕ) (x y : ι → Bool) :
    r.probeCount k (r.hybrid k x y) = r.probeCount k x := by
  rw [probeCount, history_hybrid, probeCount]

/-- The hybrid word has the open count of the lower word. -/
@[simp]
theorem openCount_hybrid (k : ℕ) (x y : ι → Bool) :
    r.openCount k (r.hybrid k x y) = r.openCount k x := by
  rw [openCount, history_hybrid, openCount]

end Hybrid

/-! ### The likelihood ratio -/

/-- The likelihood ratio of the biases `p'` to the biases `p` along the first `k` probes. -/
noncomputable def lr (p' p : ι → ℝ) (k : ℕ) (ω : ι → Bool) : ℝ :=
  ∏ j ∈ range k, (r.answer j ω).elim 1 (answerRatio p' p)

/-- The likelihood ratio as a product over the prefix set. -/
theorem lr_eq_prod_prefixSet [DecidableEq ι] (p' p : ι → ℝ) (k : ℕ) (ω : ι → Bool) :
    r.lr p' p k ω = ∏ i ∈ r.prefixSet k ω, answerRatio p' p (i, ω i) :=
  (r.prod_prefixSet_eq_prod_answer (answerRatio p' p) k ω).symm

/-- The likelihood ratio is nonnegative. -/
theorem lr_nonneg (h : IsLowerBias p' p) (k : ℕ) (ω : ι → Bool) : 0 ≤ r.lr p' p k ω :=
  prod_nonneg fun j _ => by
    cases r.answer j ω with
    | none => exact zero_le_one
    | some a => exact h.answerRatio_nonneg a

/-- The likelihood ratio is the product of `1 - (pᵢ - p'ᵢ)` times the scores of the answers. -/
theorem lr_eq_prod_one_sub (p' p : ι → ℝ) (hp : ∀ i, r.Reads i → p i ≠ 0 ∧ p i ≠ 1) (k : ℕ)
    (ω : ι → Bool) :
    r.lr p' p k ω =
      ∏ j ∈ range k, (r.answer j ω).elim 1 fun a => 1 - (p a.1 - p' a.1) * probeScore p a := by
  refine prod_congr rfl fun j _ => ?_
  cases ha : r.answer j ω with
  | none => rfl
  | some a =>
    obtain ⟨h0, h1⟩ := hp a.1 (r.reads_of_answer_eq_some ha)
    exact answerRatio_eq_one_sub p' p h0 h1 a.2

variable [Fintype ι] [DecidableEq ι]

/-- The mixed law of the first `k` probes is the likelihood ratio law under `p`. -/
private theorem sum_prefixSet_weight_eq (h : IsLowerBias p' p) (k : ℕ) (F : (ι → Bool) → ℝ) :
    ∑ ω, bernWeight ((r.prefixSet k ω).piecewise p' p) ω * F ω =
      bernExp p fun ω => r.lr p' p k ω * F ω :=
  sum_congr rfl fun ω _ => by
    rw [h.bernWeight_piecewise, ← r.lr_eq_prod_prefixSet, mul_assoc]

/-- **The law of the hybrid word**: `E[F(hybrid)] = E_p[L_k F]`. -/
theorem bernExp_hybrid (h : IsLowerBias p' p) (k : ℕ) (F : (ι → Bool) → ℝ) :
    (bernExp p' fun x => bernExp (tiltBias p' p) fun y => F (r.hybrid k x y)) =
      bernExp p fun ω => r.lr p' p k ω * F ω := by
  have hs := (r.isStoppingSet_prefixSet k).bernExp_piecewise_sup p' (tiltBias p' p) F
  rw [funext h.one_sub_mul_one_sub_tiltBias] at hs
  exact hs.trans (r.sum_prefixSet_weight_eq h k F)

/-- **Change of bias on a prefix**: a function decided by the first `k` probes has mean
`E_{p'} F = E_p[L_k F]`. -/
theorem bernExp_eq_bernExp_lr_mul (h : IsLowerBias p' p) (k : ℕ) {F : (ι → Bool) → ℝ}
    (hF : ∀ x y, r.history k x = r.history k y → F x = F y) :
    bernExp p' F = bernExp p fun ω => r.lr p' p k ω * F ω :=
  ((r.isStoppingSet_prefixSet k).bernExp_eq_sum_of_forall p' p fun x y hxy =>
    hF y x (r.history_eq_iff.2 fun i hi => (hxy i hi).symm)).trans
      (r.sum_prefixSet_weight_eq h k F)

/-- The likelihood ratio has mean one. -/
theorem bernExp_lr (h : IsLowerBias p' p) (k : ℕ) : bernExp p (r.lr p' p k) = 1 := by
  simpa [bernExp_const] using
    (r.bernExp_eq_bernExp_lr_mul h k (F := fun _ => 1) fun _ _ _ => rfl).symm

/-- **The `q`-th moment of the likelihood ratio** is at most `ρ ^ k` when `ρ ≥ 1` bounds the `q`-th
moment of the ratio of the weights of the answer at every coordinate read by the rule. -/
theorem bernExp_lr_pow_le (h : IsLowerBias p' p) (k q : ℕ) {ρ : ℝ} (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i, r.Reads i → p i * answerRatio p' p (i, true) ^ q +
      (1 - p i) * answerRatio p' p (i, false) ^ q ≤ ρ) :
    bernExp p (fun ω => r.lr p' p k ω ^ q) ≤ ρ ^ k := by
  have hfun : ∀ ω, r.lr p' p k ω ^ q =
      ∏ j ∈ range k, (r.answer j ω).elim 1 fun a => answerRatio p' p a ^ q := fun ω => by
    rw [lr, ← prod_pow]
    exact prod_congr rfl fun j _ => by cases r.answer j ω <;> simp
  simp only [hfun]
  exact (r.bernExp_prod_answer_le h.isBias_right k (ρ := fun _ => ρ)
    (fun _ a => pow_nonneg (h.answerRatio_nonneg a) q) (fun _ => zero_le_one) (fun _ => hρ1)
    fun _ i hi => hρ i hi).trans (by simp)

/-- **Comparison of an event decided by a prefix under two biases**: for `A` decided by the first
`k` probes, `P_{p'}(A) ≤ √((1 + ρ) ^ k P_p(A))` when `(pᵢ - p'ᵢ) ^ 2 / (pᵢ (1 - pᵢ)) ≤ ρ` at the
coordinates read by the rule. -/
theorem bernProb_le_sqrt_pow_mul (h : IsLowerBias p' p) (k : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ i, r.Reads i → (p i - p' i) ^ 2 / (p i * (1 - p i)) ≤ ρ) {A : Set (ι → Bool)}
    (hA : ∀ x y, r.history k x = r.history k y → (x ∈ A ↔ y ∈ A)) :
    bernProb p' A ≤ √((1 + ρ) ^ k * bernProb p A) := by
  classical
  have hsq : ∀ ω, A.indicator (1 : (ι → Bool) → ℝ) ω ^ 2 = A.indicator 1 ω := fun ω => by
    by_cases hω : ω ∈ A <;> simp [hω]
  have hCS := bernExp_mul_sq_le h.isBias_right (r.lr p' p k) (A.indicator 1)
  rw [bernExp_congr p hsq, ← bernProb_def,
    ← r.bernExp_eq_bernExp_lr_mul h k fun x y hxy => by
      simp only [Set.indicator_apply, hA x y hxy, Pi.one_apply], ← bernProb_def] at hCS
  have h2 := r.bernExp_lr_pow_le h k 2 (ρ := 1 + ρ) (le_add_of_nonneg_right hρ0) fun i hi => by
    rw [h.mean_answerRatio_sq i]
    exact add_le_add_right (hρ i hi) 1
  exact Real.le_sqrt_of_sq_le (hCS.trans (mul_le_mul_of_nonneg_right h2
    (bernProb_nonneg h.isBias_right A)))

omit [Fintype ι] [DecidableEq ι] in
/-- **One minus the likelihood ratio** from the common bias `q` down to `u`: if the scores of the
bias `q` are at most `K` and `K (q - u) ≤ 1 / 2`, then
`1 - L_k ≤ (q - u) ∑ⱼ Yⱼ + k (q - u) ^ 2 K ^ 2`, `Yⱼ` the scores of the probes. -/
theorem one_sub_lr_le {q u K : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hKq : q⁻¹ ≤ K)
    (hK1q : (1 - q)⁻¹ ≤ K) (huq : u ≤ q) (huK : K * (q - u) ≤ 1 / 2) (k : ℕ) (x : ι → Bool) :
    1 - r.lr (fun _ => u) (fun _ => q) k x ≤
      (q - u) * ∑ j ∈ range k, r.score (fun _ => q) j x + k * (q - u) ^ 2 * K ^ 2 := by
  have hη : 0 ≤ q - u := sub_nonneg.2 huq
  have hK0 : 0 ≤ K := (inv_nonneg.2 hq0.le).trans hKq
  have hy : ∀ j, |r.score (fun _ => q) j x| ≤ K := fun j =>
    r.abs_score_le hK0 (fun _ b _ => abs_probeScore_le hq0 hq1 hKq hK1q b) j x
  have hlr : r.lr (fun _ => u) (fun _ => q) k x =
      ∏ j ∈ range k, (1 - (q - u) * r.score (fun _ => q) j x) := by
    rw [r.lr_eq_prod_one_sub _ _ fun _ _ => ⟨hq0.ne', hq1.ne⟩]
    exact prod_congr rfl fun j _ => by unfold score; cases r.answer j x <;> simp
  rw [hlr]
  refine (Real.one_sub_prod_one_sub_le _ fun j _ => ?_).trans ?_
  · rw [abs_mul, abs_of_nonneg hη, mul_comm]
    exact (mul_le_mul_of_nonneg_right (hy j) hη).trans huK
  · rw [sum_add_distrib, ← mul_sum]
    gcongr
    calc ∑ j ∈ range k, ((q - u) * r.score (fun _ => q) j x) ^ 2
        ≤ ∑ _j ∈ range k, (q - u) ^ 2 * K ^ 2 := sum_le_sum fun j _ => by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (hy j)).1 (abs_le.1 (hy j)).2)
            (sq_nonneg _)
      _ = k * (q - u) ^ 2 * K ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]

end ProbeRule

end BernoulliCube
