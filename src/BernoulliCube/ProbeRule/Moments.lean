/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import BernoulliCube.ProbeRule.Concentration
public import BernoulliCube.ProbeRule.Tilt

/-!
# Truncated comparison of two biases along a prefix

See `GUIDE.md`, section 20.

A mean at a common bias `1 / 2 - η` is compared with the mean at the bias `1 / 2` through the
likelihood ratio `L` of a prefix of a probe rule. Truncating `L` at `T` costs its moment of the
order `q + 1` divided by `T ^ q`, in place of the square root of the Cauchy–Schwarz inequality
(`ProbeRule.bernProb_le_sqrt_pow_mul`).

* `ProbeRule.bernExp_lr_pow_le_exp`: from the bias `1 / 2` down to `1 / 2 - η` the `q`-th moment of
  the likelihood ratio of `k` probes is at most `e ^ (2 q (q - 1) η ^ 2 k)`.
* `ProbeRule.bernExp_le_add_div_pow`: `E_{p'} f ≤ T E_p f + E_p[L ^ (q + 1)] / T ^ q` for a function
  `0 ≤ f ≤ 1` decided by the prefix.
* `ProbeRule.bernExp_half_sub_le`: the truncated comparison for a function decided by the complete
  transcript, when a prefix that has not stopped has few open answers. If the function vanishes
  unless the first probe is open, the two error terms are halved
  (`ProbeRule.bernExp_half_sub_le_of_next_nil`).
-/

@[expose] public section

open Finset Real

namespace BernoulliCube.ProbeRule

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ProbeRule ι)

/-! ### Moments of the likelihood ratio -/

omit [Fintype ι] [DecidableEq ι] in
/-- A common bias `1 / 2 - η` with `0 ≤ η ≤ 1 / 2` lies below the bias `1 / 2`. -/
private theorem isLowerBias_half_sub {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) :
    IsLowerBias (fun _ : ι => 1 / 2 - η) fun _ => 1 / 2 :=
  .const (by linarith) (by linarith) (by norm_num)

/-- **The `q`-th moment of the likelihood ratio** of the bias `1 / 2 - η` to the bias `1 / 2` along
`k` probes is at most `e ^ (2 q (q - 1) η ^ 2 k)`. -/
theorem bernExp_lr_pow_le_exp {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (k q : ℕ) :
    bernExp (fun _ => 1 / 2) (fun ω => r.lr (fun _ => 1 / 2 - η) (fun _ => 1 / 2) k ω ^ q) ≤
      exp (2 * q * (q - 1) * η ^ 2 * k) := by
  have hq : (0 : ℝ) ≤ q * (q - 1) := by
    rcases q.eq_zero_or_pos with rfl | hq
    · simp
    · exact mul_nonneg q.cast_nonneg (sub_nonneg.2 (Nat.one_le_cast.2 hq))
  refine (r.bernExp_lr_pow_le (isLowerBias_half_sub hη0 hη) k q
    (ρ := exp (2 * q * (q - 1) * η ^ 2)) (one_le_exp ?_) fun i _ => ?_).trans_eq ?_
  · nlinarith [mul_nonneg hq (sq_nonneg η)]
  · have h := one_add_pow_add_one_sub_pow_le (2 * η) q
    rw [show (q : ℝ) * (q - 1) / 2 * (2 * η) ^ 2 = 2 * q * (q - 1) * η ^ 2 by ring] at h
    have h1 : answerRatio (fun _ : ι => 1 / 2 - η) (fun _ => 1 / 2) (i, true) = 1 - 2 * η := by
      simp only [answerRatio, ↓reduceIte]
      ring
    have h2 : answerRatio (fun _ : ι => 1 / 2 - η) (fun _ => 1 / 2) (i, false) = 1 + 2 * η := by
      simp only [answerRatio, Bool.false_eq_true, ↓reduceIte]
      ring
    rw [h1, h2]
    linarith
  · rw [← exp_natCast_mul]
    ring_nf

/-! ### Truncated comparison -/

/-- **Truncated comparison of two biases**: a function `0 ≤ f ≤ 1` decided by the first `k` probes
satisfies `E_{p'} f ≤ T E_p f + E_p[L ^ (q + 1)] / T ^ q`, `L` the likelihood ratio of the first `k`
probes. -/
theorem bernExp_le_add_div_pow {p' p : ι → ℝ} (h : IsLowerBias p' p) (k : ℕ) {f : (ι → Bool) → ℝ}
    (hf : ∀ x y, r.history k x = r.history k y → f x = f y) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) {T : ℝ} (hT : 0 < T) (q : ℕ) :
    bernExp p' f ≤ T * bernExp p f + bernExp p (fun ω => r.lr p' p k ω ^ (q + 1)) / T ^ q := by
  rw [r.bernExp_eq_bernExp_lr_mul h k hf, ← bernExp_const_mul, ← bernExp_div_const, ← bernExp_add]
  refine bernExp_mono h.isBias_right fun x => ?_
  have hL := r.lr_nonneg h k x
  set L := r.lr p' p k x
  rcases le_total L T with hLT | hLT
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hLT (hf0 x)) (by positivity)
  · refine le_add_of_nonneg_of_le (mul_nonneg hT.le (hf0 x)) ?_
    rw [le_div_iff₀ (by positivity)]
    calc L * f x * T ^ q ≤ L * 1 * L ^ q := by gcongr; exact hf1 x
      _ = L ^ (q + 1) := by ring

/-- **Truncated comparison for an exploration.** Let the function `0 ≤ f ≤ 1` be decided by the
complete transcript of the rule, and let every run that has not stopped after `k` probes have
fewer than `s` open answers among them. Then for `0 ≤ η ≤ 1 / 2`, `ξ ≥ 0` and `T > 0`,
`E_{1/2 - η} f ≤ T E_{1/2} f + e ^ (ξ s) (1 - (1/2 - η) (1 - e ^ (-ξ))) ^ k
  + e ^ (2 (q + 1) q η ^ 2 k) / T ^ q`. -/
theorem bernExp_half_sub_le {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) {f : (ι → Bool) → ℝ}
    (hf : ∀ x y, r.history (Fintype.card ι) x = r.history (Fintype.card ι) y → f x = f y)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (k : ℕ) {s : ℝ}
    (hs : ∀ x, r.next (r.history k x) ≠ none → (r.openCount k x : ℝ) < s) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {T : ℝ} (hT : 0 < T) (q : ℕ) :
    bernExp (fun _ => 1 / 2 - η) f ≤ T * bernExp (fun _ => 1 / 2) f +
      (exp (ξ * s) * (1 - (1 / 2 - η) * (1 - exp (-ξ))) ^ k +
        exp (2 * (q + 1) * q * η ^ 2 * k) / T ^ q) := by
  classical
  have hl := isLowerBias_half_sub (ι := ι) hη0 hη
  -- `g` is `f` on the runs that have stopped after `k` probes; it is decided by these probes
  let g : (ι → Bool) → ℝ := fun x => if r.next (r.history k x) = none then f x else 0
  have hgf : ∀ x, g x ≤ f x := fun x => by
    simp only [g]
    split_ifs
    exacts [le_rfl, hf0 x]
  have hg : ∀ x y, r.history k x = r.history k y → g x = g y := fun x y hxy => by
    simp only [g, hxy]
    split_ifs with hn
    · exact hf x y (by rw [r.history_card_eq_of_next_eq_none (hxy ▸ hn),
        r.history_card_eq_of_next_eq_none hn, hxy])
    · rfl
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    simp only [g]
    split_ifs
    exacts [hf0 x, le_rfl]
  have h1 := r.bernExp_le_add_div_pow hl k hg hg0 (fun x => (hgf x).trans (hf1 x)) hT q
  have h2 := r.bernExp_lr_pow_le_exp hη0 hη k (q + 1)
  have h3 := r.bernProb_openCount_lt_le_exp_mul hl.isBias_left (u := 1 / 2 - η) (by linarith)
    (fun _ _ => le_rfl) hξ k s
  have h4 : bernExp (fun _ => 1 / 2 - η) f ≤ bernExp (fun _ => 1 / 2 - η) g +
      bernProb (fun _ => 1 / 2 - η) {x | r.probeCount k x = k ∧ (r.openCount k x : ℝ) < s} := by
    rw [bernProb_def, ← bernExp_add]
    refine bernExp_mono hl.isBias_left fun x => ?_
    by_cases hn : r.next (r.history k x) = none
    · simp only [g, hn, ↓reduceIte]
      exact le_add_of_nonneg_right (Set.indicator_one_nonneg _ _)
    · have hc : r.probeCount k x = k := (r.length_history_le k x).antisymm
        (not_lt.1 fun hlt => hn (r.next_history_eq_none hlt))
      rw [Set.indicator_of_mem (by exact ⟨hc, hs x hn⟩)]
      exact (hf1 x).trans (le_add_of_nonneg_left (hg0 x))
  have h5 : bernExp (fun _ => 1 / 2) g ≤ bernExp (fun _ => 1 / 2) f :=
    bernExp_mono hl.isBias_right hgf
  push_cast at h2
  rw [add_sub_cancel_right] at h2
  calc bernExp (fun _ => 1 / 2 - η) f
      ≤ (T * bernExp (fun _ => 1 / 2) g + bernExp (fun _ => 1 / 2)
          (fun ω => r.lr (fun _ => 1 / 2 - η) (fun _ => 1 / 2) k ω ^ (q + 1)) / T ^ q) +
        exp (ξ * s) * (1 - (1 / 2 - η) * (1 - exp (-ξ))) ^ k := h4.trans (add_le_add h1 h3)
    _ ≤ (T * bernExp (fun _ => 1 / 2) f + exp (2 * (q + 1) * q * η ^ 2 * k) / T ^ q) +
        exp (ξ * s) * (1 - (1 / 2 - η) * (1 - exp (-ξ))) ^ k := by gcongr
    _ = _ := by ring

/-- **Truncated comparison for an exploration from a coordinate.** If the rule reads `i` first and
`f` vanishes on the words with the bit `0` at `i`, the two error terms of
`ProbeRule.bernExp_half_sub_le` are halved. -/
theorem bernExp_half_sub_le_of_next_nil {i : ι} (hi : r.next [] = some i) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 2) {f : (ι → Bool) → ℝ}
    (hf : ∀ x y, r.history (Fintype.card ι) x = r.history (Fintype.card ι) y → f x = f y)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hfi : ∀ x, x i = false → f x = 0) (k : ℕ) {s : ℝ}
    (hs : ∀ x, r.next (r.history (k + 1) x) ≠ none → (r.openCount (k + 1) x : ℝ) < s) {ξ : ℝ}
    (hξ : 0 ≤ ξ) {T : ℝ} (hT : 0 < T) (q : ℕ) :
    bernExp (fun _ => 1 / 2 - η) f ≤ T * bernExp (fun _ => 1 / 2) f +
      (exp (ξ * s) * (1 - (1 / 2 - η) * (1 - exp (-ξ))) ^ k +
        exp (2 * (q + 1) * q * η ^ 2 * k) / T ^ q) / 2 := by
  -- the mean of `f` is the bias of `i` times the mean of `f` on the words opened at `i`
  let F : (ι → Bool) → ℝ := fun x => f (Function.update x i true)
  have hsplit : ∀ c : ℝ, bernExp (fun _ => c) f = c * bernExp (fun _ => c) F := fun c => by
    rw [bernExp_split _ f i, bernExp_congr _ (f := fun x => f (Function.update x i false))
      (g := fun _ => 0) fun x => hfi _ (Function.update_self ..), bernExp_const, mul_zero, add_zero]
  have hhist : ∀ (l : ℕ) (x : ι → Bool), r.history (l + 1) (Function.update x i true) =
      (i, true) :: (r.shift (i, true)).history l x := fun l x => by
    rw [r.history_succ_of_next_eq_some hi, Function.update_self,
      history_update_of_not_reads _ (r.not_reads_shift i true)]
  have hF : ∀ x y, (r.shift (i, true)).history (Fintype.card ι) x =
      (r.shift (i, true)).history (Fintype.card ι) y → F x = F y := fun x y hxy =>
    hf _ _ (by rw [← r.history_eq_history_card (Nat.le_succ _),
      ← r.history_eq_history_card (Nat.le_succ _) (Function.update y i true), hhist, hhist, hxy])
  have hsF : ∀ x, (r.shift (i, true)).next ((r.shift (i, true)).history k x) ≠ none →
      ((r.shift (i, true)).openCount k x : ℝ) < s := fun x hx => by
    have h := hs (Function.update x i true) (by rwa [hhist])
    rw [openCount, hhist, List.countP_cons_of_pos rfl, Nat.cast_add, Nat.cast_one] at h
    exact (lt_add_one _).trans h
  have h := (r.shift (i, true)).bernExp_half_sub_le hη0 hη hF (fun x => hf0 _) (fun x => hf1 _) k
    hsF hξ hT q
  have hE : 0 ≤ exp (ξ * s) * (1 - (1 / 2 - η) * (1 - exp (-ξ))) ^ k +
      exp (2 * (q + 1) * q * η ^ 2 * k) / T ^ q := by
    have h1 : exp (-ξ) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 hξ)
    have h2 : 0 ≤ 1 - (1 / 2 - η) * (1 - exp (-ξ)) := by nlinarith [exp_pos (-ξ)]
    positivity
  have hF0 : 0 ≤ bernExp (fun _ => 1 / 2 - η) F :=
    bernExp_nonneg (isLowerBias_half_sub hη0 hη).isBias_left fun x => hf0 _
  rw [hsplit, hsplit (1 / 2)]
  calc (1 / 2 - η) * bernExp (fun _ => 1 / 2 - η) F ≤ 1 / 2 * bernExp (fun _ => 1 / 2 - η) F :=
        mul_le_mul_of_nonneg_right (by linarith) hF0
    _ ≤ 1 / 2 * _ := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

end BernoulliCube.ProbeRule
