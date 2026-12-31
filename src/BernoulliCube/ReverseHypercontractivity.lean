/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Basic
public import BernoulliCube.Biases
public import BernoulliCube.CovarianceFormula
public import BernoulliCube.Tools.Analysis.TwoPointInequality

/-!
# Reverse hypercontractivity for two words that share few bits

Let `x` be a word of fair bits. A second word `y` copies every bit of `x` with probability `t` and
tosses it anew otherwise, independently for the bits. If `R` is the set of the bits that are copied,
then the mean of `f x * g y` is the mean of `E(f | R) E(g | R)`, that is `meanProdCondOn`.

`rpow_bernExp_mul_rpow_bernExp_le` is Borell's reverse hypercontractive inequality: for `f, g ≥ 0`
and exponents `0 < p, q ≤ 1` with `t ^ 2 ≤ (1 - p) * (1 - q)`,

`(E f ^ p) ^ (1 / p) * (E g ^ q) ^ (1 / q) ≤ E[f x * g y]`.

For independent words, `t = 0` and `p = q = 1`, this is an equality; for a small `t` the means of
`f` and `g` are replaced by slightly smaller power means. The inequality on two points is
`rpow_mean_mul_rpow_mean_le`. The step to many bits is an induction on their number: given the first
bits of the two words, the inequality for the remaining bits bounds the conditional mean by a
product, and the inequality on two points applies to the two factors.

For indicator functions the choice `p = q = 1 - t` gives the bound `(α β) ^ (1 / (1 - t))`, where
`α` and `β` are the means (`rpow_mul_le_meanProdCondOn`).
-/

@[expose] public section

open Finset Real

namespace BernoulliCube

/-! ### Reverse hypercontractivity -/

/-- The mean of `f x * g y` for a fair word `x` and a word `y` that copies every bit of `x` with
probability `t`: given `x`, the bits of `y` are independent, and bit `i` has the bias
`t * x i + (1 - t) / 2`. -/
private noncomputable def copyMean {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℝ)
    (f g : (ι → Bool) → ℝ) : ℝ :=
  bernExp (fun _ => 1 / 2) fun x =>
    f x * bernExp (fun i => t * bitInd (x i) + (1 - t) * (1 / 2)) g

/-- The mean over the first bits of the two words. -/
private theorem copyMean_fin_succ {n : ℕ} (t : ℝ) (f g : (Fin (n + 1) → Bool) → ℝ) :
    copyMean t f g =
      ((1 + t) * (copyMean t (fun u => f (Fin.cons false u)) (fun u => g (Fin.cons false u)) +
          copyMean t (fun u => f (Fin.cons true u)) fun u => g (Fin.cons true u)) +
        (1 - t) * (copyMean t (fun u => f (Fin.cons false u)) (fun u => g (Fin.cons true u)) +
          copyMean t (fun u => f (Fin.cons true u)) fun u => g (Fin.cons false u))) / 4 := by
  simp only [copyMean]
  rw [bernExp_fin_succ]
  simp only [bernExp_fin_succ _ g, Fin.cons_zero, Fin.cons_succ, bitInd_true, bitInd_false, mul_add,
    mul_left_comm (f _), bernExp_add, bernExp_const_mul]
  ring

/-- The inequality for words that are indexed by `Fin n`, by induction on `n`. -/
private theorem rpow_mul_rpow_le_copyMean {p q t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q)
    (hq1 : q ≤ 1) (ht0 : 0 ≤ t) (ht : t ^ 2 ≤ (1 - p) * (1 - q)) (n : ℕ) :
    ∀ f g : (Fin n → Bool) → ℝ, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      bernExp (fun _ => 1 / 2) (fun x => f x ^ p) ^ (1 / p) *
        bernExp (fun _ => 1 / 2) (fun x => g x ^ q) ^ (1 / q) ≤ copyMean t f g := by
  have ht1 : t ≤ 1 := by
    refine le_of_sq_le_sq (ht.trans ?_) zero_le_one
    rw [one_pow, ← one_mul (1 : ℝ)]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) zero_le_one
  induction n with
  | zero =>
    intro f g hf hg
    have h : ∀ (r : Fin 0 → ℝ) (φ : (Fin 0 → Bool) → ℝ), bernExp r φ = φ Fin.elim0 := fun r φ => by
      rw [bernExp, Fintype.sum_subsingleton _ Fin.elim0, bernWeight, Fin.prod_univ_zero, one_mul]
    simp only [copyMean, h]
    rw [← rpow_mul (hf _), ← rpow_mul (hg _), mul_one_div_cancel hp0.ne',
      mul_one_div_cancel hq0.ne', rpow_one, rpow_one]
  | succ n ih =>
    intro f g hf hg
    -- the power means of the remaining bits
    set U : Bool → ℝ := fun a =>
      bernExp (fun _ : Fin n => 1 / 2) (fun u => f (Fin.cons a u) ^ p) ^ (1 / p)
    set V : Bool → ℝ := fun b =>
      bernExp (fun _ : Fin n => 1 / 2) (fun u => g (Fin.cons b u) ^ q) ^ (1 / q)
    have hhalf : IsBias fun _ : Fin n => (1 / 2 : ℝ) := fun _ => ⟨by norm_num, by norm_num⟩
    have hU : ∀ a, 0 ≤ bernExp (fun _ : Fin n => 1 / 2) fun u => f (Fin.cons a u) ^ p := fun a =>
      bernExp_nonneg hhalf fun u => rpow_nonneg (hf _) _
    have hV : ∀ b, 0 ≤ bernExp (fun _ : Fin n => 1 / 2) fun u => g (Fin.cons b u) ^ q := fun b =>
      bernExp_nonneg hhalf fun u => rpow_nonneg (hg _) _
    have hUp : ∀ a, U a ^ p = bernExp (fun _ : Fin n => 1 / 2) fun u => f (Fin.cons a u) ^ p :=
      fun a => by rw [← rpow_mul (hU a), one_div_mul_cancel hp0.ne', rpow_one]
    have hVq : ∀ b, V b ^ q = bernExp (fun _ : Fin n => 1 / 2) fun u => g (Fin.cons b u) ^ q :=
      fun b => by rw [← rpow_mul (hV b), one_div_mul_cancel hq0.ne', rpow_one]
    have hUV : ∀ a b, U a * V b ≤
        copyMean t (fun u => f (Fin.cons a u)) fun u => g (Fin.cons b u) := fun a b =>
      ih _ _ (fun _ => hf _) fun _ => hg _
    have h := rpow_mean_mul_rpow_mean_le hp0 hp1 hq0 hq1 ht0 ht (a := U false) (b := U true)
      (c := V false) (d := V true) (rpow_nonneg (hU _) _) (rpow_nonneg (hU _) _)
      (rpow_nonneg (hV _) _) (rpow_nonneg (hV _) _)
    have hmean : ∀ F : (Fin (n + 1) → Bool) → ℝ, bernExp (fun _ => 1 / 2) F =
        (bernExp (fun _ => 1 / 2) (fun u => F (Fin.cons false u)) +
          bernExp (fun _ => 1 / 2) fun u => F (Fin.cons true u)) / 2 := fun F => by
      rw [bernExp_fin_succ]
      ring
    rw [hmean fun x => f x ^ p, hmean fun x => g x ^ q, ← hUp, ← hUp, ← hVq, ← hVq,
      copyMean_fin_succ]
    refine h.trans (div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by norm_num))
    · exact mul_le_mul_of_nonneg_left (add_le_add (hUV _ _) (hUV _ _)) (by linarith)
    · exact mul_le_mul_of_nonneg_left (add_le_add (hUV _ _) (hUV _ _)) (sub_nonneg.2 ht1)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The mean of `E(f | R) E(g | R)`, for a random set `R` that contains every bit with probability
`t`, in terms of the biases of the second word given the first. -/
private theorem bernExp_meanProdCondOn_eq_copyMean (t : ℝ) (f g : (ι → Bool) → ℝ) :
    (bernExp (fun _ => t) fun r =>
      meanProdCondOn (fun _ => 1 / 2) f g {i | r i = true}) = copyMean t f g := by
  simp only [meanProdCondOn_eq_bernExp_mul_condOn, condOn_eq_bernExp_piecewise]
  rw [bernExp_comm]
  refine bernExp_congr _ fun x => ?_
  rw [bernExp_const_mul]
  congr 1
  have h := bernExp_bernExp_bias (fun _ => t) (fun i b => if b then bitInd (x i) else 1 / 2) g
  simp only [ite_true, Bool.false_eq_true, ite_false] at h
  rw [← h]
  refine bernExp_congr _ fun r => congrArg (bernExp · g) (funext fun i => ?_)
  simp [piecewise]

/-- **Reverse hypercontractivity** (Borell). Let `x` be a word of fair bits, and let `R` contain
every bit with probability `t`, independently of the others and of `x`. For nonnegative functions
`f` and `g` and exponents `p, q` in `(0, 1]` with `t ^ 2 ≤ (1 - p) * (1 - q)`, the mean of
`E(f | R) E(g | R)`, which is the mean of `f x * g y` for two fair words that share the bits in `R`
(`meanProdCondOn_eq`), is at least the product of the power means of `f` and `g`. -/
theorem rpow_bernExp_mul_rpow_bernExp_le {p q t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q)
    (hq1 : q ≤ 1) (ht0 : 0 ≤ t) (ht : t ^ 2 ≤ (1 - p) * (1 - q)) {f g : (ι → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    bernExp (fun _ => 1 / 2) (fun x => f x ^ p) ^ (1 / p) *
        bernExp (fun _ => 1 / 2) (fun x => g x ^ q) ^ (1 / q) ≤
      bernExp (fun _ => t) fun r => meanProdCondOn (fun _ => 1 / 2) f g {i | r i = true} := by
  -- a relabelling of the bits
  set e := Fintype.equivFin ι
  have h := rpow_mul_rpow_le_copyMean hp0 hp1 hq0 hq1 ht0 ht (Fintype.card ι)
    (fun x => f fun i => x (e i)) (fun x => g fun i => x (e i)) (fun _ => hf _) fun _ => hg _
  have hf' := bernExp_comp_equiv e (fun _ => 1 / 2) fun x => f x ^ p
  have hg' := bernExp_comp_equiv e (fun _ => 1 / 2) fun x => g x ^ q
  have hcopy : copyMean t (fun x : Fin (Fintype.card ι) → Bool => f fun i => x (e i))
      (fun x => g fun i => x (e i)) = copyMean t f g := by
    simp only [copyMean, bernExp_comp_equiv e _ g]
    exact bernExp_comp_equiv e (fun _ => 1 / 2) fun x =>
      f x * bernExp (fun i => t * bitInd (x i) + (1 - t) * (1 / 2)) g
  rw [hf', hg', hcopy] at h
  rwa [bernExp_meanProdCondOn_eq_copyMean]

/-- **Reverse hypercontractivity for indicator functions**: if `f` and `g` have the values `0` and
`1` only, then the mean of `E(f | R) E(g | R)` is at least `(E f * E g) ^ (1 / (1 - t))`. -/
theorem rpow_mul_le_meanProdCondOn {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {f g : (ι → Bool) → ℝ}
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hg : ∀ x, g x = 0 ∨ g x = 1) :
    (bernExp (fun _ => 1 / 2) f * bernExp (fun _ => 1 / 2) g) ^ (1 / (1 - t)) ≤
      bernExp (fun _ => t) fun r => meanProdCondOn (fun _ => 1 / 2) f g {i | r i = true} := by
  have hnn : ∀ {f : (ι → Bool) → ℝ}, (∀ x, f x = 0 ∨ f x = 1) → ∀ x, 0 ≤ f x := fun hf x => by
    rcases hf x with h | h <;> simp [h]
  have hpow : ∀ {f : (ι → Bool) → ℝ}, (∀ x, f x = 0 ∨ f x = 1) → ∀ x, f x ^ (1 - t) = f x :=
    fun hf x => by
      rcases hf x with h | h
      · rw [h, zero_rpow (sub_pos.2 ht1).ne']
      · rw [h, one_rpow]
  have hhalf : IsBias fun _ : ι => (1 / 2 : ℝ) := fun _ => ⟨by norm_num, by norm_num⟩
  have h := rpow_bernExp_mul_rpow_bernExp_le (sub_pos.2 ht1) (sub_le_self 1 ht0) (sub_pos.2 ht1)
    (sub_le_self 1 ht0) ht0 (by rw [sub_sub_cancel, sq]) (hnn hf) (hnn hg)
  simp only [hpow hf, hpow hg] at h
  rwa [mul_rpow (bernExp_nonneg hhalf (hnn hf)) (bernExp_nonneg hhalf (hnn hg))]

end BernoulliCube
