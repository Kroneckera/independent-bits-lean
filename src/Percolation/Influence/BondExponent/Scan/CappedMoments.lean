/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Scan.Capped

/-!
# The isolation credit in a stopped second moment

Squaring a stopped likelihood doubles the tilt and introduces a constant per discovery.
For an isolated initial class there are no such factors, and the doubled likelihood is
at least one. Keeping this credit before averaging gives a bound proportional to the
probability of a nonzero rank, without conditioning on the first arrival.
See `GUIDE.md` §11.6, rank payment on the ordinary clock.
-/

@[expose] public section

open BernoulliCube Finset ProbabilityTheory

namespace Percolation.Influence.BondExponent

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

private theorem ratio_ge_one {t : ℝ} (ht : 2 * t < 1) :
    1 ≤ (1 - t) ^ 2 / (1 - 2 * t) := by
  rw [le_div_iff₀ (sub_pos.mpr ht), one_mul]
  linarith only [sq_nonneg t]

private theorem prefix_sq {t : ℝ} (ht : 2 * t < 1) (B : ℝ) (j : ℕ) :
    prefixLikelihood t B j ^ 2 = ((1 - t) ^ 2 / (1 - 2 * t)) ^ j *
      prefixLikelihood (2 * t) B j := by
  unfold prefixLikelihood
  rw [mul_pow, show 2 * t * B = t * B + t * B by ring, Real.exp_add, ← sq,
    mul_left_comm (_ ^ j), ← mul_pow (_ / _) _ j, div_mul_cancel₀ _ (sub_pos.mpr ht).ne',
    pow_right_comm (1 - t) j 2]

private theorem centered_credit {t B : ℝ} (ht : 2 * t < 1) {j k : ℕ} (hj : j ≤ k)
    {X : ℝ} (hx : X ≤ (prefixLikelihood t B j - 1) ^ 2) :
    X + 2 * prefixLikelihood t B j ≤
      ((1 - t) ^ 2 / (1 - 2 * t)) ^ k * prefixLikelihood (2 * t) B j + 1 := by
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (ratio_ge_one ht) hj)
    (show 0 ≤ prefixLikelihood (2 * t) B j from
      mul_nonneg (Real.exp_pos _).le (pow_nonneg (sub_nonneg.mpr ht.le) _))
  rw [← prefix_sq ht] at h
  linarith only [h, hx]

private theorem isolated_credit {t B : ℝ} (ht0 : 0 ≤ t) (ht : 2 * t < 1) (hB : 0 ≤ B) (k : ℕ) :
    2 * prefixLikelihood t B 0 ≤
      ((1 - t) ^ 2 / (1 - 2 * t)) ^ k * prefixLikelihood (2 * t) B 0 +
      (2 - ((1 - t) ^ 2 / (1 - 2 * t)) ^ k) := by
  have h : 1 ≤ prefixLikelihood (2 * t) B 0 := by
    rw [prefixLikelihood, pow_zero, mul_one]
    exact Real.one_le_exp_iff.mpr (by positivity)
  have he := prefix_sq ht B 0
  rw [pow_zero, one_mul] at he
  have ha := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (ratio_ge_one ht) (n := k)))
    (sub_nonneg.mpr h)
  linarith only [ha, he, sq_nonneg (prefixLikelihood t B 0 - 1)]

variable {G : Network V E} (eqv : Setoid V) {r : E → ℝ} {m : ℕ} {t : ℝ}

private theorem scan_credit (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) (v : V) (k : ℕ)
    (ht0 : 0 ≤ t) (ht : 2 * t < 1) (π : Fin m → E) (s : Fin m → ℝ) :
    let y := bondCompRank G eqv π v
    let A := ((1 - t) ^ 2 / (1 - 2 * t)) ^ k
    (if 1 ≤ y ∧ y < k then (bondScanLikelihood G eqv r π s v t - 1) ^ 2 else 0) +
        2 * bondCappedLikelihood G eqv r π s v k t ≤
      A * bondCappedLikelihood G eqv r π s v k (2 * t) +
        ((2 - A) + (A - 1) * (if 1 ≤ y then 1 else 0)) := by
  intro y A
  let z := Scan.search G eqv (occupied π) v k
  have hj : z.hits ≤ k := Scan.run_hits_le ..
  by_cases hy : 1 ≤ y
  · rw [ite_eq_left hy, mul_one, show 2 - A + (A - 1) = 1 by ring]
    apply centered_credit ht hj
    split
    · rename_i h
      rw [← bondCappedLikelihood_eq_of_lt hG eqv r π s v h.2]
      exact le_rfl
    · exact sq_nonneg _
  · have hz : z.hits = 0 := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · exact Nat.eq_zero_of_le_zero (hj.trans hk.le)
      have he : (Scan.search G eqv (occupied π) v (Fintype.card E)).hits = 0 :=
        (Scan.search_full hG eqv _ v).2.trans (Nat.eq_zero_of_not_pos hy)
      exact congrArg Scan.Trace.hits (Scan.search_eq_of_lt G eqv _ v
        (he.trans_lt hk)) |>.trans he
    simp only [hy, false_and, ↓reduceIte, mul_zero, add_zero, zero_add]
    unfold bondCappedLikelihood
    dsimp only
    rw [show (Scan.search G eqv (occupied π) v k).hits = 0 from hz]
    exact isolated_credit ht0 ht (Scan.length_mem hr _ _).1 k

omit [DecidableEq E] in
private theorem exp_add_le_add {X Y Z T : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → ℝ}
    (hr : ∀ e, 0 ≤ r e) {a b c d : ℝ}
    (hx : ∀ n π s, |X n π s| ≤ a) (hy : ∀ n π s, |Y n π s| ≤ b)
    (hz : ∀ n π s, |Z n π s| ≤ c) (ht : ∀ n π s, |T n π s| ≤ d)
    (mx : ∀ n π, Measurable (X n π)) (my : ∀ n π, Measurable (Y n π))
    (mz : ∀ n π, Measurable (Z n π)) (mt : ∀ n π, Measurable (T n π))
    (h : ∀ n π s, X n π s + Y n π s ≤ Z n π s + T n π s) :
    markedPoissonExp r (fun n π s _ => X n π s) + markedPoissonExp r (fun n π s _ => Y n π s) ≤
      markedPoissonExp r (fun n π s _ => Z n π s) +
        markedPoissonExp r (fun n π s _ => T n π s) := by
  rw [← markedPoissonExp_add_s hr hx hy mx my, ← markedPoissonExp_add_s hr hz ht mz mt]
  exact markedPoissonExp_mono_s hr
    (f := fun n π s => X n π s + Y n π s) (g := fun n π s => Z n π s + T n π s)
    (fun n π s => (abs_add_le ..).trans (add_le_add (hx n π s) (hy n π s)))
    (fun n π s => (abs_add_le ..).trans (add_le_add (hz n π s) (ht n π s)))
    (fun n π => (mx n π).add (my n π)) (fun n π => (mz n π).add (mt n π)) h

private theorem abs_cap_mul (G : Network V E) (hr : ∀ e, 0 ≤ r e) (v : V) (k : ℕ)
    (ht0 : 0 ≤ t) (ht : t ≤ 1) (a : ℝ) (π : Fin m → E) (s : Fin m → ℝ) :
    |a * bondCappedLikelihood G eqv r π s v k t| ≤ |a| * Real.exp (t * ∑ e, r e) := by
  have h := bondCappedLikelihood_mem_Icc G eqv hr π s v k ht0 ht
  rw [abs_mul, abs_of_nonneg h.1]
  exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)

private theorem credit_mean (G : Network V E) (r : E → ℝ) (v : V) (A : ℝ) :
    markedPoissonExp r (fun _ π _ _ => (2 - A) + (A - 1) *
      (if 1 ≤ bondCompRank G eqv π v then (1 : ℝ) else 0)) =
      (2 - A) + (A - 1) * markedPoissonExp r
        (fun _ π _ _ => if 1 ≤ bondCompRank G eqv π v then (1 : ℝ) else 0) := by
  classical
  let H := fun ω => if 1 ≤ Clock.scanEqvClassCard eqv
    (univ.filter fun w => (eqv ⊔ G.conn ω) v w) - 1 then (1 : ℝ) else 0
  change markedPoissonExp r (fun _ π _ _ => (2 - A) + (A - 1) * H (occupied π)) =
    (2 - A) + (A - 1) * markedPoissonExp r (fun _ π _ _ => H (occupied π))
  rw [markedPoissonExp_occupied r (fun ω => (2 - A) + (A - 1) * H ω),
    markedPoissonExp_occupied r H, bernExp_add, bernExp_const, bernExp_const_mul]

/-- The small-component second moment at any discovery cap, for any nonnegative tilt
strictly below one half. The right side vanishes on a surely isolated initial class. -/
theorem markedPoissonExp_bondScanLikelihood_sq_le_of_cap (hG : G.IsBond) (eqv : Setoid V)
    (v : V) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht : 2 * t < 1) :
    markedPoissonExp r (fun _ π s _ =>
        if 1 ≤ bondCompRank G eqv π v ∧ bondCompRank G eqv π v < k then
          (bondScanLikelihood G eqv r π s v t - 1) ^ 2 else 0) ≤
      (((1 - t) ^ 2 / (1 - 2 * t)) ^ k - 1) *
        markedPoissonExp r (fun _ π _ _ => if 1 ≤ bondCompRank G eqv π v then (1 : ℝ) else 0) := by
  have ht1 : t < 1 := by linarith only [ht]
  have ht2 : 0 ≤ 2 * t := by positivity
  let A := ((1 - t) ^ 2 / (1 - 2 * t)) ^ k
  let X := fun (m : ℕ) (π : Fin m → E) (s : Fin m → ℝ) =>
    if 1 ≤ bondCompRank G eqv π v ∧ bondCompRank G eqv π v < k then
      (bondScanLikelihood G eqv r π s v t - 1) ^ 2 else 0
  let I := fun (m : ℕ) (π : Fin m → E) (_ : Fin m → ℝ) =>
    (2 - A) + (A - 1) * (if 1 ≤ bondCompRank G eqv π v then (1 : ℝ) else 0)
  have hx (m π s) : |X m π s| ≤ (Real.exp (t * ∑ e, r e) + 1) ^ 2 := by
    unfold X
    split
    · have h := bondScanLikelihood_mem_Icc G eqv hr π s v ht0 ht1.le
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub ..).trans (by
        rw [abs_of_nonneg h.1, abs_one]; exact add_le_add h.2 le_rfl)) _
    · rw [abs_zero]; exact sq_nonneg _
  have mx (m π) : Measurable (X m π) := by
    unfold X
    split
    · exact (((measurable_bondScanLikelihood G eqv r π v).comp
        (measurable_const.prodMk measurable_id)).sub measurable_const).pow_const _
    · exact measurable_const
  have hi (m π s) : |I m π s| ≤ |2 - A| + |A - 1| := by
    unfold I
    refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
    split <;> simp
  have h := exp_add_le_add hr hx
    (Y := fun _ π s => 2 * bondCappedLikelihood G eqv r π s v k t)
    (Z := fun _ π s => A * bondCappedLikelihood G eqv r π s v k (2 * t))
    (fun _ => abs_cap_mul eqv G hr v k ht0 ht1.le 2)
    (fun _ => abs_cap_mul eqv G hr v k ht2 ht.le A) hi mx
    (fun _ π => measurable_const.mul (measurable_bondCappedLikelihood G eqv r π v k t))
    (fun _ π => measurable_const.mul (measurable_bondCappedLikelihood G eqv r π v k (2 * t)))
    (fun _ _ => measurable_const) (fun _ => scan_credit eqv hG hr v k ht0 ht)
  unfold I at h
  rw [markedPoissonExp_const_mul, markedPoissonExp_const_mul,
    markedPoissonExp_bondCappedLikelihood_eq_one G eqv hr v k ht0 ht1,
    markedPoissonExp_bondCappedLikelihood_eq_one G eqv hr v k ht2 ht,
    credit_mean eqv G r v A, mul_one, mul_one, ← add_assoc, add_sub_cancel] at h
  rw [add_comm _ (2 : ℝ)] at h
  exact le_of_add_le_add_left h

end Percolation.Influence.BondExponent
