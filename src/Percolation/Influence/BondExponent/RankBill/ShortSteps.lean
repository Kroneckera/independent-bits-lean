/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.RankBill.BlockTerms
public import Percolation.Tools.Probability.MarkedPoisson.MarkAlgebra

/-!
# Small components in the short-age bill

The kernel is constant below the rank cutoff. We bound the change in the likelihood payment
by the stopped second moment, with Young parameter `36000 * t`. Applying the same bound with
zero kernel makes the majorant nonnegative even beyond the last short age. Its integral uses
the full small-component credit. See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory

namespace Percolation.Influence.BondExponent

namespace SmallBlock

private noncomputable def slope : ℝ := 70 * 36000 / 2

private noncomputable def error : ℝ := 70 / 36000 * (101 / 100) * bKStar

private theorem young {t d w : ℝ} (ht : 0 < t) (hd : |d| ≤ 70) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (x : ℝ) :
    d * (w * x) ≤ (d + slope * t) * w + 70 / (2 * (36000 * t)) * (x - 1) ^ 2 := by
  have h : d * (x - 1) ≤ slope * t + 70 / (2 * (36000 * t)) * (x - 1) ^ 2 := by
    calc
      _ ≤ 70 * |x - 1| := (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hd (abs_nonneg _))
      _ ≤ _ := by
        rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
        unfold slope
        have hs := sq_nonneg (|x - 1| - 36000 * t)
        rw [sub_sq, sq_abs] at hs
        linarith only [hs]
  calc
    _ = (d + d * (x - 1)) * w := by ring
    _ ≤ (d + (slope * t + 70 / (2 * (36000 * t)) * (x - 1) ^ 2)) * w :=
      mul_le_mul_of_nonneg_right (add_le_add_right h _) hw.1
    _ ≤ _ := by
      rw [← add_assoc, add_mul (d + _)]
      exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hw.2)

private theorem kernel_small {y : ℕ} (hy : y < bKStar) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ Real.exp (-bL0)) : bKernel (t * Real.sqrt y) = bKernel 0 := by
  have hs : (t * Real.sqrt y) ^ 2 ≤ bThresh ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hy.le) (sq_nonneg t)).trans
      ((bKStar_mul_sq_le ht0 ht).trans (by unfold bThresh; norm_num))
  have hb : 0 ≤ bThresh := by unfold bThresh; positivity
  rw [bKernel_apply, bKernel_apply, max_eq_left (le_of_sq_le_sq hs hb), max_eq_left hb]

private theorem budget {A : ℝ} (hA : 0 ≤ A) :
    (slope * A + error) * bAlpha * Real.exp (-bL0) - bC * A ≤ 4 / 10000 := by
  have hlow : 21000 ≤ Real.exp bL0 := by
    have h := Real.pow_le_exp_natCast 10
    rw [show ((10 : ℕ) : ℝ) = bL0 by unfold bL0; norm_num] at h
    exact le_trans (by norm_num) h
  have hhigh : Real.exp bL0 ≤ 23000 := by
    rw [show bL0 = (10 : ℕ) * (1 : ℝ) by unfold bL0; norm_num, Real.exp_natCast_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le
      (show Real.exp 1 ≤ 2.72 by linarith only [Real.exp_one_lt_d9]) 10).trans (by norm_num)
  have hc : slope * bAlpha * Real.exp (-bL0) ≤ bC := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    unfold slope bAlpha bC
    linarith only [hlow]
  have hk : (bKStar : ℝ) * Real.exp (-bL0) ≤ 58 := by
    refine (mul_le_mul_of_nonneg_right bKStar_lt.le (Real.exp_pos (-bL0)).le).trans ?_
    rw [add_mul, one_mul, mul_assoc, ← Real.exp_add,
      show 20 + -bL0 = bL0 by unfold bL0; norm_num]
    linarith only [hhigh, exp_neg_bL0_le]
  have he : error * bAlpha * Real.exp (-bL0) ≤ 4 / 10000 := by
    unfold error bAlpha
    linarith only [hk]
  linarith only [mul_le_mul_of_nonneg_right hc hA, he]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Network V E) (eqv : Setoid V) (a b : V) {r : E → ℝ} {t : ℝ}

open Classical in
private noncomputable def pay (r : E → ℝ) (t : ℝ) (m : ℕ) (π : Fin m → E) (s : Fin m → ℝ) : ℝ :=
  ∑ q : Quotient eqv,
    let y := bondCompRank G eqv π q.out
    if bondCompNonterm G eqv a b π q.out ∧ 0 < y ∧ y < bKStar then
      ((y : ℝ) / (y + 1 : ℝ)) * bondScanLikelihood G eqv r π s q.out t
    else 0

private noncomputable def credit (r : E → ℝ) (t : ℝ) : ℝ :=
  (expOpenRank G eqv r)⁻¹ * markedPoissonExp r (fun m π s _ => pay G eqv a b r t m π s)

private theorem fraction_mem (y : ℕ) : (y : ℝ) / (y + 1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)⟩

open Classical in
private theorem pay_mem (hr : ∀ e, 0 ≤ r e) (ht0 : 0 ≤ t) (ht : t ≤ 1) (m π s) :
    pay G eqv a b r t m π s ∈
      Set.Icc 0 (Fintype.card (Quotient eqv) * Real.exp (∑ e, r e)) := by
  have hu (v : V) := bondScanLikelihood_mem_Icc G eqv hr π s v ht0 ht
  unfold pay
  refine ⟨sum_nonneg fun q _ => ?_, ?_⟩
  · dsimp only
    split
    · exact mul_nonneg (fraction_mem _).1 (hu q.out).1
    · exact le_rfl
  · rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun q _ => ?_
    dsimp only
    split
    · exact (mul_le_of_le_one_left (hu q.out).1 (fraction_mem _).2).trans
        ((hu q.out).2.trans (Real.exp_le_exp.mpr
          (mul_le_of_le_one_left (sum_nonneg fun e _ => hr e) ht)))
    · exact (Real.exp_pos _).le

open Classical in
private theorem abs_pay (hr : ∀ e, 0 ≤ r e) (ht0 : 0 ≤ t) (ht : t ≤ 1) (m π s) :
    |pay G eqv a b r t m π s| ≤ Fintype.card (Quotient eqv) * Real.exp (∑ e, r e) := by
  have h := pay_mem G eqv a b hr ht0 ht m π s
  rw [abs_of_nonneg h.1]
  exact h.2

private theorem measurable_pay (r : E → ℝ) (m : ℕ) (π : Fin m → E) :
    Measurable fun p : ℝ × (Fin m → ℝ) => pay G eqv a b r p.1 m π p.2 := by
  refine Finset.measurable_sum _ fun q _ => ?_
  dsimp only
  split
  · exact measurable_const.mul (measurable_bondScanLikelihood G eqv r π q.out)
  · exact measurable_const

private theorem measurable_pay_marks (r : E → ℝ) (t : ℝ) (m : ℕ) (π : Fin m → E) :
    Measurable (pay G eqv a b r t m π) :=
  (measurable_pay G eqv a b r m π).comp (f := fun s : Fin m → ℝ => (t, s))
    (measurable_const.prodMk measurable_id)

private theorem credit_nonneg (hr : ∀ e, 0 ≤ r e) (ht0 : 0 ≤ t) (ht : t ≤ 1) :
    0 ≤ credit G eqv a b r t :=
  mul_nonneg (inv_nonneg.mpr (expOpenRank_nonneg G eqv hr))
    (markedPoissonExp_nonneg hr fun m π s _ => (pay_mem G eqv a b hr ht0 ht m π s).1)

private theorem integrable_credit (hr : ∀ e, 0 ≤ r e) :
    IntegrableOn (fun L => bDens L * credit G eqv a b r (Real.exp (-L))) (Set.Ioi bL0) := by
  classical
  let u := fun L : ℝ => min (Real.exp (-L)) 1
  have hu (L : ℝ) : u L ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min (Real.exp_pos _).le zero_le_one, min_le_right ..⟩
  have hm : Measurable u := (Real.measurable_exp.comp measurable_id.neg).min measurable_const
  let M := (Fintype.card (Quotient eqv) : ℝ) * Real.exp (∑ e, r e)
  have hb (L : ℝ) := abs_pay G eqv a b hr (hu L).1 (hu L).2
  have hpm : Measurable fun L => markedPoissonExp r (fun m π s _ => pay G eqv a b r (u L) m π s) :=
    measurable_markedPoissonExp_param hr (F := fun L => pay G eqv a b r (u L))
      (fun m π => (measurable_pay G eqv a b r m π).comp
        (f := fun p : ℝ × (Fin m → ℝ) => (u p.1, p.2))
        ((hm.comp measurable_fst).prodMk measurable_snd)) (fun L => ⟨M, hb L⟩)
  have hi : IntegrableOn (fun L => bDens L * credit G eqv a b r (u L)) (Set.Ioi bL0) := by
    have hd : Measurable bDens := by unfold bDens; fun_prop
    refine ((integrableOn_bDens_Ioi bL0).mul_const ((expOpenRank G eqv r)⁻¹ * M)).mono'
      (hd.mul (measurable_const.mul hpm)).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun L => ?_
    have hd0 : 0 ≤ bDens L := by unfold bDens bAlpha; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hd0
      (credit_nonneg G eqv a b hr (hu L).1 (hu L).2))]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (inv_nonneg.mpr (expOpenRank_nonneg G eqv hr))) hd0
    refine (markedPoissonExp_mono_s hr (hb L) (g := fun _ _ _ => M)
      (fun _ _ _ => le_rfl) (measurable_pay_marks G eqv a b r _) (fun _ _ => measurable_const)
      (fun m π s => (le_abs_self _).trans (hb L m π s))).trans_eq (markedPoissonExp_const r M)
  refine hi.congr_fun (fun L hL => ?_) measurableSet_Ioi
  have ht := (Real.exp_le_exp.mpr (neg_le_neg (Set.mem_Ioi.mp hL).le)).trans exp_neg_bL0_le
  simp only [u, min_eq_left (ht.trans (by norm_num : (1 : ℝ) / 20000 ≤ 1))]

private theorem pay_zero (r : E → ℝ) (m : ℕ) (π : Fin m → E) (s : Fin m → ℝ) (v : V) :
    bondScanLikelihood G eqv r π s v 0 = 1 := by
  rw [bondScanLikelihood_def, zero_mul, Real.exp_zero, sub_zero, one_pow, one_mul]

private theorem term_eq (hr : ∀ e, 0 ≤ r e) {L : ℝ} (hL : L ∈ Set.Ioi bL0) :
    bondSmallBlockTerm G eqv a b r L =
      bKernel 0 * (credit G eqv a b r (Real.exp (-L)) - credit G eqv a b r 0) := by
  classical
  let t := Real.exp (-L)
  have ht : t ≤ Real.exp (-bL0) := Real.exp_le_exp.mpr (neg_le_neg (Set.mem_Ioi.mp hL).le)
  have ht1 := ht.trans (exp_neg_bL0_le.trans (by norm_num : (1 : ℝ) / 20000 ≤ 1))
  have hb₀ := abs_pay G eqv a b hr le_rfl zero_le_one
  have hm₀ := measurable_pay_marks G eqv a b r 0
  have hadd := markedPoissonExp_add_s hr (abs_pay G eqv a b hr (Real.exp_pos _).le ht1)
    (g := fun m π s => -1 * pay G eqv a b r 0 m π s)
    (fun m π s => by rw [abs_mul, abs_neg, abs_one, one_mul]; exact hb₀ m π s)
    (measurable_pay_marks G eqv a b r t) (fun m π => measurable_const.mul (hm₀ m π))
  rw [markedPoissonExp_const_mul, neg_one_mul, ← sub_eq_add_neg] at hadd
  rw [bondSmallBlockTerm_apply, bondBlockTerm, credit, credit, ← mul_sub, ← hadd,
    mul_left_comm (bKernel 0), ← markedPoissonExp_const_mul r (bKernel 0)]
  refine congrArg ((expOpenRank G eqv r)⁻¹ * ·) (congrArg (markedPoissonExp r) ?_)
  funext m π s _
  unfold pay
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  dsimp only
  split
  · rename_i h
    rw [kernel_small h.2.2 (Real.exp_pos _).le ht, pay_zero]
    ring
  · ring

private noncomputable def variation (r : E → ℝ) (t : ℝ) (v : V) (m : ℕ)
    (π : Fin m → E) (s : Fin m → ℝ) : ℝ :=
  if 1 ≤ bondCompRank G eqv π v ∧ bondCompRank G eqv π v < bKStar then
    (bondScanLikelihood G eqv r π s v t - 1) ^ 2 else 0

private theorem abs_variation (hr : ∀ e, 0 ≤ r e) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (v m π s) :
    |variation G eqv r t v m π s| ≤ (Real.exp (t * ∑ e, r e) + 1) ^ 2 := by
  unfold variation
  split
  · have h := bondScanLikelihood_mem_Icc G eqv hr π s v ht0 ht1
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub ..).trans ?_) _
    rw [abs_of_nonneg h.1, abs_one]
    exact add_le_add h.2 le_rfl
  · rw [abs_zero]; exact sq_nonneg _

private theorem measurable_variation (r : E → ℝ) (t : ℝ) (v m π) :
    Measurable (variation G eqv r t v m π) := by
  unfold variation
  split
  · exact (((measurable_bondScanLikelihood G eqv r π v).comp
      (measurable_const.prodMk measurable_id)).sub measurable_const).pow_const _
  · exact measurable_const

open Classical in
private theorem active_sum_le (hr : ∀ e, 0 ≤ r e) :
    (∑ q : Quotient eqv, markedPoissonExp r fun _ π _ _ =>
      if 1 ≤ bondCompRank G eqv π q.out then (1 : ℝ) else 0) ≤ 2 * expOpenRank G eqv r := by
  let I := fun (q : Quotient eqv) (m : ℕ) (π : Fin m → E) (_ : Fin m → ℝ) =>
    if 1 ≤ bondCompRank G eqv π q.out then (1 : ℝ) else 0
  have hi (q m π s) : |I q m π s| ≤ 1 := by unfold I; split <;> simp
  have hb (m : ℕ) (π : Fin m → E) : 2 * (openRank G eqv (occupied π) : ℝ) ≤
      2 * Fintype.card V := by gcongr; exact openRank_le_card ..
  have hs (m π s) : |∑ q, I q m π s| ≤ 2 * Fintype.card V := by
    rw [abs_of_nonneg (sum_nonneg fun q _ => by unfold I; split <;> simp)]
    exact (sum_bondCompRank_pos_le_two_mul_openRank G eqv π).trans (hb m π)
  rw [← markedPoissonExp_sum_s hr univ (f := I) (fun q _ => hi q)
    (fun _ _ _ _ => measurable_const), expOpenRank_def, ← markedPoissonExp_occupied,
    ← markedPoissonExp_const_mul]
  exact markedPoissonExp_mono_s hr hs
    (fun m π _ => by rw [abs_of_nonneg (by positivity)]; exact hb m π)
    (fun _ _ => Finset.measurable_sum _ fun _ _ => measurable_const)
    (fun _ _ => measurable_const)
    (fun _ π _ => sum_bondCompRank_pos_le_two_mul_openRank G eqv π)

variable {G}

open Classical in
private theorem variation_sum_le (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) (ht0 : 0 < t)
    (ht : t ≤ Real.exp (-bL0)) :
    markedPoissonExp r (fun m π s _ => ∑ q : Quotient eqv, variation G eqv r t q.out m π s) ≤
      (101 / 100 : ℝ) * bKStar * t ^ 2 * (2 * expOpenRank G eqv r) := by
  have ht1 := ht.trans (exp_neg_bL0_le.trans (by norm_num : (1 : ℝ) / 20000 ≤ 1))
  rw [markedPoissonExp_sum_s hr univ (f := fun q : Quotient eqv => variation G eqv r t q.out)
    (fun q _ => abs_variation G eqv hr ht0.le ht1 q.out)
    (fun q _ => measurable_variation G eqv r t q.out)]
  refine (sum_le_sum fun q _ =>
    markedPoissonExp_bondScanLikelihood_sq_le hG eqv q.out hr ht0 ht).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (active_sum_le G eqv hr) (by positivity)

open Classical in
private theorem pay_le {d : ℝ} (hd : |d| ≤ 70) (r : E → ℝ) (ht : 0 < t) (m π s) :
    d * pay G eqv a b r t m π s ≤ (d + slope * t) * pay G eqv a b r 0 m π s +
      70 / (2 * (36000 * t)) * ∑ q : Quotient eqv, variation G eqv r t q.out m π s := by
  unfold pay
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  dsimp only
  unfold variation
  split
  · rename_i h
    have hy : 1 ≤ bondCompRank G eqv π q.out := h.2.1
    rw [pay_zero, mul_one, ite_eq_left (And.intro hy h.2.2)]
    exact young ht hd (fraction_mem _) _
  · rw [mul_zero, mul_zero, zero_add]
    refine mul_nonneg (by positivity) ?_
    split <;> positivity

open Classical in
private theorem pay_mean_le {d : ℝ} (hd : |d| ≤ 70) (hr : ∀ e, 0 ≤ r e) (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    d * markedPoissonExp r (fun m π s _ => pay G eqv a b r t m π s) ≤
      (d + slope * t) * markedPoissonExp r (fun m π s _ => pay G eqv a b r 0 m π s) +
        70 / (2 * (36000 * t)) * markedPoissonExp r (fun m π s _ =>
          ∑ q : Quotient eqv, variation G eqv r t q.out m π s) := by
  let c := 70 / (2 * (36000 * t))
  let X := fun m π s => d * pay G eqv a b r t m π s
  let Y := fun m π s => (d + slope * t) * pay G eqv a b r 0 m π s
  let D := fun (m : ℕ) (π : Fin m → E) (s : Fin m → ℝ) =>
    c * ∑ q : Quotient eqv, variation G eqv r t q.out m π s
  let M := (Fintype.card (Quotient eqv) : ℝ) * Real.exp (∑ e, r e)
  have hx (m π s) : |X m π s| ≤ |d| * M := by
    unfold X
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_pay G eqv a b hr ht0.le ht1 m π s) (abs_nonneg _)
  have hy (m π s) : |Y m π s| ≤ |d + slope * t| * M := by
    unfold Y
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_pay G eqv a b hr le_rfl zero_le_one m π s) (abs_nonneg _)
  have hv (m π s) : |D m π s| ≤
      |c| * (Fintype.card (Quotient eqv) * (Real.exp (t * ∑ e, r e) + 1) ^ 2) := by
    unfold D
    rw [abs_mul, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans ?_) (abs_nonneg _)
    exact sum_le_sum fun q _ => abs_variation G eqv hr ht0.le ht1 q.out m π s
  have my (m π) : Measurable (Y m π) :=
    measurable_const.mul (measurable_pay_marks G eqv a b r 0 m π)
  have mv (m π) : Measurable (D m π) := measurable_const.mul
    (Finset.measurable_sum _ fun q _ => measurable_variation G eqv r t q.out m π)
  have h := markedPoissonExp_mono_s hr hx (g := fun m π s => Y m π s + D m π s)
    (fun m π s => (abs_add_le ..).trans (add_le_add (hy m π s) (hv m π s)))
    (fun m π => measurable_const.mul (measurable_pay_marks G eqv a b r t m π))
    (fun m π => (my m π).add (mv m π)) (pay_le eqv a b hd r ht0)
  rw [markedPoissonExp_add_s hr hy hv my mv] at h
  unfold X Y D at h
  rwa [markedPoissonExp_const_mul, markedPoissonExp_const_mul, markedPoissonExp_const_mul] at h

private theorem credit_le (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) (hZ : 0 < expOpenRank G eqv r)
    (ht0 : 0 < t) (ht : t ≤ Real.exp (-bL0)) {d : ℝ} (hd : |d| ≤ 70) :
    d * credit G eqv a b r t ≤
      (d + slope * t) * credit G eqv a b r 0 + error * t := by
  have ht1 := ht.trans (exp_neg_bL0_le.trans (by norm_num : (1 : ℝ) / 20000 ≤ 1))
  have h := (pay_mean_le (G := G) eqv a b hd hr ht0 ht1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (variation_sum_le eqv hG hr ht0 ht) (by positivity)))
  have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hZ.le)
  rw [mul_add, mul_left_comm _ d, mul_left_comm _ (d + _)] at h'
  refine h'.trans (add_le_add le_rfl (le_of_eq ?_))
  unfold error
  field_simp

private theorem weighted_le {k A X t p : ℝ} (ht : 0 ≤ t) (hA : 0 ≤ A) (hp : p ∈ Set.Icc 0 bAlpha)
    (h : (k - bC) * X ≤ (k - bC + slope * t) * A + error * t) :
    p * (k * (X - A)) ≤
      bC * (p * X) + (slope * A + error) * bAlpha * t - bC * A * p := by
  have h₁ : k * (X - A) ≤ bC * X + (slope * A + error) * t - bC * A := by
    linarith only [h]
  have h₂ : 0 ≤ (slope * A + error) * t := by unfold slope error; positivity
  linarith only [mul_le_mul_of_nonneg_left h₁ hp.1, mul_le_mul_of_nonneg_right hp.2 h₂]

private noncomputable def majorant (G : Network V E) (r : E → ℝ) (L : ℝ) : ℝ :=
  bC * (bDens L * credit G eqv a b r (Real.exp (-L))) +
    (slope * credit G eqv a b r 0 + error) * bAlpha * Real.exp (-L) -
    bC * credit G eqv a b r 0 * bDens L

private theorem le_majorant (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) (hZ : 0 < expOpenRank G eqv r)
    {L : ℝ} (hL : L ∈ Set.Ioi bL0) {k : ℝ} (hk : |k - bC| ≤ 70) :
    bDens L * (k * (credit G eqv a b r (Real.exp (-L)) - credit G eqv a b r 0)) ≤
      majorant eqv a b G r L := by
  have ht := Real.exp_le_exp.mpr (neg_le_neg (Set.mem_Ioi.mp hL).le)
  have ha : 0 ≤ bAlpha := by unfold bAlpha; positivity
  refine weighted_le (Real.exp_pos _).le (credit_nonneg G eqv a b hr le_rfl zero_le_one) ?_
    (credit_le eqv a b hG hr hZ (Real.exp_pos _) ht hk)
  rw [bDens_apply]
  exact ⟨mul_nonneg ha (Real.exp_pos _).le, mul_le_of_le_one_right ha
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
      (sub_nonneg.mpr (Set.mem_Ioi.mp hL).le)))⟩

private theorem majorant_integral (hr : ∀ e, 0 ≤ r e) :
    IntegrableOn (majorant eqv a b G r) (Set.Ioi bL0) ∧
      (∫ L in Set.Ioi bL0, majorant eqv a b G r L) ≤
        bC * bondSmallCredit G eqv a b r + 4 / 10000 := by
  let A := credit G eqv a b r 0
  have hc := (integrable_credit G eqv a b hr).const_mul bC
  have he := (integrableOn_exp_neg_Ioi bL0).const_mul ((slope * A + error) * bAlpha)
  have ha := (integrableOn_bDens_Ioi bL0).const_mul (bC * A)
  refine ⟨(hc.add he).sub ha, ?_⟩
  have hsub := integral_sub (hc.add he) ha
  simp only [Pi.add_apply] at hsub
  unfold majorant
  rw [hsub, integral_add hc he, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_exp_neg_Ioi, integral_bDens_Ioi, sub_self, mul_zero,
    Real.exp_zero, mul_one, add_sub_assoc]
  exact add_le_add le_rfl (budget (credit_nonneg G eqv a b hr le_rfl zero_le_one))

end SmallBlock

open SmallBlock in
/-- The short-age contribution below the rank cutoff is covered by the small-component
likelihood credit and an absolute error of `4 / 10000`. -/
theorem bond_small_blocks_bill_le {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Network V E} (hG : G.IsBond) (eqv : Setoid V) (a b : V) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (hZ : bZStar ≤ expOpenRank G eqv r) :
    (∫ L in Set.Ioc bL0 (bondLongCutoff (expOpenRank G eqv r)),
      bDens L * bondSmallBlockTerm G eqv a b r L) ≤
      bC * bondSmallCredit G eqv a b r + (4 / 10000 : ℝ) := by
  have hz : 0 < expOpenRank G eqv r := lt_of_lt_of_le (Real.exp_pos _) hZ
  obtain ⟨hi, hb⟩ := majorant_integral (G := G) eqv a b hr
  have hn (L : ℝ) (hL : L ∈ Set.Ioi bL0) : 0 ≤ majorant eqv a b G r L := by
    simpa only [zero_mul, mul_zero] using le_majorant eqv a b hG hr hz hL
      (show |0 - bC| ≤ 70 by unfold bC; norm_num)
  let S := Set.Ioc bL0 (bondLongCutoff (expOpenRank G eqv r))
  have hs : S ⊆ Set.Ioi bL0 := Set.Ioc_subset_Ioi_self
  refine le_trans ?_ ((setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Ioi hn)
    (Filter.Eventually.of_forall hs)).trans hb)
  have hf : IntegrableOn (fun L => bDens L * bondSmallBlockTerm G eqv a b r L) (Set.Ioi bL0) := by
    have h := ((integrable_credit G eqv a b hr).sub
      ((integrableOn_bDens_Ioi bL0).mul_const (credit G eqv a b r 0))).const_mul (bKernel 0)
    refine IntegrableOn.congr_fun h (fun L hL => ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply]
    rw [term_eq G eqv a b hr hL, ← mul_sub, mul_left_comm]
  refine setIntegral_mono_on (hf.mono_set hs) (hi.mono_set hs) measurableSet_Ioc fun L hL => ?_
  rw [term_eq G eqv a b hr (hs hL)]
  exact le_majorant eqv a b hG hr hz (hs hL) (by norm_num [bKernel, bThresh, bC])

end Percolation.Influence.BondExponent
