/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Percolation.Giant.CrossingRate.Scalar.TailNumbers
public import Percolation.Giant.CrossingRate.TruncationLoss

/-!
# Layer integration and entropy of the designated edge

At a near maximizer the weight retained after testing both endpoint counts is large.
The tail bound on the same network controls the logarithmic excess under the tilted law.
Together these estimates give `weight_and_entropy`. See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

/-! ### Layer cake for a seeded weight -/

open Finset MeasureTheory ProbabilityTheory

namespace Percolation.CrossingRate

variable {V E : Type*} [Fintype E] {r : E → ℝ}

/-- Increasing the log threshold can only remove a positive contribution. -/
theorem rateLayer_antitone (w : ℝ) : Antitone fun v => rateLayer v w := by
  intro u v huv
  change rateLayer v w ≤ rateLayer u w
  by_cases h : Real.exp v ≤ w
  · rw [rateLayer, rateLayer, ite_eq_left h, ite_eq_left ((Real.exp_le_exp.mpr huv).trans h)]
  · rw [rateLayer, ite_eq_right h]
    exact rateLayer_nonneg _ _

/-- A rate in the exposed range contributes its value times the length of the interval
between the initial level and its logarithm. -/
theorem integral_rateLayer {n U w : ℝ} (hn : Real.exp n ≤ w) (hU : w ≤ Real.exp U) :
    (∫ v in n..U, rateLayer v w) = (Real.log w - n) * w := by
  have hw := (Real.exp_pos n).trans_le hn
  have hlog : Real.log w ∈ Set.Icc n U :=
    ⟨(Real.le_log_iff_exp_le hw).mpr hn, (Real.log_le_iff_le_exp hw).mpr hU⟩
  have hstep (v : ℝ) : rateLayer v w = Set.indicator {u | u ≤ Real.log w} (fun _ => w) v := by
    simp only [rateLayer, Set.indicator, Set.mem_ofPred_eq, Real.le_log_iff_exp_le hw]
  simp_rw [hstep]
  rw [intervalIntegral.integral_indicator hlog, intervalIntegral.integral_const, smul_eq_mul]

private theorem log_eq_add_integral_rateLayer {n U w A : ℝ} (hA : 0 < A)
    (hw : w = 0 ∨ w ∈ Set.Icc (Real.exp n) (Real.exp U)) :
    (if 0 < w then w * Real.log (w / A) else 0) =
      (n - Real.log A) * w + ∫ v in n..U, rateLayer v w := by
  rcases hw with rfl | hw
  · simp [rateLayer]
  have hw0 := (Real.exp_pos n).trans_le hw.1
  rw [ite_eq_left hw0, integral_rateLayer hw.1 hw.2, Real.log_div hw0.ne' hA.ne']
  ring

/-- Compute any test of a finite-valued observable by summing over its fibers under the
seeded law. The finite set may contain values not attained by the observable. -/
theorem seededExp_eq_sum_fibers {α : Type*} [DecidableEq α] (hr : ∀ e, 0 ≤ r e)
    {W : E → (E → ℕ) → α} {s : Finset α} (hs : ∀ e k, W e k ∈ s) (f : α → ℝ) :
    seededExp r (fun e k => f (W e k)) =
      ∑ x ∈ s, f x * seededExp r (fun e k => if W e k = x then 1 else 0) := by
  let δ (x : α) (e : E) (k : E → ℕ) : ℝ := if W e k = x then 1 else 0
  have hδ (x : α) (e : E) : PolyGrowth (δ x e) := by
    refine polyGrowth_of_bdd zero_le_one fun k => ?_
    unfold δ
    split <;> simp
  have h (e : E) : poissonExp 1 r (fun k => f (W e k)) =
      ∑ x ∈ s, f x * poissonExp 1 r (δ x e) := by
    have hsum (k : E → ℕ) : f (W e k) = ∑ x ∈ s, f x * δ x e k := by
      simp only [δ, mul_ite, mul_one, mul_zero, sum_ite_eq, ite_eq_left (hs e k)]
    rw [funext hsum, poissonExp_finset_sum s zero_le_one hr
      (f := fun x k => f x * δ x e k) (fun x _ => (hδ x e).const_mul (f x))]
    exact sum_congr rfl fun x _ => poissonExp_const_mul _ _ _ _
  simp only [seededExp, h, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun e _ => ?_
  change _ = f x * ((∑ e, r e)⁻¹ * (r e * poissonExp 1 r (δ x e)))
  ring

/-- Exact entropy decomposition for any finite-valued seeded weight whose nonzero values
lie between `exp n` and `exp U`. The normalizer `A` can be chosen independently. -/
theorem seededExp_log_eq_layerCake (hr : ∀ e, 0 ≤ r e) {W : E → (E → ℕ) → ℝ}
    (hfin : (Set.range (Function.uncurry W)).Finite) {n U A : ℝ} (hA : 0 < A)
    (hW : ∀ e k, W e k = 0 ∨ W e k ∈ Set.Icc (Real.exp n) (Real.exp U)) :
    seededExp r (fun e k => if 0 < W e k then W e k * Real.log (W e k / A) else 0) =
      (n - Real.log A) * seededExp r W +
        ∫ v in n..U, seededExp r (fun e k => rateLayer v (W e k)) := by
  let s := hfin.toFinset
  let p (w : ℝ) := seededExp r (fun e k => if W e k = w then 1 else 0)
  have hs (e : E) (k : E → ℕ) : W e k ∈ s := hfin.mem_toFinset.mpr ⟨(e, k), rfl⟩
  have hmean : seededExp r W = ∑ w ∈ s, w * p w := seededExp_eq_sum_fibers hr hs id
  have hlayer (v : ℝ) : seededExp r (fun e k => rateLayer v (W e k)) =
      ∑ w ∈ s, rateLayer v w * p w := seededExp_eq_sum_fibers hr hs (rateLayer v)
  have hint (w : ℝ) (_ : w ∈ s) : IntervalIntegrable (fun v => rateLayer v w * p w) volume n U :=
    (rateLayer_antitone w).intervalIntegrable.mul_const _
  rw [seededExp_eq_sum_fibers hr hs (fun w => if 0 < w then w * Real.log (w / A) else 0),
    hmean, mul_sum, funext hlayer, intervalIntegral.integral_finsetSum hint, ← sum_add_distrib]
  refine sum_congr rfl fun w hw => ?_
  have hw' : w = 0 ∨ w ∈ Set.Icc (Real.exp n) (Real.exp U) := by
    obtain ⟨⟨e, k⟩, rfl⟩ := hfin.mem_toFinset.mp hw
    exact hW e k
  rw [log_eq_add_integral_rateLayer hA hw', intervalIntegral.integral_mul_const,
    add_mul, mul_assoc]

section Comparison

variable {W : E → (E → ℕ) → ℝ}

/-- A comparison of two nonnegative bounded weights persists at every level under the
seeded law. -/
theorem seededExp_rateLayer_mono (hr : ∀ e, 0 ≤ r e) {Z : E → (E → ℕ) → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hW : ∀ e k, 0 ≤ W e k) (hZ : ∀ e k, Z e k ≤ C)
    (hle : ∀ e k, W e k ≤ Z e k) (v : ℝ) :
    seededExp r (fun e k => rateLayer v (W e k)) ≤
      seededExp r (fun e k => rateLayer v (Z e k)) := by
  unfold seededExp
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hr e))
    (inv_nonneg.mpr (sum_nonneg fun e _ => hr e))
  exact poissonExp_mono zero_le_one hr
    (polyGrowth_rateLayer hC (fun k => ⟨hW e k, (hle e k).trans (hZ e k)⟩) v)
    (polyGrowth_rateLayer hC (fun k => ⟨(hW e k).trans (hle e k), hZ e k⟩) v)
    (fun k => rateLayer_mono v (hle e k))

/-- The mean of bounded layers is antitone and hence integrable on compact intervals. -/
theorem antitone_seededExp_rateLayer (hr : ∀ e, 0 ≤ r e) {C : ℝ} (hC : 0 ≤ C)
    (hW : ∀ e k, W e k ∈ Set.Icc 0 C) :
    Antitone fun v => seededExp r (fun e k => rateLayer v (W e k)) := by
  intro u v huv
  unfold seededExp
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hr e))
    (inv_nonneg.mpr (sum_nonneg fun e _ => hr e))
  exact poissonExp_mono zero_le_one hr (polyGrowth_rateLayer hC (hW e) v)
    (polyGrowth_rateLayer hC (hW e) u) (fun k => rateLayer_antitone _ huv)

/-- The normalized tail moment controls the retained mean of every nonnegative observable
bounded by the crossing rate of its edge. -/
theorem seededExp_rateLayer_le_normTailMoment [Finite V] [DecidableEq E] {G : Network V E}
    (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) (hM : 0 < ∑ e, r e) (hW : ∀ e k, 0 ≤ W e k)
    (hle : ∀ e k, W e k ≤ G.edgeCrossingRate r (G.conn (openOfCount k)) e) {v : ℝ} (hv : 0 < v) :
    seededExp r (fun e k => rateLayer v (W e k)) ≤ normTailMoment G r v := by
  rw [normTailMoment_eq_seededExp hG hr hM hv]
  exact seededExp_rateLayer_mono hr hM.le hW (fun e _ => edgeCrossingRate_le_sum G hr _ e) hle v

end Comparison

end Percolation.CrossingRate

/-! ### Mean and relative entropy of a designated edge -/

open Finset MeasureTheory ProbabilityTheory

namespace Percolation.CrossingRate

variable {V E : Type*}

/-- Integrate the tail envelope after dividing by the mean of the tilted weight. -/
private theorem integral_scaled_layers_le {S : ℝ → ℝ} {A B n U : ℝ} (hn : 9800 ≤ n)
    (hnU : n ≤ U) (hA : 0 < A) (hnear : 0.998 * B < A * crossingTailPsi n)
    (hS : IntervalIntegrable S volume n U) (hle : ∀ v, n ≤ v → crossingTailPsi v * S v ≤ B) :
    A⁻¹ * (∫ v in n..U, S v) ≤ 1 / 0.998 * (17 / 45 * n) := by
  have hpoint (v : ℝ) (hv : v ∈ Set.Icc n U) :
      A⁻¹ * S v ≤ 1 / 0.998 * (crossingTailPsi n / crossingTailPsi v) := by
    rw [inv_mul_le_iff₀ hA, ← mul_assoc, ← mul_div_assoc,
      le_div_iff₀ (crossingTailPsi_pos v)]
    linarith only [hnear, hle v hv.1]
  have hratio := intervalIntegrable_crossingTailPsi_ratio n n U
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_mono_on hnU (hS.const_mul A⁻¹)
    (hratio.const_mul (1 / 0.998)) hpoint).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_crossingTailPsi_ratio_le hn hnU) (by norm_num)

private theorem neg_log_mean_le {A B n : ℝ} (hn : 0 ≤ n) (hA : 0 < A) (hB : 1 ≤ 0.998 * B)
    (hnear : 0.998 * B < A * crossingTailPsi n) : -Real.log A ≤ 5 * n / 9800 := by
  have h := Real.log_nonneg (hB.trans hnear.le)
  rw [Real.log_mul hA.ne' (crossingTailPsi_pos n).ne'] at h
  exact (neg_le_iff_add_nonneg.mpr (by rwa [add_comm])).trans (log_crossingTailPsi_le hn)

section Seeded

variable [Fintype E] {r : E → ℝ}

/-- Entropy from a tail envelope. For a finite-valued seeded weight supported on zero and
`[exp n, exp U]`, only the levels at or above `n` need to satisfy the envelope. -/
theorem seededExp_entropy_le_of_layers (hr : ∀ e, 0 ≤ r e) {W : E → (E → ℕ) → ℝ}
    (hfin : (Set.range (Function.uncurry W)).Finite) {B n U : ℝ} (hB : 1 ≤ 0.998 * B)
    (hn : 9800 ≤ n) (hnU : n ≤ U)
    (hW : ∀ e k, W e k = 0 ∨ W e k ∈ Set.Icc (Real.exp n) (Real.exp U))
    (htail : ∀ v, n ≤ v → crossingTailPsi v * seededExp r (fun e k => rateLayer v (W e k)) ≤ B)
    (hnear : 0.998 * B / crossingTailPsi n < seededExp r W) :
    let A := seededExp r W
    A⁻¹ * seededExp r (fun e k => if 0 < W e k then W e k * Real.log (W e k / A) else 0) ≤
      1.381 * n := by
  intro A
  have hψ := crossingTailPsi_pos n
  have hA : 0 < A := (div_pos (zero_lt_one.trans_le hB) hψ).trans hnear
  have hAψ : 0.998 * B < A * crossingTailPsi n := (div_lt_iff₀ hψ).mp hnear
  have hn0 : 0 ≤ n := by linarith only [hn]
  have hbound (e : E) (k : E → ℕ) : W e k ∈ Set.Icc 0 (Real.exp U) := by
    rcases hW e k with hz | h
    · rw [hz]
      exact ⟨le_rfl, (Real.exp_pos U).le⟩
    · exact ⟨(Real.exp_pos n).le.trans h.1, h.2⟩
  have hint := integral_scaled_layers_le hn hnU hA hAψ
    (antitone_seededExp_rateLayer hr (Real.exp_pos U).le hbound).intervalIntegrable htail
  rw [seededExp_log_eq_layerCake hr hfin hA hW, mul_add,
    mul_comm (n - Real.log A), inv_mul_cancel_left₀ hA.ne']
  linarith only [hint, neg_log_mean_le hn0 hA hB hAψ, hn0]

end Seeded

variable [Fintype V] [Fintype E] [DecidableEq V] {G : Network V E} {r : E → ℝ}

/-- Counts affect designation, but every positive weight is determined by an edge and a
Boolean configuration. Thus the weight has finite range. -/
theorem finite_range_desigWeight (G : Network V E) (r : E → ℝ) (n : ℝ) :
    (Set.range (Function.uncurry (desigWeight G r n))).Finite := by
  classical
  let R (p : E × (E → Bool)) := G.edgeCrossingRate r (G.conn p.2) p.1
  refine ((Set.finite_range R).insert 0).subset ?_
  rintro _ ⟨⟨e, k⟩, rfl⟩
  rcases (desigWeight_nonneg G r n e k).eq_or_lt with h | h
  · exact Or.inl h.symm
  · exact Set.mem_insert_of_mem _ ⟨(e, openOfCount k), (desigWeight_eq_of_pos h).1.symm⟩

private theorem desigWeight_support (G : Network V E) (hr : ∀ e, 0 ≤ r e)
    (hM : 0 < ∑ e, r e) (n : ℝ) (e : E) (k : E → ℕ) :
    desigWeight G r n e k = 0 ∨ desigWeight G r n e k ∈
      Set.Icc (Real.exp n) (Real.exp (max n (Real.log (∑ f, r f)))) := by
  rcases (desigWeight_nonneg G r n e k).eq_or_lt with hz | hpos
  · exact Or.inl hz.symm
  obtain ⟨hR, hn⟩ := desigWeight_eq_of_pos hpos
  refine Or.inr ⟨hn, ?_⟩
  rw [hR]
  exact (edgeCrossingRate_le_sum G hr _ _).trans
    ((Real.log_le_iff_le_exp hM).mp (le_max_right _ _))

variable [DecidableEq E]

/-- Relative entropy of the designated law. Its tail is compared with the unconditioned
moment on the same network; no uniformity over other networks is required. -/
theorem desigWeight_entropy_le (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) (hM : 0 < ∑ e, r e)
    {B n : ℝ} (hB : 1 ≤ 0.998 * B) (hn : 9800 ≤ n)
    (htail : ∀ v, n ≤ v → crossingTailPsi v * normTailMoment G r v ≤ B)
    (hnear : 0.998 * B / crossingTailPsi n < seededExp r (desigWeight G r n)) :
    let A := seededExp r (desigWeight G r n)
    A⁻¹ * seededExp r (fun e k => if 0 < desigWeight G r n e k then
      desigWeight G r n e k * Real.log (desigWeight G r n e k / A) else 0) ≤ 1.381 * n := by
  refine seededExp_entropy_le_of_layers hr (finite_range_desigWeight G r n) hB hn
    (le_max_left _ _) (desigWeight_support G hr hM n) ?_ hnear
  intro v hv
  have hpos : 0 < v := by linarith only [hn, hv]
  have h := seededExp_rateLayer_le_normTailMoment hG hr hM (desigWeight_nonneg G r n)
    (desigWeight_le_edgeCrossingRate G hr n) hpos
  exact (mul_le_mul_of_nonneg_left h (crossingTailPsi_pos v).le).trans (htail v hv)

/-- The designated-edge tilt at a near maximizer has mean above `0.998 B / ψ(n)` and
relative entropy at most `1.381 n`. -/
theorem weight_and_entropy {G : Network V E} (hG : G.IsBond)
    (hG2 : ∀ e, (G.members e).card = 2) {r : E → ℝ} (hr : ∀ e, 0 < r e) (hM : 0 < ∑ e, r e)
    {B n : ℝ} (hB : 32 < B) (hn : 9800 < n)
    (hB_same : ∀ m : ℝ, 0 ≤ m → crossingTailPsi m * normTailMoment G r m ≤ B)
    (hnear : 0.999 * B < crossingTailPsi n * normTailMoment G r n) :
    let A := seededExp r (desigWeight G r n)
    0.998 * B / crossingTailPsi n < A ∧
      A⁻¹ * seededExp r (fun e k =>
        if 0 < desigWeight G r n e k then
          desigWeight G r n e k * Real.log (desigWeight G r n e k / A)
        else 0) ≤ 1.381 * n := by
  have hr0 := fun e => (hr e).le
  have hA := lt_seededExp_desigWeight (G := G) (fun e => (hG2 e).le) hr0 hM hB hn hnear
  exact ⟨hA, desigWeight_entropy_le hG hr0 hM (by linarith only [hB] : 1 ≤ 0.998 * B) hn.le
    (fun v hv => hB_same v (by linarith only [hn, hv])) hA⟩

end Percolation.CrossingRate
