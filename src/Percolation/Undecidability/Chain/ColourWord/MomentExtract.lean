/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.ColourWord.Saturation
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# From mixed moments to a word

See `GUIDE.md` §10. Apply the one-profile stability estimate to the common envelope.
The smallness of the error compared to the mesh absorbs the cost of recovering individual
cell means and covariances. A binomial change of origin then reads the integer moments.
-/

@[expose] public section

namespace Percolation.BondChain.ColourWord

open Finset WordCode

/-- The scalar hypotheses at mesh `s`, with a common tolerance `ε`. -/
structure Tests (x : Fin 4 → ℝ → ℝ) (s ε : ℝ) : Prop where
  /-- Square-free mixed moments match the midpoint moments. -/
  mixed : ∀ B : Finset (Fin 4), B.Nonempty →
    |(∫ t in (0 : ℝ)..1, ∏ i ∈ B, x i t) - midpointMoment B.card s| ≤ ε
  /-- Upper bound on each mixed cubic increment. -/
  cubic : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → orderedInc3 (x i) (x j) (x l) ≤ targetD 3 s + ε
  /-- A jump of one channel sees nearly equal primitives on the other channels. -/
  contrast : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
    primitiveContrast (x j) (fun t => x i t - x l t) ≤ ε
  /-- The neutral channel has small unweighted increment. -/
  neutral : weightedInc x 0 ∅ ≤ targetD 1 s + ε
  /-- The other three channels together saturate the diagonal capacity. -/
  total : |weightedInc x 1 ∅ + weightedInc x 2 ∅ + weightedInc x 3 ∅ -
    (3 * targetD 1 s + s ^ 2 / 2 - s ^ 3 / 3)| ≤ ε

private theorem mesh {s t : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 4) (ht : 0 < t) (ht' : t ≤ 1)
    {k : ℕ} (hk : 0 < k) (hd : |1 / s - k| ≤ t ^ 2 * s ^ 6) :
    4 ≤ k ∧ (k : ℝ) ≤ 2 / s ∧ |s - 1 / (k : ℝ)| ≤ t ^ 2 * s ^ 6 := by
  have hs1 : s ≤ 1 := by linarith only [hs']
  have he : t ^ 2 * s ^ 6 ≤ 1 / 4 := by
    have h := pow_le_pow_of_le_one hs.le hs1 (by decide : 1 ≤ 6)
    rw [pow_one] at h
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht.le ht')).trans (h.trans hs')
  have h4 : 4 ≤ 1 / s := (le_div_iff₀ hs).mpr (by linarith only [hs'])
  have hk4 : 4 ≤ k := by
    by_contra! hn
    have hh : (k : ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
    linarith only [hh, h4, (abs_le.mp (hd.trans he)).2]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hk1
  have hhi : (k : ℝ) ≤ 2 / s := by
    rw [show 2 / s = 1 / s + 1 / s by ring]
    linarith only [h4, (abs_le.mp (hd.trans he)).1]
  refine ⟨hk4, hhi, ?_⟩
  rw [show s - 1 / (k : ℝ) = -(s / k) * (1 / s - k) by field_simp; ring,
    abs_mul, abs_neg, abs_of_pos (div_pos hs hk0)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hk0).mpr (hs1.trans hk1))).trans hd

private theorem envelope_stability :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ {X : ℝ → ℝ} {s t : ℝ}, IsStepProfile X →
      0 < s → s ≤ 1 / 4 → 0 < t → t ≤ c * s ^ 20 →
      (∀ d ∈ ({1, 2, 3, 4} : Finset ℕ),
        |(∫ u in (0 : ℝ)..1, X u ^ d) - midpointMoment d s| ≤ 700 * t ^ 6) →
      orderedInc1 X ≤ targetD 1 s + 700 * t ^ 6 →
      orderedInc3 X X X ≤ targetD 3 s + 700 * t ^ 6 →
      ∃ k : ℕ, 4 ≤ k ∧ (k : ℝ) ≤ 2 / s ∧ |s - 1 / (k : ℝ)| ≤ t ^ 2 * s ^ 6 ∧
        |1 / s - k| + (∫ u in (0 : ℝ)..1, |X u - midpointProfile k u|) ≤ t ^ 2 * s ^ 6 := by
  obtain ⟨a, A, ha, hA, hstab⟩ := midpoint_single_stability
  let c := min 1 (min (a / Real.sqrt 700) (1 / (A * Real.sqrt 700)))
  refine ⟨c, by positivity, min_le_left .., ?_⟩
  intro X s t hX hs hs' ht hsmall hM h1 h3
  have hs1 : s ≤ 1 := by linarith only [hs']
  have ht20 := hsmall.trans (mul_le_of_le_one_left (pow_nonneg hs.le _) (min_le_left ..))
  have ht1 := ht20.trans (pow_le_one₀ hs.le hs1)
  have hroot : Real.sqrt (700 * t ^ 6) = Real.sqrt 700 * t ^ 3 := by
    rw [show t ^ 6 = (t ^ 3) ^ 2 by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  have hsmall' : Real.sqrt (700 * t ^ 6) ≤ a * s ^ 5 := by
    rw [hroot]
    have hle : t ^ 3 ≤ t := (pow_le_pow_of_le_one ht.le ht1 (by decide : 1 ≤ 3)).trans_eq
      (pow_one t)
    have hc : c ≤ a / Real.sqrt 700 := (min_le_right ..).trans (min_le_left ..)
    calc
      _ ≤ Real.sqrt 700 * (c * s ^ 20) := mul_le_mul_of_nonneg_left (hle.trans hsmall)
        (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt 700 * (a / Real.sqrt 700 * s ^ 5) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul hc
          (pow_le_pow_of_le_one hs.le hs1 (by decide)) (by positivity) (by positivity))
          (Real.sqrt_nonneg _)
      _ = _ := by field_simp
  obtain ⟨k, hk, h⟩ := hstab X hX s ⟨hs, hs1⟩ _ (by positivity) hsmall' hM h1 h3
  rw [hroot] at h
  have hb : A * (Real.sqrt 700 * t ^ 3) / s ^ 3 ≤ t ^ 2 * s ^ 6 := by
    have hc : c ≤ 1 / (A * Real.sqrt 700) := (min_le_right ..).trans (min_le_right ..)
    have htt : t ≤ 1 / (A * Real.sqrt 700) * s ^ 9 := hsmall.trans
      (mul_le_mul hc (pow_le_pow_of_le_one hs.le hs1 (by decide)) (by positivity) (by positivity))
    rw [div_le_iff₀ (by positivity)]
    calc
      _ = (A * Real.sqrt 700 * t ^ 2) * t := by ring
      _ ≤ (A * Real.sqrt 700 * t ^ 2) * (1 / (A * Real.sqrt 700) * s ^ 9) := by gcongr
      _ = _ := by field_simp
  have hd := h.trans hb
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..1, |X u - midpointProfile k u| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  obtain ⟨h4, hhi, hsb⟩ := mesh hs hs' ht ht1 hk ((le_add_of_nonneg_right hnn).trans hd)
  exact ⟨k, h4, hhi, hsb, hd⟩

private theorem near_cells {k n : ℕ} {x : Fin 4 → ℝ → ℝ} {a : Fin k → Cell n}
    (hx : ∀ i, IsStepProfile (x i)) (ha : Represents a x) {s t : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (hk : 4 ≤ k) (hhi : (k : ℝ) ≤ 2 / s)
    (hsb : |s - 1 / (k : ℝ)| ≤ t ^ 2 * s ^ 6) (htest : Tests x s (t ^ 18))
    (hm : ∀ l i, |(a l).mean i - center l| ≤ 4 * k ^ 2 * (82 * (t ^ 2 * s ^ 6)))
    (ht6 : t ^ 6 ≤ t ^ 2 * s ^ 6) : ∀ l, (a l).Near (center l) (2000 * t) := by
  have hk0 : 0 < k := by omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hb : 1 / (k : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hk1
  have hs6 := pow_le_pow_of_le_one hs.le hs1 (by decide : 1 ≤ 6)
  rw [pow_one] at hs6
  have hsmall := (pow_le_pow_of_le_one ht.le ht1 (by decide : 6 ≤ 18)).trans ht6
  have hm' (l i) : |(a l).mean i - center l| ≤ 1312 * t ^ 2 * s := by
    refine (hm l i).trans ?_
    calc
      _ ≤ 4 * (2 / s) ^ 2 * (82 * (t ^ 2 * s ^ 6)) := by gcongr
      _ = 1312 * t ^ 2 * s ^ 4 := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_of_le_one hs.le hs1 (by decide : 1 ≤ 4)).trans_eq (pow_one _)) (by positivity)
  have hp (i j : Fin 4) (hij : i ≠ j) :
      |(∑ l, lawExp (a l).wt fun p => (a l).v i p * (a l).v j p) / (k : ℝ) -
        midpointMoment 2 (1 / k)| ≤ 2 * t ^ 2 * s := by
    have h := htest.mixed {i,j} (by simp)
    simp only [prod_insert (show i ∉ ({j} : Finset (Fin 4)) by simp [hij]), prod_singleton,
      card_pair hij] at h
    rw [ha.integral hk0 hx (fun z => z i * z j)] at h
    have hsq := abs_pow_sub_pow_le s (1 / (k : ℝ)) 2
    rw [abs_of_pos hs, abs_of_nonneg (show 0 ≤ 1 / (k : ℝ) by positivity), Nat.cast_ofNat] at hsq
    have hsq' := hsq.trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (le_max_of_le_left hs.le) (max_le hs1 hb)))
    rw [midpointMoment_two] at h ⊢
    have h₁ := hsmall.trans (mul_le_mul_of_nonneg_left hs6 (sq_nonneg t))
    have h₂ := hsb.trans (mul_le_mul_of_nonneg_left hs6 (sq_nonneg t))
    exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2,
      (abs_le.mp hsq').1, (abs_le.mp hsq').2, h₁, h₂, abs_nonneg (s - 1 / (k : ℝ))])
  intro l
  refine ⟨center_mem l, by positivity, fun i => (hm' l i).trans ?_, fun i j hij => ?_⟩
  · have h := mul_le_of_le_one_right (by positivity : 0 ≤ 1312 * t ^ 2) hs1
    linarith only [h, pow_le_of_le_one ht.le ht1 (by decide : 2 ≠ 0), ht]
  · have hi := inc_product_le hk0 hm' (hp i j hij) l
    have hbig : (k : ℝ) * (2 * t ^ 2 * s + 2 * (1312 * t ^ 2 * s)) ≤ (2000 * t) ^ 2 := by
      refine (mul_le_mul_of_nonneg_right hhi (by positivity)).trans ?_
      field_simp
      linarith only [sq_nonneg t]
    by_contra! h
    have hlt := mul_lt_mul_of_pos_right h.1 (show 0 < 2000 * t by positivity)
    rw [sq (2000 * t)] at hbig
    exact (hlt.trans (mul_lt_mul_of_pos_left h.2 (lt_trans (by positivity) h.1))).not_ge
      (hi.trans hbig)

/-- A small scalar test determines one word whose uncentred excesses approximate all
screen readings. The tolerance is measured before the binomial change of origin. -/
theorem scalar_extract :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ {x : Fin 4 → ℝ → ℝ} {s t : ℝ},
      (∀ i, IsStepProfile (x i)) → 0 < s → s ≤ 1 / 4 → 0 < t → t ≤ c * s ^ 20 →
      Tests x s (t ^ 18) → ∃ (k : ℕ) (w : Fin k → ℕ), 4 ≤ k ∧ IsColourWord w ∧
        (k : ℝ) ≤ 2 / s ∧ |1 / s - k| ≤ t ∧ |s - 1 / (k : ℝ)| ≤ t ∧
        ∀ j : Fin 4, 1 ≤ j.val → ∀ B : Finset (Fin 4), j ∉ B →
          |weightedInc x j B - (midpointWeightedInc B.card (1 / k) + excess w j B.card)| ≤
            116 * (2000 * t) := by
  obtain ⟨c, hc, hc1, hs'⟩ := envelope_stability
  refine ⟨c, hc, hc1, ?_⟩
  intro x s t hx hs hs4 ht hsmall h
  have hs1 : s ≤ 1 := by linarith only [hs4]
  have ht20 := hsmall.trans (mul_le_of_le_one_left (by positivity) hc1)
  have ht1 := ht20.trans (pow_le_one₀ hs.le hs1)
  have ht6 : t ^ 6 ≤ t ^ 2 * s ^ 6 := by
    rw [show t ^ 6 = t ^ 2 * t ^ 4 by ring]
    exact mul_le_mul_of_nonneg_left (((pow_le_pow_of_le_one ht.le ht1
      (by decide : 1 ≤ 4)).trans_eq (pow_one t)).trans
        (ht20.trans (pow_le_pow_of_le_one hs.le hs1 (by decide)))) (sq_nonneg t)
  have ht18 := pow_le_pow_of_le_one ht.le ht1 (by decide : 6 ≤ 18)
  have ht' : t ^ 2 * s ^ 6 ≤ t :=
    (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hs.le hs1)).trans
    ((pow_le_pow_of_le_one ht.le ht1 (by decide : 1 ≤ 2)).trans_eq (pow_one t))
  obtain ⟨X, N, hN, d, v, V, hX, hd0, hd1, hd, hv, hV, hdom, hend, hjump, hm, h1, h3, -⟩ :=
    exists_common_profile_of_four hx ⟨pow_pos ht 18, pow_le_one₀ ht.le ht1⟩ h.mixed
      (by simpa only [weightedInc_empty] using h.neutral) h.cubic h.contrast
  have hpow : (t ^ 18) ^ (1 / 3 : ℝ) = t ^ 6 := by
    rw [← Real.rpow_natCast_mul ht.le, ← Real.rpow_natCast t 6]
    norm_num
  simp only [hpow] at hjump hm h1 h3
  obtain ⟨k, hk, hhi, hsb, hdist⟩ := hs' hX hs hs4 ht hsmall hm h1 h3
  have hk0 : 0 < k := by omega
  obtain ⟨a, ho, ha⟩ := exists_cells hx hd0 hd1 hd hv hk0
  have hl1 := (le_add_of_nonneg_left (abs_nonneg _)).trans hdist
  have hmeans (l i) : |(a l).mean i - center l| ≤ 4 * k ^ 2 * (82 * (t ^ 2 * s ^ 6)) := by
    have hdom' (r) : gridPrim d (v i) r ≤ gridPrim d V r := by
      rw [← grid_integral_knot hd0 hd.monotone (hv i).2.2,
        ← grid_integral_knot hd0 hd.monotone hV.2.2]
      exact hdom i _ ⟨hd0.symm.le.trans (hd.monotone (Fin.zero_le _)),
        (hd.monotone (Fin.le_last _)).trans hd1.le⟩
    have hgap := (grid_replace_bounds hN hd0 hd1 hd hV (hv i) hdom').1 hV
    rw [Cell.mean, ← ha l (fun z => z i)]
    apply cell_mean_close hX (hx i) hk0 (hdom i)
    · have he := hend i
      rw [← grid_integral_knot hd0 hd.monotone hV.2.2,
        ← grid_integral_knot hd0 hd.monotone (hv i).2.2, hd1] at he
      linarith only [he, ht18, ht6, pow_nonneg ht.le 18]
    · linarith only [hgap, hend i, hjump i, ht18, ht6]
    · linarith only [hl1, ht6, pow_nonneg ht.le 6]
  have hn := near_cells hx ha hs hs1 ht ht1 hk hhi hsb h hmeans ht6
  have hle : t ≤ 2000 * t := by linarith only [ht]
  obtain ⟨w, hw, herr⟩ := word_saturation hx ha ho hk hn ⟨hs.le, hs1⟩
    (hsb.trans (ht'.trans hle)) (h.total.trans (ht18.trans (ht6.trans (ht'.trans hle))))
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..1, |X u - midpointProfile k u| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  exact ⟨k, w, hk, hw, hhi, (le_add_of_nonneg_right hnn).trans (hdist.trans ht'),
    hsb.trans ht', herr⟩


/-- Binomial translation of the moments, with reciprocal mesh `p`. -/
noncomputable def translate (p : ℝ) (R : ℕ → ℝ) (r : ℕ) : ℝ :=
  6 * ∑ d ∈ range (r + 1), (r.choose d : ℝ) * (-1 / 2 : ℝ) ^ (r - d) * (p ^ (3 + d) * R d)

/-- Factor out the reciprocal mesh in the two reading formulas. -/
theorem translate_eq (s : ℝ) (R : ℕ → ℝ) (r : ℕ) :
    translate (1 / s) R r = (6 / s ^ 3) * ∑ d ∈ range (r + 1),
      (r.choose d : ℝ) * (-1 / 2 : ℝ) ^ (r - d) * s ^ (-(d : ℤ)) * R d := by
  rw [translate, mul_sum, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [pow_add, zpow_neg, zpow_natCast, one_div, inv_pow, inv_pow, div_eq_mul_inv]
  ring

/-- Exact integer decoding, independent of properness of the word. -/
theorem translate_excess {k : ℕ} (hk : 0 < k) (w : Fin k → ℕ) (j : Fin 4) (r : ℕ) :
    translate k (excess w j) r = wordMoment w (j.val + 1) r := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  simp only [translate, excess, sum_div, mul_sum, wordMoment, Nat.cast_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : w l = j.val + 1
  · rw [ite_eq_left h, Nat.cast_mul, Nat.cast_pow]
    have he : (l.val : ℝ) = (k : ℝ) * center l + (-1 / 2) := by
      unfold center
      field_simp
      ring
    conv_rhs => rw [he, add_pow, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [signal, ite_eq_left h, capacity, pow_add, mul_pow]
    field_simp
  · simp only [signal, h, ite_false, zero_mul, zero_div, mul_zero, sum_const_zero, Nat.cast_zero]

/-- Uniform perturbation bound for the four translated moments. -/
theorem translate_error {p q L E : ℝ} {R S : ℕ → ℝ} {r : ℕ} (hr : r ≤ 3)
    (hL : 1 ≤ L) (hp : |p| ≤ L) (hq : |q| ≤ L) (hpq : |p - q| ≤ E)
    (hS : ∀ d ≤ r, |S d| ≤ 1) (h : ∀ d ≤ r, |R d - S d| ≤ E) :
    |translate p R r - translate q S r| ≤ 336 * E * L ^ 6 := by
  have he := (abs_nonneg _).trans hpq
  have hL0 := zero_le_one.trans hL
  have hpow (d : ℕ) (hd : d ≤ r) :
      |p ^ (3 + d) * R d - q ^ (3 + d) * S d| ≤ 7 * E * L ^ 6 := by
    have hd6 : 3 + d ≤ 6 := by omega
    have hdiff := abs_pow_sub_pow_le q p (3 + d)
    rw [abs_sub_comm q p] at hdiff
    have ha : |q ^ (3 + d) - p ^ (3 + d)| ≤ E * 6 * L ^ 6 := by
      refine hdiff.trans (mul_le_mul (mul_le_mul hpq (by exact_mod_cast hd6)
        (by positivity) he) ?_ (by positivity) (by positivity))
      exact (pow_le_pow_left₀ (by positivity) (max_le hq hp) _).trans
        (pow_le_pow_right₀ hL (by omega))
    have hb : |p ^ (3 + d)| ≤ L ^ 6 := by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) hp _).trans (pow_le_pow_right₀ hL hd6)
    rw [abs_sub_comm]
    refine (abs_mul_sub_mul_le_add_mul ..).trans ?_
    rw [abs_sub_comm (S d)]
    exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hS d hd)).trans ha)
      (mul_le_mul hb (h d hd) (abs_nonneg _) (by positivity))).trans_eq (by ring)
  rw [translate, translate, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
    ← sum_sub_distrib]
  have hsum : (∑ d ∈ range (r + 1), (r.choose d : ℝ)) ≤ 8 := by
    rw [← Nat.cast_sum, Nat.sum_range_choose]
    exact_mod_cast (show 2 ^ r ≤ 8 from Nat.pow_le_pow_right (by decide) hr)
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by norm_num : (0 : ℝ) ≤ 6)).trans ?_
  calc
    _ ≤ 6 * ∑ d ∈ range (r + 1), (r.choose d : ℝ) * (7 * E * L ^ 6) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun d hd => ?_) (by norm_num)
      rw [← mul_sub, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg _) (by norm_num))) (hpow d (Nat.le_of_lt_succ (mem_range.mp hd)))
        (abs_nonneg _) (Nat.cast_nonneg _)
    _ ≤ 6 * (8 * (7 * E * L ^ 6)) := by rw [← sum_mul]; gcongr
    _ = _ := by ring

/-- A uniform Lipschitz bound for the four midpoint targets on the closed unit interval. -/
theorem weighted_lipschitz : ∃ K : ℝ, 0 ≤ K ∧ ∀ d ≤ 3, ∀ u ∈ Set.Icc (0 : ℝ) 1,
    ∀ v ∈ Set.Icc (0 : ℝ) 1, |midpointWeightedInc d u - midpointWeightedInc d v| ≤ K * |u - v| := by
  have hs (d : Fin 4) : ContDiff ℝ 1 (midpointWeightedInc d.val) := by
    unfold midpointWeightedInc midpointMoment
    fun_prop
  choose C hC using fun d => (hs d).contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_Icc (0 : ℝ) 1) isCompact_Icc
  refine ⟨∑ i, (C i : ℝ), sum_nonneg fun _ _ => by positivity, ?_⟩
  intro d hd u hu v hv
  let i : Fin 4 := ⟨d, by omega⟩
  have h := (hC i).dist_le_mul u hu v hv
  rw [Real.dist_eq, Real.dist_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (single_le_sum (f := fun i => (C i : ℝ))
    (fun _ _ => by positivity) (mem_univ i)) (abs_nonneg _))

/-- The excess of a word is bounded by one, in every degree. -/
theorem excess_bound {k : ℕ} (hk : 4 ≤ k) (w : Fin k → ℕ) (j : Fin 4) (d : ℕ) :
    |excess w j d| ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk0 := zero_lt_one.trans_le hk1
  have hc (l : Fin k) : |signal w j l| ≤ 1 := by
    unfold signal capacity wordWeight
    split
    · rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      split <;> push_cast <;> linarith only [hk1]
    · rw [abs_zero]; exact zero_le_one
  rw [excess, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ)), div_le_iff₀ (by positivity), one_mul]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ 1 fun l _ => ?_).trans ?_)
  · rw [abs_mul, abs_of_nonneg (pow_nonneg (center_mem l).1 _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (center_mem l).1
      (center_mem l).2)).trans (hc l)
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sq]
    exact le_mul_of_one_le_right hk0.le hk1

end Percolation.BondChain.ColourWord
