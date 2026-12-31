/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.ColourWord.MomentExtract
public import Percolation.Undecidability.Chain.ColourWord.WitnessSpec

/-!
# Colour words on the eight-terminal face

See `GUIDE.md` §10. Small residuals force the nine readings near those of one colour
word. Conversely, every proper word of length at least four has finite network witnesses
with arbitrarily prescribed limiting auxiliary readings.
-/

@[expose] public section

namespace Percolation.BondChain

open WordCode Finset ColourWord
open scoped Percolation.Partitions

variable {μ : Setoid (Fin 8) → ℝ} {s : ℝ}

/-- The six families of conditions in the colour test, with arbitrary error predicate. -/
theorem forall_mem_colourWordResiduals_iff (P : ℝ → Prop) :
    (∀ e ∈ colourWordResiduals μ s, P e) ↔
    (∀ e ∈ baseResidualList μ, P e) ∧
    (∀ B : Finset (Fin 4), B.Nonempty → P (leftRow μ B - midpointMoment B.card s)) ∧
    (∀ i j l : Fin 4, i < j → j < l → P (middleRow μ {i, j, l} - targetD 3 s)) ∧
    (∀ j i l : Fin 4, j ≠ i → j ≠ l → i < l → P (contrastRow μ j i l)) ∧
    P (screenRow μ 0 ∅ ∅ - targetD 1 s) ∧
    P (screenRow μ 1 ∅ ∅ + screenRow μ 2 ∅ ∅ + screenRow μ 3 ∅ ∅ -
      (3 * targetD 1 s + s ^ 2 / 2 - s ^ 3 / 3)) := by
  simp only [colourWordResiduals, midpointResiduals, List.forall_mem_append,
    List.forall_mem_map, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, mem_toList, mem_filter, mem_univ, true_and, Prod.forall,
    and_imp, and_assoc]
  simp

private theorem all_coordinates {k : ℕ} {w : Fin k → ℕ} (P : ℝ → Prop)
    (h0 : P (1 / s - k))
    (hm : ∀ j : Fin 4, 1 ≤ j.val → ∀ r ≤ 3,
      P (netColourMoment μ s j r - (wordMoment w (j.val + 1) r : ℝ))) (i : Fin 9) :
    P (netWordReadings μ s i - wordReadings w i) := by
  fin_cases i
  · exact h0
  · exact hm 1 (by decide) 0 (by decide)
  · exact hm 1 (by decide) 1 (by decide)
  · exact hm 1 (by decide) 2 (by decide)
  · exact hm 1 (by decide) 3 (by decide)
  · exact hm 2 (by decide) 0 (by decide)
  · exact hm 2 (by decide) 1 (by decide)
  · exact hm 2 (by decide) 2 (by decide)
  · exact hm 2 (by decide) 3 (by decide)

private theorem sum_three {a b c x y z e : ℝ}
    (h₁ : |a - x| ≤ e) (h₂ : |b - y| ≤ e) (h₃ : |c - z| ≤ e) :
    |a + b + c - (x + y + z)| ≤ 3 * e := by
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp h₁).1, (abs_le.mp h₁).2,
    (abs_le.mp h₂).1, (abs_le.mp h₂).2, (abs_le.mp h₃).1, (abs_le.mp h₃).2])

private theorem scalar_tests {x : Fin 4 → ℝ → ℝ} {δ e ε : ℝ} (hδ : 0 ≤ δ)
    (he : 3 * δ + e ≤ ε) (h : ∀ z ∈ colourWordResiduals μ s, |z| ≤ e)
    (hH : ∀ B : Finset (Fin 4), B.Nonempty →
      |leftRow μ B - ∫ t in (0 : ℝ)..1, ∏ i ∈ B, x i t| ≤ δ)
    (hM : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      |middleRow μ {i, j, l} - orderedInc3 (x i) (x j) (x l)| ≤ δ)
    (hK : ∀ j i l, j ≠ i → j ≠ l → i ≠ l →
      |contrastRow μ j i l - primitiveContrast (x j) (fun t => x i t - x l t)| ≤ δ)
    (hR : ∀ j B, j ∉ B → |screenRow μ j B ∅ - weightedInc x j B| ≤ δ) : Tests x s ε := by
  obtain ⟨-, hm, hc, ht, h₀, hsum⟩ := (forall_mem_colourWordResiduals_iff (fun z => |z| ≤ e)).mp h
  have combine {a b c : ℝ} (h₁ : |a - b| ≤ δ) (h₂ : |a - c| ≤ e) : |b - c| ≤ ε := by
    rw [abs_sub_comm] at h₁
    exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans (by linarith only [hδ, he]))
  refine ⟨fun B hB => combine (hH B hB) (hm B hB), ?_, ?_, ?_, ?_⟩
  · intro i j l hij hil hjl
    obtain ⟨u, v, z, huv, hvz, hset⟩ := exists_sorted_triple hij hil hjl
    have h' := hc u v z huv hvz
    rw [← hset] at h'
    linarith only [(abs_le.mp (combine (hM i j l hij hil hjl) h')).2]
  · intro i j l hij hil hjl
    have hb : |contrastRow μ j i l| ≤ e := by
      rcases lt_or_gt_of_ne hil with hlt | hlt
      · exact ht j i l hij.symm hjl hlt
      · rw [show contrastRow μ j i l = contrastRow μ j l i by unfold contrastRow; ring]
        exact ht j l i hjl hij.symm hlt
    linarith only [(abs_le.mp hb).2, (abs_le.mp (hK j i l hij.symm hjl hil)).1, he, hδ]
  · linarith only [(abs_le.mp (combine (hR 0 ∅ (notMem_empty _)) h₀)).2]
  · have h' := sum_three (hR 1 ∅ (notMem_empty _)) (hR 2 ∅ (notMem_empty _))
      (hR 3 ∅ (notMem_empty _))
    rw [abs_sub_comm] at h'
    exact (abs_sub_le _ _ _).trans ((add_le_add h' hsum).trans he)

private theorem net_translate (μ : Setoid (Fin 8) → ℝ) (s : ℝ) (j : Fin 4) (r : ℕ) :
    netColourMoment μ s j r = translate (1 / s)
      (fun d => screenRow μ j (avoidSubset j d) ∅ - midpointWeightedInc d s) r :=
  (translate_eq ..).symm

private theorem reading_bound {k : ℕ} {w : Fin k → ℕ} (hk : 4 ≤ k)
    {L E : ℝ} (hL : 1 ≤ L) (hs : |1 / s| ≤ L) (hkL : (k : ℝ) ≤ L)
    (hd : |1 / s - k| ≤ E)
    (hr : ∀ j : Fin 4, 1 ≤ j.val → ∀ d ≤ 3,
      |screenRow μ j (avoidSubset j d) ∅ - midpointWeightedInc d s - excess w j d| ≤ E)
    (idx : Fin 9) : |netWordReadings μ s idx - wordReadings w idx| ≤ 336 * E * L ^ 6 := by
  have hE := (abs_nonneg _).trans hd
  refine all_coordinates (fun z => |z| ≤ 336 * E * L ^ 6) (hd.trans ?_) ?_ idx
  · exact (show E ≤ 336 * E by linarith only [hE]).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))
  · intro j hj r h
    rw [net_translate, ← translate_excess (by omega : 0 < k)]
    exact translate_error h hL hs ((abs_of_nonneg (Nat.cast_nonneg _)).le.trans hkL) hd
      (fun d _ => excess_bound hk w j d) (fun d hd => hr j hj d (hd.trans h))

private theorem rpow_control {y c A : ℝ} (hy : 0 < y) (hc : c ≤ 1)
    (hyc : y ^ (1 / 36 : ℝ) ≤ c) (hA : 1 ≤ A) :
    y ≤ c ∧ Real.sqrt y ≤ y ^ (1 / 36 : ℝ) ∧ y ^ 2 ≤ Real.sqrt y ∧
      A * Real.sqrt y ≤ (A * y ^ (1 / 36 : ℝ)) ^ 18 ∧
      y ^ (1 / 36 : ℝ) ≤ y ^ (1 / 72 : ℝ) := by
  have hy1 : y ≤ 1 := (Real.rpow_le_rpow_iff hy.le zero_le_one
    (by norm_num : (0 : ℝ) < 1 / 36)).mp (by rw [Real.one_rpow]; exact hyc.trans hc)
  rw [Real.sqrt_eq_rpow]
  refine ⟨?_, Real.rpow_le_rpow_of_exponent_ge hy hy1 (by norm_num), ?_, ?_,
    Real.rpow_le_rpow_of_exponent_ge hy hy1 (by norm_num)⟩
  · refine le_trans ?_ hyc
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hy hy1
      (by norm_num : (1 / 36 : ℝ) ≤ 1)
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hy hy1 (by norm_num)
  · rw [mul_pow, ← Real.rpow_mul_natCast hy.le, show (1 / 36 : ℝ) * (18 : ℕ) = 1 / 2 by norm_num]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hA (by decide)) (by positivity)

/-- A network passing the three-colour test determines a word. Its reciprocal mesh and
all nine readings have uniform power-law errors. -/
theorem colourWord_network_extract :
    ∃ (c' C' : ℝ), 0 < c' ∧ 0 < C' ∧
      ∀ {μ : Setoid (Fin 8) → ℝ} {s y : ℝ},
        μ ∈ bondLaws (Fin 8) → 0 < massO μ → 0 < massA μ → massZ μ = 0 →
        0 < s → s ≤ 1 / 4 → 0 < y → y ^ (1 / 36 : ℝ) ≤ c' * s ^ 20 →
        (∀ e ∈ colourWordResiduals μ s, |e| ≤ y ^ 2) →
        ∃ (k : ℕ) (w : Fin k → ℕ), 2 ≤ k ∧ IsColourWord w ∧
          |1 / s - (k : ℝ)| ≤ C' * y ^ (1 / 36 : ℝ) * s ^ (-3 : ℤ) ∧
          ∀ idx : Fin 9,
            |netWordReadings μ s idx - wordReadings w idx| ≤
              C' * y ^ (1 / 72 : ℝ) * s ^ (-9 : ℤ) := by
  obtain ⟨y₀, C, hy₀, hC, extract⟩ := extract_weighted_increments
  obtain ⟨c, hc, -, decode⟩ := scalar_extract
  obtain ⟨K, hK, lip⟩ := weighted_lipschitz
  let A := 3 * C + 1
  let D := (1 + 116 * 2000 + K) * A
  have hA : 1 ≤ A := by unfold A; linarith only [hC]
  have hA0 := zero_lt_one.trans_le hA
  have hD : A ≤ D := le_mul_of_one_le_left hA0.le (by linarith only [hK])
  have hD0 := hA0.trans_le hD
  let c' := min 1 (min y₀ (c / A))
  let C' := 336 * D * 2 ^ 6
  have hC' : A ≤ C' := hD.trans (by unfold C'; linarith only [hD0])
  refine ⟨c', C', by positivity, hA0.trans_le hC', ?_⟩
  intro μ s y hμ hO hAμ hZ hs hs4 hy hsmall hres
  have hs1 : s ≤ 1 := by linarith only [hs4]
  have hc' : 0 < c' := by positivity
  have hyc := hsmall.trans (mul_le_of_le_one_right hc'.le (pow_le_one₀ hs.le hs1))
  obtain ⟨hyy, hsqrt, hsq, hpow, hroot⟩ := rpow_control hy (min_le_left ..) hyc hA
  have hy' : y ≤ y₀ := hyy.trans ((min_le_right ..).trans (min_le_left ..))
  have hbase := ((forall_mem_colourWordResiduals_iff (fun z => |z| ≤ y ^ 2)).mp hres).1
  obtain ⟨x, hx, hH, -, hM, hKx, hR⟩ := extract hμ hO hAμ hZ hy hy' hbase
  let t := A * y ^ (1 / 36 : ℝ)
  have ht : 0 < t := by positivity
  have ht' : t ≤ c * s ^ 20 := by
    have hcc : c' ≤ c / A := (min_le_right ..).trans (min_le_right ..)
    calc
      t ≤ A * (c / A * s ^ 20) := mul_le_mul_of_nonneg_left
        (hsmall.trans (mul_le_mul_of_nonneg_right hcc (by positivity))) hA0.le
      _ = _ := by field_simp
  have htest : Tests x s (t ^ 18) := by
    refine scalar_tests (by positivity) (le_trans ?_ hpow) hres hH hM hKx hR
    unfold A
    linarith only [hsq]
  obtain ⟨k, w, hk, hw, hhi, hdist, hsb, hraw⟩ := decode hx hs hs4 ht ht' htest
  refine ⟨k, w, by omega, hw, ?_, ?_⟩
  · have hle : (1 : ℝ) ≤ s ^ (-3 : ℤ) := by
      rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, ← one_div]
      exact (one_le_div (by positivity)).mpr (pow_le_one₀ hs.le hs1)
    exact hdist.trans ((mul_le_mul_of_nonneg_right hC' (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hle))
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hb : 1 / (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).mpr hk1⟩
  have he : t ≤ D * y ^ (1 / 36 : ℝ) := mul_le_mul_of_nonneg_right hD (by positivity)
  have hnoise : C * Real.sqrt y ≤ t := mul_le_mul (by unfold A; linarith only [hC])
    hsqrt (Real.sqrt_nonneg _) hA0.le
  have hread (j : Fin 4) (hj : 1 ≤ j.val) (d : ℕ) (hd : d ≤ 3) :
      |screenRow μ j (avoidSubset j d) ∅ - midpointWeightedInc d s - excess w j d| ≤
        D * y ^ (1 / 36 : ℝ) := by
    have h₁ := (hR j _ (not_mem_avoidSubset j d)).trans hnoise
    have h₂ := hraw j hj _ (not_mem_avoidSubset j d)
    rw [card_avoidSubset j hd] at h₂
    have h₃ := (lip d hd s ⟨hs.le, hs1⟩ _ hb).trans (mul_le_mul_of_nonneg_left hsb hK)
    rw [show D * y ^ (1 / 36 : ℝ) = (1 + 116 * 2000 + K) * t by unfold D t; ring]
    exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp h₁).1, (abs_le.mp h₁).2,
      (abs_le.mp h₂).1, (abs_le.mp h₂).2, (abs_le.mp h₃).1, (abs_le.mp h₃).2])
  intro idx
  have hL : 1 ≤ 2 / s := (one_le_div hs).mpr (by linarith only [hs1])
  have hLs : |1 / s| ≤ 2 / s := by rw [abs_of_pos (by positivity)]; gcongr; norm_num
  refine (reading_bound hk hL hLs hhi (hdist.trans he) hread idx).trans ?_
  rw [zpow_neg, show (9 : ℤ) = ((9 : ℕ) : ℤ) from rfl, zpow_natCast, ← one_div, div_pow]
  calc
    _ = C' * y ^ (1 / 36 : ℝ) / s ^ 6 := by unfold C'; ring
    _ ≤ C' * y ^ (1 / 72 : ℝ) / s ^ 9 := by
      refine div_le_div₀ (by positivity) ?_ (by positivity)
        (pow_le_pow_of_le_one hs.le hs1 (by decide))
      exact mul_le_mul_of_nonneg_left hroot (hA0.trans_le hC').le
    _ = _ := by ring


/-- Conversely each proper word of length at least four admits finite witnesses on the
zero face. The eight auxiliary coordinates and the screen ratio can be chosen independently. -/
theorem colourWord_network_witness {k : ℕ} (hk : 4 ≤ k) {w : Fin k → ℕ} (hw : IsProperWord w)
    (uStar : Fin 8 → ℝ) (hu : ∀ idx, uStar idx ∈ Set.Icc (0 : ℝ) 1)
    (vStar : ℝ) (hv : vStar ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ∈ bondLaws (Fin 8),
      0 < massO μ ∧ 0 < massA μ ∧ massZ μ = 0 ∧
      (∀ e ∈ colourWordResiduals μ (1 / (k : ℝ)), |e| < ε) ∧
      (∀ idx : Fin 9, |netWordReadings μ (1 / (k : ℝ)) idx - wordReadings w idx| < ε) ∧
      (∀ idx : Fin 8, |auxU μ idx - uStar idx| < ε) ∧
      |auxV μ - vStar| < ε := by
  have hk0 : 0 < k := by omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  let δ := ε / (4 + 336 * (k : ℝ) ^ 6)
  have hd : 0 < δ := by positivity
  have he : δ * (4 + 336 * (k : ℝ) ^ 6) = ε := div_mul_cancel₀ _ (by positivity)
  have hsmall : 3 * δ < ε := by linarith only [he, hd, mul_nonneg hd.le (pow_nonneg
    (Nat.cast_nonneg (α := ℝ) k) 6)]
  have hdε : δ < ε := by linarith only [hsmall, hd]
  obtain ⟨hx, hmean, hm, hc, hcon, hzero, htot, -⟩ := colourWordGrid_spec hk hw
  obtain ⟨μ, hμ, hO, hA, hZ, hbase, hH, -, hM, hK, hR, hU, hV⟩ :=
    exists_stepProfile_witness (by omega : 0 < 6 * k) (colourWordGrid w)
      (colourWordGrid_mem_Icc w) (colourWordGrid_monotone hw) hmean uStar hu vStar hv hd
  refine ⟨μ, hμ, hO, hA, hZ, ?_, ?_, fun i => (hU i).trans hdε, hV.trans hdε⟩
  · apply (forall_mem_colourWordResiduals_iff (fun z => |z| < ε)).mpr
    refine ⟨fun z hz => (hbase z hz).trans hdε, ?_, ?_, ?_, ?_, ?_⟩
    · intro B hB
      rw [← hm B]
      exact (hH B hB).trans hdε
    · intro i j l hij hjl
      rw [← hc i j l hij.ne (hij.trans hjl).ne hjl.ne]
      exact (hM i j l hij.ne (hij.trans hjl).ne hjl.ne).trans hdε
    · intro j i l hji hjl hil
      have h := (hK j i l hji hjl hil.ne).trans hdε
      change |contrastRow μ j i l - primitiveContrast (wordProfiles w j)
        (fun t => wordProfiles w i t - wordProfiles w l t)| < ε at h
      rwa [hcon j i l hji hjl, sub_zero] at h
    · rw [← hzero]
      exact (hR 0 ∅ (notMem_empty _)).trans hdε
    · rw [← htot]
      exact (sum_three (hR 1 ∅ (notMem_empty _)).le (hR 2 ∅ (notMem_empty _)).le
        (hR 3 ∅ (notMem_empty _)).le).trans_lt hsmall
  · have hread (j : Fin 4) (_ : 1 ≤ j.val) (d : ℕ) (hd3 : d ≤ 3) :
        |screenRow μ j (avoidSubset j d) ∅ - midpointWeightedInc d (1 / k) -
          excess w j d| ≤ δ := by
      have h := weighted_word hk hw hx j (not_mem_avoidSubset j d)
      rw [card_avoidSubset j hd3] at h
      rw [sub_sub, ← h]
      exact (hR j _ (not_mem_avoidSubset j d)).le
    have hdist : |1 / (1 / (k : ℝ)) - k| ≤ δ := by
      rw [one_div_one_div, sub_self, abs_zero]; exact hd.le
    have hL : |1 / (1 / (k : ℝ))| ≤ k := by rw [one_div_one_div, abs_of_nonneg (by positivity)]
    intro idx
    exact (reading_bound hk hk1 hL le_rfl hdist hread idx).trans_lt
      (by linarith only [he, hd])

end Percolation.BondChain
