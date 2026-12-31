/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Hub.HiddenEdge
public import Percolation.Undecidability.Hub.Register
public import Percolation.Undecidability.Hub.Touch

/-!
# One hidden edge deceives the register

The register of four terminals recognizes whole numbers in the laws of hub networks
(`exists_register_closure_hubLaws`). For all bond networks this is false: one edge between two
hidden vertices is enough to deceive it (`not_exists_register_bondLaws`).

The deceiving network imitates `13 / 2` equal stars. Let `s = 2 / 13`.

* Stars with slopes that depend only on the number of their arms have the moments
  `m_B = s ^ (|B| - 1)` of `1 / s` equal stars (`exists_slopes_two_thirteenths`): one star with four
  arms, four stars with three arms, and six stars with two arms in the place of the direct edges.
  By `registerCoeff_eq_of_slopeMoment_eq` the coefficient of `t ^ 5` in the covariance is too small
  by `2 Δ`.
* An edge of probability `q t` between two of the centres does not change the block probabilities to
  leading order, but it adds `q A B` to this coefficient, where `A` and `B` are the growths of the
  moments of the pairs `01` and `23` when the two centres are united
  (`exists_hiddenEdge_register`). For the right `q` the coefficient is that of `1 / s` equal stars.
-/

@[expose] public section

open Asymptotics BernoulliCube Filter Finset Topology
open scoped Percolation.Partitions

namespace Percolation

variable {H : Type*} [Fintype H] [DecidableEq H]

/-! ### Mixtures of two laws -/

section Mixture

variable {T : Type*} [Finite T] {μ μ₀ μ₁ : Setoid T → ℝ} {r : ℝ}

/-- Probabilities under a mixture. -/
private theorem lawProb_mixture (h : ∀ π, μ π = (1 - r) * μ₀ π + r * μ₁ π) (A : Set (Setoid T)) :
    lawProb μ A = (1 - r) * lawProb μ₀ A + r * lawProb μ₁ A := by
  rw [lawProb_def, lawProb_def, lawProb_def, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun π _ => ?_
  by_cases hπ : π ∈ A <;> simp [hπ, h π]

/-- The covariance of two connections under a mixture has an extra term: the product of the two
changes of the connection probabilities. -/
private theorem pairCov_mixture (h : ∀ π, μ π = (1 - r) * μ₀ π + r * μ₁ π) (a b c d : T) :
    pairCov μ a b c d = (1 - r) * pairCov μ₀ a b c d + r * pairCov μ₁ a b c d +
      r * (1 - r) * ((connProb μ₁ a b - connProb μ₀ a b) *
        (connProb μ₁ c d - connProb μ₀ c d)) := by
  simp only [pairCov_def, connProb_def, lawProb_mixture h]
  ring

end Mixture

/-! ### The united centres -/

/-- The slopes when the centres `u` and `v` are united, at the scale `t`. -/
private def mergeSlopes (u v : H) (a : H → Fin 4 → ℝ) (t : ℝ) (h : H) (i : Fin 4) : ℝ :=
  if h = u then a u i + a v i - t * a u i * a v i else if h = v then 0 else a h i

omit [Fintype H] in
/-- The arms of the united centres have the slopes `mergeSlopes`. -/
private theorem mergeArms_mul (u v : H) (a : H → Fin 4 → ℝ) (t : ℝ) :
    mergeArms u v (fun h i => t * a h i) = fun h i => t * mergeSlopes u v a t h i := by
  funext h i
  simp only [mergeArms, mergeSlopes]
  split_ifs <;> ring

omit [DecidableEq H] in
/-- Larger slopes have a larger weight `Γ`. -/
private theorem slopeGamma_mono {a b : H → Fin 4 → ℝ} (ha : ∀ h i, 0 ≤ a h i)
    (hab : ∀ h i, a h i ≤ b h i) : slopeGamma a ≤ slopeGamma b :=
  sum_le_sum fun h _ => sum_le_sum fun X _ => mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun i _ => ha h i) fun i _ => hab h i) (by positivity)

omit [DecidableEq H] in
/-- Larger slopes have larger moments. -/
private theorem slopeMoment_mono {a b : H → Fin 4 → ℝ} (ha : ∀ h i, 0 ≤ a h i)
    (hab : ∀ h i, a h i ≤ b h i) (B : Finset (Fin 4)) : slopeMoment a B ≤ slopeMoment b B :=
  sum_le_sum fun h _ => prod_le_prod₀ (fun i _ => ha h i) fun i _ => hab h i

omit [DecidableEq H] in
/-- A bound for the coefficient of the covariance that increases with the slopes. -/
private theorem abs_registerCoeff_le {a b : H → Fin 4 → ℝ} (ha : ∀ h i, 0 ≤ a h i)
    (hab : ∀ h i, a h i ≤ b h i) : |registerCoeff a| ≤
      ∑ zw ∈ registerPairs, slopeMoment b (univ.erase zw.2) * slopeMoment b {zw.1, zw.2} +
        2 * ∑ z, slopeL b z := by
  have hm (B : Finset (Fin 4)) : 0 ≤ slopeMoment a B :=
    sum_nonneg fun h _ => prod_nonneg fun i _ => ha h i
  have hL (z : Fin 4) : 0 ≤ slopeL a z ∧ slopeL a z ≤ slopeL b z :=
    ⟨sum_nonneg fun h _ => mul_nonneg (ha h z) (prod_nonneg fun i _ => ha h i),
      sum_le_sum fun h _ => mul_le_mul (hab h z) (prod_le_prod₀ (fun i _ => ha h i)
        fun i _ => hab h i) (prod_nonneg fun i _ => ha h i) ((ha h z).trans (hab h z))⟩
  have h₁ : 0 ≤ ∑ zw ∈ registerPairs, slopeMoment a (univ.erase zw.2) *
      slopeMoment a {zw.1, zw.2} := sum_nonneg fun zw _ => mul_nonneg (hm _) (hm _)
  have h₂ : 0 ≤ 2 * ∑ z, slopeL a z := mul_nonneg zero_le_two (sum_nonneg fun z _ => (hL z).1)
  rw [registerCoeff]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg h₁]
    exact sum_le_sum fun zw _ => mul_le_mul (slopeMoment_mono ha hab _) (slopeMoment_mono ha hab _)
      (hm _) ((hm _).trans (slopeMoment_mono ha hab _))
  · rw [abs_of_nonneg h₂]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => (hL z).2) zero_le_two

/-- The moment of a pair after the centres are united. -/
private theorem slopeMoment_mergeSlopes_pair {u v : H} (huv : u ≠ v) (a : H → Fin 4 → ℝ) (t : ℝ)
    {i j : Fin 4} (hij : i ≠ j) : slopeMoment (mergeSlopes u v a t) {i, j} =
      slopeMoment a {i, j} + (a u i * a v j + a v i * a u j) -
        t * (a u i * a v i * (a u j + a v j) + a u j * a v j * (a u i + a v i) -
          t * (a u i * a v i * a u j * a v j)) := by
  have hsplit (b : H → Fin 4 → ℝ) : slopeMoment b {i, j} =
      b u i * b u j + (b v i * b v j + ∑ h ∈ (univ.erase u).erase v, b h i * b h j) := by
    rw [slopeMoment, sum_congr rfl fun h _ => prod_pair hij, ← add_sum_erase _ _ (mem_univ u),
      ← add_sum_erase _ _ (mem_erase.2 ⟨huv.symm, mem_univ v⟩)]
  have hrest : ∑ h ∈ (univ.erase u).erase v, mergeSlopes u v a t h i * mergeSlopes u v a t h j =
      ∑ h ∈ (univ.erase u).erase v, a h i * a h j := sum_congr rfl fun h hh => by
    simp only [mem_erase, mem_univ, and_true] at hh
    simp [mergeSlopes, hh.1, hh.2]
  rw [hsplit, hsplit a, hrest]
  simp only [mergeSlopes, ite_true, huv.symm, ite_false]
  ring

/-! ### The deception -/

/-- **The profit from one hidden edge.** Let the slopes `a` have the moments `m_B = s ^ (|B| - 1)`,
and let `A` and `B` be the growths of the moments of the pairs `01` and `23` when the centres
`u ≠ v` are united, `A B > 0`. Then for some constants `q ≥ 0` and `K` and all small `t > 0` the law
of the independent stars with the arm probabilities `t a` and one more edge of probability `q t`
between `u` and `v` satisfies the conditions of the register at `s` with the relative error
`K t`. -/
theorem exists_hiddenEdge_register {a : H → Fin 4 → ℝ} (ha : ∀ h i, 0 ≤ a h i) {s : ℝ}
    (hM : ∀ B : Finset (Fin 4), 2 ≤ #B → slopeMoment a B = s ^ (#B - 1)) {u v : H} (huv : u ≠ v)
    (hAB : 0 < (a u 0 * a v 1 + a v 0 * a u 1) * (a u 2 * a v 3 + a v 2 * a u 3)) :
    ∃ q K t₁ : ℝ, 0 ≤ q ∧ 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t < t₁ →
      hiddenEdgeLaw u v (fun h i => t * a h i) (q * t) ∈ bondLaws (Fin 4) ∧
      (∀ B : Finset (Fin 4), 2 ≤ #B →
        |blockProb (hiddenEdgeLaw u v (fun h i => t * a h i) (q * t)) B -
          t ^ #B * s ^ (#B - 1)| ≤ K * t ^ (#B + 1)) ∧
      |pairCov (hiddenEdgeLaw u v (fun h i => t * a h i) (q * t)) 0 1 2 3 -
        8 * t ^ 5 * s ^ 3 * (1 - s)| ≤ K * t ^ 6 := by
  set A := a u 0 * a v 1 + a v 0 * a u 1
  set B' := a u 2 * a v 3 + a v 2 * a u 3
  set q := 2 * slopeVariance a s / (A * B')
  have hq : 0 ≤ q := div_nonneg (mul_nonneg zero_le_two (slopeVariance_nonneg ha s)) hAB.le
  have hqAB : q * (A * B') = 2 * slopeVariance a s := div_mul_cancel₀ _ hAB.ne'
  -- the two laws of independent stars, and small scales
  let μ₀ : ℝ → Setoid (Fin 4) → ℝ := fun t => starFamilyLaw fun h i => t * a h i
  let μ₁ : ℝ → Setoid (Fin 4) → ℝ := fun t => starFamilyLaw fun h i => t * mergeSlopes u v a t h i
  set M := 1 + q + ∑ h, ∑ i, a h i
  have hM0 : 0 < M := by
    have : 0 ≤ ∑ h, ∑ i, a h i := sum_nonneg fun h _ => sum_nonneg fun i _ => ha h i
    linarith
  have haM (h : H) (i : Fin 4) : a h i ≤ M := by
    have h₁ : a h i ≤ ∑ i, a h i := single_le_sum (fun i _ => ha h i) (mem_univ i)
    have h₂ : ∑ i, a h i ≤ ∑ h, ∑ i, a h i :=
      single_le_sum (f := fun h => ∑ i, a h i) (fun h _ => sum_nonneg fun i _ => ha h i)
        (mem_univ h)
    linarith
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 ∧ t * M ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (inv_pos.2 hM0))] with t ht
    refine ⟨ht.1, ht.2.le.trans (min_le_left _ _), ?_⟩
    rw [← le_div_iff₀ hM0, one_div]
    exact ht.2.le.trans (min_le_right _ _)
  have hmerge0 {t : ℝ} (ht : 0 < t) (htM : t * M ≤ 1) (h : H) (i : Fin 4) :
      0 ≤ mergeSlopes u v a t h i ∧ mergeSlopes u v a t h i ≤ mergeSlopes u v a 0 h i := by
    simp only [mergeSlopes]
    split_ifs
    · have h₁ : t * a u i ≤ 1 := (mul_le_mul_of_nonneg_left (haM u i) ht.le).trans htM
      have h₂ : 0 ≤ t * a u i * a v i := mul_nonneg (mul_nonneg ht.le (ha u i)) (ha v i)
      have h₃ : t * a u i * a v i ≤ a v i := mul_le_of_le_one_left (ha v i) h₁
      constructor <;> linarith [ha u i]
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨ha h i, le_rfl⟩
  -- the expansions of the two laws, as `t → 0`
  let l := 𝓝[>] (0 : ℝ)
  have hbig {f g : ℝ → ℝ} {C : ℝ}
      (h : ∀ t, 0 < t → t ≤ 1 → t * M ≤ 1 → |f t| ≤ C * g t) (hg : ∀ t, 0 < t → 0 ≤ g t) :
      f =O[l] g := IsBigO.of_bound C <| hsmall.mono fun t ⟨h₀, h₁, h₂⟩ => by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (hg t h₀)]
    exact h t h₀ h₁ h₂
  have hpow {m n : ℕ} (hmn : m ≤ n) : (fun t : ℝ => t ^ n) =O[l] fun t => t ^ m :=
    hbig (C := 1) (fun t h₀ h₁ _ => by
      rw [abs_of_pos (pow_pos h₀ n), one_mul]
      exact pow_le_pow_of_le_one h₀.le h₁ hmn) fun t h₀ => (pow_pos h₀ m).le
  have hP₀ (B : Finset (Fin 4)) (hB : 2 ≤ #B) :
      (fun t => blockProb (μ₀ t) B - t ^ #B * s ^ (#B - 1)) =O[l] fun t => t ^ (#B + 1) :=
    hbig (C := Real.exp (slopeGamma a)) (fun t h₀ h₁ _ => by
      rw [← hM B hB]
      exact (abs_blockProb_starFamilyLaw_sub_le a ha h₀.le h₁ hB).trans_eq (mul_comm _ _))
      fun t h₀ => by positivity
  have hP₁ (B : Finset (Fin 4)) (hB : 2 ≤ #B) :
      (fun t => blockProb (μ₁ t) B - t ^ #B * slopeMoment (mergeSlopes u v a t) B) =O[l]
        fun t => t ^ (#B + 1) :=
    hbig (C := Real.exp (slopeGamma (mergeSlopes u v a 0))) (fun t h₀ h₁ h₂ => by
      refine (abs_blockProb_starFamilyLaw_sub_le _ (fun h i => (hmerge0 h₀ h₂ h i).1) h₀.le h₁
        hB).trans ?_
      rw [mul_comm]
      gcongr
      exact slopeGamma_mono (fun h i => (hmerge0 h₀ h₂ h i).1) fun h i => (hmerge0 h₀ h₂ h i).2)
      fun t h₀ => by positivity
  have hm₁ (B : Finset (Fin 4)) : (fun t => t ^ #B * slopeMoment (mergeSlopes u v a t) B) =O[l]
      fun t => t ^ #B :=
    hbig (C := slopeMoment (mergeSlopes u v a 0) B) (fun t h₀ h₁ h₂ => by
      have h₃ : 0 ≤ slopeMoment (mergeSlopes u v a t) B :=
        sum_nonneg fun h _ => prod_nonneg fun i _ => (hmerge0 h₀ h₂ h i).1
      rw [abs_of_nonneg (by positivity), mul_comm]
      gcongr
      exact slopeMoment_mono (fun h i => (hmerge0 h₀ h₂ h i).1) (fun h i => (hmerge0 h₀ h₂ h i).2)
        B) fun t h₀ => by positivity
  have hconst (c : ℝ) (k : ℕ) : (fun t : ℝ => c * t ^ k) =O[l] fun t => t ^ k :=
    (isBigO_refl _ l).const_mul_left c
  have hP₀' (B : Finset (Fin 4)) (hB : 2 ≤ #B) :
      (fun t => blockProb (μ₀ t) B) =O[l] fun t => t ^ #B :=
    (((hP₀ B hB).trans (hpow (Nat.le_succ _))).add (hconst (s ^ (#B - 1)) #B)).congr_left
      fun t => by ring
  have hP₁' (B : Finset (Fin 4)) (hB : 2 ≤ #B) :
      (fun t => blockProb (μ₁ t) B) =O[l] fun t => t ^ #B :=
    (((hP₁ B hB).trans (hpow (Nat.le_succ _))).add (hm₁ B)).congr_left fun t => by ring
  -- the law with the hidden edge as a mixture
  let μ : ℝ → Setoid (Fin 4) → ℝ := fun t => hiddenEdgeLaw u v (fun h i => t * a h i) (q * t)
  have hmix (t : ℝ) (π : Setoid (Fin 4)) :
      μ t π = (1 - q * t) * μ₀ t π + q * t * μ₁ t π := by
    simp only [μ, μ₀, μ₁, hiddenEdgeLaw_eq huv, mergeArms_mul]
  -- the block probabilities
  have hblock (B : Finset (Fin 4)) (hB : 2 ≤ #B) :
      (fun t => blockProb (μ t) B - t ^ #B * s ^ (#B - 1)) =O[l] fun t => t ^ (#B + 1) := by
    have h := (hconst q 1).mul ((hP₁' B hB).sub (hP₀' B hB))
    refine ((hP₀ B hB).add (h.congr_right fun t => ?_)).congr_left fun t => ?_
    · ring
    · rw [blockProb_def (μ t), lawProb_mixture (hmix t), ← blockProb_def, ← blockProb_def]
      ring
  -- the growth of the connection probabilities
  have hgrow {i j : Fin 4} (hij : i ≠ j) : (fun t => connProb (μ₁ t) i j - connProb (μ₀ t) i j -
      (a u i * a v j + a v i * a u j) * t ^ 2) =O[l] fun t => t ^ 3 := by
    have hc : #({i, j} : Finset (Fin 4)) = 2 := card_pair hij
    have h₀ := hP₀ {i, j} hc.ge
    have h₁ := hP₁ {i, j} hc.ge
    rw [hc] at h₀ h₁
    have h₂ := (hconst (a u i * a v i * (a u j + a v j) + a u j * a v j * (a u i + a v i)) 3).sub
      ((hconst (a u i * a v i * a u j * a v j) 4).trans (hpow (by norm_num : 3 ≤ 4)))
    refine ((h₁.sub h₀).sub h₂).congr_left fun t => ?_
    simp only [slopeMoment_mergeSlopes_pair huv a t hij, hM {i, j} hc.ge, hc, blockProb_pair]
    ring
  have hgrow' {i j : Fin 4} (hij : i ≠ j) :
      (fun t => connProb (μ₁ t) i j - connProb (μ₀ t) i j) =O[l] fun t => t ^ 2 :=
    (((hgrow hij).trans (hpow (by norm_num : 2 ≤ 3))).add
      (hconst (a u i * a v j + a v i * a u j) 2)).congr_left fun t => by ring
  -- the covariances of the two laws
  have hc₀ : (fun t => pairCov (μ₀ t) 0 1 2 3 - t ^ 5 * registerCoeff a) =O[l] fun t => t ^ 6 :=
    hbig (fun t h₀ h₁ _ => (abs_pairCov_starFamilyLaw_sub_le a ha h₀.le h₁).trans_eq
      (mul_comm _ _)) fun t h₀ => by positivity
  have hc₀' : (fun t => pairCov (μ₀ t) 0 1 2 3) =O[l] fun t => t ^ 5 :=
    ((hc₀.trans (hpow (by norm_num : 5 ≤ 6))).add (hconst (registerCoeff a) 5)).congr_left
      fun t => by ring
  have hc₁ : (fun t => pairCov (μ₁ t) 0 1 2 3) =O[l] fun t => t ^ 5 := by
    have h₁ : (fun t => pairCov (μ₁ t) 0 1 2 3 - t ^ 5 * registerCoeff (mergeSlopes u v a t)) =O[l]
        fun t => t ^ 6 :=
      hbig (C := (1 + slopeMoment (mergeSlopes u v a 0) {0, 1} +
        slopeMoment (mergeSlopes u v a 0) {2, 3}) * Real.exp (slopeGamma (mergeSlopes u v a 0)) +
          Real.exp (2 * slopeGamma (mergeSlopes u v a 0))) (fun t h₀ h₁ h₂ => by
        have hnn (h : H) (i : Fin 4) := (hmerge0 h₀ h₂ h i).1
        have hle (h : H) (i : Fin 4) := (hmerge0 h₀ h₂ h i).2
        have hΓ := slopeGamma_mono hnn hle
        have hm01 := slopeMoment_mono hnn hle {0, 1}
        have hm23 := slopeMoment_mono hnn hle {2, 3}
        have h01 : 0 ≤ slopeMoment (mergeSlopes u v a t) {0, 1} :=
          sum_nonneg fun h _ => prod_nonneg fun i _ => hnn h i
        have h23 : 0 ≤ slopeMoment (mergeSlopes u v a t) {2, 3} :=
          sum_nonneg fun h _ => prod_nonneg fun i _ => hnn h i
        refine (abs_pairCov_starFamilyLaw_sub_le _ hnn h₀.le h₁).trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul (by linarith)
          (Real.exp_le_exp.2 hΓ) (Real.exp_pos _).le (by linarith))
            (Real.exp_le_exp.2 (by linarith))) (by positivity)) fun t h₀ => by positivity
    have h₂ : (fun t => t ^ 5 * registerCoeff (mergeSlopes u v a t)) =O[l] fun t => t ^ 5 :=
      hbig (fun t h₀ h₁ h₂ => by
        rw [abs_mul, abs_of_pos (pow_pos h₀ 5), mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_registerCoeff_le (fun h i => (hmerge0 h₀ h₂ h i).1)
          fun h i => (hmerge0 h₀ h₂ h i).2) (by positivity)) fun t h₀ => by positivity
    exact ((h₁.trans (hpow (by norm_num : 5 ≤ 6))).add h₂).congr_left fun t => by ring
  -- the covariance with the hidden edge
  have hcov : (fun t => pairCov (μ t) 0 1 2 3 - 8 * t ^ 5 * s ^ 3 * (1 - s)) =O[l]
      fun t => t ^ 6 := by
    have h01 := hgrow (i := 0) (j := 1) (by decide)
    have h23 := hgrow (i := 2) (j := 3) (by decide)
    have h01' := hgrow' (i := 0) (j := 1) (by decide)
    have h23' := hgrow' (i := 2) (j := 3) (by decide)
    have e₁ := ((hconst q 1).mul (hc₁.sub hc₀')).congr_right (g₂ := fun t => t ^ 6) fun t => by ring
    have e₂ := ((hconst q 1).mul (h01.mul h23')).congr_right (g₂ := fun t => t ^ 6)
      fun t => by ring
    have e₃ := ((hconst q 1).mul ((hconst A 2).mul h23)).congr_right (g₂ := fun t => t ^ 6)
      fun t => by ring
    have e₄ := ((hconst (q ^ 2) 2).mul (h01'.mul h23')).congr_right (g₂ := fun t => t ^ 6)
      fun t => by ring
    refine ((((hc₀.add e₁).add e₂).add e₃).sub e₄).congr_left fun t => ?_
    have hG := registerCoeff_eq_of_slopeMoment_eq a hM
    rw [pairCov_mixture (hmix t), hG, ← hqAB]
    ring
  -- one constant for all conditions
  obtain ⟨C, hC⟩ := hcov.bound
  choose! c hc using fun B hB => (hblock B hB).bound
  have hall : ∀ᶠ t in l, ∀ B : Finset (Fin 4), 2 ≤ #B →
      ‖blockProb (μ t) B - t ^ #B * s ^ (#B - 1)‖ ≤ c B * ‖t ^ (#B + 1)‖ :=
    eventually_all.2 fun B => by
      by_cases hB : 2 ≤ #B
      · exact (hc B hB).mono fun t ht _ => ht
      · exact Eventually.of_forall fun t h => absurd h hB
  obtain ⟨t₁, ht₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hsmall.and (hC.and hall))
  have hK : 0 ≤ ∑ B, |c B| := sum_nonneg fun B _ => abs_nonneg _
  refine ⟨q, |C| + ∑ B, |c B|, t₁, hq, ht₁, fun t h₀ hlt => ?_⟩
  obtain ⟨⟨-, h₁, h₂⟩, h₃, h₄⟩ := hsub ⟨h₀, hlt⟩
  have hle {x : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) : t * x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg h₀.le hx, (mul_le_mul_of_nonneg_left hxM h₀.le).trans h₂⟩
  refine ⟨hiddenEdgeLaw_mem_bondLaws u v (fun h i => hle (ha h i) (haM h i)) ?_, fun B hB => ?_, ?_⟩
  · rw [mul_comm]
    refine hle hq ?_
    have : 0 ≤ ∑ h, ∑ i, a h i := sum_nonneg fun h _ => sum_nonneg fun i _ => ha h i
    linarith
  · have h := h₄ B hB
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h
    refine h.trans ?_
    gcongr
    have := single_le_sum (f := fun B => |c B|) (fun B _ => abs_nonneg _) (mem_univ B)
    linarith [le_abs_self (c B), abs_nonneg C]
  · rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h₃
    refine h₃.trans ?_
    gcongr
    linarith [le_abs_self C]

/-! ### Six and a half stars -/

/-- The slopes of the imitation: the star with the set `X` of its terminals has the slope `w j` at
each of them, where `j` is the number of the terminals. -/
def sizeSlopes (w : ℕ → ℝ) (X : Finset (Fin 4)) (i : Fin 4) : ℝ :=
  if i ∈ X then w #X else 0

/-- The moments of slopes that depend on the size of the star. -/
private theorem slopeMoment_sizeSlopes (w : ℕ → ℝ) (B : Finset (Fin 4)) :
    slopeMoment (sizeSlopes w) B = ∑ X with B ⊆ X, w #X ^ #B := by
  rw [slopeMoment, sum_filter]
  refine sum_congr rfl fun X _ => ?_
  by_cases h : B ⊆ X
  · rw [ite_eq_left h, prod_congr rfl fun i hi =>
      show sizeSlopes w X i = w #X from ite_eq_left (h hi), prod_const]
  · obtain ⟨i, hi, hiX⟩ := not_subset.1 h
    rw [ite_eq_right h]
    exact prod_eq_zero hi (ite_eq_right hiX)

/-- **The imitation of six and a half equal stars**: one star with four arms, four stars with three
arms and six stars with two arms have the moments of `13 / 2` equal stars. The slopes of the stars
with three and with four arms are positive. -/
theorem exists_slopes_two_thirteenths : ∃ w : ℕ → ℝ, (∀ j, 0 ≤ w j) ∧ 0 < w 3 ∧ 0 < w 4 ∧
    ∀ B : Finset (Fin 4), 2 ≤ #B → slopeMoment (sizeSlopes w) B = (2 / 13 : ℝ) ^ (#B - 1) := by
  -- `x` is the fourth root of `2 / 13`
  obtain ⟨x, hx0, hx⟩ : ∃ x : ℝ, 0 < x ∧ x ^ 4 = 2 / 13 :=
    ⟨(2 / 13 : ℝ) ^ ((4 : ℕ)⁻¹ : ℝ), by positivity,
      Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)⟩
  have hx₁ : 3 / 5 ≤ x := le_of_pow_le_pow_left₀ four_ne_zero hx0.le (by rw [hx]; norm_num)
  have hx₂ : x ≤ 13 / 20 := le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) (by rw [hx]; norm_num)
  -- `y` is the slope of the stars with three arms
  have hc0 : 0 < x ^ 8 * (1 - x) := mul_pos (by positivity) (by linarith)
  obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, 0 < y ∧ y ^ 3 = x ^ 8 * (1 - x) :=
    ⟨(x ^ 8 * (1 - x)) ^ ((3 : ℕ)⁻¹ : ℝ), Real.rpow_pos_of_pos hc0 _,
      Real.rpow_inv_natCast_pow hc0.le (by norm_num)⟩
  -- the rest for the stars with two arms is not negative
  have hrest : 2 * y ^ 2 ≤ x ^ 4 * (1 - x ^ 2) := by
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le (by linarith)
    refine le_of_pow_le_pow_left₀ three_ne_zero (mul_nonneg (by positivity) (by linarith)) ?_
    have h₁ : 8 * x ^ 4 ≤ (1 - x) * (1 + x) ^ 3 := by
      rw [hx]
      calc 8 * (2 / 13 : ℝ) ≤ 7 / 20 * (8 / 5) ^ 3 := by norm_num
        _ ≤ (1 - x) * (1 + x) ^ 3 := by
            gcongr <;> linarith
    have h₂ : 0 ≤ x ^ 12 * (1 - x) ^ 2 := by positivity
    calc (2 * y ^ 2) ^ 3 = 8 * (y ^ 3) ^ 2 := by ring
      _ = x ^ 12 * (1 - x) ^ 2 * (8 * x ^ 4) := by rw [hy]; ring
      _ ≤ x ^ 12 * (1 - x) ^ 2 * ((1 - x) * (1 + x) ^ 3) := mul_le_mul_of_nonneg_left h₁ h₂
      _ = (x ^ 4 * (1 - x ^ 2)) ^ 3 := by ring
  set z := √(x ^ 4 * (1 - x ^ 2) - 2 * y ^ 2)
  have hz : z ^ 2 = x ^ 4 * (1 - x ^ 2) - 2 * y ^ 2 := Real.sq_sqrt (by linarith)
  let w : ℕ → ℝ := fun j => if j = 4 then x ^ 3 else if j = 3 then y else if j = 2 then z else 0
  have hw₂ : w 2 = z := by simp [w]
  have hw₃ : w 3 = y := by simp [w]
  have hw₄ : w 4 = x ^ 3 := by simp [w]
  refine ⟨w, fun j => ?_, hw₃ ▸ hy0, hw₄ ▸ by positivity, fun B hB => ?_⟩
  · simp only [w]
    split_ifs
    exacts [by positivity, hy0.le, Real.sqrt_nonneg _, le_rfl]
  -- the numbers of the sets of a given size that contain `B`
  have hcount : ∀ B : Finset (Fin 4), ∀ j ∈ range 5,
      #{X | B ⊆ X ∧ #X = j} = if #B ≤ j then (4 - #B).choose (j - #B) else 0 := by decide
  have hsum : slopeMoment (sizeSlopes w) B =
      ∑ j ∈ range 5, (if #B ≤ j then (4 - #B).choose (j - #B) else 0 : ℕ) * w j ^ #B := by
    rw [slopeMoment_sizeSlopes w B,
      ← sum_fiberwise_of_maps_to (g := fun X : Finset (Fin 4) => #X) (t := range 5) fun X _ =>
        mem_range.2 (Nat.lt_succ_of_le ((card_le_univ X).trans_eq (Fintype.card_fin 4)))]
    refine sum_congr rfl fun j hj => ?_
    rw [← hcount B j hj, filter_filter, sum_congr rfl fun X hX => by
      rw [(mem_filter.1 hX).2.2], sum_const, nsmul_eq_mul]
  have hB4 : #B ≤ 4 := (card_le_univ B).trans_eq (Fintype.card_fin 4)
  rw [hsum]
  generalize #B = b at hB hB4
  simp only [sum_range_succ, sum_range_zero]
  interval_cases b
  · norm_num [hw₂, hw₃, hw₄, Nat.choose]
    rw [hz, ← hx]
    ring
  · norm_num [hw₂, hw₃, hw₄, Nat.choose]
    rw [hy, show (4 / 169 : ℝ) = (x ^ 4) ^ 2 by rw [hx]; norm_num]
    ring
  · norm_num [hw₂, hw₃, hw₄, Nat.choose]
    rw [show (8 / 2197 : ℝ) = (x ^ 4) ^ 3 by rw [hx]; norm_num]
    ring

/-- **The deception.** For the number `s = 2 / 13`, whose reciprocal is not whole, there are a
constant `K` and, for all small `t > 0`, laws of bond networks with four terminals that satisfy the
conditions of the register at `s` with the relative error `K t`. In these networks one edge joins
two hidden vertices. -/
theorem exists_mem_bondLaws_register_two_thirteenths : ∃ K t₁ : ℝ, 0 < t₁ ∧
    ∀ t : ℝ, 0 < t → t < t₁ → ∃ μ ∈ bondLaws (Fin 4),
      (∀ B : Finset (Fin 4), 2 ≤ #B →
        |blockProb μ B - t ^ #B * (2 / 13 : ℝ) ^ (#B - 1)| ≤ K * t ^ (#B + 1)) ∧
      |pairCov μ 0 1 2 3 - 8 * t ^ 5 * (2 / 13 : ℝ) ^ 3 * (1 - 2 / 13)| ≤ K * t ^ 6 := by
  obtain ⟨w, hw, hw3, hw4, hM⟩ := exists_slopes_two_thirteenths
  have hne : (univ : Finset (Fin 4)) ≠ {0, 1, 2} := by decide
  obtain ⟨q, K, t₁, -, ht₁, h⟩ := exists_hiddenEdge_register (a := sizeSlopes w)
    (fun X i => by unfold sizeSlopes; split_ifs <;> [exact hw _; exact le_rfl]) hM hne (by
      have h₃ : #({0, 1, 2} : Finset (Fin 4)) = 3 := by decide
      have h₄ : #(univ : Finset (Fin 4)) = 4 := by decide
      simp only [sizeSlopes, h₃, h₄, mem_univ, ite_true, mem_insert, mem_singleton, Fin.reduceEq,
        or_false, or_true, or_self, ite_false, mul_zero, zero_add]
      positivity)
  exact ⟨K, t₁, ht₁, fun t h₀ hlt => ⟨_, h t h₀ hlt⟩⟩

/-- **One hidden edge is enough to deceive the register**: the statement
`exists_register_closure_hubLaws` is false for the laws of all bond networks with four terminals in
the place of the limits of laws of hub networks. -/
theorem not_exists_register_bondLaws : ¬∃ K t₀ : ℝ, 0 < t₀ ∧
    ∀ μ ∈ bondLaws (Fin 4), ∀ t s e : ℝ, 0 < t → t < t₀ → 0 < s → s ≤ 2 → 0 ≤ e → e ≤ 1 →
      (∀ B : Finset (Fin 4), 2 ≤ #B →
        |blockProb μ B - t ^ #B * s ^ (#B - 1)| ≤ e * t ^ #B) →
      |pairCov μ 0 1 2 3 - 8 * t ^ 5 * s ^ 3 * (1 - s)| ≤ e * t ^ 5 →
      ∃ k : ℕ, |s⁻¹ - k| ≤ K * √(e + t) * s⁻¹ ^ 5 := by
  rintro ⟨K, t₀, ht₀, h⟩
  obtain ⟨K', t₁, ht₁, hdec⟩ := exists_mem_bondLaws_register_two_thirteenths
  -- for small `t` the bound for the distance of `13 / 2` to the integers is below `1 / 2`
  have hlim : Tendsto (fun t : ℝ => K * √(|K'| * t + t) * (2 / 13 : ℝ)⁻¹ ^ 5) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hK' : Tendsto (fun t : ℝ => |K'| * t) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      K * √(|K'| * t + t) * (2 / 13 : ℝ)⁻¹ ^ 5 < 1 / 2 ∧ |K'| * t < 1 := nhdsWithin_le_nhds
    ((hlim.eventually_lt_const (by norm_num)).and (hK'.eventually_lt_const one_pos))
  obtain ⟨t, ⟨h₁, h₂⟩, ht⟩ := (hev.and (Ioo_mem_nhdsGT (lt_min ht₀ ht₁))).exists
  have ht0 : 0 < t := ht.1
  obtain ⟨μ, hμ, hB, hC⟩ := hdec t ht0 (ht.2.trans_le (min_le_right _ _))
  obtain ⟨k, hk⟩ := h μ hμ t (2 / 13) (|K'| * t) ht0 (ht.2.trans_le (min_le_left _ _))
    (by norm_num) (by norm_num) (by positivity) h₂.le
    (fun B hB' => (hB B hB').trans (by
      rw [mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_right (le_abs_self K') (by positivity)))
    (hC.trans (by
      rw [mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_right (le_abs_self K') (by positivity)))
  have hlt := abs_lt.1 (hk.trans_lt h₁)
  rw [show (2 / 13 : ℝ)⁻¹ = 13 / 2 by norm_num] at hlt
  have h6 : (6 : ℝ) < k := by linarith [hlt.2]
  have h7 : (k : ℝ) < 7 := by linarith [hlt.1]
  have h6' : 6 < k := by exact_mod_cast h6
  have h7' : k < 7 := by exact_mod_cast h7
  omega

end Percolation
