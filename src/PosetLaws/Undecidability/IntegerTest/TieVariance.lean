/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.IntegerTest.TieVariancePrices
public import PosetLaws.Undecidability.IntegerTest.Factorization

/-!
# The strict extremes, the tied opponents and the tie variance bound

Outline: GUIDE.md §6.7.

Statement in words (10): for a setup with small `t` and distinct types `i, j, k`, on the event
that the opponents `j, k` are both present and tied (and carry no other sign), the projected
chance `Uᵢⱼ⁼` that `i` ties `j` is close to `s` in mean square, conditionally on all three
types being present: `E_H[D₌ (Uᵢⱼ⁼ - s)²] = O(t^(1/4))`, uniformly in `s`.

Steps: for a strict sign `e` (`e = <`: `i` strictly lowest, `e = >`: `i` strictly highest)
with `f` the other strict sign, the five projected prices of that extreme plus the extra term
`E_H[D₌ Uᵢⱼᵉ Uᵢₖ⁼]` equal the reference covariance `nameBelow s - ((1 - s)/2)²` up to `O(√t)`.
On tied opponents the two projected tie chances agree in mean square up to `O(√t)`, so the two
extra terms together are `E_H[D₌ Uᵢⱼ⁼ (1 - Uᵢⱼ⁼)] + O(t^(1/4))`; also
`E_H[D₌ Uᵢⱼ⁼] = s² + O(√t)` and `E_H[D₌] = s + O(t)`.

Route: the test estimate against the increasing tests `D⁺ W`, `D⁻ W` (the unique-sign event is
their difference) replaces projected chances by flags; the conditional singleton law and the
consistency of single reports evaluate the flags; the conditional factorization splits
`E_H[Uᵢⱼᵉ Uᵢₖᵉ]`; an exact pointwise identity expands the complements `1 - Uᵢₖᵉ` into the
other signs, with remainder controlled by the square bound and by non-single reports. The ten
projected prices are at most the reference redraw price plus `O(t)` (TieVariancePrices), so
subtracting the two extremes leaves `E_H[D₌ Uᵢⱼ⁼ (1 - Uᵢⱼ⁼)] ≥ s²(1 - s) - O(t^(1/4))`, and
completing the square gives the bound.
-/

@[expose] public section

namespace PosetLaws.Undecidability.IntegerTest

open Finset BernoulliCube PosetLaws.Tools Filter

namespace Tie

/-! ### Real helpers -/

/-- `t ≤ tᵉ` for `0 < t ≤ 1` and `e ≤ 1`. -/
theorem le_rpow {t e : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (he : e ≤ 1) : t ≤ t ^ e := by
  simpa using Real.rpow_le_rpow_of_exponent_ge ht0 ht1 he

/-- A square bound gives the bound with half the exponent. -/
theorem abs_le_of_sq_le_mul_rpow {a c t e : ℝ} (hc : 0 ≤ c) (ht : 0 < t)
    (h : a ^ 2 ≤ c * t ^ e) : |a| ≤ √c * t ^ (e / 2) := by
  rw [div_eq_mul_one_div, Real.rpow_mul ht.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hc]
  exact Real.abs_le_sqrt h

theorem abs_le_one_of_mem_Icc {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) : |x| ≤ 1 :=
  (abs_of_nonneg h.1).trans_le h.2

/-! ### Tests built from the unique-sign events -/

theorem eventually_cov_G_U_le : ∀ᶠ σ in smallT, ∀ i j a : Fin 3,
    bernCov σ.p (σ.G i) (σ.U i j a) ≤ σ.t ^ 21 := by
  filter_upwards [cov_G_U_self_le, eventually_t_le_one] with σ h ht i j a
  exact (h i j a).trans (pow_le_pow_of_le_one σ.t_pos.le ht (by norm_num))

/-- (8) against `D_a W`, with `D_a` the unique sign `a` of a pair `{m, n}` omitting `i`. -/
theorem abs_EH_B_sub_U_mul_uniq_le : ∀ᶠ σ in smallT, ∀ i j m n : Fin 3, i ≠ j →
    i ≠ m → i ≠ n → m ≠ n → ∀ b a : Fin 3, ∀ W : (Fin σ.n → Bool) → ℝ, Monotone W →
      (∀ x, 0 ≤ W x ∧ W x ≤ 1) → bernCov σ.p (σ.G i) W ≤ σ.t ^ 21 →
        |σ.EH (fun x => (σ.B i j b x - σ.U i j b x) * (σ.rd (uniq m n a) x * W x))| ≤
          15072 * σ.t ^ ((1 : ℝ) / 2) := by
  filter_upwards [abs_EH_B_sub_U_mul_le,
    eventually_mul_pow_le (K := 12) (by norm_num) (e := 100) (e' := 20) (by norm_num),
    eventually_mul_pow_le (K := 2) (by norm_num) (e := 21) (e' := 20) (by norm_num)]
    with σ hK₈ h100 h21 i j m n hij him hin hmn b a W hW hW01 hWc
  -- the test estimate against `D W` for an increasing event `D` of the pair `{m, n}`
  have key : ∀ D : Cube 12 → ℝ, PairDep m n D → Monotone D → (∀ y, 0 ≤ D y ∧ D y ≤ 1) →
      |σ.EH (fun x => (σ.B i j b x - σ.U i j b x) * (σ.rd D x * W x))| ≤
        7536 * σ.t ^ ((1 : ℝ) / 2) := fun D hD hDm hD01 => by
    have h01 : ∀ x, 0 ≤ σ.rd D x ∧ σ.rd D x ≤ 1 := fun x => hD01 (σ.f x)
    refine hK₈ i j b hij (fun x => σ.rd D x * W x)
      ((σ.monotone_rd hDm).mul hW (fun x => (h01 x).1) fun x => (hW01 x).1)
      (fun x => unitInterval.mul_mem (h01 x) (hW01 x)) ?_
    linarith [bernCov_mul_le_right σ.isBias (σ.monotone_rd hDm) hW (σ.monotone_G i) h01 hW01,
      cov_G_rd_le σ him hin hmn hD fun y => abs_le_one_of_mem_Icc (hD01 y)]
  -- `D_a W = D⁺ W - D⁻ W`
  have hsplit : σ.EH (fun x => (σ.B i j b x - σ.U i j b x) * (σ.rd (uniq m n a) x * W x)) =
      σ.EH (fun x => (σ.B i j b x - σ.U i j b x) * (σ.rd (flag m n a) x * W x)) -
        σ.EH (fun x => (σ.B i j b x - σ.U i j b x) *
          (σ.rd (fun y => flag m n a y - uniq m n a y) x * W x)) := by
    rw [← σ.EH_sub]
    exact σ.EH_congr fun x => by simp only [Setup.rd]; ring
  rw [hsplit]
  refine (abs_sub _ _).trans ?_
  linarith [key _ (pairDep_flag m n a) (monotone_flag m n a) (flag_mem_Icc m n a),
    key _ ((pairDep_flag m n a).sub (pairDep_uniq m n a)) (monotone_flag_sub_uniq m n a)
      (flag_sub_uniq_mem_Icc m n a)]

/-- A projected chance against a unique-sign event, evaluated at the singleton law. -/
theorem abs_EH_uniq_mul_U_sub_singleExp_le : ∀ᶠ σ in smallT, ∀ i j m n : Fin 3,
    i ≠ j → i ≠ m → i ≠ n → m ≠ n → ∀ a b : Fin 3,
      |σ.EH (fun x => σ.rd (uniq m n a) x * σ.U i j b x) -
        singleExp σ.s (fun y => uniq m n a y * flag i j b y)| ≤
          17184 * σ.t ^ ((1 : ℝ) / 2) := by
  filter_upwards [abs_EH_rd_sub_singleExp_le, abs_EH_B_sub_U_mul_uniq_le, eventually_t_le_one]
    with σ hK₁ hK₂ ht i j m n hij him hin hmn a b
  have h₃ := hK₂ i j m n hij him hin hmn b a (fun _ => 1) monotone_const
    (fun _ => ⟨zero_le_one, le_rfl⟩) (by rw [bernCov_const_right]; exact pow_nonneg σ.t_pos.le _)
  have h₄ := hK₁ (fun y => uniq m n a y * flag i j b y) fun y =>
    abs_mul_le_one (abs_le_one_of_mem_Icc (uniq_mem_Icc m n a y)) (abs_flag_le i j b y)
  have e : σ.EH (fun x => σ.rd (uniq m n a) x * σ.U i j b x) =
      σ.EH (σ.rd fun y => uniq m n a y * flag i j b y) -
        σ.EH (fun x => (σ.B i j b x - σ.U i j b x) * (σ.rd (uniq m n a) x * 1)) := by
    rw [← σ.EH_sub]
    exact σ.EH_congr fun x => by simp only [Setup.rd, Setup.B]; ring
  rw [e]
  rw [abs_le] at h₃ h₄ ⊢
  constructor <;>
    linarith [le_rpow σ.t_pos ht (by norm_num : (1 : ℝ) / 2 ≤ 1)]

/-- The strict projected chance has conditional mean `(1 - s)/2 + O(√t)`. -/
theorem abs_EH_U_sub_le : ∀ᶠ σ in smallT, ∀ i j : Fin 3, i ≠ j → ∀ e : Fin 3,
    e ≠ 1 → |σ.EH (σ.U i j e) - (1 - σ.s) / 2| ≤ 9648 * σ.t ^ ((1 : ℝ) / 2) := by
  filter_upwards [abs_EH_B_sub_U_mul_le, abs_EH_rd_sub_singleExp_le, eventually_t_le_one]
    with σ hK₈ hK₁ ht i j hij e he
  have h₃ := hK₈ i j e hij (fun _ => 1) monotone_const (fun _ => ⟨zero_le_one, le_rfl⟩)
    (by rw [bernCov_const_right]; exact pow_nonneg σ.t_pos.le _)
  have hfl : |σ.EH (σ.B i j e) - singleExp σ.s (flag i j e)| ≤ 2112 * σ.t :=
    hK₁ _ (abs_flag_le i j e)
  have hs : singleExp σ.s (flag i j e) = (1 - σ.s) / 2 := by
    rw [singleExp_congr σ.s (ψ := cmpBit i j e) fun y hy => flag_eq_cmpBit_of_isSingle e hy]
    fin_cases e
    exacts [singleExp_cmpBit_lt σ.s hij, absurd rfl he, singleExp_cmpBit_gt σ.s hij]
  simp only [mul_one, σ.EH_sub] at h₃
  rw [hs] at hfl
  rw [abs_le] at h₃ hfl ⊢
  constructor <;>
    linarith [le_rpow σ.t_pos ht (by norm_num : (1 : ℝ) / 2 ≤ 1)]

/-- (9) for the two strict chances of the same direction. -/
theorem abs_EH_U_mul_U_sub_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k →
    j ≠ k → ∀ e : Fin 3, e ≠ 1 →
      |σ.EH (fun x => σ.U i j e x * σ.U i k e x) - ((1 - σ.s) / 2) ^ 2| ≤
        2 ^ 33 * σ.t ^ ((1 : ℝ) / 2) := by
  filter_upwards [abs_EH_mul_sub_le, abs_EH_U_sub_le, eventually_E_H_bounds,
    eventually_t_le_one] with
    σ hK₉ hK hH ht i j k hij hik hjk e he
  have hH0 : 0 < bernExp σ.p σ.H := lt_of_lt_of_le (by have := σ.t_pos; positivity) hH.1
  -- `min · 1` is the identity on the chances, bounded and `1`-Lipschitz on `[0, 3]`
  have hF : ∀ z ∈ Set.Icc (0 : ℝ) 3, |min z 1| ≤ 1 := fun z hz =>
    abs_le.2 ⟨by linarith [le_min hz.1 zero_le_one], min_le_right _ _⟩
  have hlip : ∀ z ∈ Set.Icc (0 : ℝ) 3, ∀ z' ∈ Set.Icc (0 : ℝ) 3,
      |min z 1 - min z' 1| ≤ 1 * |z - z'| := fun z _ z' _ => by
    have h := abs_min_sub_min_le_max z 1 z' 1
    rwa [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← one_mul |z - z'|] at h
  have hmin : ∀ m w x, min (σ.U i m w x) 1 = σ.U i m w x := fun m w x =>
    min_eq_left (σ.U_mem_Icc ht i m w x).2
  have h₁ := hK₉ i j k hij hik hjk {e} {e} (fun z => min z 1) (fun z => min z 1) 1 le_rfl hF hF
    hlip hlip
  simp only [sum_singleton, hmin, one_pow, mul_one] at h₁
  -- `E U E V - c² = (E U - c) E V + c (E V - c)` with `|E V| ≤ 1`, `|c| ≤ 1`
  have hV := σ.EH_mem_Icc (σ.U_mem_Icc ht i k e)
  have hp : |(σ.EH (σ.U i j e) - (1 - σ.s) / 2) * σ.EH (σ.U i k e)| ≤
      9648 * σ.t ^ ((1 : ℝ) / 2) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le_one_of_mem_Icc hV)).trans
      (hK i j hij e he)
  have hq : |(1 - σ.s) / 2 * (σ.EH (σ.U i k e) - (1 - σ.s) / 2)| ≤
      9648 * σ.t ^ ((1 : ℝ) / 2) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le_one_of_mem_Icc
      ⟨by linarith [σ.s_lt], by linarith [σ.s_pos]⟩)).trans (hK i k hik e he)
  have ht0 := Real.rpow_nonneg σ.t_pos.le ((1 : ℝ) / 2)
  rw [abs_le] at h₁ hp hq ⊢
  constructor <;> linarith

theorem EH_abs_sum_U_sub_one_le : ∀ᶠ σ in smallT, ∀ i j : Fin 3, i ≠ j →
    σ.EH (fun x => |∑ a, σ.U i j a x - 1|) ≤ 233 * σ.t ^ ((1 : ℝ) / 2) := by
  filter_upwards [EH_sum_U_sub_one_sq_le, eventually_E_H_bounds] with σ hK hH i j hij
  have hH0 : 0 < bernExp σ.p σ.H := lt_of_lt_of_le (by have := σ.t_pos; positivity) hH.1
  have h : σ.EH (fun x => |∑ a, σ.U i j a x - 1|) ^ 2 ≤ 54096 * σ.t ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact (σ.EH_abs_sq_le _).trans (hK i j hij)
  exact (le_abs_self _).trans ((abs_le_of_sq_le_mul_rpow (by norm_num) σ.t_pos h).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
      (Real.rpow_nonneg σ.t_pos.le _)))

/-! ### The strict extremes -/

/-- The extreme `e` of `i`, read off by sign of the opponents, has conditional chance
`nameBelow s + O(√t)`. -/
theorem abs_EH_extreme_sub_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k →
    j ≠ k → ∀ e f : Fin 3, e ≠ 1 → f ≠ 1 → e ≠ f →
      |σ.EH (fun x => σ.rd (uniq j k e) x * σ.U i j e x) +
        σ.EH (fun x => σ.rd (uniq j k 1) x * σ.U i j e x) +
        σ.EH (fun x => σ.rd (uniq j k f) x * σ.U i k e x) - nameBelow σ.s| ≤
          51552 * σ.t ^ ((1 : ℝ) / 2) := by
  filter_upwards [abs_EH_uniq_mul_U_sub_singleExp_le] with σ hK i j k hij hik hjk e f he hf hef
  have h₁ := hK i j j k hij hij hik hjk e e
  have h₂ := hK i j j k hij hij hik hjk 1 e
  have h₃ := hK i k j k hik hij hik hjk f e
  have hs : singleExp σ.s (fun y => uniq j k e y * flag i j e y) +
      singleExp σ.s (fun y => uniq j k 1 y * flag i j e y) +
      singleExp σ.s (fun y => uniq j k f y * flag i k e y) = nameBelow σ.s := by
    rw [← singleExp_add, ← singleExp_add,
      singleExp_congr σ.s (ψ := fun y => cmpBit i j e y * cmpBit i k e y) fun y hy => by
        rw [← extreme_of_isSingle hij hik hjk he hf hef hy]; ring]
    fin_cases e
    exacts [singleExp_low σ.s hij hik hjk, absurd rfl he, singleExp_high σ.s hij hik hjk]
  rw [← hs]
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

/-- The pointwise rearrangement of one extreme, with the three sums written out. -/
theorem abs_extreme_pointwise_le {Ue Ve U1 Uf V1 Vf De D1 Df : ℝ}
    (hUe : 0 ≤ Ue ∧ Ue ≤ 1) (hVe : 0 ≤ Ve ∧ Ve ≤ 1)
    (hDe : 0 ≤ De + D1 ∧ De + D1 ≤ 1) (hDf : 0 ≤ Df ∧ Df ≤ 1) :
    |De * Ue + D1 * Ue + Df * Ve - Ue * Ve -
        (De * Ue * V1 + De * Ue * Vf + Df * U1 * Ve + Df * Uf * Ve + D1 * Ue * Vf +
          D1 * Ue * V1)| ≤
      |Ue + U1 + Uf - 1| + |Ve + V1 + Vf - 1| + |1 - (De + D1 + Df)| := by
  have h : ∀ {p : ℝ} (a : ℝ), 0 ≤ p ∧ p ≤ 1 → |p * a| ≤ |a| := fun a hp => by
    rw [abs_mul, abs_of_nonneg hp.1]
    exact mul_le_of_le_one_left (abs_nonneg a) hp.2
  calc _ = |Ue * Ve * (1 - (De + D1 + Df)) + (De + D1) * Ue * (Ve + V1 + Vf - 1) +
          Df * Ve * (Ue + U1 + Uf - 1)| := by rw [← abs_neg]; congr 1; ring
    _ ≤ _ := (abs_add_three _ _ _).trans (by
      linarith [h (1 - (De + D1 + Df)) (unitInterval.mul_mem hUe hVe),
        h (Ve + V1 + Vf - 1) (unitInterval.mul_mem hDe hUe),
        h (Ue + U1 + Uf - 1) (unitInterval.mul_mem hDf hVe)])

/-- The exact rearrangement of one extreme into its prices, with remainder. -/
theorem abs_extreme_identity_le (σ : Setup) (ht : σ.t ≤ 1) {i j k e f : Fin 3}
    (he : e ≠ 1) (hf : f ≠ 1) (hef : e ≠ f) :
    |σ.EH (fun x => σ.rd (uniq j k e) x * σ.U i j e x) +
        σ.EH (fun x => σ.rd (uniq j k 1) x * σ.U i j e x) +
        σ.EH (fun x => σ.rd (uniq j k f) x * σ.U i k e x) -
        σ.EH (fun x => σ.U i j e x * σ.U i k e x) -
        (price σ i j k e e 1 + price σ i j k e e f + price σ i j k f 1 e +
          price σ i j k f f e + price σ i j k 1 e f + price σ i j k 1 e 1)| ≤
      σ.EH (fun x => |∑ a, σ.U i j a x - 1|) + σ.EH (fun x => |∑ a, σ.U i k a x - 1|) +
        σ.EH (fun x => |σ.rd (fun y => 1 - ∑ a, uniq j k a y) x|) := by
  have hsum : ∀ g : Fin 3 → ℝ, ∑ a, g a = g e + g 1 + g f := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : e = 0 ∧ f = 2 ∨ e = 2 ∧ f = 0 := by revert e f; decide
    all_goals exact fun g => (Fin.sum_univ_three g).trans (by ring)
  simp only [price, ← σ.EH_add, ← σ.EH_sub]
  refine (σ.abs_EH_le _).trans (σ.EH_mono fun x => ?_)
  simp only [Setup.rd, hsum]
  exact abs_extreme_pointwise_le (σ.U_mem_Icc ht i j e x) (σ.U_mem_Icc ht i k e x)
    ⟨add_nonneg (uniq_mem_Icc j k e (σ.f x)).1 (uniq_mem_Icc j k 1 (σ.f x)).1,
      uniq_add_uniq_le_one j k he (σ.f x)⟩ (uniq_mem_Icc j k f (σ.f x))

/-- **The covariance identity of one strict extreme.** -/
theorem abs_extreme_prices_sub_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j →
    i ≠ k → j ≠ k → ∀ e f : Fin 3, e ≠ 1 → f ≠ 1 → e ≠ f →
      |price σ i j k e e 1 + price σ i j k e e f + price σ i j k f 1 e +
          price σ i j k f f e + price σ i j k 1 e f + price σ i j k 1 e 1 -
        (nameBelow σ.s - ((1 - σ.s) / 2) ^ 2)| ≤ 2 ^ 34 * σ.t ^ ((1 : ℝ) / 2) := by
  filter_upwards [abs_EH_extreme_sub_le, abs_EH_U_mul_U_sub_le, EH_abs_sum_U_sub_one_le,
    EH_abs_rd_le_of_single, eventually_E_H_bounds, eventually_t_le_one]
    with σ hK₁ hK₂ hK₃ hK₄ hH ht i j k hij hik hjk e f he hf hef
  have hH0 : 0 < bernExp σ.p σ.H := lt_of_lt_of_le (by have := σ.t_pos; positivity) hH.1
  have hI := abs_extreme_identity_le σ ht (i := i) (j := j) (k := k) he hf hef
  have h₁ := hK₁ i j k hij hik hjk e f he hf hef
  have h₂ := hK₂ i j k hij hik hjk e he
  have h₃ := hK₃ i j hij
  have h₃' := hK₃ i k hik
  have h₄ := hK₄ (fun y => 1 - ∑ a, uniq j k a y)
    (fun y => abs_le.2 ⟨by linarith [sum_uniq_le_one j k y],
      by linarith [sum_nonneg fun a (_ : a ∈ univ) => (uniq_mem_Icc j k a y).1]⟩)
    (fun y hy => by rw [sum_uniq_of_isSingle hjk hy, sub_self])
  have h₅ := le_rpow σ.t_pos ht (by norm_num : (1 : ℝ) / 2 ≤ 1)
  have ht0 := Real.rpow_nonneg σ.t_pos.le ((1 : ℝ) / 2)
  rw [abs_le] at hI h₁ h₂ ⊢
  constructor <;> linarith

/-! ### Tied opponents -/

/-- On tied opponents the two projected tie chances agree in mean square. -/
theorem EH_uniq_mul_U_sub_U_sq_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j →
    i ≠ k → j ≠ k →
      σ.EH (fun x => σ.rd (uniq j k 1) x * (σ.U i j 1 x - σ.U i k 1 x) ^ 2) ≤
        62400 * σ.t ^ ((1 : ℝ) / 2) := by
  filter_upwards [abs_EH_B_sub_U_mul_uniq_le, EH_abs_rd_le_of_single, eventually_cov_G_U_le,
    eventually_E_H_bounds, eventually_t_le_one] with σ hK₁ hK₂ hc hH ht i j k hij hik hjk
  have hH0 : 0 < bernExp σ.p σ.H := lt_of_lt_of_le (by have := σ.t_pos; positivity) hH.1
  -- the main term: `|U - V| ≤ 1`, and the flags of `i` against tied opponents agree on single
  -- reports
  have h₀ : σ.EH (fun x => (σ.U i j 1 x - σ.U i k 1 x) *
      (σ.rd (uniq j k 1) x * (σ.B i j 1 x - σ.B i k 1 x))) ≤ 2112 * σ.t := by
    refine (le_abs_self _).trans ((σ.abs_EH_le _).trans ((σ.EH_mono fun x => ?_).trans
      (hK₂ (fun y => uniq j k 1 y * (flag i j 1 y - flag i k 1 y)) (fun y => ?_)
        fun y hy => tie_of_isSingle hij hik hjk 1 hy)))
    · have hU := σ.U_mem_Icc ht i j 1 x
      have hV := σ.U_mem_Icc ht i k 1 x
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
    · have h₁ := flag_mem_Icc i j 1 y
      have h₂ := flag_mem_Icc i k 1 y
      exact abs_mul_le_one (abs_le_one_of_mem_Icc (uniq_mem_Icc j k 1 y))
        (abs_le.2 ⟨by linarith, by linarith⟩)
  -- the pointwise identity: the main term and four `(B - U)` terms
  have hid : ∀ x, σ.rd (uniq j k 1) x * (σ.U i j 1 x - σ.U i k 1 x) ^ 2 =
      (σ.U i j 1 x - σ.U i k 1 x) * (σ.rd (uniq j k 1) x * (σ.B i j 1 x - σ.B i k 1 x))
        - (σ.B i j 1 x - σ.U i j 1 x) * (σ.rd (uniq j k 1) x * σ.U i j 1 x)
        + (σ.B i j 1 x - σ.U i j 1 x) * (σ.rd (uniq j k 1) x * σ.U i k 1 x)
        + (σ.B i k 1 x - σ.U i k 1 x) * (σ.rd (uniq j k 1) x * σ.U i j 1 x)
        - (σ.B i k 1 x - σ.U i k 1 x) * (σ.rd (uniq j k 1) x * σ.U i k 1 x) := fun x => by
    ring
  have hB : ∀ m w, i ≠ m → ∀ W : (Fin σ.n → Bool) → ℝ, W = σ.U i w 1 → i ≠ w →
      |σ.EH (fun x => (σ.B i m 1 x - σ.U i m 1 x) * (σ.rd (uniq j k 1) x * W x))| ≤
        15072 * σ.t ^ ((1 : ℝ) / 2) := by
    rintro m w him W rfl hiw
    exact hK₁ i m j k him hij hik hjk 1 1 _ (σ.monotone_U i w 1) (σ.U_mem_Icc ht i w 1)
      (hc i w 1)
  have hB₁ := abs_le.1 (hB j j hij _ rfl hij)
  have hB₂ := abs_le.1 (hB j k hij _ rfl hik)
  have hB₃ := abs_le.1 (hB k j hik _ rfl hij)
  have hB₄ := abs_le.1 (hB k k hik _ rfl hik)
  rw [σ.EH_congr hid, σ.EH_sub, σ.EH_add, σ.EH_add, σ.EH_sub]
  linarith [hB₁.1, hB₂.2, hB₃.2, hB₄.1,
    le_rpow σ.t_pos ht (by norm_num : (1 : ℝ) / 2 ≤ 1)]

/-- The two extra terms together. -/
theorem abs_tie_extra_sub_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k →
    j ≠ k →
      |price σ i j k 1 0 1 + price σ i j k 1 2 1 -
        σ.EH (fun x => σ.rd (uniq j k 1) x * (σ.U i j 1 x * (1 - σ.U i j 1 x)))| ≤
          733 * σ.t ^ ((1 : ℝ) / 4) := by
  filter_upwards [EH_uniq_mul_U_sub_U_sq_le, EH_abs_sum_U_sub_one_le, eventually_E_H_bounds,
    eventually_t_le_one] with σ hK₂ hK₃ hH ht i j k hij hik hjk
  have ht0 := σ.t_pos
  have hH0 : 0 < bernExp σ.p σ.H := lt_of_lt_of_le (by positivity) hH.1
  set D := σ.rd (uniq j k 1)
  have hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1 := fun x => uniq_mem_Icc j k 1 (σ.f x)
  have hU : ∀ a x, 0 ≤ σ.U i j a x ∧ σ.U i j a x ≤ 1 := σ.U_mem_Icc ht i j
  -- the rearrangement: a Cauchy–Schwarz term and a sum term
  have hsplit : price σ i j k 1 0 1 + price σ i j k 1 2 1 -
      σ.EH (fun x => D x * (σ.U i j 1 x * (1 - σ.U i j 1 x))) =
      σ.EH (fun x => D x * σ.U i j 1 x * (∑ a, σ.U i j a x - 1)) -
        σ.EH (fun x => (σ.U i j 0 x + σ.U i j 2 x) * (D x * (σ.U i j 1 x - σ.U i k 1 x))) := by
    simp only [price, ← σ.EH_add, ← σ.EH_sub]
    exact σ.EH_congr fun x => by rw [Fin.sum_univ_three]; ring
  -- the Cauchy–Schwarz term
  have hCS : σ.EH (fun x => (σ.U i j 0 x + σ.U i j 2 x) *
      (D x * (σ.U i j 1 x - σ.U i k 1 x))) ^ 2 ≤ 4 * 62400 * σ.t ^ ((1 : ℝ) / 2) := by
    have h₄ : σ.EH (fun x => (σ.U i j 0 x + σ.U i j 2 x) ^ 2) ≤ 4 :=
      (σ.EH_mono fun x => by nlinarith [hU 0 x, hU 2 x]).trans (σ.EH_const hH0 4).le
    have hg : σ.EH (fun x => (D x * (σ.U i j 1 x - σ.U i k 1 x)) ^ 2) ≤
        62400 * σ.t ^ ((1 : ℝ) / 2) :=
      (σ.EH_mono fun x => by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (hD x).1 (hD x).2 two_ne_zero)
          (sq_nonneg _)).trans (hK₂ i j k hij hik hjk)
    calc _ ≤ _ := σ.EH_mul_sq_le _ _
      _ ≤ 4 * (62400 * σ.t ^ ((1 : ℝ) / 2)) :=
          mul_le_mul h₄ hg (σ.EH_nonneg fun x => sq_nonneg _) zero_le_four
      _ = _ := by ring
  have hT₁ := abs_le_of_sq_le_mul_rpow (by positivity) ht0 hCS
  rw [show (1 : ℝ) / 2 / 2 = 1 / 4 by norm_num] at hT₁
  have hsqrt : √(4 * 62400) ≤ 500 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  replace hT₁ := hT₁.trans (mul_le_mul_of_nonneg_right hsqrt (Real.rpow_nonneg ht0.le _))
  -- the sum term
  have hT₂ : |σ.EH (fun x => D x * σ.U i j 1 x * (∑ a, σ.U i j a x - 1))| ≤
      233 * σ.t ^ ((1 : ℝ) / 4) :=
    (σ.abs_EH_le _).trans ((σ.EH_mono fun x => by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_mul_le_one
        (abs_le_one_of_mem_Icc (hD x)) (abs_le_one_of_mem_Icc (hU 1 x)))).trans
      ((hK₃ i j hij).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge ht0 ht (by norm_num)) (by norm_num))))
  rw [hsplit]
  rw [abs_le] at hT₁ hT₂ ⊢
  constructor <;> linarith

theorem abs_EH_uniq_mul_U_eq_sub_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j →
    i ≠ k → j ≠ k →
      |σ.EH (fun x => σ.rd (uniq j k 1) x * σ.U i j 1 x) - σ.s ^ 2| ≤
        17184 * σ.t ^ ((1 : ℝ) / 2) := by
  filter_upwards [abs_EH_uniq_mul_U_sub_singleExp_le] with σ hK i j k hij hik hjk
  have h := hK i j j k hij hij hik hjk 1 1
  rwa [singleExp_congr σ.s (ψ := fun y => cmpBit j k 1 y * cmpBit i j 1 y) fun y hy => by
    rw [uniq_eq_cmpBit_of_isSingle hjk 1 hy, flag_eq_cmpBit_of_isSingle 1 hy],
    singleExp_allTie σ.s hij hik hjk] at h

theorem abs_EH_uniq_sub_le : ∀ᶠ σ in smallT, ∀ j k : Fin 3, j ≠ k →
    |σ.EH (σ.rd (uniq j k 1)) - σ.s| ≤ 2112 * σ.t := by
  filter_upwards [abs_EH_rd_sub_singleExp_le] with σ hK j k hjk
  have h := hK (uniq j k 1) fun y => abs_le_one_of_mem_Icc (uniq_mem_Icc j k 1 y)
  rwa [singleExp_congr σ.s (ψ := cmpBit j k 1) fun y hy => uniq_eq_cmpBit_of_isSingle hjk 1 hy,
    singleExp_cmpBit_eq σ.s hjk] at h

end Tie

/-! ### The tie variance bound -/

/-- (10) **The tie variance bound.** -/
theorem EH_uniq_mul_U_sub_sq_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j →
    i ≠ k → j ≠ k → σ.EH (fun x => σ.rd (uniq j k 1) x * (σ.U i j 1 x - σ.s) ^ 2) ≤
      2 ^ 36 * σ.t ^ ((1 : ℝ) / 4) := by
  filter_upwards [Tie.price_sum_le, Tie.abs_extreme_prices_sub_le, Tie.abs_tie_extra_sub_le,
    Tie.abs_EH_uniq_mul_U_eq_sub_le, Tie.abs_EH_uniq_sub_le, eventually_t_le_one]
    with σ hK₁ hK₂ hK₃ hK₄ hK₅ ht i j k hij hik hjk
  have ht0 := σ.t_pos
  have hs0 := σ.s_pos
  have hs1 : 0 ≤ 1 - 2 * σ.s ∧ 1 - 2 * σ.s ≤ 1 := ⟨by linarith [σ.s_lt], by linarith⟩
  have hs2 : σ.s ^ 2 ≤ 1 := pow_le_one₀ hs0.le (by linarith [σ.s_lt])
  -- every error term is `O(t^(1/4))`
  have hq : σ.t ^ ((1 : ℝ) / 2) ≤ σ.t ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_ge ht0 ht (by norm_num)
  have hτ : 0 ≤ σ.t ^ ((1 : ℝ) / 4) := by positivity
  -- the prices: all ten, the two extremes, and the two extra terms
  have h₁ := hK₁ i j k hij hik hjk
  simp only [Tie.sum_map_doubleReports] at h₁
  have h₁' := Tie.le_rpow ht0 ht (by norm_num : (1 : ℝ) / 4 ≤ 1)
  have hL := (abs_le.1 (hK₂ i j k hij hik hjk 0 2 (by decide) (by decide) (by decide))).1
  have hU := (abs_le.1 (hK₂ i j k hij hik hjk 2 0 (by decide) (by decide) (by decide))).1
  have h₃ := (abs_le.1 (hK₃ i j k hij hik hjk)).2
  have hid : 2 * (nameBelow σ.s - ((1 - σ.s) / 2) ^ 2) =
      doubleWeight σ.s + σ.s ^ 2 * (1 - σ.s) := by
    unfold nameBelow doubleWeight
    ring
  -- completing the square, with `E_H[D₌ Uᵢⱼ⁼] = s² + O(√t)` and `E_H[D₌] = s + O(t)`
  set D := σ.rd (uniq j k 1)
  have e : σ.EH (fun x => D x * (σ.U i j 1 x - σ.s) ^ 2) =
      (1 - 2 * σ.s) * σ.EH (fun x => D x * σ.U i j 1 x) -
        σ.EH (fun x => D x * (σ.U i j 1 x * (1 - σ.U i j 1 x))) + σ.s ^ 2 * σ.EH D := by
    rw [← σ.EH_const_mul, ← σ.EH_const_mul, ← σ.EH_sub, ← σ.EH_add]
    exact σ.EH_congr fun x => by ring
  have m₄ : (1 - 2 * σ.s) * (σ.EH (fun x => D x * σ.U i j 1 x) - σ.s ^ 2) ≤
      17184 * σ.t ^ ((1 : ℝ) / 4) :=
    (mul_le_mul_of_nonneg_left ((abs_le.1 (hK₄ i j k hij hik hjk)).2.trans
      (mul_le_mul_of_nonneg_left hq (by norm_num))) hs1.1).trans
      (mul_le_of_le_one_left (by positivity) hs1.2)
  have m₅ : σ.s ^ 2 * (σ.EH D - σ.s) ≤ 2112 * σ.t ^ ((1 : ℝ) / 4) :=
    (mul_le_mul_of_nonneg_left ((abs_le.1 (hK₅ j k hjk)).2.trans
      (mul_le_mul_of_nonneg_left h₁' (by norm_num))) (sq_nonneg _)).trans
      (mul_le_of_le_one_left (by positivity) hs2)
  rw [e]
  linarith

end PosetLaws.Undecidability.IntegerTest
