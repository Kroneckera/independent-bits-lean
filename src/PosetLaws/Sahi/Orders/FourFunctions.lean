/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Sahi.Orders.SmallerExponent
public import PosetLaws.Sahi.Payment

/-!
# Four increasing functions of independent bits

For four nonnegative increasing functions of independent bits, `E₄^(q)(f₀, f₁, f₂, f₃) ≥ 0` for all
`1/3 ≤ q ≤ 1` (`sahiPower_four_nonneg`), in particular for four increasing events
(`sahiPower_four_indicator_nonneg`).

By `sahiPower_bernWeight_nonneg_of_forall` the exponent `q = 1/3` is enough. There the partition
into four blocks has the weight zero, and for every law `81 E₄^(1/3)` is the sum of
`20 E₃(f_k f_l, f_i, f_j) + 8 E[f_k f_l] Cov(f_i, f_j)` over the six pairs `i, j` with the other two
indices `k, l`. Each of the six terms is nonnegative, since one pair pays a third
(`neg_third_mul_cov_le_sahiThree`).

See `GUIDE.md` §13.
-/

@[expose] public section

namespace PosetLaws.Sahi

open Finset Finpartition BernoulliCube PosetLaws.Laws

/-- A set with four elements has fifteen partitions. -/
private theorem weightedSum_fin_four (w : ℕ → ℝ) (a : Finset (Fin 4) → ℝ) :
    weightedSum w a univ = w 1 * a {0, 1, 2, 3} +
      w 2 * (a {0, 1, 2} * a {3} + a {0, 1, 3} * a {2} + a {0, 2, 3} * a {1} +
        a {1, 2, 3} * a {0} + a {0, 1} * a {2, 3} + a {0, 2} * a {1, 3} + a {0, 3} * a {1, 2}) +
      w 3 * (a {0, 1} * a {2} * a {3} + a {0, 2} * a {1} * a {3} + a {0, 3} * a {1} * a {2} +
        a {1, 2} * a {0} * a {3} + a {1, 3} * a {0} * a {2} + a {2, 3} * a {0} * a {1}) +
      w 4 * (a {0} * a {1} * a {2} * a {3}) := by
  have hp : ({1, 2, 3} : Finset (Fin 4)).powerset =
      {∅, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}, {1, 2, 3}} := by decide
  have h1 : ({1, 2, 3} : Finset (Fin 4)) \ {1} = {2, 3} := by decide
  have h2 : ({1, 2, 3} : Finset (Fin 4)) \ {2} = {1, 3} := by decide
  have h3 : ({1, 2, 3} : Finset (Fin 4)) \ {3} = {1, 2} := by decide
  have h12 : ({1, 2, 3} : Finset (Fin 4)) \ {1, 2} = {3} := by decide
  have h13 : ({1, 2, 3} : Finset (Fin 4)) \ {1, 3} = {2} := by decide
  have h23 : ({1, 2, 3} : Finset (Fin 4)) \ {2, 3} = {1} := by decide
  rw [show (univ : Finset (Fin 4)) = insert 0 {1, 2, 3} from rfl,
    weightedSum_insert_eq_sum_block (by decide), hp]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton, sdiff_empty, sdiff_self, h1, h2, h3, h12, h13, h23, insert_empty_eq,
    weightedSum_triple (by decide) (by decide) (by decide), weightedSum_pair (by decide),
    weightedSum_pair (by decide), weightedSum_pair (by decide), weightedSum_singleton,
    weightedSum_singleton, weightedSum_singleton]
  simp only [bot_eq_empty, weightedSum_empty]
  ring

/-- **The exponent one third**: `81 E₄^(1/3)` is a sum over the six pairs of functions, for every
law. -/
private theorem sahiPower_third_fin_four {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (f : Fin 4 → Ω → ℝ)
    {t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (ht : ∀ i j k l, t i j k l =
      20 * sahiThree μ (f k * f l) (f i) (f j) + 8 * (mean μ (f k * f l) * cov μ (f i) (f j))) :
    sahiPower (1 / 3) μ f =
      (t 0 1 2 3 + t 0 2 1 3 + t 0 3 1 2 + t 1 2 0 3 + t 1 3 0 2 + t 2 3 0 1) / 81 := by
  have hw : countWeight (1 / 3 : ℝ) 2 = -(2 / 3) ∧ countWeight (1 / 3 : ℝ) 3 = 2 / 9 ∧
      countWeight (1 / 3 : ℝ) 4 = 0 := by
    norm_num [countWeight_succ]
  have hb : blockWeight (1 / 3 : ℝ) 2 = 2 / 3 ∧ blockWeight (1 / 3 : ℝ) 3 = 10 / 9 ∧
      blockWeight (1 / 3 : ℝ) 4 = 80 / 27 := by
    norm_num [blockWeight_succ]
  rw [sahiPower, sahiPowerSum, weightedSum_fin_four, countWeight_one, hw.1, hw.2.1, hw.2.2]
  simp +decide only [prod_insert, prod_singleton, card_insert_of_notMem, card_singleton,
    mem_insert, mem_singleton, Nat.reduceAdd, blockWeight_one, hb.1, hb.2.1, hb.2.2, one_mul, ht,
    sahiThree, cov]
  ring_nf

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {q : ℝ}

/-- The exponent one third for four functions of independent bits. -/
private theorem sahiPower_third_nonneg (hp : IsBias p) {f : Fin 4 → (ι → Bool) → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf : ∀ i, Monotone (f i)) :
    0 ≤ sahiPower (1 / 3) (bernWeight p) f := by
  have key : ∀ i j k l : Fin 4, 0 ≤ 20 * sahiThree (bernWeight p) (f k * f l) (f i) (f j) +
      8 * (mean (bernWeight p) (f k * f l) * cov (bernWeight p) (f i) (f j)) := by
    intro i j k l
    have h1 := neg_third_mul_cov_le_sahiThree hp ((hf k).mul (hf l) (hf0 k) (hf0 l)) (hf i)
      (hf j) (mul_nonneg (hf0 k) (hf0 l)) (hf0 i) (hf0 j)
    have h2 : 0 ≤ bernExp p (f k * f l) * bernCov p (f i) (f j) :=
      mul_nonneg (bernExp_nonneg hp (mul_nonneg (hf0 k) (hf0 l))) (bernCov_nonneg hp (hf i) (hf j))
    rw [mean_bernWeight, cov_bernWeight]
    linarith
  rw [sahiPower_third_fin_four _ _ fun _ _ _ _ => rfl]
  have := key 0 1 2 3
  have := key 0 2 1 3
  have := key 0 3 1 2
  have := key 1 2 0 3
  have := key 1 3 0 2
  have := key 2 3 0 1
  positivity

/-- **Four functions, from one third on.** For `1/3 ≤ q ≤ 1` and nonnegative increasing functions
of independent bits, `E₄^(q)(f₀, f₁, f₂, f₃) ≥ 0`. -/
theorem sahiPower_four_nonneg (hp : IsBias p) (hq : q ∈ Set.Icc (1 / 3 : ℝ) 1)
    {f : Fin 4 → (ι → Bool) → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf : ∀ i, Monotone (f i)) :
    0 ≤ sahiPower q (bernWeight p) f :=
  sahiPower_bernWeight_nonneg_of_forall hp (by linarith [hq.1]) hq.2 hq.1
    (fun _ => sahiPower_third_nonneg hp) hf0 hf

/-- **Four events, from one third on.** For `1/3 ≤ q ≤ 1` and four increasing events of independent
bits, `E₄^(q) ≥ 0`. -/
theorem sahiPower_four_indicator_nonneg (hp : IsBias p) (hq : q ∈ Set.Icc (1 / 3 : ℝ) 1)
    {A : Fin 4 → Set (ι → Bool)} (hA : ∀ i, IsUpperSet (A i)) :
    0 ≤ sahiPower q (bernWeight p) fun i => (A i).indicator 1 :=
  sahiPower_four_nonneg hp hq (fun i => Set.indicator_one_nonneg (A i))
    fun i => (hA i).monotone_indicator_one

end PosetLaws.Sahi
