/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Region

/-!
# The balance `o H - e₃` of masses on the star

For masses `ν` on the star write `o = ν ⊥`, `w = ν ⊤` and `H = o w - e₂`. This module treats the
balance `o H - e₃` as an algebraic expression in the masses:
* the elementary symmetric functions are homogeneous (`e_const_mul`), vanish beyond the number of
  the colors with nonzero mass (`e_eq_zero_of_card_support_lt`), and split by the participation of a
  color (`e_succ_eq_add`);
* for at most three colors and total mass one, `o H = e₃` has the product form
  `o ∏ᵢ (o + νᵢ) = o ^ k` (`bot_mul_H_eq_e_three_iff`);
* `balance_of_move`: the balance along a segment on which `⊥` moves to a color `i`, and the other
  colors move to `⊤`.

See `GUIDE.md` §3.9–§3.12.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset

variable {k : ℕ}

/-- The elementary symmetric functions see only the masses of the colors. -/
theorem e_congr {ν μ : Mk k → ℝ} (h : ∀ i, ν (.atom i) = μ (.atom i)) (j : ℕ) :
    Mk.e j ν = Mk.e j μ :=
  sum_congr rfl fun _ _ => prod_congr rfl fun i _ => h i

/-- The elementary symmetric functions are homogeneous. -/
theorem e_const_mul (ν : Mk k → ℝ) (c : ℝ) (j : ℕ) :
    Mk.e j (fun v => c * ν v) = c ^ j * Mk.e j ν := by
  rw [Mk.e, Mk.e, mul_sum]
  exact sum_congr rfl fun S hS => by rw [prod_mul_distrib, prod_const, (mem_powersetCard.1 hS).2]

/-- If fewer than `j` colors have nonzero mass, then `e_j` vanishes. -/
theorem e_eq_zero_of_card_support_lt {ν : Mk k → ℝ} {j : ℕ} (h : #{i | ν (.atom i) ≠ 0} < j) :
    Mk.e j ν = 0 := by
  refine sum_eq_zero fun S hS => ?_
  obtain ⟨i, hiS, hi⟩ : ∃ i ∈ S, i ∉ ({i | ν (.atom i) ≠ 0} : Finset (Fin k)) :=
    not_subset.1 fun hS' => h.not_ge ((mem_powersetCard.1 hS).2 ▸ card_le_card hS')
  exact prod_eq_zero hiS (by simpa using hi)

/-- The elementary symmetric functions split by the participation of the color `i`. -/
theorem e_succ_eq_add (ν : Mk k → ℝ) (i : Fin k) (j : ℕ) :
    Mk.e (j + 1) ν = ν (.atom i) * Mk.e j (Function.update ν (.atom i) 0) +
      Mk.e (j + 1) (Function.update ν (.atom i) 0) := by
  -- without the mass of `i`, only the sets without `i` contribute
  have h0 (n : ℕ) : Mk.e n (Function.update ν (.atom i) 0) =
      ∑ S ∈ (univ.erase i).powersetCard n, ∏ l ∈ S, ν (.atom l) := by
    rw [Mk.e, ← sum_subset (powersetCard_mono (erase_subset i univ)) fun S hS hS' => ?_]
    · exact sum_congr rfl fun S hS => prod_congr rfl fun l hl => Function.update_of_ne
        (by simpa using ne_of_mem_erase ((mem_powersetCard.1 hS).1 hl)) 0 ν
    · have hi : i ∈ S := by
        by_contra hi
        exact hS' (mem_powersetCard.2 ⟨subset_erase.2 ⟨subset_univ S, hi⟩,
          (mem_powersetCard.1 hS).2⟩)
      exact prod_eq_zero hi (Function.update_self ..)
  have hnot (S) (hS : S ∈ (univ.erase i).powersetCard j) : i ∉ S := fun hi =>
    notMem_erase i univ ((mem_powersetCard.1 hS).1 hi)
  rw [h0, h0, Mk.e, ← insert_erase (mem_univ i), powersetCard_succ_insert (notMem_erase i univ),
    sum_union, sum_image, erase_insert (notMem_erase i univ), mul_sum, add_comm]
  · exact congrArg (· + _) (sum_congr rfl fun S hS => prod_insert (hnot S hS))
  · exact fun S hS T hT h => by
      rw [← erase_insert (hnot S (mem_coe.1 hS)), h, erase_insert (hnot T (mem_coe.1 hT))]
  · refine disjoint_left.2 fun S hS hS' => ?_
    obtain ⟨T, -, rfl⟩ := mem_image.1 hS'
    exact notMem_erase i univ ((mem_powersetCard.1 hS).1 (mem_insert_self i T))

/-- `∏ᵢ (t + νᵢ)` for at most three colors of nonzero mass, without subtraction in the exponents. -/
theorem pow_three_mul_prod_add_atom {ν : Mk k → ℝ} (h3 : #{i | ν (.atom i) ≠ 0} ≤ 3) (t : ℝ) :
    t ^ 3 * ∏ i, (t + ν (.atom i)) =
      t ^ k * (t ^ 3 + t ^ 2 * Mk.e 1 ν + t * Mk.e 2 ν + Mk.e 3 ν) := by
  have hk : #{i | ν (.atom i) ≠ 0} ≤ k := card_finset_fin_le _
  -- both sides are the sum of `t ^ (k + 3 - j) * e_j` over all `j < k + 4`
  have h1 : ∑ j ∈ range (k + 1), t ^ (k + 3 - j) * Mk.e j ν =
      ∑ j ∈ range (k + 4), t ^ (k + 3 - j) * Mk.e j ν :=
    sum_subset (range_subset_range.2 (by omega)) fun j _ hj => by
      rw [e_eq_zero_of_card_support_lt (hk.trans_lt (not_lt.1 (mem_range.not.1 hj))), mul_zero]
  have h2 : ∑ j ∈ range 4, t ^ (k + 3 - j) * Mk.e j ν =
      ∑ j ∈ range (k + 4), t ^ (k + 3 - j) * Mk.e j ν :=
    sum_subset (range_subset_range.2 (by omega)) fun j _ hj => by
      rw [e_eq_zero_of_card_support_lt (h3.trans_lt (not_lt.1 (mem_range.not.1 hj))), mul_zero]
  rw [prod_add_atom, mul_sum, sum_congr rfl fun j hj => ?_, h1, ← h2]
  · simp only [sum_range_succ, sum_range_zero, e_zero, Nat.sub_zero, Nat.add_sub_cancel,
      show k + 3 - 1 = k + 2 from rfl, show k + 3 - 2 = k + 1 from rfl]
    ring
  · have hj : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [← mul_assoc, ← pow_add, show 3 + (k - j) = k + 3 - j by omega]

/-- **The product form of the balance.** For masses of sum one with at most three colors and
`o = ν ⊥ ≠ 0`, the equality `o H = e₃` says that `o ∏ᵢ (o + νᵢ) = o ^ k`. -/
theorem bot_mul_H_eq_e_three_iff {ν : Mk k → ℝ} (h1 : ∑ v, ν v = 1)
    (h3 : #{i | ν (.atom i) ≠ 0} ≤ 3) (h0 : ν .bot ≠ 0) :
    ν .bot * Mk.H ν = Mk.e 3 ν ↔ ν .bot * ∏ i, (ν .bot + ν (.atom i)) = ν .bot ^ k := by
  have h := pow_three_mul_prod_add_atom h3 (ν .bot)
  rw [sum_univ_mk, ← e_one] at h1
  have key : ν .bot ^ 2 * (ν .bot * ∏ i, (ν .bot + ν (.atom i)) - ν .bot ^ k) =
      ν .bot ^ k * (Mk.e 3 ν - ν .bot * Mk.H ν) := by
    rw [Mk.H]
    linear_combination h + ν .bot ^ (k + 2) * h1
  rw [← sub_eq_zero (a := ν .bot * ∏ i, _), eq_comm, ← sub_eq_zero (a := Mk.e 3 ν),
    ← mul_right_inj' (pow_ne_zero k h0), ← key, mul_zero, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 h0)]

/-- **The balance along a move.** Let a fraction `u` of the mass `ν` move up by the rule
`⊥, i ↦ i` and `j, ⊤ ↦ ⊤` for the colors `j ≠ i`. Then `o H - e₃` becomes
`(1 - u)² ((o H - e₃) + u e₃')`, where `e₃'` is `e₃` without the color `i`. -/
theorem balance_of_move {ν μ : Mk k → ℝ} {i : Fin k} {u : ℝ}
    (hbot : μ .bot = (1 - u) * ν .bot)
    (hi : μ (.atom i) = ν (.atom i) + u * ν .bot)
    (hj : ∀ j ≠ i, μ (.atom j) = (1 - u) * ν (.atom j))
    (htop : μ .top = ν .top + u * Mk.e 1 (Function.update ν (.atom i) 0)) :
    μ .bot * Mk.H μ - Mk.e 3 μ = (1 - u) ^ 2 *
      (ν .bot * Mk.H ν - Mk.e 3 ν + u * Mk.e 3 (Function.update ν (.atom i) 0)) := by
  have hE (m : ℕ) : Mk.e m (Function.update μ (.atom i) 0) =
      (1 - u) ^ m * Mk.e m (Function.update ν (.atom i) 0) := by
    rw [← e_const_mul]
    refine e_congr (fun j => ?_) m
    by_cases hji : j = i
    · simp [hji]
    · simp [hji, hj j hji]
  rw [Mk.H, Mk.H, e_succ_eq_add μ i 1, e_succ_eq_add μ i 2, e_succ_eq_add ν i 1,
    e_succ_eq_add ν i 2, hE, hE, hE, hbot, hi, htop]
  ring

end PosetLaws.Mk
