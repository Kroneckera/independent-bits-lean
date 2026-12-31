/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# The region `I_k`: symmetric functions, rungs, the product condition at either pole

A law on the star `Mₖ` has the masses `s = ν ⊥` and `w = ν ⊤` at the poles and `aᵢ = ν (atom i)`
at the colors; `e j ν` is the elementary symmetric function of degree `j` of the colors and
`H ν = s w - e 2 ν`. The region `I_k` (`Mk.regionI`) asks for `H ≥ 0` and
`∏ᵢ (M + aᵢ) ≤ M^(k-1)`, where `M = max s w`.

Statements in words:
* for `t ∈ {s, w}`, `t > 0`, the slack of the product condition is
  `t^(k-1) - ∏ᵢ (t + aᵢ) = t^(k-2) (H - ∑_{j=3}^k e_j / t^(j-2))` (`pow_sub_prod_add_atom`; without
  division, and for `t = 0` too: `pow_sub_prod_add_atom_eq_sum`);
* if `e_j = 0`, then fewer than `j` colors have positive mass (`card_support_lt_of_e_eq_zero`);
* the product condition at one pole of positive mass puts the law into `I_k`
  (`mem_regionI_of_prod_add_atom_le`): it passes from the lighter pole to the heavier one, and it
  contains `H ≥ 0`.

The rungs `Q n` of the ladder (`Mk.Q`) contain the polynomials `u j = ∑_{i ≤ j} s^i w^(j-i)`. Here
are their recursions and lower bounds (`u_succ_max`, `max_pow_mul_u_le`, `succ_mul_min_pow_le_u`),
and `Q 2 = H` (`Q_two`).

For three colors `I₃ = {H ≥ 0, a₀ a₁ a₂ ≤ M H}` (`Mk.regionI_three`).
The mathematics is in *Monotone Functions of Independent Bits*, the chapter on five values.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset

variable {k : ℕ}

/-! ### Elementary symmetric functions of the colors -/

/-- `e 0 = 1`. -/
@[simp] theorem e_zero (ν : Mk k → ℝ) : Mk.e 0 ν = 1 := by
  simp [Mk.e]

/-- `e 1` is the total mass of the colors. -/
theorem e_one (ν : Mk k → ℝ) : Mk.e 1 ν = ∑ i, ν (.atom i) := by
  simp [Mk.e, powersetCard_one]

/-- The elementary symmetric functions of nonnegative masses are nonnegative. -/
theorem e_nonneg {ν : Mk k → ℝ} (hν : ∀ v, 0 ≤ ν v) (j : ℕ) : 0 ≤ Mk.e j ν :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => hν _

/-- If `e_j` of nonnegative masses vanishes, then fewer than `j` colors have positive mass. -/
theorem card_support_lt_of_e_eq_zero {ν : Mk k → ℝ} (hν : ∀ v, 0 ≤ ν v) {j : ℕ}
    (h : Mk.e j ν = 0) : #{i | ν (.atom i) ≠ 0} < j := by
  by_contra! hj
  obtain ⟨S, hS, hSj⟩ := exists_subset_card_eq hj
  have h0 := (sum_eq_zero_iff_of_nonneg fun T _ =>
    prod_nonneg fun i (_ : i ∈ T) => hν (.atom i)).1 h S (mem_powersetCard.2 ⟨subset_univ S, hSj⟩)
  obtain ⟨i, hi, hi0⟩ := prod_eq_zero_iff.1 h0
  exact (mem_filter.1 (hS hi)).2 hi0

/-- `e 2` as a sum over the pairs `i < j`. -/
theorem e_two_eq_sum_lt (ν : Mk k → ℝ) :
    Mk.e 2 ν = ∑ ij : Fin k × Fin k with ij.1 < ij.2, ν (.atom ij.1) * ν (.atom ij.2) := by
  unfold Mk.e
  symm
  refine sum_bij (fun ij _ => {ij.1, ij.2}) ?_ ?_ ?_ ?_
  · intro ij h
    simp only [mem_filter, mem_univ, true_and] at h
    simp [mem_powersetCard, card_pair h.ne]
  · rintro ⟨a, b⟩ h ⟨c, d⟩ h' he
    simp only [mem_filter, mem_univ, true_and] at h h'
    have ha : a ∈ ({c, d} : Finset (Fin k)) := he ▸ mem_insert_self _ _
    have hb : b ∈ ({c, d} : Finset (Fin k)) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at ha hb
    ext <;> simp <;> omega
  · intro S hS
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hS).2
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨(x, y), by simpa using h, rfl⟩
    · exact ⟨(y, x), by simpa using h, pair_comm _ _⟩
  · rintro ⟨a, b⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    simp [prod_pair h.ne]

/-- `e 3` as a sum over the triples `i < j < l`. -/
theorem e_three_eq_sum_lt (ν : Mk k → ℝ) :
    Mk.e 3 ν = ∑ t : Fin k × Fin k × Fin k with t.1 < t.2.1 ∧ t.2.1 < t.2.2,
      ν (.atom t.1) * ν (.atom t.2.1) * ν (.atom t.2.2) := by
  unfold Mk.e
  symm
  refine sum_bij (fun t _ => {t.1, t.2.1, t.2.2}) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    exact mem_powersetCard.2 ⟨subset_univ _,
      card_eq_three.2 ⟨a, b, c, h.1.ne, (h.1.trans h.2).ne, h.2.ne, rfl⟩⟩
  · rintro ⟨a, b, c⟩ h ⟨a', b', c'⟩ h' he
    simp only [mem_filter, mem_univ, true_and] at h h'
    have hm : ∀ x, x = a ∨ x = b ∨ x = c ↔ x = a' ∨ x = b' ∨ x = c' := fun x => by
      simpa using Finset.ext_iff.1 he x
    have ha := (hm a).1 (.inl rfl)
    have hb := (hm b).1 (.inr (.inl rfl))
    have hc := (hm c).1 (.inr (.inr rfl))
    simp only [Prod.mk.injEq]
    omega
  · intro S hS
    have hS3 := (mem_powersetCard.1 hS).2
    refine ⟨(S.orderEmbOfFin hS3 0, S.orderEmbOfFin hS3 1, S.orderEmbOfFin hS3 2),
      by simp, ?_⟩
    ext x
    rw [← mem_coe (s := S), ← range_orderEmbOfFin S hS3, Set.mem_range, Fin.exists_fin_succ,
      Fin.exists_fin_two]
    simp [eq_comm (a := x)]
  · rintro ⟨a, b, c⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    rw [prod_insert (by simp [h.1.ne, (h.1.trans h.2).ne]), prod_pair h.2.ne, mul_assoc]

/-! ### The rungs -/

@[simp] theorem u_zero (s w : ℝ) : Mk.u 0 s w = 1 := by
  simp [Mk.u]

theorem u_comm (j : ℕ) (s w : ℝ) : Mk.u j s w = Mk.u j w s :=
  geom_sum₂_comm s w (j + 1)

theorem u_succ_left (s w : ℝ) (j : ℕ) :
    Mk.u (j + 1) s w = w * Mk.u j s w + s ^ (j + 1) :=
  (geom_sum₂_succ_eq s w).trans (add_comm _ _)

theorem u_succ_right (s w : ℝ) (j : ℕ) :
    Mk.u (j + 1) s w = s * Mk.u j s w + w ^ (j + 1) := by
  rw [u_comm, u_succ_left, u_comm]

/-- `u (j + 1) = max s w * u j + min s w ^ (j + 1)`. -/
theorem u_succ_max (s w : ℝ) (j : ℕ) :
    Mk.u (j + 1) s w = max s w * Mk.u j s w + min s w ^ (j + 1) := by
  rcases le_total s w with h | h
  · rw [max_eq_right h, min_eq_left h, u_succ_left]
  · rw [max_eq_left h, min_eq_right h, u_succ_right]

/-- `m ^ i * u j ≤ u (j + i)` for `m = max s w`. -/
theorem max_pow_mul_u_le {s w : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w) (i j : ℕ) :
    max s w ^ i * Mk.u j s w ≤ Mk.u (j + i) s w := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, u_succ_max, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (hs.trans (le_max_left _ _))).trans
      (le_add_of_nonneg_right (pow_nonneg (le_min hs hw) _))

theorem max_pow_le_u {s w : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w) (j : ℕ) :
    max s w ^ j ≤ Mk.u j s w := by
  simpa using max_pow_mul_u_le hs hw j 0

theorem succ_mul_min_pow_le_u {s w : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w) (j : ℕ) :
    ((j : ℝ) + 1) * min s w ^ j ≤ Mk.u j s w := by
  have h0 := le_min hs hw
  induction j with
  | zero => simp
  | succ j ih =>
    rw [u_succ_max, Nat.cast_succ, add_one_mul (j + 1 : ℝ), pow_succ', mul_left_comm]
    gcongr
    exact min_le_max

/-- The rung `Q 2` is `H`. -/
theorem Q_two (ν : Mk k → ℝ) : Mk.Q 2 ν = Mk.H ν := by
  simp [Mk.Q]

/-! ### The product condition -/

/-- `∏ᵢ (t + aᵢ) = ∑_{j ≤ k} t^(k-j) e_j`. -/
theorem prod_add_atom (ν : Mk k → ℝ) (t : ℝ) :
    ∏ i, (t + ν (.atom i)) = ∑ j ∈ range (k + 1), t ^ (k - j) * Mk.e j ν := by
  simp only [add_comm t, prod_add, prod_const, Mk.e, mul_sum]
  rw [← sum_fiberwise_of_maps_to (g := card) (t := range (k + 1)) fun S _ =>
    mem_range_succ_iff.2 (card_finset_fin_le S)]
  refine sum_congr rfl fun j _ => sum_congr (powersetCard_eq_filter ..).symm fun S hS => ?_
  rw [← compl_eq_univ_sdiff, card_compl, Fintype.card_fin, (mem_powersetCard.1 hS).2, mul_comm]

/-- The slack of the product condition at a pole, without division: for `t ∈ {s, w}`,
`t^(k-1) - ∏ᵢ (t + aᵢ) = t^(k-2) H - ∑_{j=3}^k t^(k-j) e_j`. -/
theorem pow_sub_prod_add_atom_eq_sum (hk : 2 ≤ k) {ν : Mk k → ℝ} (h1 : ∑ v, ν v = 1)
    {t : ℝ} (ht : t = ν .bot ∨ t = ν .top) :
    t ^ (k - 1) - ∏ i, (t + ν (.atom i)) =
      t ^ (k - 2) * Mk.H ν - ∑ j ∈ Icc 3 k, t ^ (k - j) * Mk.e j ν := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [sum_univ_mk, ← e_one] at h1
  have hsplit : ∑ j ∈ range (n + 2 + 1), t ^ (n + 2 - j) * Mk.e j ν =
      t ^ (n + 2) + t ^ (n + 1) * Mk.e 1 ν + t ^ n * Mk.e 2 ν +
        ∑ j ∈ Icc 3 (n + 2), t ^ (n + 2 - j) * Mk.e j ν := by
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le 3) (by omega), ← range_eq_Ico,
      sum_range_succ, sum_range_succ, sum_range_one, e_zero, mul_one]
    rfl
  rw [prod_add_atom, hsplit, Mk.H, show n + 2 - 1 = n + 1 from rfl, Nat.add_sub_cancel]
  rcases ht with rfl | rfl <;> linear_combination -(_ : ℝ) ^ (n + 1) * h1

/-- **The slack of the product condition at a pole of positive mass**: for `t ∈ {s, w}`, `t > 0`,
`t^(k-1) - ∏ᵢ (t + aᵢ) = t^(k-2) (H - ∑_{j=3}^k e_j / t^(j-2))`. -/
theorem pow_sub_prod_add_atom (hk : 2 ≤ k) {ν : Mk k → ℝ} (h1 : ∑ v, ν v = 1) {t : ℝ}
    (ht : t = ν .bot ∨ t = ν .top) (ht0 : 0 < t) :
    t ^ (k - 1) - ∏ i, (t + ν (.atom i)) =
      t ^ (k - 2) * (Mk.H ν - ∑ j ∈ Icc 3 k, Mk.e j ν / t ^ (j - 2)) := by
  rw [pow_sub_prod_add_atom_eq_sum hk h1 ht, mul_sub, mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨h3, hjk⟩ := mem_Icc.1 hj
  rw [show k - 2 = k - j + (j - 2) by omega, pow_add, mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero _ ht0.ne')]

/-- **The product condition may be tested at either pole**: if a law satisfies
`∏ᵢ (t + aᵢ) ≤ t^(k-1)` for one positive `t ∈ {s, w}`, then it lies in `I_k`. In particular
`H ≥ 0`, and the condition holds at the heavier pole. -/
theorem mem_regionI_of_prod_add_atom_le (hk : 2 ≤ k) {ν : Mk k → ℝ}
    (hν : ν ∈ simplex (Mk k)) {t : ℝ} (ht : t = ν .bot ∨ t = ν .top) (ht0 : 0 < t)
    (h : ∏ i, (t + ν (.atom i)) ≤ t ^ (k - 1)) : ν ∈ Mk.regionI k := by
  set M := max (ν .bot) (ν .top) with hM
  have htM : t ≤ M := by rcases ht with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  have hM0 : 0 < M := ht0.trans_le htM
  have hMp : M = ν .bot ∨ M = ν .top := max_choice _ _
  -- at the pole `t` the condition says `∑ e_j / t^(j-2) ≤ H`, and the sum does not grow with `t`
  have h1 : ∑ j ∈ Icc 3 k, Mk.e j ν / t ^ (j - 2) ≤ Mk.H ν := by
    have := pow_sub_prod_add_atom hk hν.2 ht ht0
    exact sub_nonneg.1 ((mul_nonneg_iff_of_pos_left (pow_pos ht0 _)).1 (this ▸ sub_nonneg.2 h))
  have h2 : ∑ j ∈ Icc 3 k, Mk.e j ν / M ^ (j - 2) ≤
      ∑ j ∈ Icc 3 k, Mk.e j ν / t ^ (j - 2) :=
    sum_le_sum fun j _ => div_le_div_of_nonneg_left (e_nonneg hν.1 j) (pow_pos ht0 _)
      (pow_le_pow_left₀ ht0.le htM _)
  have h3 : 0 ≤ ∑ j ∈ Icc 3 k, Mk.e j ν / M ^ (j - 2) :=
    sum_nonneg fun j _ => div_nonneg (e_nonneg hν.1 j) (pow_pos hM0 _).le
  refine ⟨hν, h3.trans (h2.trans h1), sub_nonneg.1 ?_⟩
  rw [pow_sub_prod_add_atom hk hν.2 hMp hM0]
  exact mul_nonneg (pow_pos hM0 _).le (sub_nonneg.2 (h2.trans h1))

end PosetLaws.Mk
