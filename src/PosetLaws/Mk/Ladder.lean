/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Inner

/-!
# The ladder describes the region, for every number of colors

Let `k ≥ 2`, and let `ν` be a law on the star `Mₖ`. The rungs `Q n ν`, `n ≥ 2`, are polynomials in
the masses (`Mk.Q`): `Q 2 = H`, `Q 3 = (s + w) H - e₃`, and so on.

Statements in words:
* `ν` lies in the region `I_k` if and only if `Q n ν ≥ 0` for all `n ≥ 2`
  (`mem_regionI_iff_forall_Q_nonneg`);
* consequently the three open statements about the star `Mₖ` for all `k` are equivalent: every
  rung is nonnegative on every finite image law, the finite image laws are exactly `I_k`, and their
  closure is `I_k` (`ladderConjecture_iff_finiteImageLawsConjecture`,
  `closureFiniteImageLawsConjecture_iff_finiteImageLawsConjecture`). One inclusion,
  `I_k ⊆ 𝓕(Mₖ)`, is known for every `k`.

The proof: `m = max s w` is the limit of the quotients `u (j + 1) / u j`, `u j = ∑ i, sⁱ w^(j-i)`,
and `m · u j ≤ u (j + 1)`.
The mathematics is in *Monotone Functions of Independent Bits*, the chapter on proofs by counting.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset Filter Topology

variable {k : ℕ} {ν : Mk k → ℝ} {s w : ℝ}

/-- `u j / u (j + i)` tends to `(1 / m) ^ i`, `m = max s w > 0`. -/
theorem tendsto_u_div_u (hs : 0 ≤ s) (hw : 0 ≤ w) (hm : 0 < max s w) (i : ℕ) :
    Tendsto (fun j => Mk.u j s w / Mk.u (j + i) s w) atTop
      (𝓝 ((max s w)⁻¹ ^ i)) := by
  set m := max s w with hmdef
  have hu : ∀ j, 0 < Mk.u j s w := fun j =>
    (pow_pos hm j).trans_le (max_pow_le_u hs hw j)
  -- one step: `m u j ≤ u (j + 1) ≤ m (1 + 1 / (j + 1)) u j`
  have h1 : Tendsto (fun j => Mk.u (j + 1) s w / Mk.u j s w) atTop (𝓝 m) := by
    have h0 : Tendsto (fun j : ℕ => m + m * (1 / ((j : ℝ) + 1))) atTop (𝓝 m) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul m).const_add m
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun j => ?_)
      fun j => ?_
    · rw [le_div_iff₀ (hu j)]
      simpa using max_pow_mul_u_le hs hw 1 j
    · have h2 := succ_mul_min_pow_le_u hs hw j
      have h3 : min s w ^ (j + 1) ≤ m * (1 / ((j : ℝ) + 1)) * Mk.u j s w := by
        have hj : 0 < (j : ℝ) + 1 := by positivity
        rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hj, pow_succ']
        calc min s w * min s w ^ j * ((j : ℝ) + 1) = min s w * (((j : ℝ) + 1) * min s w ^ j) := by
              ring
          _ ≤ m * Mk.u j s w := mul_le_mul min_le_max h2
              (mul_nonneg hj.le (pow_nonneg (le_min hs hw) _)) hm.le
      rw [div_le_iff₀ (hu j), u_succ_max, add_mul]
      exact add_le_add_right h3 _
  have h2 : Tendsto (fun j => Mk.u j s w / Mk.u (j + 1) s w) atTop (𝓝 m⁻¹) := by
    simpa only [inv_div] using h1.inv₀ hm.ne'
  induction i with
  | zero => simp [div_self (hu _).ne']
  | succ i ih =>
    have h3 := ih.mul (h2.comp (tendsto_add_atTop_nat i))
    rw [← pow_succ] at h3
    refine h3.congr fun j => ?_
    rw [Function.comp_apply, add_assoc, div_mul_div_cancel₀ (hu _).ne']

/-- If `e 2` vanishes, then all higher elementary symmetric functions vanish. -/
theorem e_eq_zero_of_e_two_eq_zero (hν : ∀ v, 0 ≤ ν v) (h : Mk.e 2 ν = 0) {j : ℕ}
    (hj : 2 ≤ j) : Mk.e j ν = 0 := by
  have hc := card_support_lt_of_e_eq_zero hν h
  refine sum_eq_zero fun S hS => ?_
  by_contra hne
  have hS' : S ⊆ univ.filter fun i => ν (.atom i) ≠ 0 := fun i hi =>
    mem_filter.2 ⟨mem_univ i, prod_ne_zero_iff.1 hne i hi⟩
  have := card_le_card hS'
  rw [(mem_powersetCard.1 hS).2] at this
  omega

/-- **The ladder describes the region**: for `k ≥ 2` a law on `Mₖ` lies in `I_k` if and only if all
rungs `Q n`, `n ≥ 2`, are nonnegative on it. -/
theorem mem_regionI_iff_forall_Q_nonneg (hk : 2 ≤ k) (hν : ν ∈ simplex (Mk k)) :
    ν ∈ Mk.regionI k ↔ ∀ n, 2 ≤ n → 0 ≤ Mk.Q n ν := by
  have hs := hν.1 .bot
  have hw := hν.1 .top
  have he := e_nonneg hν.1
  rcases (hs.trans (le_max_left _ (ν .top))).eq_or_lt with hm | hm
  · -- both poles are empty
    have hb : ν .bot = 0 := le_antisymm (hm ▸ le_max_left _ _) hs
    have ht : ν .top = 0 := le_antisymm (hm ▸ le_max_right _ _) hw
    have h2 : 0 ≤ Mk.H ν → Mk.e 2 ν = 0 := fun hH => by
      rw [Mk.H, hb, zero_mul, zero_sub] at hH
      exact le_antisymm (neg_nonneg.1 hH) (he 2)
    constructor
    · rintro ⟨-, hH, -⟩ n -
      rw [Mk.Q, Mk.H, hb, h2 hH, sum_eq_zero fun j hj => by
        rw [e_eq_zero_of_e_two_eq_zero hν.1 (h2 hH)
          ((by omega : 2 ≤ 3).trans (mem_Icc.1 hj).1), mul_zero]]
      simp
    · intro h
      have hH : 0 ≤ Mk.H ν := Q_two ν ▸ h 2 le_rfl
      refine ⟨hν, hH, ?_⟩
      -- one of the at least two colors is empty
      obtain ⟨i, hi⟩ : ∃ i, ν (.atom i) = 0 := by
        by_contra! hcon
        have := card_support_lt_of_e_eq_zero hν.1 (h2 hH)
        rw [filter_true_of_mem fun i _ => hcon i, card_univ, Fintype.card_fin] at this
        omega
      rw [← hm, prod_eq_zero (mem_univ i) (by rw [hi, zero_add]), zero_pow (by omega)]
  · set m := max (ν .bot) (ν .top) with hmdef
    have hu : ∀ j, 0 < Mk.u j (ν .bot) (ν .top) := fun j =>
      (pow_pos hm j).trans_le (max_pow_le_u hs hw j)
    have hslack := pow_sub_prod_add_atom hk hν.2 (max_choice (ν .bot) (ν .top)) hm
    constructor
    · rintro ⟨-, hH, hprod⟩ n hn
      have h1 : ∑ j ∈ Icc 3 k, Mk.e j ν / m ^ (j - 2) ≤ Mk.H ν :=
        sub_nonneg.1 ((mul_nonneg_iff_of_pos_left (pow_pos hm _)).1
          (hslack ▸ sub_nonneg.2 hprod))
      refine sub_nonneg.2 (le_trans ?_ (mul_le_mul_of_nonneg_left h1 (hu (n - 2)).le))
      rw [mul_sum]
      refine (sum_le_sum fun j hj => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc_right (min_le_left k n)) fun j _ _ => mul_nonneg (hu _).le
          (div_nonneg (he j) (pow_pos hm _).le))
      obtain ⟨h3, hj⟩ := mem_Icc.1 hj
      have h4 := max_pow_mul_u_le hs hw (j - 2) (n - j)
      rw [show n - j + (j - 2) = n - 2 by omega] at h4
      rw [mul_div_assoc', le_div_iff₀ (pow_pos hm _), mul_right_comm, mul_comm (Mk.u _ _ _)]
      exact mul_le_mul_of_nonneg_right h4 (he j)
    · intro h
      have hH : 0 ≤ Mk.H ν := Q_two ν ▸ h 2 le_rfl
      refine ⟨hν, hH, sub_nonneg.1 ?_⟩
      rw [hslack]
      refine mul_nonneg (pow_pos hm _).le (sub_nonneg.2 ?_)
      -- divide `Q (n + k) ≥ 0` by `u (n + k - 2)` and let `n` tend to infinity
      have hlim : Tendsto (fun n => ∑ j ∈ Icc 3 k, Mk.u (n + k - j) (ν .bot) (ν .top) /
          Mk.u (n + k - 2) (ν .bot) (ν .top) * Mk.e j ν) atTop
          (𝓝 (∑ j ∈ Icc 3 k, Mk.e j ν / m ^ (j - 2))) := by
        refine tendsto_finsetSum _ fun j hj => ?_
        obtain ⟨h3, hj⟩ := mem_Icc.1 hj
        have h1 := ((tendsto_u_div_u hs hw hm (j - 2)).comp
          (tendsto_add_atTop_nat (k - j))).mul_const (Mk.e j ν)
        rw [div_eq_inv_mul, ← inv_pow]
        refine h1.congr fun n => ?_
        rw [Function.comp_apply, show n + (k - j) + (j - 2) = n + k - 2 by omega,
          show n + (k - j) = n + k - j by omega]
      refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
      have h1 := h (n + k) (by omega)
      rw [Mk.Q, min_eq_left (Nat.le_add_left k n), sub_nonneg] at h1
      simp only [div_mul_eq_mul_div, ← sum_div]
      rw [div_le_iff₀ (hu _)]
      exact h1.trans_eq (mul_comm _ _)

/-- **The ladder conjecture is equivalent to the main conjecture** on the star posets. -/
theorem ladderConjecture_iff_finiteImageLawsConjecture :
    Mk.LadderConjecture ↔ Mk.FiniteImageLawsConjecture := by
  constructor
  · intro h k hk
    refine Set.Subset.antisymm (fun ν hν => ?_) (regionI_subset_finiteImageLaws k)
    exact (mem_regionI_iff_forall_Q_nonneg hk (finiteImageLaws_subset_simplex _ hν)).2
      fun n hn => h k hk n hn ν hν
  · intro h k hk n hn ν hν
    exact (mem_regionI_iff_forall_Q_nonneg hk (finiteImageLaws_subset_simplex _ hν)).1
      (h k hk ▸ hν) n hn

/-- **The closure form is equivalent to the main conjecture**: if every limit of finite image laws
lies in `I_k`, then the finite image laws are exactly `I_k`. -/
theorem closureFiniteImageLawsConjecture_iff_finiteImageLawsConjecture :
    Mk.ClosureFiniteImageLawsConjecture ↔ Mk.FiniteImageLawsConjecture :=
  ⟨fun h k hk => Set.Subset.antisymm (subset_closure.trans (h k hk).subset)
    (regionI_subset_finiteImageLaws k),
    Mk.closureFiniteImageLawsConjecture_of_finiteImageLawsConjecture⟩

end PosetLaws.Mk
