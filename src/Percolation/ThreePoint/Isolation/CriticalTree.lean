/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.ReverseHarris.Sharp

/-!
# The exponents of the weighted isolation inequality are sharp

The weighted isolation inequality for three terminals says in particular that
`o ^ 6 ≤ I_a ^ 2 * I_b ^ 3 * I_c ^ 3` for every bond network (`isolProb_weighted`). The exponent of
the root cannot be larger: for every `α > 2` the inequality `o ^ 6 ≤ I_a ^ α * I_b ^ 3 * I_c ^ 3`
fails for the critical trees `criticalTreeLaw 2 n` with two far terminals, for all large `n`
(`eventually_isolProb_criticalTreeLaw_lt`).

With `y = 1 - I_a` and `R = λ / o` one has `I_b = I_c = o (1 + R)`, so the logarithm of
`I_a ^ α * I_b ^ 3 * I_c ^ 3 / o ^ 6` is `α log (1 - y) + 6 log (1 + R) ≤ -α y + 6 R`, and
`y / R → 3`. That the factor `3 / 2` in the reverse Harris inequality is sharp is
`exists_mem_bondLaws_reverseHarris_gt` for two far terminals.
-/

@[expose] public section

open Filter Topology Finset
open scoped Percolation.Partitions

namespace Percolation

/-- A far terminal of the critical tree with two far terminals is isolated when nothing is joined,
and when the root is joined to the other far terminal only. -/
theorem isolProb_criticalTreeLaw_two_some (n : ℕ) (i : Fin 2) :
    isolProb (criticalTreeLaw 2 n) (some i) =
      criticalTreeLaw 2 n ⊥ + criticalTreeLaw 2 n (Setoid.block {none, some i}) := by
  have hother : ∃ j, j ≠ i ∧ ∀ k : Option (Fin 2), k = none ∨ k = some i ∨ k = some j := by
    revert i
    decide
  obtain ⟨j, hj, hall⟩ := hother
  have hset : {π : Setoid (Option (Fin 2)) | ∀ k, π (some i) k → k = some i} =
      Set.Iic (Setoid.block {none, some j}) := by
    ext π
    constructor
    · intro h x y hxy
      by_cases hx : x = some i
      · subst hx
        exact .inl (h y hxy).symm
      by_cases hy : y = some i
      · subst hy
        exact .inl (h x (π.symm' hxy))
      exact .inr ⟨by simpa [hx] using hall x, by simpa [hy] using hall y⟩
    · intro h k hk
      rcases h hk with h | ⟨h, -⟩
      · exact h.symm
      · simp [hj.symm] at h
  rw [isolProb_def, hset, lawProb_Iic_block_pair (Option.some_ne_none j).symm,
    criticalTreeLaw_block_eq n i j]

/-- **The exponent `2` of the root is sharp.** For `α > 2` and all large `n` the critical tree with
two far terminals violates `o ^ 6 ≤ I_a ^ α * I_b ^ 3 * I_c ^ 3`. -/
theorem eventually_isolProb_criticalTreeLaw_lt {α : ℝ} (hα : 2 < α) :
    ∀ᶠ n in atTop, isolProb (criticalTreeLaw 2 n) none ^ α *
        isolProb (criticalTreeLaw 2 n) (some 0) ^ 3 *
          isolProb (criticalTreeLaw 2 n) (some 1) ^ 3 < criticalTreeLaw 2 n ⊥ ^ 6 := by
  set y : ℕ → ℝ := fun n => 1 - isolProb (criticalTreeLaw 2 n) none with hy
  set R : ℕ → ℝ := fun n =>
    criticalTreeLaw 2 n (Setoid.block {none, some 0}) / criticalTreeLaw 2 n ⊥ with hR
  have hpos := fun n => criticalTreeLaw_pos (m := 2) n 0
  have hRpos : ∀ n, 0 < R n := fun n => div_pos (hpos n).2 (hpos n).1
  have hy0 : y 0 = 3 / 4 := by
    rw [hy]
    simp only [criticalTreeLaw_zero, isolProb_fairStarLaw]
    norm_num
  -- `n y → 4` and `n R → 4 / 3`
  have hylim := tendsto_natCast_mul_reach (y := y) (by rw [hy0]; norm_num) (by rw [hy0]; norm_num)
    fun n => criticalTreeLaw_reach_succ n
  have hRlim := tendsto_natCast_mul_ratio (m := 2) (by norm_num) (R := R) (hRpos 0)
    fun n => by simpa using criticalTreeLaw_ratio_succ (m := 2) n 0
  have hlim : Tendsto (fun n : ℕ => 6 * (n * R n) - α * (n * y n)) atTop
      (𝓝 (6 * (4 / (2 * 2 - 1)) - α * 4)) := (hRlim.const_mul 6).sub (hylim.const_mul α)
  have hneg : 6 * (4 / (2 * 2 - 1)) - α * 4 < (0 : ℝ) := by norm_num; linarith
  filter_upwards [hlim.eventually (gt_mem_nhds hneg), eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hlt : 6 * R n < α * y n := by
    refine lt_of_mul_lt_mul_left ?_ hn0'.le
    linarith
  have hI : isolProb (criticalTreeLaw 2 n) none = 1 - y n := by simp [hy]
  have hb : ∀ i : Fin 2, isolProb (criticalTreeLaw 2 n) (some i) =
      criticalTreeLaw 2 n ⊥ * (1 + R n) := fun i => by
    rw [isolProb_criticalTreeLaw_two_some, criticalTreeLaw_block_eq n i 0, hR]
    field_simp [(hpos n).1.ne']
  have hI0 : 0 < 1 - y n := by
    have hnn := nonneg_of_mem_bondClosure
      (bondLaws_subset_bondClosure _ (criticalTreeLaw_mem_bondLaws 2 n))
    rw [← hI, isolProb_def]
    refine (hpos n).1.trans_le ?_
    rw [← lawProb_singleton (criticalTreeLaw 2 n) ⊥]
    exact lawProb_mono hnn (Set.singleton_subset_iff.2 fun _ h => h.symm)
  rw [hI, hb, hb]
  -- compare the factors with exponentials
  have h1 : (1 - y n) ^ α ≤ Real.exp (-(α * y n)) := by
    rw [Real.rpow_def_of_pos hI0]
    refine Real.exp_le_exp.2 ?_
    have := Real.log_le_sub_one_of_pos hI0
    nlinarith
  have h2 : (1 + R n) ^ 6 ≤ Real.exp (6 * R n) := by
    have h := pow_le_pow_left₀ (by linarith [hRpos n]) (Real.add_one_le_exp (R n)) 6
    rw [← Real.exp_natCast_mul] at h
    rw [add_comm]
    exact_mod_cast h
  have h3 : (1 - y n) ^ α * (1 + R n) ^ 6 < 1 := by
    refine (mul_le_mul h1 h2 (by have := hRpos n; positivity) (Real.exp_pos _).le).trans_lt ?_
    rw [← Real.exp_add, Real.exp_lt_one_iff]
    linarith
  calc (1 - y n) ^ α * (criticalTreeLaw 2 n ⊥ * (1 + R n)) ^ 3 *
        (criticalTreeLaw 2 n ⊥ * (1 + R n)) ^ 3
      = criticalTreeLaw 2 n ⊥ ^ 6 * ((1 - y n) ^ α * (1 + R n) ^ 6) := by ring
    _ < criticalTreeLaw 2 n ⊥ ^ 6 * 1 := mul_lt_mul_of_pos_left h3 (pow_pos (hpos n).1 6)
    _ = criticalTreeLaw 2 n ⊥ ^ 6 := mul_one _

end Percolation
