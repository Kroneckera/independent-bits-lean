/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ClusterCount.Lattice

/-!
# A two-sided gap at the nearest-neighbour value

Outline: `GUIDE.md` §12.8. The directional comparison gives a gap below the nearest-neighbour
probability. Isolating the origin gives the gap on the other side.
-/

@[expose] public section

namespace Percolation.Lattice

variable {d : ℕ} {x : Site d}

/-- The sites of graph distance one are exactly the signed coordinate steps. -/
theorem oneNorm_eq_one_iff : oneNorm x = 1 ↔ ∃ i, x = step i ∨ x = -step i := by
  constructor
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      simp at h
    obtain ⟨y, i, hy, hxy⟩ := exists_oneNorm_add_one hx
    have hy0 : y = 0 := oneNorm_eq_zero.mp (by omega)
    subst hy0
    rcases hxy with hxy | hxy
    · exact ⟨i, .inl (by simpa using hxy)⟩
    · exact ⟨i, .inr (eq_neg_of_add_eq_zero_left hxy.symm)⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact oneNorm_step i
    · rw [oneNorm_neg, oneNorm_step]

/-- Outside the origin and its immediate neighbours, the graph distance is at least two. -/
theorem two_le_oneNorm_of_ne_step (hx : x ≠ 0) (h : ∀ i, x ≠ step i ∧ x ≠ -step i) :
    2 ≤ oneNorm x := by
  have h₀ := mt oneNorm_eq_zero.mp hx
  have h₁ : oneNorm x ≠ 1 := by
    intro h₁
    obtain ⟨i, hi⟩ := oneNorm_eq_one_iff.mp h₁
    exact hi.elim (h i).1 (h i).2
  omega

/-- A nearest neighbour is separated from certainty by at least the comparison gap. -/
theorem twoPoint_step_add_gap_le_one (p : unitInterval) (i : Fin d) :
    twoPoint p 0 (step i) + p * (1 - p : ℝ) ^ (4 * d - 1) ≤ 1 := by
  have h1 := one_sub_pow_le_one_sub_twoPoint p (step_ne_zero i).symm
  have hd : 2 * d ≤ 4 * d - 1 := by
    have := i.pos
    omega
  have h2 : (1 - p : ℝ) ^ (4 * d - 1) ≤ (1 - p : ℝ) ^ (2 * d) :=
    pow_le_pow_of_le_one (sub_nonneg.2 (unitInterval.le_one p)) (sub_le_self _ p.property.1) hd
  have h3 : (p : ℝ) * (1 - p : ℝ) ^ (4 * d - 1) ≤ (1 - p : ℝ) ^ (4 * d - 1) :=
    mul_le_of_le_one_left (pow_nonneg (sub_nonneg.2 (unitInterval.le_one p)) _)
      (unitInterval.le_one p)
  exact le_sub_iff_add_le'.mp (h3.trans (h2.trans h1))

/-- No bias strictly between the endpoints makes the comparison gap vanish. -/
theorem unitGap_pos {p : unitInterval} (hp : 0 < p) (hp₁ : p < 1) (d : ℕ) :
    0 < p * (1 - p : ℝ) ^ (4 * d - 1) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hp₁' : (p : ℝ) < 1 := by exact_mod_cast hp₁
  exact mul_pos hp' (pow_pos (sub_pos.2 hp₁') _)

/-- One explicit gap separates the value at a unit step from both the origin and all sites
at distance at least two. -/
theorem unitGap_bond {p : unitInterval} (hp : 0 < p) (hp₁ : p < 1) (d : ℕ) :
    let g := p * (1 - p : ℝ) ^ (4 * d - 1)
    0 < g ∧ (∀ i : Fin d, twoPoint p 0 (step i) + g ≤ twoPoint p 0 (0 : Site d)) ∧
      ∀ (i : Fin d) (x : Site d), x ≠ 0 → (∀ j, x ≠ step j ∧ x ≠ -step j) →
        twoPoint p 0 x + g ≤ twoPoint p 0 (step i) := by
  refine ⟨unitGap_pos hp hp₁ d, fun i => ?_, fun i _ hx h =>
    twoPoint_add_le_twoPoint_step p (two_le_oneNorm_of_ne_step hx h) i⟩
  rw [twoPoint_self]
  exact twoPoint_step_add_gap_le_one p i

end Percolation.Lattice
