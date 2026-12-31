/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Equality.Balance
public import PosetLaws.Mk.UpwardMoves
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The masses on a face of four coordinates

Consider two rows and two columns with the colors `u, v` in the first row and `x, y` in the second
row, all different from the color `i`. `faceMass i u v x y z r` are the masses of the face of four
coordinates that is studied in `PosetLaws.Mk.Equality.FourEvents`: a cell at distance `j` from the
cell of the color `i` has the weight `r ^ j`. For `r → 0+`

`o ~ w ~ 2 r`, `H ~ b r³`, `e₃ ~ (b + b') r⁴`,

where `b` is the number of the pairs of different colors in a row or a column, and `b'` the number
of the pairs of different colors on a diagonal. So the bounds `min(o, w) H ≤ e₃ ≤ max(o, w) H` force
`b = b'`, and for `u ≠ v` this means that the two rows agree (`eq_and_eq_of_faceMass_bounds`).

See `GUIDE.md` §3.9–§3.12.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset Filter Topology

variable {k : ℕ} {i u v x y : Fin k} {z : Mk k}

/-- The scaled masses on a face of four coordinates. -/
def faceMass (i u v x y : Fin k) (z : Mk k) (r : ℝ) (t : Mk k) : ℝ :=
  (if .atom i = t then 1 else 0) +
    r * (2 * (if .bot = t then 1 else 0) + 2 * (if .top = t then 1 else 0)) +
    r ^ 2 * ((if .bot = t then 1 else 0) + (if .top = t then 1 else 0) +
      ((if .atom u = t then 1 else 0) + (if .atom v = t then 1 else 0) +
        (if .atom x = t then 1 else 0) + (if .atom y = t then 1 else 0))) +
    r ^ 3 * ((if .top = t then 1 else 0) +
      ((if (if x = y then .atom x else .top) = t then 1 else 0) +
        (if (if u = x then .atom u else .bot) = t then 1 else 0) +
        (if (if v = y then .atom v else .bot) = t then 1 else 0))) +
    r ^ 4 * (if z = t then 1 else 0)

/-- The masses of the colors other than `i`, divided by `r ^ 2`. -/
private def colorMass (i u v x y : Fin k) (z : Mk k) (r : ℝ) : Mk k → ℝ :=
  Function.update (fun t => (if .atom u = t then 1 else 0) + (if .atom v = t then 1 else 0) +
    (if .atom x = t then 1 else 0) + (if .atom y = t then 1 else 0) +
      r * ((if (if x = y then .atom x else .top) = t then 1 else 0) +
        (if (if u = x then .atom u else .bot) = t then 1 else 0) +
        (if (if v = y then .atom v else .bot) = t then 1 else 0)) +
      r ^ 2 * (if z = t then 1 else 0)) (.atom i) 0

/-- The elementary symmetric functions of the colors other than `i`. -/
private theorem e_update_faceMass (r : ℝ) (j : ℕ) :
    Mk.e j (Function.update (faceMass i u v x y z r) (.atom i) 0) =
      (r ^ 2) ^ j * Mk.e j (colorMass i u v x y z r) := by
  rw [← e_const_mul]
  refine e_congr (fun l => ?_) j
  by_cases hl : l = i
  · simp [hl, colorMass]
  · simp only [ne_eq, atom.injEq, hl, not_false_eq_true, Function.update_of_ne, faceMass, colorMass,
      Ne.symm hl, reduceCtorEq, ↓reduceIte]
    ring

/-- The elementary symmetric functions of the scaled color masses are continuous in `r`. -/
private theorem continuous_e_colorMass (j : ℕ) :
    Continuous fun r => Mk.e j (colorMass i u v x y z r) := by
  refine continuous_finsetSum _ fun S _ => continuous_finsetProd _ fun l _ => ?_
  by_cases hl : l = i
  · simpa [hl, colorMass] using continuous_const
  · simp only [colorMass, ne_eq, atom.injEq, hl, not_false_eq_true, Function.update_of_ne]
    fun_prop

/-- The total mass of the colors for a point mass. -/
private theorem sum_ite_atom_eq (w : Mk k) :
    ∑ l, (if w = .atom l then (1 : ℝ) else 0) = if w = .bot ∨ w = .top then 0 else 1 := by
  cases w <;> simp

/-- The total scaled mass of the colors other than `i`. -/
private theorem e_one_colorMass (hui : u ≠ i) (hvi : v ≠ i) (hxi : x ≠ i) (hyi : y ≠ i) :
    ∃ Z : ℝ, ∀ r, Mk.e 1 (colorMass i u v x y z r) =
      4 + ((if x = y then 1 else 0) + (if u = x then 1 else 0) + (if v = y then 1 else 0)) * r +
        Z * r ^ 2 := by
  refine ⟨(if z = .bot ∨ z = .top then 0 else 1) - (if z = .atom i then 1 else 0), fun r => ?_⟩
  have h := e_succ_eq_add (fun t => (if .atom u = t then 1 else 0) +
    (if .atom v = t then 1 else 0) + (if .atom x = t then 1 else 0) +
      (if .atom y = t then 1 else 0) +
      r * ((if (if x = y then .atom x else .top) = t then 1 else 0) +
        (if (if u = x then .atom u else .bot) = t then 1 else 0) +
        (if (if v = y then .atom v else .bot) = t then 1 else 0)) +
      r ^ 2 * (if z = t then 1 else 0)) i 0
  rw [e_zero, mul_one, zero_add, ← colorMass, ← sub_eq_iff_eq_add'] at h
  rw [← h, e_one]
  simp only [sum_add_distrib, ← mul_sum, sum_ite_atom_eq]
  generalize (if z = .bot ∨ z = .top then (0 : ℝ) else 1) = c
  generalize (if z = .atom i then (1 : ℝ) else 0) = c'
  rcases Classical.propComplete (x = y) with h1 | h1 <;>
    rcases Classical.propComplete (u = x) with h2 | h2 <;>
      rcases Classical.propComplete (v = y) with h3 | h3 <;>
        simp [h1, h2, h3, hui, hvi, hxi, hyi] <;> ring

/-- At `r = 0` the scaled colors have six pairs, and the pairs of equal colors do not count. -/
private theorem e_two_colorMass_zero (hui : u ≠ i) (hvi : v ≠ i) (hxi : x ≠ i) (hyi : y ≠ i) :
    Mk.e 2 (colorMass i u v x y z 0) =
      6 - ((if u = v then 1 else 0) + (if x = y then 1 else 0) + (if u = x then 1 else 0) +
        (if v = y then 1 else 0) + (if u = y then 1 else 0) + (if v = x then 1 else 0)) := by
  have hval : ∀ l, colorMass i u v x y z 0 (.atom l) = (if u = l then 1 else 0) +
      (if v = l then 1 else 0) + (if x = l then 1 else 0) + (if y = l then 1 else 0) := fun l => by
    by_cases hl : l = i
    · simp [hl, colorMass, hui, hvi, hxi, hyi]
    · simp [colorMass, hl]
  have h := two_mul_e_two (colorMass i u v x y z 0)
  have hpair (a b : Fin k) :
      ∑ l, (if a = l then (1 : ℝ) else 0) * (if b = l then 1 else 0) = if a = b then 1 else 0 := by
    simp
  have hsq (l : Fin k) : ((if u = l then 1 else 0) + (if v = l then 1 else 0) +
      (if x = l then 1 else 0) + (if y = l then (1 : ℝ) else 0)) ^ 2 =
      (if u = l then 1 else 0) * (if u = l then 1 else 0) +
      (if v = l then 1 else 0) * (if v = l then 1 else 0) +
      (if x = l then 1 else 0) * (if x = l then 1 else 0) +
      (if y = l then 1 else 0) * (if y = l then 1 else 0) +
      2 * ((if u = l then 1 else 0) * (if v = l then 1 else 0) +
        (if x = l then 1 else 0) * (if y = l then 1 else 0) +
        (if u = l then 1 else 0) * (if x = l then 1 else 0) +
        (if v = l then 1 else 0) * (if y = l then 1 else 0) +
        (if u = l then 1 else 0) * (if y = l then 1 else 0) +
        (if v = l then 1 else 0) * (if x = l then 1 else 0)) := by ring
  simp only [hval, hsq, sum_add_distrib, ← mul_sum, hpair, sum_ite_eq, mem_univ, ↓reduceIte] at h
  linarith

/-- The limit `r → 0+` in the bounds. -/
private theorem eq_two_mul_of_bounds {α β γ δ ε M Z : ℝ} {E₂ E₃ : ℝ → ℝ} (h2 : Continuous E₂)
    (h3 : Continuous E₃)
    (h : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      min (r * (2 + r + α * r ^ 2 + β * r ^ 3)) (r * (2 + r + γ * r ^ 2 + δ * r ^ 3)) *
          (r * (2 + r + α * r ^ 2 + β * r ^ 3) * (r * (2 + r + γ * r ^ 2 + δ * r ^ 3)) -
            ((1 + ε * r ^ 4) * ((r ^ 2) ^ 1 * (4 + M * r + Z * r ^ 2)) + (r ^ 2) ^ 2 * E₂ r)) ≤
          (1 + ε * r ^ 4) * ((r ^ 2) ^ 2 * E₂ r) + (r ^ 2) ^ 3 * E₃ r ∧
        (1 + ε * r ^ 4) * ((r ^ 2) ^ 2 * E₂ r) + (r ^ 2) ^ 3 * E₃ r ≤
          max (r * (2 + r + α * r ^ 2 + β * r ^ 3)) (r * (2 + r + γ * r ^ 2 + δ * r ^ 3)) *
          (r * (2 + r + α * r ^ 2 + β * r ^ 3) * (r * (2 + r + γ * r ^ 2 + δ * r ^ 3)) -
            ((1 + ε * r ^ 4) * ((r ^ 2) ^ 1 * (4 + M * r + Z * r ^ 2)) + (r ^ 2) ^ 2 * E₂ r))) :
    E₂ 0 = 2 * (4 - M) := by
  -- divide `o` and `w` by `r`, `H` by `r ^ 3` and `e₃` by `r ^ 4`
  let o (r : ℝ) : ℝ := 2 + r + α * r ^ 2 + β * r ^ 3
  let w (r : ℝ) : ℝ := 2 + r + γ * r ^ 2 + δ * r ^ 3
  let H (r : ℝ) : ℝ := (4 - M) + (1 + 2 * γ + 2 * α - Z) * r +
    (2 * δ + γ + α + 2 * β) * r ^ 2 + (δ + β + α * γ - 4 * ε) * r ^ 3 +
      (α * δ + β * γ - ε * M) * r ^ 4 + (β * δ - ε * Z) * r ^ 5 - r * E₂ r
  let c (r : ℝ) : ℝ := (1 + ε * r ^ 4) * E₂ r + r ^ 2 * E₃ r
  have ho : Continuous o := by fun_prop
  have hw : Continuous w := by fun_prop
  have hH : Continuous H := by fun_prop
  have hc : Continuous c := by fun_prop
  have hbounds : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      min (o r) (w r) * H r ≤ c r ∧ c r ≤ max (o r) (w r) * H r := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
    have hr4 : 0 < r ^ 4 := pow_pos hr.1 4
    have h := h r hr
    rw [← mul_min_of_nonneg _ _ hr.1.le, ← mul_max_of_nonneg _ _ hr.1.le] at h
    refine ⟨le_of_mul_le_mul_left ?_ hr4, le_of_mul_le_mul_left ?_ hr4⟩
    · convert h.1 using 1 <;> ring
    · convert h.2 using 1 <;> ring
  have htendsto {F : ℝ → ℝ} (hF : Continuous F) : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
    (hF.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : min (o 0) (w 0) * H 0 ≤ c 0 := le_of_tendsto_of_tendsto
    (htendsto ((ho.min hw).mul hH)) (htendsto hc) (hbounds.mono fun _ h => h.1)
  have h2 : c 0 ≤ max (o 0) (w 0) * H 0 := le_of_tendsto_of_tendsto
    (htendsto hc) (htendsto ((ho.max hw).mul hH)) (hbounds.mono fun _ h => h.2)
  simp only [o, w, H, c, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, zero_mul, sub_zero, min_self, max_self, one_mul] at h1 h2
  exact h2.antisymm h1

/-- **Two rows that agree.** If the masses on the face satisfy the cubic bounds for all small `r`,
and the colors of the first row are different, then the two rows agree. -/
theorem eq_and_eq_of_faceMass_bounds (hui : u ≠ i) (hvi : v ≠ i) (hxi : x ≠ i) (hyi : y ≠ i)
    (huv : u ≠ v)
    (h : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      min (faceMass i u v x y z r .bot) (faceMass i u v x y z r .top) *
          Mk.H (faceMass i u v x y z r) ≤ Mk.e 3 (faceMass i u v x y z r) ∧
        Mk.e 3 (faceMass i u v x y z r) ≤
          max (faceMass i u v x y z r .bot) (faceMass i u v x y z r .top) *
            Mk.H (faceMass i u v x y z r)) :
    x = u ∧ y = v := by
  obtain ⟨Z, hZ⟩ := e_one_colorMass (z := z) hui hvi hxi hyi
  have hbot (r : ℝ) : faceMass i u v x y z r .bot = r * (2 + r + ((if u = x then 0 else 1) +
      (if v = y then 0 else 1)) * r ^ 2 + (if z = .bot then 1 else 0) * r ^ 3) := by
    rw [faceMass]
    generalize (if z = .bot then (1 : ℝ) else 0) = c
    rcases Classical.propComplete (x = y) with h1 | h1 <;>
      rcases Classical.propComplete (u = x) with h2 | h2 <;>
      rcases Classical.propComplete (v = y) with h3 | h3 <;>
      simp [h1, h2, h3] <;> ring
  have htop (r : ℝ) : faceMass i u v x y z r .top = r * (2 + r + (1 + (if x = y then 0 else 1)) *
      r ^ 2 + (if z = .top then 1 else 0) * r ^ 3) := by
    rw [faceMass]
    generalize (if z = .top then (1 : ℝ) else 0) = c
    rcases Classical.propComplete (x = y) with h1 | h1 <;>
      rcases Classical.propComplete (u = x) with h2 | h2 <;>
      rcases Classical.propComplete (v = y) with h3 | h3 <;>
      simp [h1, h2, h3] <;> ring
  have hi (r : ℝ) :
      faceMass i u v x y z r (.atom i) = 1 + (if z = .atom i then 1 else 0) * r ^ 4 := by
    rw [faceMass]
    generalize (if z = .atom i then (1 : ℝ) else 0) = c
    rcases Classical.propComplete (x = y) with h1 | h1 <;>
      rcases Classical.propComplete (u = x) with h2 | h2 <;>
      rcases Classical.propComplete (v = y) with h3 | h3 <;>
      simp [h1, h2, h3, hui, hvi, hxi, hyi, mul_comm]
  simp only [Mk.H, fun r => e_succ_eq_add (faceMass i u v x y z r) i 1,
    fun r => e_succ_eq_add (faceMass i u v x y z r) i 2, Nat.reduceAdd, e_update_faceMass, hbot,
    htop, hi, hZ] at h
  have h2 := eq_two_mul_of_bounds (continuous_e_colorMass 2) (continuous_e_colorMass 3) h
  rw [e_two_colorMass_zero hui hvi hxi hyi, ite_eq_right huv] at h2
  by_cases h1 : x = y
  · subst h1
    simp only [↓reduceIte] at h2
    linarith
  · by_cases h3 : u = x <;> by_cases h4 : v = y
    · exact ⟨h3.symm, h4.symm⟩
    all_goals
      simp only [h1, h3, h4, ↓reduceIte] at h2
      split_ifs at h2 <;> norm_num at h2

end PosetLaws.Mk
