/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Topology.Order.Basic
public import Percolation.ThreePoint.StarRatio.KeyInequality

/-!
# The star ratio: the algebraic core

Outline: `GUIDE.md` §7.5. Source: the proof that the star ratio of three terminals in bond
percolation is at most `3 / 2`, §§2, 4 and 5.

The proof of `Percolation.StarRatio` takes a network that would violate
`s ^ 2 (2 - o) ≤ C P_ab P_ac P_bc` for some `C > 9 / 4`, moves to an extremal point, and reads off
first and second order conditions along one edge. This file and `ThreePoint/StarRatio/KeyInequality`
contain everything that happens on real numbers.

* `StarRatio.cubic_lt_cubic`, `StarRatio.shifted_cubic_lt`: the cubic `x ^ 2 (1 + |P| - 2 x)`
  increases up to the smallest connection probability, so a law that satisfies the bound with
  `9 / 4` lies strictly inside the region of `C`.
* `StarRatio.coeffs_of_eventually_nonneg`, `StarRatio.first_second_order`: a cubic in `η` that
  vanishes at `0` and is nonnegative near `0` has no linear term and a nonnegative quadratic term;
  for the cubic `C Π - f ^ 2 (1 + |P| - 2 f)` along an edge these are the first and second order
  conditions.
* `StarRatio.false_of_edge_conditions`: **§§4–6**. Let `s, o, x_a, x_b, x_c > 0` have sum `1`,
  `x_a ≥ x_b, x_c`, and `s ^ 2 (2 - o) = C (s + x_a) (s + x_b) (s + x_c)` with `C > 9 / 4`. Then no
  `i, k, l ≥ 0` with `i + k > 0` and no `S, h` satisfy the relations (5), (6), (7) of the source and
  `2 S + h = i + k + l`.
* `StarRatio.edge_at`, `StarRatio.false_of_slopes`: the same statement in the variables of a
  network: the masses of the law, the shift `τ`, and the slopes of the connection probabilities
  along one edge, with `edge` taken at the current probability of the edge.

The proof of `false_of_edge_conditions` follows the source: normalize `i + k = 2`, deduce
`d ^ 2 ≤ u` from (6) (`sq_le_of_second_order`), turn (5) into (9) (`ineq_nine_of_edge`), prove (10)
(`StarRatio.ineq_ten`), and conclude with a discriminant (`false_of_discriminant`).
-/

@[expose] public section

namespace Percolation.StarRatio

/-! ### §2: the cubic along the diagonal -/

/-- The cubic `x ^ 2 (1 + P - 2 x)` increases strictly in `x` as long as `3 x ≤ P`. -/
private theorem cubic_lt_cubic {P x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : 3 * y ≤ P) :
    x ^ 2 * (1 + P - 2 * x) < y ^ 2 * (1 + P - 2 * y) := by
  have hyx : 0 < y + x := by linarith
  have hA : 0 ≤ 3 * y * (y + x) - 2 * (y ^ 2 + x * y + x ^ 2) := by
    have e : 3 * y * (y + x) - 2 * (y ^ 2 + x * y + x ^ 2) = (y - x) * (y + 2 * x) := by ring
    rw [e]
    exact mul_nonneg (by linarith) (by linarith)
  have hB : (y + x) * (3 * y) ≤ (y + x) * P :=
    mul_le_mul_of_nonneg_left hy hyx.le
  have hQ : 0 < (y + x) * (1 + P) - 2 * (y ^ 2 + x * y + x ^ 2) := by
    have e : (y + x) * (1 + P) = (y + x) + (y + x) * P := by ring
    linarith
  have key : y ^ 2 * (1 + P - 2 * y) - x ^ 2 * (1 + P - 2 * x) =
      (y - x) * ((y + x) * (1 + P) - 2 * (y ^ 2 + x * y + x ^ 2)) := by ring
  have := mul_pos (sub_pos.2 hxy) hQ
  linarith

/-- A law with the masses `s, o, x_a, x_b, x_c` that satisfies the star ratio with the constant
`9 / 4` is strictly inside the region of every `C > 9 / 4` after a positive shift `τ ≤ s`. Here
`3 s + x_a + x_b + x_c = |P|` is the sum of the connection probabilities. -/
theorem shifted_cubic_lt {s o xa xb xc τ C : ℝ} (hxa : 0 ≤ xa) (hxb : 0 ≤ xb)
    (hxc : 0 ≤ xc) (hsum : s + o + xa + xb + xc = 1) (hC : 9 / 4 < C) (hτ : 0 < τ) (hτs : τ ≤ s)
    (h : s ^ 2 * (2 - o) ≤ 9 / 4 * ((s + xa) * (s + xb) * (s + xc))) :
    (s - τ) ^ 2 * (1 + (3 * s + xa + xb + xc) - 2 * (s - τ)) <
      C * ((s + xa) * (s + xb) * (s + xc)) := by
  have hs : 0 < s := lt_of_lt_of_le hτ hτs
  have hPi : 0 < (s + xa) * (s + xb) * (s + xc) :=
    mul_pos (mul_pos (add_pos_of_pos_of_nonneg hs hxa) (add_pos_of_pos_of_nonneg hs hxb))
      (add_pos_of_pos_of_nonneg hs hxc)
  have h1 := cubic_lt_cubic (P := 3 * s + xa + xb + xc) (x := s - τ) (y := s)
    (by linarith only [hτ, hτs]) (by linarith only [hτ]) (by linarith only [hxa, hxb, hxc])
  have h2 : 1 + (3 * s + xa + xb + xc) - 2 * s = 2 - o := by linarith only [hsum]
  rw [h2] at h1
  have h3 := mul_lt_mul_of_pos_right hC hPi
  linarith only [h1, h, h3]

/-! ### Comparison of coefficients -/

/-- A cubic polynomial in `η` without constant term that is nonnegative near `0` has no linear
term and a nonnegative quadratic term. -/
private theorem coeffs_of_eventually_nonneg {a b c : ℝ}
    (h : ∀ᶠ η in nhds (0 : ℝ), 0 ≤ a * η + b * η ^ 2 + c * η ^ 3) : a = 0 ∧ 0 ≤ b := by
  have hc : Continuous (fun η : ℝ => a + b * η + c * η ^ 2) := by fun_prop
  have hpos : ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ a + b * η + c * η ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with η hη hη0
    have hη0' : 0 < η := hη0
    have e : η * (a + b * η + c * η ^ 2) = a * η + b * η ^ 2 + c * η ^ 3 := by ring
    have : 0 ≤ η * (a + b * η + c * η ^ 2) := by rw [e]; exact hη
    exact (mul_nonneg_iff_of_pos_left hη0').1 this
  have hneg : ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Iio 0), a + b * η + c * η ^ 2 ≤ 0 := by
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with η hη hη0
    have hη0' : η < 0 := hη0
    have e : η * (a + b * η + c * η ^ 2) = a * η + b * η ^ 2 + c * η ^ 3 := by ring
    have : 0 ≤ η * (a + b * η + c * η ^ 2) := by rw [e]; exact hη
    by_contra hcon
    have := mul_neg_of_neg_of_pos hη0' (not_le.1 hcon)
    linarith
  have hlim : Filter.Tendsto (fun η : ℝ => a + b * η + c * η ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  have hlim' : Filter.Tendsto (fun η : ℝ => a + b * η + c * η ^ 2)
      (nhdsWithin 0 (Set.Iio 0)) (nhds a) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ)))
    simpa using this
  have ha0 : 0 ≤ a := ge_of_tendsto hlim hpos
  have ha1 : a ≤ 0 := le_of_tendsto hlim' hneg
  have ha : a = 0 := le_antisymm ha1 ha0
  subst ha
  have hb : ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ b + c * η := by
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with η hη hη0
    have hη0' : 0 < η := hη0
    have e : η ^ 2 * (b + c * η) = 0 * η + b * η ^ 2 + c * η ^ 3 := by ring
    have : 0 ≤ η ^ 2 * (b + c * η) := by rw [e]; exact hη
    exact (mul_nonneg_iff_of_pos_left (pow_pos hη0' 2)).1 this
  have hc2 : Continuous (fun η : ℝ => b + c * η) := by fun_prop
  have hlimb : Filter.Tendsto (fun η : ℝ => b + c * η) (nhdsWithin 0 (Set.Ioi 0)) (nhds b) := by
    have := (hc2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  exact ⟨rfl, ge_of_tendsto hlimb hb⟩

/-- **The first and second order conditions** along an edge. Let the masses `s, x_a, x_b, x_c`
move with the slopes `s', x_a', x_b', x_c'`, let `f = s - τ`, and let the cubic
`C Π - f ^ 2 (1 + |P| - 2 f)` vanish at `η = 0` and be nonnegative near `0`. Then its linear
coefficient vanishes and its quadratic coefficient is nonnegative; with `β' = s' + x_c'`,
`γ' = s' + x_b'`, `δ' = s' + x_a'` these are the relations used in `false_of_slopes`. -/
theorem first_second_order {C τ s xa xb xc ds dxa dxb dxc : ℝ}
    (heq : (s - τ) ^ 2 * (1 + (s + xa + (s + xb) + (s + xc)) - 2 * (s - τ)) =
      C * ((s + xa) * (s + xb) * (s + xc)))
    (hloc : ∀ᶠ η in nhds (0 : ℝ), (s + η * ds - τ) ^ 2 *
        (1 + (s + η * ds + (xa + η * dxa) + (s + η * ds + (xb + η * dxb)) +
          (s + η * ds + (xc + η * dxc))) - 2 * (s + η * ds - τ)) ≤
      C * ((s + η * ds + (xa + η * dxa)) * (s + η * ds + (xb + η * dxb)) *
        (s + η * ds + (xc + η * dxc)))) :
    C * ((ds + dxc) * (s + xb) * (s + xa) + (s + xc) * (ds + dxb) * (s + xa) +
        (s + xc) * (s + xb) * (ds + dxa)) =
      2 * (s - τ) * ds * (1 + (3 * s + xa + xb + xc) - 2 * (s - τ)) +
        (s - τ) ^ 2 * (ds + dxc + (ds + dxb) + (ds + dxa) - 2 * ds) ∧
    ds ^ 2 * (1 + (3 * s + xa + xb + xc) - 2 * (s - τ)) +
        2 * (s - τ) * ds * (ds + dxc + (ds + dxb) + (ds + dxa) - 2 * ds) ≤
      C * ((ds + dxc) * (ds + dxb) * (s + xa) + (ds + dxc) * (s + xb) * (ds + dxa) +
        (s + xc) * (ds + dxb) * (ds + dxa)) := by
  set A₁ := C * ((ds + dxc) * (s + xb) * (s + xa) + (s + xc) * (ds + dxb) * (s + xa) +
      (s + xc) * (s + xb) * (ds + dxa)) -
    (2 * (s - τ) * ds * (1 + (3 * s + xa + xb + xc) - 2 * (s - τ)) +
      (s - τ) ^ 2 * (ds + dxc + (ds + dxb) + (ds + dxa) - 2 * ds)) with hA₁
  set A₂ := C * ((ds + dxc) * (ds + dxb) * (s + xa) + (ds + dxc) * (s + xb) * (ds + dxa) +
      (s + xc) * (ds + dxb) * (ds + dxa)) -
    (ds ^ 2 * (1 + (3 * s + xa + xb + xc) - 2 * (s - τ)) +
      2 * (s - τ) * ds * (ds + dxc + (ds + dxb) + (ds + dxa) - 2 * ds)) with hA₂
  set A₃ := C * ((ds + dxc) * (ds + dxb) * (ds + dxa)) -
    ds ^ 2 * (ds + dxc + (ds + dxb) + (ds + dxa) - 2 * ds) with hA₃
  have h : ∀ᶠ η in nhds (0 : ℝ), 0 ≤ A₁ * η + A₂ * η ^ 2 + A₃ * η ^ 3 := by
    filter_upwards [hloc] with η hη
    have key : A₁ * η + A₂ * η ^ 2 + A₃ * η ^ 3 =
        (C * ((s + η * ds + (xa + η * dxa)) * (s + η * ds + (xb + η * dxb)) *
          (s + η * ds + (xc + η * dxc))) - (s + η * ds - τ) ^ 2 *
          (1 + (s + η * ds + (xa + η * dxa) + (s + η * ds + (xb + η * dxb)) +
            (s + η * ds + (xc + η * dxc))) - 2 * (s + η * ds - τ))) -
        (C * ((s + xa) * (s + xb) * (s + xc)) -
          (s - τ) ^ 2 * (1 + (s + xa + (s + xb) + (s + xc)) - 2 * (s - τ))) := by
      rw [hA₁, hA₂, hA₃]
      ring
    rw [key, heq, sub_self, sub_zero]
    exact sub_nonneg.2 hη
  obtain ⟨h1, h2⟩ := coeffs_of_eventually_nonneg h
  exact ⟨sub_eq_zero.1 h1, sub_nonneg.1 h2⟩

/-! ### §4: the first and second order conditions -/

/-- §4: the mass `o` of `a|b|c` is positive at an extremal point. -/
private theorem bot_pos_of_extremal {s o xa xb xc C : ℝ} (hs : 0 < s) (hxa : 0 ≤ xa)
    (hxb : 0 ≤ xb) (hxc : 0 ≤ xc) (hsum : s + o + xa + xb + xc = 1) (hC : 9 / 4 < C)
    (h4 : s ^ 2 * (2 - o) = C * ((s + xa) * (s + xb) * (s + xc))) : 0 < o := by
  by_contra hneg
  have ho : o ≤ 0 := not_lt.1 hneg
  have hsq : 0 < s ^ 2 := pow_pos hs 2
  have hX : s ^ 2 * (s + xa + xb + xc) ≤ (s + xa) * (s + xb) * (s + xc) := by
    have e : (s + xa) * (s + xb) * (s + xc) - s ^ 2 * (s + xa + xb + xc) =
        xa * xb * xc + s * (xa * xb + xa * xc + xb * xc) := by ring
    have : 0 ≤ xa * xb * xc + s * (xa * xb + xa * xc + xb * xc) :=
      add_nonneg (mul_nonneg (mul_nonneg hxa hxb) hxc)
        (mul_nonneg hs.le
          (add_nonneg (add_nonneg (mul_nonneg hxa hxb) (mul_nonneg hxa hxc))
            (mul_nonneg hxb hxc)))
    linarith
  have hE : s ^ 2 * (s + xa + xb + xc) = s ^ 2 * (1 - o) := by
    rw [show s + xa + xb + xc = 1 - o by linarith]
  have hpos : 0 < s ^ 2 * (s + xa + xb + xc) := mul_pos hsq (by linarith)
  have hA := mul_le_mul_of_nonneg_left hX (show (0 : ℝ) ≤ C by linarith)
  have hB := mul_lt_mul_of_pos_right hC hpos
  have hN : 0 ≤ s ^ 2 * (-o) := mul_nonneg hsq.le (by linarith)
  linarith

/-- §4, consequence of (8): with `i = 1 + d`, `k = 1 - d` and `u = l - h`, the second order
condition (6) and the relation (7) give `u ≥ 0` and `d ^ 2 ≤ u`. -/
private theorem sq_le_of_second_order {xa xb xc d l S h : ℝ} (hxa : 0 < xa) (hxb : 0 < xb)
    (hxc : 0 < xc) (hxb1 : xb < 1) (hxc1 : xc < 1) (hd : -1 ≤ d) (hd' : d ≤ 1) (hl : 0 ≤ l)
    (h6 : S ^ 2 + 2 * S * h ≤ (1 + d) * (1 - d) + (1 + d) * l + (1 - d) * l)
    (h7 : (1 + xa + xb + xc) * h = xc * (1 + d) + xb * (1 - d) + xa * l)
    (hS : 2 * S + h = 1 + d + (1 - d) + l) : 0 ≤ l - h ∧ d ^ 2 ≤ l - h := by
  have hr : 0 ≤ xc * (1 + d) + xb * (1 - d) + xa * l :=
    add_nonneg (add_nonneg (mul_nonneg hxc.le (by linarith only [hd]))
      (mul_nonneg hxb.le (by linarith only [hd']))) (mul_nonneg hxa.le hl)
  have hh : 0 ≤ h := le_of_mul_le_mul_left (by rw [mul_zero, h7]; exact hr)
    (by linarith only [hxa, hxb, hxc] : (0 : ℝ) < 1 + xa + xb + xc)
  have hS' : S = 1 + (l - h) / 2 := by linarith only [hS]
  subst hS'
  have hkey : d ^ 2 ≤ (l - h) * (1 - h - (l - h) / 4) := by linarith only [h6]
  have hu : 0 ≤ l - h := by
    by_contra hneg
    simp only [not_le] at hneg
    have hlh : l < h := by linarith only [hneg]
    have hxl : xa * l < xa * h := mul_lt_mul_of_pos_left hlh hxa
    have hcd : d * xc - d * xb ≤ 1 := by
      linarith only [mul_nonneg (by linarith only [hd] : (0 : ℝ) ≤ 1 + d)
          (by linarith only [hxc1, hxb] : (0 : ℝ) ≤ 1 - xc + xb),
        mul_nonneg (by linarith only [hd'] : (0 : ℝ) ≤ 1 - d)
          (by linarith only [hxb1, hxc] : (0 : ℝ) ≤ 1 - xb + xc)]
    have hlt' : (1 + xb + xc) * h < (1 + xb + xc) * 1 := by linarith only [h7, hxl, hcd]
    have hlt : h < 1 := lt_of_mul_lt_mul_left hlt' (by linarith only [hxb, hxc])
    have hf : 0 < 1 - h - (l - h) / 4 := by linarith only [hlt, hneg]
    have hneg' : (l - h) * (1 - h - (l - h) / 4) < 0 := mul_neg_of_neg_of_pos hneg hf
    linarith only [hkey, hneg', sq_nonneg d]
  refine ⟨hu, ?_⟩
  rcases eq_or_lt_of_le hu with hz | hpos
  · have hz' : (l - h) * (1 - h - (l - h) / 4) = 0 := by rw [← hz, zero_mul]
    linarith only [hkey, hz', hz]
  · linarith only [hkey, mul_nonneg hpos.le hh, sq_nonneg (l - h)]

/-! ### §5: the condition from `edge` -/

/-- §5: the inequality (5) of `edge`, with `i = 1 + d`, `k = 1 - d`, `l = h + u`,
`S = 1 + u / 2`, becomes (9), multiplied by `M = 1 + x_b + x_c`:
`M Δ + u M K₂ ≤ d (x_b - x_c) M K₁`. -/
private theorem ineq_nine_of_edge {s o xa xb xc d u h : ℝ} (hM : 0 < 1 + xb + xc)
    (h7 : (1 + xb + xc) * h = xb + xc + d * (xc - xb) + xa * u)
    (h5 : (s + xa) * (h + u) * ((o + xb) * (o + xc)) ≤
      ((s + xb) * (1 - d) - s * (1 + u / 2) + (s + xa) * (h + u)) * xc * (o + xb) +
        ((s + xc) * (1 + d) - s * (1 + u / 2) + (s + xa) * (h + u)) * xb * (o + xc)) :
    (s + xa) * (o ^ 2 - xb * xc) * (xb + xc) -
          (1 + xb + xc) * (xb * xc) * (2 * o + xb + xc) +
        u * ((s + xa) * (o ^ 2 - xb * xc) * (1 + xb + xc + xa) +
          (1 + xb + xc) * s * (o * (xb + xc) / 2 + xb * xc)) ≤
      d * (xb - xc) * ((1 + xb + xc) * (s * o - xb * xc) + (s + xa) * (o ^ 2 - xb * xc)) := by
  have hfin := mul_nonneg hM.le (sub_nonneg.2 h5)
  have key : d * (xb - xc) * ((1 + xb + xc) * (s * o - xb * xc) + (s + xa) * (o ^ 2 - xb * xc)) -
      ((s + xa) * (o ^ 2 - xb * xc) * (xb + xc) -
          (1 + xb + xc) * (xb * xc) * (2 * o + xb + xc) +
        u * ((s + xa) * (o ^ 2 - xb * xc) * (1 + xb + xc + xa) +
          (1 + xb + xc) * s * (o * (xb + xc) / 2 + xb * xc))) =
      (1 + xb + xc) * (((s + xb) * (1 - d) - s * (1 + u / 2) + (s + xa) * (h + u)) * xc * (o + xb) +
        ((s + xc) * (1 + d) - s * (1 + u / 2) + (s + xa) * (h + u)) * xb * (o + xc) -
        (s + xa) * (h + u) * ((o + xb) * (o + xc))) := by
    linear_combination (-((s + xa) * (xc * (o + xb) + xb * (o + xc) - (o + xb) * (o + xc)))) * h7
  rw [← key] at hfin
  exact sub_nonneg.1 hfin

/-! ### The contradiction -/

/-- The end of §5: (9), `d ^ 2 ≤ u` and (10) are incompatible, because the quadratic
`K₂ d ^ 2 - w K₁ d + Δ` has a negative discriminant. -/
private theorem false_of_discriminant {Δ K₁ K₂ d u w : ℝ} (h9 : Δ + u * K₂ ≤ d * w * K₁)
    (hdu : d ^ 2 ≤ u) (hK₂ : 0 < K₂) (h10 : w ^ 2 * K₁ ^ 2 < 4 * Δ * K₂) : False := by
  have h1 := mul_le_mul_of_nonneg_left h9 (by positivity : (0 : ℝ) ≤ 4 * K₂)
  have h2 := mul_le_mul_of_nonneg_left hdu (by positivity : (0 : ℝ) ≤ 4 * K₂ ^ 2)
  nlinarith [sq_nonneg (2 * K₂ * d - w * K₁)]

/-- `false_of_edge_conditions` with the normalization `i = 1 + d`, `k = 1 - d`, `l = h + u` and
`S = 1 + u / 2` of §4. -/
private theorem false_of_edge_conditions_normalized {s o xa xb xc C d u h : ℝ} (hs : 0 < s)
    (ho : 0 < o) (hxa : 0 < xa) (hxb : 0 < xb) (hxc : 0 < xc) (hsum : s + o + xa + xb + xc = 1)
    (hba : xb ≤ xa) (hca : xc ≤ xa) (hC : 9 / 4 < C)
    (h4 : s ^ 2 * (2 - o) = C * ((s + xa) * (s + xb) * (s + xc)))
    (hd : -1 ≤ d) (hd' : d ≤ 1) (hl : 0 ≤ h + u)
    (h5 : (s + xa) * (h + u) * ((o + xb) * (o + xc)) ≤
      ((s + xb) * (1 - d) - s * (1 + u / 2) + (s + xa) * (h + u)) * xc * (o + xb) +
        ((s + xc) * (1 + d) - s * (1 + u / 2) + (s + xa) * (h + u)) * xb * (o + xc))
    (h6 : (1 + u / 2) ^ 2 + 2 * (1 + u / 2) * h ≤
      (1 + d) * (1 - d) + (1 + d) * (h + u) + (1 - d) * (h + u))
    (h7 : (1 + xa + xb + xc) * h = xc * (1 + d) + xb * (1 - d) + xa * (h + u)) : False := by
  obtain ⟨-, hdu⟩ := sq_le_of_second_order hxa hxb hxc (by linarith) (by linarith) hd hd' hl h6
    h7 (by ring)
  rw [add_sub_cancel_left] at hdu
  have h9 := ineq_nine_of_edge (by linarith) (by linear_combination h7) h5
  obtain ⟨-, hK₂, h10⟩ := ineq_ten hs ho hxb hxc hsum hba hca hC h4
  exact false_of_discriminant h9 hdu hK₂ h10

/-- **§§4–6 of the star ratio.** Let `s, o, x_a, x_b, x_c > 0` have sum `1`, let `x_a ≥ x_b, x_c`,
and let `s ^ 2 (2 - o) = C (s + x_a) (s + x_b) (s + x_c)` with `C > 9 / 4`. Then no `i, k, l ≥ 0`
with `i + k > 0` and no `S, h` satisfy `2 S + h = i + k + l` and the relations (5), (6), (7) of
the source, which are the conditions at an extremal point along an edge at the terminal `a`. -/
theorem false_of_edge_conditions {s o xa xb xc C i k l S h : ℝ} (hs : 0 < s) (ho : 0 < o)
    (hxa : 0 < xa) (hxb : 0 < xb) (hxc : 0 < xc) (hsum : s + o + xa + xb + xc = 1)
    (hba : xb ≤ xa) (hca : xc ≤ xa) (hC : 9 / 4 < C)
    (h4 : s ^ 2 * (2 - o) = C * ((s + xa) * (s + xb) * (s + xc)))
    (hi : 0 ≤ i) (hk : 0 ≤ k) (hl : 0 ≤ l) (hik : 0 < i + k)
    (h5 : (s + xa) * l * ((o + xb) * (o + xc)) ≤
      ((s + xb) * k - s * S + (s + xa) * l) * xc * (o + xb) +
        ((s + xc) * i - s * S + (s + xa) * l) * xb * (o + xc))
    (h6 : S ^ 2 + 2 * S * h ≤ i * k + i * l + k * l)
    (h7 : (1 + xa + xb + xc) * h = xc * i + xb * k + xa * l)
    (hS : 2 * S + h = i + k + l) : False := by
  -- normalize to `i + k = 2`
  set c := 2 / (i + k) with hc
  have hc0 : 0 < c := div_pos two_pos hik
  have hck : c * i + c * k = 2 := by rw [hc, ← mul_add, div_mul_cancel₀ _ hik.ne']
  have hci : c * i = 1 + (c * i - 1) := by ring
  have hck' : c * k = 1 - (c * i - 1) := by linarith
  have hcl : c * l = c * h + (c * l - c * h) := by ring
  have hcS : c * S = 1 + (c * l - c * h) / 2 := by linear_combination c * hS / 2 + hck / 2
  refine false_of_edge_conditions_normalized (d := c * i - 1) (u := c * l - c * h) (h := c * h)
    hs ho hxa hxb hxc hsum hba hca hC h4 (by linarith [mul_nonneg hc0.le hi])
    (by linarith [mul_nonneg hc0.le hk]) (by rw [← hcl]; exact mul_nonneg hc0.le hl) ?_ ?_ ?_
  · rw [← hcl, ← hcS, ← hci, ← hck']
    have := mul_le_mul_of_nonneg_left h5 hc0.le
    convert this using 1 <;> ring
  · rw [← hcl, ← hcS, ← hci, ← hck']
    have := mul_le_mul_of_nonneg_left h6 (sq_nonneg c)
    convert this using 1 <;> ring
  · rw [← hcl, ← hci, ← hck']
    linear_combination c * h7

/-- The end of §1: the claim `y₁ (o + x_c) ≤ (z₂ + y₁) x_c` at the network without the edge gives
the inequality of `edge` at the current probability `q` of the edge, where `o + x_b`, `o + x_c`,
`x_b`, `x_c` have the slopes `-(z₁ + y₂)`, `-(z₂ + y₁)`, `z₂ - y₂`, `z₁ - y₁`. -/
theorem edge_at {o xb xc o₀ xb₀ xc₀ y₁ y₂ z₁ z₂ q : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) (hq : 0 ≤ q)
    (hob : o + xb = o₀ + xb₀ - q * (z₁ + y₂)) (hoc : o + xc = o₀ + xc₀ - q * (z₂ + y₁))
    (hxb : xb = xb₀ + q * (z₂ - y₂)) (hxc : xc = xc₀ + q * (z₁ - y₁))
    (hob0 : 0 ≤ o + xb) (hoc0 : 0 ≤ o + xc)
    (h₁ : y₁ * (o₀ + xc₀) ≤ (z₂ + y₁) * xc₀) (h₂ : y₂ * (o₀ + xb₀) ≤ (z₁ + y₂) * xb₀) :
    (y₁ + y₂) * ((o + xb) * (o + xc)) ≤
      (z₂ + y₁) * xc * (o + xb) + (z₁ + y₂) * xb * (o + xc) := by
  have k₁ : y₁ * (o + xc) ≤ (z₂ + y₁) * xc := by
    rw [hoc, hxc]
    linarith [mul_nonneg (mul_nonneg hq (add_nonneg hz₂ hy₁)) hz₁]
  have k₂ : y₂ * (o + xb) ≤ (z₁ + y₂) * xb := by
    rw [hob, hxb]
    linarith [mul_nonneg (mul_nonneg hq (add_nonneg hz₁ hy₂)) hz₂]
  linarith [mul_le_mul_of_nonneg_right k₁ hob0, mul_le_mul_of_nonneg_right k₂ hoc0]

/-- (5) for the shifted variables: if the slopes satisfy `edge` at the masses `o, x_b, x_c`, then
they satisfy it at `o - 2 τ`, `x_b + τ`, `x_c + τ`. -/
private theorem edge_shift {o xb xc τ l D₁ D₂ : ℝ} (hxb : 0 ≤ xb) (hxc : 0 ≤ xc) (hτ : 0 < τ)
    (hoτ : 0 < o - 2 * τ) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (h : l * ((o + xb) * (o + xc)) ≤ D₁ * xc * (o + xb) + D₂ * xb * (o + xc)) :
    l * ((o - 2 * τ + (xb + τ)) * (o - 2 * τ + (xc + τ))) ≤
      D₁ * (xc + τ) * (o - 2 * τ + (xb + τ)) + D₂ * (xb + τ) * (o - 2 * τ + (xc + τ)) := by
  have hA : 0 < o + xb := by linarith
  have hB : 0 < o + xc := by linarith
  have hA' : 0 < o - 2 * τ + (xb + τ) := by linarith
  have hB' : 0 < o - 2 * τ + (xc + τ) := by linarith
  have hAB : 0 < (o + xb) * (o + xc) := mul_pos hA hB
  have hG : 0 ≤ (o + xb) * (o + xc) * (D₁ * (xc + τ) * (o - 2 * τ + (xb + τ)) +
      D₂ * (xb + τ) * (o - 2 * τ + (xc + τ)) -
      l * ((o - 2 * τ + (xb + τ)) * (o - 2 * τ + (xc + τ)))) := by
    calc (0 : ℝ) ≤ D₁ * (o + xb) * (o - 2 * τ + (xb + τ)) * τ * ((o + xc) + xc) +
          D₂ * (o + xc) * (o - 2 * τ + (xc + τ)) * τ * ((o + xb) + xb) +
          (o - 2 * τ + (xb + τ)) * (o - 2 * τ + (xc + τ)) *
            ((D₁ * xc * (o + xb) + D₂ * xb * (o + xc)) - l * ((o + xb) * (o + xc))) := by
          refine add_nonneg (add_nonneg ?_ ?_)
            (mul_nonneg (mul_nonneg hA'.le hB'.le) (sub_nonneg.2 h))
          · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hD₁ hA.le) hA'.le) hτ.le)
              (by linarith)
          · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hD₂ hB.le) hB'.le) hτ.le)
              (by linarith)
      _ = (o + xb) * (o + xc) * (D₁ * (xc + τ) * (o - 2 * τ + (xb + τ)) +
          D₂ * (xb + τ) * (o - 2 * τ + (xc + τ)) -
          l * ((o - 2 * τ + (xb + τ)) * (o - 2 * τ + (xc + τ)))) := by ring
  have := (mul_nonneg_iff_of_pos_left hAB).1 hG
  linarith

/-- **The algebraic core of the star ratio, in the variables of a network.** Let `s, o, x_a, x_b,
x_c` be the masses of a law of three terminals, with `x_a ≥ x_b, x_c`, let `0 < τ < s`, and let
`f = s - τ` satisfy `f ^ 2 (1 + |P| - 2 f) = C Π` with `C > 9 / 4`, where `β = s + x_c`,
`γ = s + x_b`, `δ = s + x_a` are the connection probabilities, `|P| = β + γ + δ` and `Π = β γ δ`.
Slopes `β', γ', δ', s'` along an edge that satisfy `edge`, are not all zero, and for which the
cubic `C Π - f ^ 2 (1 + |P| - 2 f)` along the edge has a local minimum at `0` do not exist. -/
theorem false_of_slopes {s o xa xb xc τ C dβ dγ dδ ds : ℝ} (hxa : 0 ≤ xa)
    (hxb : 0 ≤ xb) (hxc : 0 ≤ xc) (hsum : s + o + xa + xb + xc = 1) (hτ : 0 < τ) (hτs : τ < s)
    (hba : xb ≤ xa) (hca : xc ≤ xa) (hC : 9 / 4 < C)
    (heq : (s - τ) ^ 2 * (1 + (3 * s + xa + xb + xc) - 2 * (s - τ)) =
      C * ((s + xa) * (s + xb) * (s + xc)))
    (hdβ : 0 ≤ dβ) (hdγ : 0 ≤ dγ) (hdδ : 0 ≤ dδ) (hpos : 0 < dβ + dγ)
    (hD₁ : 0 ≤ dγ - ds + dδ) (hD₂ : 0 ≤ dβ - ds + dδ)
    (hedge : dδ * ((o + xb) * (o + xc)) ≤
      (dγ - ds + dδ) * xc * (o + xb) + (dβ - ds + dδ) * xb * (o + xc))
    (h1 : C * (dβ * (s + xb) * (s + xa) + (s + xc) * dγ * (s + xa) + (s + xc) * (s + xb) * dδ) =
      2 * (s - τ) * ds * (1 + (3 * s + xa + xb + xc) - 2 * (s - τ)) +
        (s - τ) ^ 2 * (dβ + dγ + dδ - 2 * ds))
    (h2 : ds ^ 2 * (1 + (3 * s + xa + xb + xc) - 2 * (s - τ)) +
        2 * (s - τ) * ds * (dβ + dγ + dδ - 2 * ds) ≤
      C * (dβ * dγ * (s + xa) + dβ * (s + xb) * dδ + (s + xc) * dγ * dδ)) : False := by
  have hf : 0 < s - τ := sub_pos.2 hτs
  have hs : 0 < s := hτ.trans hτs
  have hβ : 0 < s + xc := add_pos_of_pos_of_nonneg hs hxc
  have hγ : 0 < s + xb := add_pos_of_pos_of_nonneg hs hxb
  have hδ : 0 < s + xa := add_pos_of_pos_of_nonneg hs hxa
  set g := 1 + (3 * s + xa + xb + xc) - 2 * (s - τ) with hgdef
  have hg : g = 2 - (o - 2 * τ) := by rw [hgdef]; linarith only [hsum]
  have hsum' : s - τ + (o - 2 * τ) + (xa + τ) + (xb + τ) + (xc + τ) = 1 := by
    linarith only [hsum]
  have h4 : (s - τ) ^ 2 * (2 - (o - 2 * τ)) =
      C * ((s - τ + (xa + τ)) * (s - τ + (xb + τ)) * (s - τ + (xc + τ))) := by
    rw [← hg, heq]; ring
  have hω : 0 < o - 2 * τ :=
    bot_pos_of_extremal hf (add_nonneg hxa hτ.le) (add_nonneg hxb hτ.le)
      (add_nonneg hxc hτ.le) hsum' hC h4
  have hg0 : 0 < g := by rw [hg]; linarith only [hsum', hf, hxa, hxb, hxc, hτ]
  have hfg : 0 < (s - τ) ^ 2 * g := mul_pos (pow_pos hf 2) hg0
  -- the normalized slopes: `dβ = β i`, `dγ = γ k`, `dδ = δ l`, `ds = f S`, `g' = g h`
  obtain ⟨i, rfl⟩ : ∃ i, dβ = (s + xc) * i := ⟨dβ / (s + xc), (mul_div_cancel₀ _ hβ.ne').symm⟩
  obtain ⟨k, rfl⟩ : ∃ k, dγ = (s + xb) * k := ⟨dγ / (s + xb), (mul_div_cancel₀ _ hγ.ne').symm⟩
  obtain ⟨l, rfl⟩ : ∃ l, dδ = (s + xa) * l := ⟨dδ / (s + xa), (mul_div_cancel₀ _ hδ.ne').symm⟩
  obtain ⟨S, rfl⟩ : ∃ S, ds = (s - τ) * S := ⟨ds / (s - τ), (mul_div_cancel₀ _ hf.ne').symm⟩
  obtain ⟨h, hh⟩ : ∃ h, g * h =
      (s + xc) * i + (s + xb) * k + (s + xa) * l - 2 * ((s - τ) * S) :=
    ⟨_, mul_div_cancel₀ _ hg0.ne'⟩
  have hi : 0 ≤ i := (mul_nonneg_iff_of_pos_left hβ).1 hdβ
  have hk : 0 ≤ k := (mul_nonneg_iff_of_pos_left hγ).1 hdγ
  have hl : 0 ≤ l := (mul_nonneg_iff_of_pos_left hδ).1 hdδ
  have hik : 0 < i + k := by
    refine lt_of_le_of_ne (add_nonneg hi hk) fun h0 => ?_
    obtain rfl : i = 0 := by linarith only [h0, hi, hk]
    obtain rfl : k = 0 := by linarith only [h0, hi, hk]
    simp at hpos
  -- the first order condition: `2 S + h = i + k + l`
  have hS : 2 * S + h = i + k + l := by
    refine mul_left_cancel₀ hfg.ne' ?_
    linear_combination (s - τ) ^ 2 * hh - h1 - (i + k + l) * heq
  -- the second order condition (6)
  have h6 : S ^ 2 + 2 * S * h ≤ i * k + i * l + k * l := by
    refine le_of_mul_le_mul_left ?_ hfg
    have hh' : 2 * (s - τ) ^ 2 * S * (g * h) = 2 * (s - τ) ^ 2 * S *
        ((s + xc) * i + (s + xb) * k + (s + xa) * l - 2 * ((s - τ) * S)) := by rw [hh]
    have heq' : (i * k + i * l + k * l) * ((s - τ) ^ 2 * g) =
        (i * k + i * l + k * l) * (C * ((s + xa) * (s + xb) * (s + xc))) := by rw [heq]
    linarith only [h2, hh', heq']
  -- (7)
  have h7 : (1 + (xa + τ) + (xb + τ) + (xc + τ)) * h =
      (xc + τ) * i + (xb + τ) * k + (xa + τ) * l := by
    linear_combination hh - (s - τ) * hS - h * hgdef
  -- (5), from `edge` at the shifted masses
  have h5 := edge_shift hxb hxc hτ hω hD₁ hD₂ hedge
  have e : ∀ x, s - τ + (x + τ) = s + x := fun x => by ring
  refine false_of_edge_conditions (s := s - τ) (o := o - 2 * τ) (xa := xa + τ) (xb := xb + τ)
    (xc := xc + τ) hf hω (add_pos_of_nonneg_of_pos hxa hτ) (add_pos_of_nonneg_of_pos hxb hτ)
    (add_pos_of_nonneg_of_pos hxc hτ) hsum' (add_le_add_left hba τ) (add_le_add_left hca τ) hC h4
    hi hk hl hik ?_ h6 h7 hS
  simpa only [e] using h5

end Percolation.StarRatio
