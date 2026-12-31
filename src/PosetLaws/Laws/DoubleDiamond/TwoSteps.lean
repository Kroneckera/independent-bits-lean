/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.DoubleDiamond.Price

/-!
# Two steps against almost equality

Let `Λ` be a band pair whose slack is almost `0`, and let the slope `P` of the band `i` lie at a
distance of at least `2 r` from the ends of the band. Then the defect of the band `i` at `P` is
small.

* The function `balance a b` of the levels has the integral `bandCov ν i`, up to the unspent
  prices. Outside the window `[P - r, P + r)` it is at most `r⁻¹` times the gap between the prices
  and the tent (`mul_balance_le_tentGap`). So the mass of the window is almost `bandCov ν i`.
* In the window the gap is at least `r |t - P|` (`mul_abs_sub_le_tentGap`). So the steps at `P - r`
  and at `P + r` are almost as good as the step at `P` (`mul_step_le`), and the defect of the other
  band is small at two points `θ₀`, `θ₁`, whose distance is the mass of the window.
* Every level of the other band is far from `θ₀` or from `θ₁`. So `balance` is bounded there by the
  two gaps, and `bandCov ν (!i)` by the two defects.

The result is an explicit lower bound for the slack (`IsBandPair.sq_mul_bandCov_le`).

See `GUIDE.md` §4.7.
-/

@[expose] public section

namespace PosetLaws.DoubleDiamond

/-! ### The gap between the prices and the tent -/

/-- The gap between the ends of the band, on the left of the top of the tent. -/
theorem tentGap_of_le {a b θ t : ℝ} (ha : a ≤ t) (hb : t ≤ 1 - b) (h : t ≤ θ) :
    tentGap a b θ t = (t - a) * (θ - t) := by
  rw [tentGap, tent_of_le h, max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- The gap between the ends of the band, on the right of the top of the tent. -/
theorem tentGap_of_ge {a b θ t : ℝ} (ha : a ≤ t) (hb : t ≤ 1 - b) (h : θ ≤ t) :
    tentGap a b θ t = (1 - b - t) * (t - θ) := by
  rw [tentGap, tent_of_ge h, max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- Away from the ends of the band the gap is at least a multiple of the distance to the top of the
tent. -/
theorem mul_abs_sub_le_tentGap {a b r θ t : ℝ} (hr : 0 ≤ r) (ha : a + r ≤ t) (hb : t + r ≤ 1 - b) :
    r * |t - θ| ≤ tentGap a b θ t := by
  rcases le_total t θ with h | h
  · rw [tentGap_of_le (by linarith) (by linarith) h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 h)
  · rw [tentGap_of_ge (by linarith) (by linarith) h, abs_of_nonneg (sub_nonneg.2 h)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 h)

/-- **A step near the slope.** The step at `σ` is as good as the step at `P`, up to a multiple of
the gap, if the distance between `σ` and `P` is at most `r`. -/
theorem mul_step_le {a b r P σ t : ℝ} (hr : 0 < r) (ha : a + 2 * r ≤ P) (hb : P + 2 * r ≤ 1 - b)
    (hP : P ∈ Set.Icc (0 : ℝ) 1) (hσ : |σ - P| ≤ r) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t * step σ t ≤ P * step σ t - max (P - t) 0 + r⁻¹ * tentGap a b P t := by
  have hgap : 0 ≤ r⁻¹ * tentGap a b P t := mul_nonneg (inv_nonneg.2 hr.le) (tentGap_nonneg hP ht)
  have key : P - r ≤ t → t ≤ P + r → |t - P| ≤ r⁻¹ * tentGap a b P t := fun h1 h2 =>
    (le_inv_mul_iff₀ hr).2 (mul_abs_sub_le_tentGap hr.le (by linarith) (by linarith))
  obtain ⟨hσ1, hσ2⟩ := abs_le.1 hσ
  rcases le_total t P with h | h
  · rw [max_eq_left (sub_nonneg.2 h), step]
    split_ifs with h3
    · linarith
    · linarith [neg_le_abs (t - P), key (by linarith) (by linarith)]
  · rw [max_eq_right (sub_nonpos.2 h), step]
    split_ifs with h3
    · linarith [le_abs_self (t - P), key (by linarith) (by linarith)]
    · linarith

/-! ### The balance -/

/-- The prices of a band with the ends `a` and `1 - b`, weighted by `b` and `1 - b`, minus the
multiple of `t` that makes the difference vanish at both ends. -/
noncomputable def balance (a b t : ℝ) : ℝ :=
  b * (t * max (1 - b - t) 0) + (1 - b) * ((1 - t) * max (t - a) 0) - b * (1 - a - b) * t

/-- The balance is at most `1`. -/
theorem balance_le_one {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : balance a b t ≤ 1 := by
  have h1 : t * max (1 - b - t) 0 ≤ 1 :=
    (mul_le_of_le_one_right ht.1 (max_le (by linarith [ht.1]) zero_le_one)).trans ht.2
  have h2 : (1 - t) * max (t - a) 0 ≤ 1 :=
    (mul_le_of_le_one_right (sub_nonneg.2 ht.2) (max_le (by linarith [ht.2]) zero_le_one)).trans
      (by linarith [ht.1])
  have h3 := mul_le_of_le_one_right hb h1
  have h4 := mul_le_of_le_one_right (show 0 ≤ 1 - b by linarith) h2
  have h5 : 0 ≤ b * (1 - a - b) * t := mul_nonneg (mul_nonneg hb (by linarith)) ht.1
  unfold balance
  linarith

/-- **The balance under the gap.** At a distance of at least `r` from the top of the tent the gap is
at least `r` times the balance. -/
theorem mul_balance_le_tentGap {a b r θ t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hrθ : r ≤ θ) (hθ : θ ∈ Set.Icc a (1 - b)) (ht : t ∈ Set.Icc (0 : ℝ) 1) (h : r ≤ |t - θ|) :
    r * balance a b t ≤ tentGap a b θ t := by
  obtain ⟨hθa, hθb⟩ := hθ
  obtain ⟨ht0, ht1⟩ := ht
  rcases le_total t a with h1 | h1
  · have hrb : r * b ≤ 1 - θ := (mul_le_of_le_one_left hb (by linarith)).trans (by linarith)
    rw [balance, tentGap, tent_of_le (h1.trans hθa), max_eq_left (by linarith),
      max_eq_right (by linarith)]
    linarith [mul_le_mul_of_nonneg_right hrb (mul_nonneg ht0 (sub_nonneg.2 h1))]
  rcases le_total t (1 - b) with h2 | h2
  · have hB : balance a b t = (t - a) * (1 - b - t) := by
      rw [balance, max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    rcases le_total t θ with h3 | h3
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h3)] at h
      rw [hB, tentGap_of_le h1 h2 h3, mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hr (by linarith)).trans h)
        (sub_nonneg.2 h1)
    · rw [abs_of_nonneg (sub_nonneg.2 h3)] at h
      rw [hB, tentGap_of_ge h1 h2 h3, mul_comm (t - a), mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hr (by linarith)).trans h)
        (sub_nonneg.2 h2)
  · have hs : 0 ≤ t - (1 - b) := sub_nonneg.2 h2
    have hrb : r * (1 - b) ≤ θ := (mul_le_of_le_one_right hr (by linarith)).trans hrθ
    have h3 := mul_le_mul_of_nonneg_right hrb (mul_nonneg (sub_nonneg.2 ht1) hs)
    have h4 := mul_nonneg (mul_nonneg hr (show 0 ≤ 1 - a - b by linarith)) hs
    rw [balance, tentGap, tent_of_ge (hθb.trans h2), max_eq_right (by linarith),
      max_eq_left (by linarith)]
    linarith

/-- The balance under the gap, with the window `[P - r, P + r)` taken out. -/
theorem mul_balance_le_tentGap_add_step {a b r P t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hrP : r ≤ P) (hP : P ∈ Set.Icc a (1 - b)) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    r * balance a b t ≤ tentGap a b P t + r * (step (P + r) t - step (P - r) t) := by
  have hP01 : P ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans hP.1, by linarith [hP.2]⟩
  unfold step
  split_ifs with h1 h2 h2
  · rw [sub_self, mul_zero, add_zero]
    exact mul_balance_le_tentGap ha hb hr hrP hP ht (le_abs.2 (Or.inr (by linarith)))
  · have h3 := mul_le_mul_of_nonneg_left
      (balance_le_one ha hb (by linarith [hP.1, hP.2]) ht) hr
    linarith [tentGap_nonneg (a := a) (b := b) hP01 ht]
  · linarith
  · rw [sub_self, mul_zero, add_zero]
    exact mul_balance_le_tentGap ha hb hr hrP hP ht (le_abs.2 (Or.inl (by linarith)))

/-- The balance under the gaps of two tents whose tops have a distance of at least `2 r`. -/
theorem mul_balance_le_tentGap_add_tentGap {a b r θ₀ θ₁ t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hra : r ≤ a) (h₀ : θ₀ ∈ Set.Icc a (1 - b)) (h₁ : θ₁ ∈ Set.Icc a (1 - b))
    (h : 2 * r ≤ θ₁ - θ₀) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    r * balance a b t ≤ tentGap a b θ₀ t + tentGap a b θ₁ t := by
  have h01 : ∀ {θ}, θ ∈ Set.Icc a (1 - b) → 0 ≤ tentGap a b θ t := fun hθ =>
    tentGap_nonneg ⟨ha.trans hθ.1, by linarith [hθ.2]⟩ ht
  rcases le_total (θ₀ + r) t with h2 | h2
  · exact (mul_balance_le_tentGap ha hb hr (hra.trans h₀.1) h₀ ht
      (le_abs.2 (Or.inl (by linarith)))).trans (le_add_of_nonneg_right (h01 h₁))
  · exact (mul_balance_le_tentGap ha hb hr (hra.trans h₁.1) h₁ ht
      (le_abs.2 (Or.inr (by linarith)))).trans (le_add_of_nonneg_left (h01 h₀))

/-! ### The lower bound for the slack -/

namespace IsBandPair

variable {ν : DoubleDiamond → ℝ} {Λ : Bool → (ℝ → ℝ) →ₗ[ℝ] ℝ} (h : IsBandPair ν Λ)
include h

/-- A pointwise bound for the balance by the gap at `θ` and an error `χ` gives a bound for the
weighted sum of the covariances by the defect at `θ` and the integral of `χ`. -/
theorem mul_bandCov_le (i : Bool) {r θ : ℝ} (hr : 0 ≤ r) (hrθ : r ≤ θ)
    (hθ : θ ≤ 1 - upperEnd ν i) {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Set.Icc (0 : ℝ) 1, r * balance (lowerEnd ν i) (upperEnd ν i) t ≤
      tentGap (lowerEnd ν i) (upperEnd ν i) θ t + χ t) :
    r * bandCov ν i ≤ defect ν Λ i θ + Λ i χ := by
  have hb := (h.ends_nonneg i).2
  have h1 : r * upperEnd ν i ≤ 1 - θ :=
    (mul_le_of_le_one_left hb (by linarith)).trans (by linarith)
  have h2 : r * (1 - upperEnd ν i) ≤ θ :=
    (mul_le_of_le_one_right hr (by linarith)).trans hrθ
  have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 (h.price_bot i))
  have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 (h.price_top i))
  have h5 : Λ i (r • balance (lowerEnd ν i) (upperEnd ν i)) ≤
      Λ i (tentGap (lowerEnd ν i) (upperEnd ν i) θ + χ) := h.mono i hχ
  have e : balance (lowerEnd ν i) (upperEnd ν i) =
      upperEnd ν i • (fun t => t * max (1 - upperEnd ν i - t) 0) +
        (1 - upperEnd ν i) • (fun t => (1 - t) * max (t - lowerEnd ν i) 0) -
          (upperEnd ν i * (1 - lowerEnd ν i - upperEnd ν i)) • (fun t : ℝ => t) := rfl
  simp only [e, map_sub, map_add, map_smul, smul_eq_mul, h.map_id] at h5
  rw [bandCov_eq h.mem_simplex.2 i, defect_eq]
  linarith

/-- **Two steps.** Let the slope of the band `i` have a distance of at least `2 r` from the ends of
the band. If the slack is small compared to `bandCov ν i`, then it is at least a multiple of
`bandCov ν (!i)`. -/
theorem sq_mul_bandCov_le (i : Bool) {r : ℝ} (hr : 0 < r) (hM : 0 < bandMass ν i)
    (h1 : (lowerEnd ν i + 2 * r) * bandMass ν i ≤ tiltedMass ν i)
    (h2 : tiltedMass ν i ≤ (1 - upperEnd ν i - 2 * r) * bandMass ν i)
    (h3 : r ≤ lowerEnd ν (!i))
    (h4 : 2 * r * (r * bandMass ν i) + slack ν ≤ r * bandMass ν i * bandCov ν i) :
    r ^ 2 * (bandMass ν (!i) * bandCov ν (!i)) ≤ 4 * slack ν := by
  obtain ⟨ha, hb⟩ := h.ends_nonneg i
  obtain ⟨ha', hb'⟩ := h.ends_nonneg (!i)
  have hM' := h.bandMass_nonneg (!i)
  have hS := h.slack_nonneg
  have e1 := one_sub_lowerEnd_sub_upperEnd h.mem_simplex.2 i
  have e2 := one_sub_lowerEnd_sub_upperEnd h.mem_simplex.2 (!i)
  rw [Bool.not_not] at e2
  -- the slope of the band `i`, and the defect there
  obtain ⟨P, hP⟩ : ∃ P, bandMass ν i * P = tiltedMass ν i := ⟨_, mul_div_cancel₀ _ hM.ne'⟩
  rw [← hP, mul_comm] at h1 h2
  have hPa := le_of_mul_le_mul_left h1 hM
  have hPb : P ≤ 1 - upperEnd ν i - 2 * r := le_of_mul_le_mul_left (by linarith) hM
  have hP01 : P ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hD : bandMass ν i * defect ν Λ i P ≤ slack ν := by
    linarith [h.sq_add_defect_le_slack i hP, sq_nonneg (upperCov ν - lowerCov ν)]
  -- the defect of the other band for a step near the slope
  have key : ∀ σ, |σ - P| ≤ r →
      r * bandMass ν (!i) * defect ν Λ (!i) (lowerEnd ν (!i) + Λ i (step σ)) ≤
        2 * slack ν := fun σ hσ => by
    have hG := mul_nonneg hM.le (h.nonneg i fun t ht => tentGap_nonneg (a := lowerEnd ν i)
      (b := upperEnd ν i) hP01 ht)
    have h5 := mul_le_mul_of_nonneg_left (h.map_tentGap_le_defect i hP01) hM.le
    have h6 := mul_le_of_le_one_left hG (show bandMass ν (!i) ≤ 1 by linarith)
    have h7 := mul_le_of_le_one_left hS (show r ≤ 1 by linarith)
    have h8 := mul_le_mul_of_nonneg_left (h.defect_add_defect_le i hP (antitone_step σ)
      (step_mem_Icc σ) (e := r⁻¹ • tentGap (lowerEnd ν i) (upperEnd ν i) P)
      fun t ht => mul_step_le hr hPa (by linarith) hP01 hσ ht) hr.le
    rw [map_smul, smul_eq_mul] at h8
    have h9 := mul_nonneg hr.le (hG.trans h5)
    have h10 := mul_nonneg hr.le (sq_nonneg (upperCov ν - lowerCov ν))
    have h11 : ∀ m M G : ℝ, r * (m * (M * (r⁻¹ * G))) = m * (M * G) := fun m M G => by
      field_simp
    linarith [h11 (bandMass ν (!i)) (bandMass ν i)
      (Λ i (tentGap (lowerEnd ν i) (upperEnd ν i) P))]
  -- the mass of the window
  have hW : 2 * r ≤ Λ i (step (P + r)) - Λ i (step (P - r)) := by
    have h5 := h.mul_bandCov_le i hr.le (θ := P) (by linarith) (by linarith)
      (χ := r • (step (P + r) - step (P - r))) fun t ht =>
        mul_balance_le_tentGap_add_step ha hb hr.le (by linarith) ⟨by linarith, by linarith⟩ ht
    rw [map_smul, map_sub, smul_eq_mul] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 hM.le
    exact le_of_mul_le_mul_left (by linarith) (mul_pos hr hM)
  -- both points between the ends of the other band
  have hθ₀ := h.lowerEnd_add_mem_Icc i (step_mem_Icc (P - r))
  have hθ₁ := h.lowerEnd_add_mem_Icc i (step_mem_Icc (P + r))
  have h5 := h.mul_bandCov_le (!i) hr.le (h3.trans hθ₀.1) hθ₀.2 fun t ht =>
    mul_balance_le_tentGap_add_tentGap ha' hb' hr.le h3 hθ₀ hθ₁ (by linarith) ht
  have h6 := h.map_tentGap_le_defect (!i) (θ := lowerEnd ν (!i) + Λ i (step (P + r)))
    ⟨ha'.trans hθ₁.1, by linarith [hθ₁.2]⟩
  have h7 := mul_le_mul_of_nonneg_left (h5.trans (add_le_add le_rfl h6)) (mul_nonneg hr.le hM')
  linarith [key (P - r) (by simp [abs_of_pos hr]), key (P + r) (by simp [abs_of_pos hr])]

end IsBandPair

end PosetLaws.DoubleDiamond
