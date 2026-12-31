/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.StepProfile.Grid

/-!
# Hinge functions and chord deficits

The primitive of a step profile is a linear function plus a sum of hinges. This gives a
pointwise bound for its deficit below any chord.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped Topology

namespace Percolation

/-- Helper: rewriting `∫₀¹ X h - ∫₀¹ f h` as `∫₀¹ (X - f) h` for grid-matching profiles. -/
theorem grid_integral_mul_sub {N : ℕ} {c : Fin (N + 1) → ℝ} (hc0 : c 0 = 0)
    (hc1 : c (Fin.last N) = 1) (hc : StrictMono c) {Xv fv hv : Fin N → ℝ} {X f h : ℝ → ℝ}
    (hX : MatchesGrid c Xv X) (hf : MatchesGrid c fv f) (hh : MatchesGrid c hv h) :
    (∫ t in (0 : ℝ)..1, X t * h t) - (∫ t in (0 : ℝ)..1, f t * h t) =
      ∫ t in (0 : ℝ)..1, (X t - f t) * h t := by
  have hint : ∀ (av : Fin N → ℝ) (a : ℝ → ℝ), MatchesGrid c av a →
      IntervalIntegrable a volume 0 1 := fun av a ha => by
    rw [← hc1]
    exact grid_intervalIntegrable_prefix hc0 (fun r =>
      grid_intervalIntegrable_of_const (hc (Fin.castSucc_lt_succ (i := r))).le (ha.2.2 r))
      (Fin.last N)
  have hXh : IntervalIntegrable (fun t => X t * h t) volume 0 1 :=
    hint _ _ (matchesGrid_mul hX hh)
  have hfh : IntervalIntegrable (fun t => f t * h t) volume 0 1 :=
    hint _ _ (matchesGrid_mul hf hh)
  rw [← intervalIntegral.integral_sub hXh hfh]
  exact intervalIntegral.integral_congr fun t _ => by ring

/-- Closed form of the primitive: `G k = v 0 * (c k - c 0) + ∑_r gridJump v r * max 0 (c k - c r)`
for a monotone partition `c`. -/
lemma gridPrim_closed {N : ℕ} (hN : 0 < N) {c : Fin (N + 1) → ℝ} (hc : Monotone c)
    (v : Fin N → ℝ) (k : Fin (N + 1)) :
    gridPrim c v k = v ⟨0, hN⟩ * (c k - c 0) +
      ∑ r : Fin N, gridJump v r * max 0 (c k - c r.castSucc) := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero =>
    have h0 : gridPrim c v ⟨0, hk⟩ = 0 := by
      unfold gridPrim
      exact Finset.sum_eq_zero fun r _ => by simp
    have h1 : ∀ r : Fin N, gridJump v r * max 0 (c ⟨0, hk⟩ - c r.castSucc) = 0 := by
      intro r
      have hle : c ⟨0, hk⟩ ≤ c r.castSucc := hc (Fin.mk_le_of_le_val (by simp))
      rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]
    rw [h0, Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_const_zero]
    simp
  | succ k ih =>
    have hk' : k < N := by omega
    have ihk := ih (by omega)
    have hA : gridPrim c v ⟨k + 1, hk⟩ =
        gridPrim c v ⟨k, by omega⟩ + (c ⟨k + 1, hk⟩ - c ⟨k, by omega⟩) * v ⟨k, hk'⟩ := by
      unfold gridPrim
      have hsplit : ∀ r : Fin N,
          (if r.val < k + 1 then (c r.succ - c r.castSucc) * v r else 0) =
          (if r.val < k then (c r.succ - c r.castSucc) * v r else 0) +
            (if r = ⟨k, hk'⟩ then (c r.succ - c r.castSucc) * v r else 0) := by
        intro r
        by_cases h1 : r.val < k
        · have h2 : r ≠ ⟨k, hk'⟩ := fun h => by
            rw [h] at h1
            simp at h1
          simp [h1, h2, show r.val < k + 1 by omega]
        · by_cases h3 : r.val = k
          · have h4 : r = ⟨k, hk'⟩ := Fin.ext h3
            simp [h4]
          · have h5 : ¬ r.val < k + 1 := by omega
            have h6 : r ≠ ⟨k, hk'⟩ := fun h => h3 (by rw [h])
            simp [h1, h5, h6]
      rw [Finset.sum_congr rfl fun r _ => hsplit r, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    have hB : ∑ r : Fin N, gridJump v r * max 0 (c ⟨k + 1, hk⟩ - c r.castSucc) =
        ∑ r : Fin N, gridJump v r * max 0 (c ⟨k, by omega⟩ - c r.castSucc) +
          (c ⟨k + 1, hk⟩ - c ⟨k, by omega⟩) *
            ∑ r : Fin N, (if r.val ≤ k then gridJump v r else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h1 : r.val ≤ k
      · have hle1 : c r.castSucc ≤ c ⟨k, by omega⟩ :=
          hc (Fin.le_iff_val_le_val.mpr (show r.val ≤ k by omega))
        have hle2 : c ⟨k, by omega⟩ ≤ c ⟨k + 1, hk⟩ :=
          hc (Fin.le_iff_val_le_val.mpr (show k ≤ k + 1 by omega))
        have e1 : max (0 : ℝ) (c ⟨k + 1, hk⟩ - c r.castSucc) = c ⟨k + 1, hk⟩ - c r.castSucc :=
          max_eq_right (by linarith)
        have e2 : max (0 : ℝ) (c ⟨k, by omega⟩ - c r.castSucc) = c ⟨k, by omega⟩ - c r.castSucc :=
          max_eq_right (by linarith)
        simp only [h1, ↓reduceIte]
        rw [e1, e2]
        ring
      · have hle1 : c ⟨k + 1, hk⟩ ≤ c r.castSucc :=
          hc (Fin.le_iff_val_le_val.mpr (show k + 1 ≤ r.val by omega))
        have hle2 : c ⟨k, by omega⟩ ≤ c ⟨k + 1, hk⟩ :=
          hc (Fin.le_iff_val_le_val.mpr (show k ≤ k + 1 by omega))
        have e1 : max (0 : ℝ) (c ⟨k + 1, hk⟩ - c r.castSucc) = 0 :=
          max_eq_left (by linarith)
        have e2 : max (0 : ℝ) (c ⟨k, by omega⟩ - c r.castSucc) = 0 :=
          max_eq_left (by linarith)
        simp only [h1, ↓reduceIte]
        rw [e1, e2]
        ring
    have hT := gridJump_telescope v hN k hk'
    rw [hA, ihk, hB, hT]
    ring

/-- A primitive of a `[0,1]`-valued step sequence lies in `[0, 1]` at every knot. -/
lemma chord_gridPrim_mem_Icc {N : ℕ} (hN : 0 < N) {c : Fin (N + 1) → ℝ} (hc : Monotone c)
    (hc0 : c 0 = 0) (hc1 : c (Fin.last N) = 1) {v : Fin N → ℝ}
    (hv : ∀ r, v r ∈ Icc (0 : ℝ) 1) (k : Fin (N + 1)) :
    gridPrim c v k ∈ Icc (0 : ℝ) 1 := by
  have hΔ : ∀ r : Fin N, 0 ≤ c r.succ - c r.castSucc := fun r =>
    sub_nonneg.mpr (hc (Fin.castSucc_lt_succ (i := r)).le)
  have hk1 : c k ≤ 1 := by
    have := hc (Fin.le_last k)
    linarith
  have hlo : 0 ≤ gridPrim c v k := by
    unfold gridPrim
    refine Finset.sum_nonneg fun r _ => ?_
    split_ifs
    · exact mul_nonneg (hΔ r) (hv r).1
    · exact le_rfl
  have hup : gridPrim c v k ≤ gridPrim c (fun _ => (1 : ℝ)) k := by
    unfold gridPrim
    refine Finset.sum_le_sum fun r _ => ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hv r).2 (hΔ r)
    · exact le_rfl
  have hconst : gridPrim c (fun _ => (1 : ℝ)) k = c k - c 0 := by
    rw [gridPrim_closed hN hc]
    simp [gridJump]
  exact ⟨hlo, by linarith⟩

/-- Hinge weight of the jump at `r` in the chord on `[a, b]`, evaluated at the knot `k`. -/
noncomputable def hingeW {N : ℕ} (c : Fin (N + 1) → ℝ) (a b : Fin (N + 1)) (r : Fin N)
    (k : Fin (N + 1)) : ℝ :=
  if k ≤ r.castSucc then (c k - c a) * (c b - c r.castSucc) / (c b - c a)
  else (c b - c k) * (c r.castSucc - c a) / (c b - c a)

/-- Pointwise hinge identity: the chord-deficit contribution of one jump. -/
lemma hinge_term {N : ℕ} {c : Fin (N + 1) → ℝ} (hc : Monotone c)
    {a b k : Fin (N + 1)} (hak : a ≤ k) (hkb : k ≤ b) (hab : c a < c b) (r : Fin N) (J : ℝ) :
    J * max 0 (c a - c r.castSucc) +
        (c k - c a) / (c b - c a) *
          (J * max 0 (c b - c r.castSucc) - J * max 0 (c a - c r.castSucc))
          - J * max 0 (c k - c r.castSucc) =
      if a.val < r.val ∧ r.val < b.val then J * hingeW c a b r k else 0 := by
  have hD : c b - c a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hDi : (c b - c a) * (c b - c a)⁻¹ = 1 := mul_inv_cancel₀ hD
  have hlc : (c b - c a) * ((c k - c a) / (c b - c a)) = c k - c a := by
    field_simp
  have hak' : c a ≤ c k := hc hak
  have hkb' : c k ≤ c b := hc hkb
  by_cases hr : a.val < r.val ∧ r.val < b.val
  · simp only [and_self, hr, ↓reduceIte]
    have hax : c a ≤ c r.castSucc := hc (Fin.le_iff_val_le_val.mpr (show a.val ≤ r.val by omega))
    have hxb : c r.castSucc ≤ c b := hc (Fin.le_iff_val_le_val.mpr (show r.val ≤ b.val by omega))
    rw [max_eq_left (by linarith : c a - c r.castSucc ≤ 0),
      max_eq_right (by linarith : (0 : ℝ) ≤ c b - c r.castSucc)]
    unfold hingeW
    by_cases hk : k ≤ r.castSucc
    · have hkx : c k ≤ c r.castSucc := hc hk
      simp only [hk, ↓reduceIte]
      rw [max_eq_left (by linarith : c k - c r.castSucc ≤ 0)]
      ring
    · have hxk : c r.castSucc ≤ c k := hc (le_of_lt (not_le.mp hk))
      simp only [hk, ↓reduceIte]
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ c k - c r.castSucc)]
      linear_combination (J * (c k - c r.castSucc)) * hDi
  · simp only [hr, ↓reduceIte]
    by_cases hr' : r.val ≤ a.val
    · have hx : c r.castSucc ≤ c a := hc (Fin.le_iff_val_le_val.mpr (show r.val ≤ a.val by omega))
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ c a - c r.castSucc),
        max_eq_right (by linarith : (0 : ℝ) ≤ c b - c r.castSucc),
        max_eq_right (by linarith : (0 : ℝ) ≤ c k - c r.castSucc)]
      linear_combination J * hlc
    · have hx : c b ≤ c r.castSucc := hc (Fin.le_iff_val_le_val.mpr (show b.val ≤ r.val by omega))
      rw [max_eq_left (by linarith : c a - c r.castSucc ≤ 0),
        max_eq_left (by linarith : c b - c r.castSucc ≤ 0),
        max_eq_left (by linarith : c k - c r.castSucc ≤ 0)]
      ring

/-- Discrete chord-deficit identity (hinge representation): for `a ≤ k ≤ b` and `c a < c b`,
the chord of `gridPrim c v` on `[a, b]` minus its value at `k` is the sum of the interior jumps
weighted by the hinge weights. -/
lemma chord_sub_gridPrim {N : ℕ} (hN : 0 < N) {c : Fin (N + 1) → ℝ} (hc : Monotone c)
    (v : Fin N → ℝ) {a b k : Fin (N + 1)} (hak : a ≤ k) (hkb : k ≤ b) (hab : c a < c b) :
    gridPrim c v a + (gridPrim c v b - gridPrim c v a) * ((c k - c a) / (c b - c a)) -
        gridPrim c v k =
      ∑ r : Fin N,
        if a.val < r.val ∧ r.val < b.val then gridJump v r * hingeW c a b r k else 0 := by
  have hlc : (c b - c a) * ((c k - c a) / (c b - c a)) = c k - c a := by
    field_simp [ne_of_gt (sub_pos.mpr hab)]
  rw [gridPrim_closed hN hc v a, gridPrim_closed hN hc v b, gridPrim_closed hN hc v k,
    Finset.sum_congr rfl fun r _ => (hinge_term hc hak hkb hab r (gridJump v r)).symm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination v ⟨0, hN⟩ * hlc

/-- Bounds on the hinge weight of an interior jump: `0 ≤ w ≤ min (c k - c a) (c b - c k)`. -/
lemma hinge_bounds {N : ℕ} {c : Fin (N + 1) → ℝ} (hc : Monotone c)
    {a b k : Fin (N + 1)} (hak : a ≤ k) (hkb : k ≤ b) (hab : c a < c b) (r : Fin N)
    (hr : a.val < r.val ∧ r.val < b.val) :
    0 ≤ hingeW c a b r k ∧ hingeW c a b r k ≤ min (c k - c a) (c b - c k) := by
  have hD : 0 < c b - c a := sub_pos.mpr hab
  have hak' : c a ≤ c k := hc hak
  have hkb' : c k ≤ c b := hc hkb
  have hax : c a ≤ c r.castSucc := hc (Fin.le_iff_val_le_val.mpr (show a.val ≤ r.val by omega))
  have hxb : c r.castSucc ≤ c b := hc (Fin.le_iff_val_le_val.mpr (show r.val ≤ b.val by omega))
  unfold hingeW
  by_cases hk : k ≤ r.castSucc
  · have hkx : c k ≤ c r.castSucc := hc hk
    simp only [hk, ↓reduceIte]
    refine ⟨div_nonneg (mul_nonneg (sub_nonneg.2 hak') (sub_nonneg.2 hxb)) hD.le, le_min ?_ ?_⟩
    · rw [div_le_iff₀ hD]
      nlinarith [mul_nonneg (sub_nonneg.2 hak') (sub_nonneg.2 hax)]
    · rw [div_le_iff₀ hD]
      nlinarith [mul_nonneg (sub_nonneg.2 hak') (sub_nonneg.2 hkx), sq_nonneg (c b - c k)]
  · have hxk : c r.castSucc ≤ c k := hc (le_of_lt (not_le.mp hk))
    simp only [hk, ↓reduceIte]
    refine ⟨div_nonneg (mul_nonneg (sub_nonneg.2 hkb') (sub_nonneg.2 hax)) hD.le, le_min ?_ ?_⟩
    · rw [div_le_iff₀ hD]
      nlinarith [sq_nonneg (c k - c a), mul_nonneg (sub_nonneg.2 hkb') (sub_nonneg.2 hxk)]
    · rw [div_le_iff₀ hD]
      nlinarith [mul_nonneg (sub_nonneg.2 hkb') (sub_nonneg.2 hxb)]

/-- Midpoint identity: for knots `p` and `q = p + 1` bracketing the midpoint `(c a + c b) / 2`,
the hinge weights at `p` and `q` interpolate to half of the tent `min (c r - c a) (c b - c r)`. -/
lemma hinge_mid {N : ℕ} {c : Fin (N + 1) → ℝ} (hc : Monotone c)
    {a b p q : Fin (N + 1)} (hab : c a < c b) (hap : a ≤ p)
    (hpq : q.val = p.val + 1) (hcp : c p ≤ (c a + c b) / 2) (hcq : (c a + c b) / 2 ≤ c q)
    {lam : ℝ} (hlam : lam * (c q - c p) = (c a + c b) / 2 - c p) (r : Fin N) :
    (1 - lam) * hingeW c a b r p + lam * hingeW c a b r q =
      min (c r.castSucc - c a) (c b - c r.castSucc) / 2 := by
  have hD : c b - c a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hDi : (c b - c a) * (c b - c a)⁻¹ = 1 := mul_inv_cancel₀ hD
  have hlam' : (c p - c a) + lam * (c q - c p) = (c b - c a) / 2 := by linarith
  unfold hingeW
  by_cases hq : q ≤ r.castSucc
  · have hp : p ≤ r.castSucc :=
      le_trans (Fin.le_iff_val_le_val.mpr (show p.val ≤ q.val by omega)) hq
    have hqx : c q ≤ c r.castSucc := hc hq
    simp only [hp, hq, ↓reduceIte]
    rw [min_eq_right (by linarith)]
    linear_combination ((c b - c r.castSucc) * (c b - c a)⁻¹) * hlam' +
      ((c b - c r.castSucc) / 2) * hDi
  · by_cases hp : p ≤ r.castSucc
    · have hq' : ¬ q.val ≤ r.val := fun h => hq (Fin.le_iff_val_le_val.mpr h)
      have hp' : p.val ≤ r.val := Fin.le_iff_val_le_val.mp hp
      have hpx : p = r.castSucc := Fin.ext (show p.val = r.val by omega)
      simp only [hp, hq, ↓reduceIte]
      subst hpx
      rw [min_eq_left (by linarith)]
      linear_combination (-(c r.castSucc - c a) * (c b - c a)⁻¹) * hlam +
        ((c r.castSucc - c a) / 2) * hDi
    · have hxp : c r.castSucc ≤ c p := hc (le_of_lt (not_le.mp hp))
      simp only [hp, hq, ↓reduceIte]
      rw [min_eq_left (by linarith)]
      linear_combination (-(c r.castSucc - c a) * (c b - c a)⁻¹) * hlam +
        ((c r.castSucc - c a) / 2) * hDi

/-- Chord of `G` on `[a, b]` evaluated at the knot `k` (linear in the `c`-position). -/
noncomputable def chordG {N : ℕ} (c : Fin (N + 1) → ℝ) (G : Fin (N + 1) → ℝ)
    (a b k : Fin (N + 1)) : ℝ :=
  G a + (G b - G a) * ((c k - c a) / (c b - c a))

/-- Discrete convexity: the primitive lies below its chord on `[a, b]`. -/
lemma gridPrim_le_chordG {N : ℕ} (hN : 0 < N) {c : Fin (N + 1) → ℝ} (hc : Monotone c)
    (v : Fin N → ℝ) (hv : Monotone v) {a b k : Fin (N + 1)} (hak : a ≤ k) (hkb : k ≤ b)
    (hab : c a < c b) : gridPrim c v k ≤ chordG c (gridPrim c v) a b k := by
  have h := chord_sub_gridPrim hN hc v hak hkb hab
  have hnn : 0 ≤ ∑ r : Fin N,
      if a.val < r.val ∧ r.val < b.val then gridJump v r * hingeW c a b r k else 0 := by
    refine Finset.sum_nonneg fun r _ => ?_
    split_ifs with hr
    · exact mul_nonneg (gridJump_nonneg hv r) (hinge_bounds hc hak hkb hab r hr).1
    · exact le_rfl
  unfold chordG
  linarith

/-- Chord deficit bound: the chord of the primitive exceeds its value by at most the
distance-weighted interior jump mass. -/
lemma gridPrim_chordG_sub_le {N : ℕ} (hN : 0 < N) {c : Fin (N + 1) → ℝ}
    (hc : Monotone c) (v : Fin N → ℝ) (hv : Monotone v) {a b k : Fin (N + 1)}
    (hak : a ≤ k) (hkb : k ≤ b) (hab : c a < c b) :
    chordG c (gridPrim c v) a b k - gridPrim c v k ≤
      min (c k - c a) (c b - c k) *
        ∑ r : Fin N, if a.val < r.val ∧ r.val < b.val then gridJump v r else 0 := by
  have h := chord_sub_gridPrim hN hc v hak hkb hab
  have hle : ∑ r : Fin N,
      (if a.val < r.val ∧ r.val < b.val then gridJump v r * hingeW c a b r k else 0) ≤
      ∑ r : Fin N, min (c k - c a) (c b - c k) *
        (if a.val < r.val ∧ r.val < b.val then gridJump v r else 0) := by
    refine Finset.sum_le_sum fun r _ => ?_
    split_ifs with hr
    · have hH := (hinge_bounds hc hak hkb hab r hr).2
      have hJ := gridJump_nonneg hv r
      calc gridJump v r * hingeW c a b r k ≤ gridJump v r * min (c k - c a) (c b - c k) :=
            mul_le_mul_of_nonneg_left hH hJ
        _ = min (c k - c a) (c b - c k) * gridJump v r := mul_comm _ _
    · simp
  rw [Finset.mul_sum]
  unfold chordG
  linarith

/-- Midpoint identity: for knots `p` and `q = p + 1` bracketing the midpoint `(c a + c b) / 2`,
the tent sum `∑_{a < r < b} gridJump v r * min (c r - c a) (c b - c r)` equals twice the
interpolated chord deficits at `p` and `q`. -/
lemma gridPrim_mid_sum {N : ℕ} (hN : 0 < N) {c : Fin (N + 1) → ℝ} (hc : Monotone c)
    (v : Fin N → ℝ) {a b p q : Fin (N + 1)} (hab : c a < c b) (hap : a ≤ p) (hpb : p ≤ b)
    (hqb : q ≤ b) (hpq : q.val = p.val + 1) (hcp : c p ≤ (c a + c b) / 2)
    (hcq : (c a + c b) / 2 ≤ c q) {lam : ℝ} (hlam : lam * (c q - c p) = (c a + c b) / 2 - c p) :
    ∑ r : Fin N, (if a.val < r.val ∧ r.val < b.val then
        gridJump v r * min (c r.castSucc - c a) (c b - c r.castSucc) else 0) =
      2 * ((1 - lam) * (chordG c (gridPrim c v) a b p - gridPrim c v p) +
        lam * (chordG c (gridPrim c v) a b q - gridPrim c v q)) := by
  have hap' : a ≤ q := le_trans hap (Fin.le_iff_val_le_val.mpr (by omega))
  have hDp : chordG c (gridPrim c v) a b p - gridPrim c v p =
      ∑ r : Fin N, if a.val < r.val ∧ r.val < b.val then
        gridJump v r * hingeW c a b r p else 0 :=
    chord_sub_gridPrim hN hc v hap hpb hab
  have hDq : chordG c (gridPrim c v) a b q - gridPrim c v q =
      ∑ r : Fin N, if a.val < r.val ∧ r.val < b.val then
        gridJump v r * hingeW c a b r q else 0 :=
    chord_sub_gridPrim hN hc v hap' hqb hab
  rw [hDp, hDq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : a.val < r.val ∧ r.val < b.val
  · simp only [hr, and_self, ↓reduceIte]
    have hm := hinge_mid hc hab hap hpq hcp hcq hlam r
    linear_combination (-2 * gridJump v r) * hm
  · simp only [hr, ↓reduceIte]
    ring

/-- A bracketing pair: for `a < b` there are knots `p < q = p + 1` with `a ≤ p`, `q ≤ b`
and the midpoint `(c a + c b) / 2` in `[c p, c q]`. -/
lemma exists_mid_bracket {N : ℕ} {c : Fin (N + 1) → ℝ} (hcs : StrictMono c)
    {a b : Fin (N + 1)} (hab : a < b) :
    ∃ p q : Fin (N + 1), a ≤ p ∧ p < b ∧ q ≤ b ∧ q.val = p.val + 1 ∧
      c p ≤ (c a + c b) / 2 ∧ (c a + c b) / 2 ≤ c q := by
  classical
  have hca : c a < c b := hcs hab
  set S := Finset.univ.filter fun s : Fin (N + 1) => a ≤ s ∧ c s ≤ (c a + c b) / 2 with hS
  have hne : S.Nonempty := ⟨a, by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_refl a, by linarith⟩⟩
  have hmem := Finset.max'_mem S hne
  set p := S.max' hne with hp
  simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  obtain ⟨hap, hcp⟩ := hmem
  have hpb : p < b := by
    refine lt_of_not_ge fun h => ?_
    have : c b ≤ c p := hcs.monotone h
    linarith
  have hpval : p.val < b.val := Fin.lt_def.mp hpb
  have hpN : p.val + 1 < N + 1 := by
    have := b.isLt
    omega
  refine ⟨p, ⟨p.val + 1, hpN⟩, hap, hpb, ?_, rfl, hcp, ?_⟩
  · exact Fin.le_iff_val_le_val.mpr (show p.val + 1 ≤ b.val by omega)
  · by_contra hlt
    have hlt' : c (⟨p.val + 1, hpN⟩ : Fin (N + 1)) < (c a + c b) / 2 := not_le.mp hlt
    have hq_mem : (⟨p.val + 1, hpN⟩ : Fin (N + 1)) ∈ S := by
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨le_trans hap (Fin.le_iff_val_le_val.mpr (show p.val ≤ p.val + 1 by omega)),
        hlt'.le⟩
    have hle : (⟨p.val + 1, hpN⟩ : Fin (N + 1)) ≤ p := Finset.le_max' S _ hq_mem
    have h2 : p.val + 1 ≤ p.val := Fin.le_iff_val_le_val.mp hle
    omega

end Percolation
