/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.StepProfile.GridFormulas

/-!
# Replacing one factor in an ordered integral

Abel summation bounds the change in the integral by endpoint error and two weighted sums
of primitive errors at the jumps.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped Topology

namespace Percolation

/-- The jump of a grid function at `s`, when `p` is the preceding knot index. -/
theorem grid_jump_of {N : ℕ} (h : Fin N → ℝ) (s p : Fin N) (hp : p.val + 1 = s.val) :
    gridJump h s = h s - h p := by
  have hs : 0 < s.val := by omega
  have hpe : p = ⟨s.val - 1, by omega⟩ := Fin.ext (by simp; omega)
  rw [hpe]
  simp [gridJump, hs]

/-- Rising-jump inequality for a product of two nondecreasing sequences. -/
theorem grid_prod_rise_le {x0 x1 x2 y0 y1 y2 : ℝ}
    (hx0 : 0 ≤ x0) (hx01 : x0 ≤ x1) (hx12 : x1 ≤ x2) (hx2 : x2 ≤ 1)
    (hy0 : 0 ≤ y0) (hy01 : y0 ≤ y1) (hy12 : y1 ≤ y2) (hy2 : y2 ≤ 1) :
    0 ≤ (x2 - x0) * (y2 - y0) - (x1 - x0) * (y1 - y0) ∧
      (x2 - x0) * (y2 - y0) - (x1 - x0) * (y1 - y0) ≤ (x2 - x1) + (y2 - y1) := by
  have e : (x2 - x0) * (y2 - y0) - (x1 - x0) * (y1 - y0) =
      (x2 - x1) * (y2 - y0) + (x1 - x0) * (y2 - y1) := by ring
  have hA : 0 ≤ (x2 - x1) * (y2 - y0) := mul_nonneg (by linarith) (by linarith)
  have hB : 0 ≤ (x1 - x0) * (y2 - y1) := mul_nonneg (by linarith) (by linarith)
  have hC : (x2 - x1) * (y2 - y0) ≤ x2 - x1 := mul_le_of_le_one_right (by linarith) (by linarith)
  have hD : (x1 - x0) * (y2 - y1) ≤ y2 - y1 := mul_le_of_le_one_left (by linarith) (by linarith)
  rw [e]
  constructor <;> linarith

/-- Positive product of two nondecreasing increments in `[0, 1]`. -/
theorem grid_prod_nonneg {xp xs yp ys : ℝ} (hxs : xp ≤ xs)
    (hyp : 0 ≤ yp) (hys : yp ≤ ys) (hys1 : ys ≤ 1) :
    0 ≤ (xs - xp) * (ys - yp) ∧ (xs - xp) * (ys - yp) ≤ (xs - xp) + (ys - yp) := by
  have hA : 0 ≤ (xs - xp) * (ys - yp) := mul_nonneg (by linarith) (by linarith)
  have hC : (xs - xp) * (ys - yp) ≤ xs - xp := mul_le_of_le_one_right (by linarith) (by linarith)
  constructor <;> linarith

/-- Falling-jump inequality for a product with a fixed right endpoint, strict case. -/
theorem grid_prod_fall_le {xp xs xb yp ys yb : ℝ}
    (hx0 : 0 ≤ xp) (hxs : xp ≤ xs) (hsb : xs ≤ xb) (hxb : xb ≤ 1)
    (hy0 : 0 ≤ yp) (hys : yp ≤ ys) (hyb : ys ≤ yb) (hyb1 : yb ≤ 1) :
    -((xs - xp) + (ys - yp)) ≤ (xb - xs) * (yb - ys) - (xb - xp) * (yb - yp) ∧
      (xb - xs) * (yb - ys) - (xb - xp) * (yb - yp) ≤ 0 := by
  have e : (xb - xs) * (yb - ys) - (xb - xp) * (yb - yp) =
      -((xs - xp) * (yb - yp) + (xb - xs) * (ys - yp)) := by ring
  have hA : 0 ≤ (xs - xp) * (yb - yp) := mul_nonneg (by linarith) (by linarith)
  have hB : 0 ≤ (xb - xs) * (ys - yp) := mul_nonneg (by linarith) (by linarith)
  have hC : (xs - xp) * (yb - yp) ≤ xs - xp := mul_le_of_le_one_right (by linarith) (by linarith)
  have hD : (xb - xs) * (ys - yp) ≤ ys - yp := mul_le_of_le_one_left (by linarith) (by linarith)
  rw [e]
  constructor <;> linarith

/-- Falling-jump inequality for a product with a fixed right endpoint, equal case. -/
theorem grid_prod_sub_eq {xp xs yp ys : ℝ} (hxs : xp ≤ xs)
    (hyp : 0 ≤ yp) (hys : yp ≤ ys) (hys1 : ys ≤ 1) :
    -((xs - xp) + (ys - yp)) ≤ -((xs - xp) * (ys - yp)) ∧ -((xs - xp) * (ys - yp)) ≤ 0 := by
  have hA : 0 ≤ (xs - xp) * (ys - yp) := mul_nonneg (by linarith) (by linarith)
  have hC : (xs - xp) * (ys - yp) ≤ xs - xp := mul_le_of_le_one_right (by linarith) (by linarith)
  constructor <;> linarith

/-- The jump of the indicator-weighted product, at a point to the right of the piece index. -/
theorem grid_jump_rise {N : ℕ} {gv hv : Fin N → ℝ} (hg : Monotone gv) (hh : Monotone hv)
    (hg01 : ∀ r, gv r ∈ Icc (0 : ℝ) 1) (hh01 : ∀ r, hv r ∈ Icc (0 : ℝ) 1) (a s : Fin N) :
    0 ≤ gridJump (fun b => if a < b then (gv b - gv a) * (hv b - hv a) else 0) s ∧
      gridJump (fun b => if a < b then (gv b - gv a) * (hv b - hv a) else 0) s ≤
        gridJump gv s + gridJump hv s := by
  by_cases hs : s.val = 0
  · rw [gridJump_eq_zero_of_val _ hs, gridJump_eq_zero_of_val gv hs, gridJump_eq_zero_of_val hv hs]
    simp
  · obtain ⟨p, hp⟩ : ∃ p : Fin N, p.val + 1 = s.val := ⟨⟨s.val - 1, by omega⟩, by simp; omega⟩
    have hps : p < s := Fin.lt_def.mpr (by omega)
    rw [grid_jump_of (fun b => if a < b then (gv b - gv a) * (hv b - hv a) else 0) s p hp,
      grid_jump_of gv s p hp, grid_jump_of hv s p hp]
    have hgp : gv p ≤ gv s := hg hps.le
    have hhp : hv p ≤ hv s := hh hps.le
    rcases lt_trichotomy a p with hap | hap | hap
    · have has : a < s := lt_trans hap hps
      simp only [has, hap, ↓reduceIte]
      have hR := grid_prod_rise_le (x0 := gv a) (x1 := gv p) (x2 := gv s)
        (y0 := hv a) (y1 := hv p) (y2 := hv s) (hg01 a).1 (hg hap.le) hgp (hg01 s).2
        (hh01 a).1 (hh hap.le) hhp (hh01 s).2
      exact hR
    · subst hap
      have has : a < s := hps
      simp only [has, lt_irrefl, ↓reduceIte]
      have hR := grid_prod_nonneg (xp := gv a) (xs := gv s) (yp := hv a) (ys := hv s)
        hgp (hh01 a).1 hhp (hh01 s).2
      constructor
      · linarith [hR.1]
      · linarith [hR.2]
    · have hns : ¬ a < s := fun h => by
        have h1 : a.val < s.val := Fin.lt_def.mp h
        have h2 : p.val < a.val := Fin.lt_def.mp hap
        omega
      have hnp : ¬ a < p := not_lt.mpr hap.le
      simp only [hns, hnp, ↓reduceIte, sub_zero]
      constructor
      · have := hg hps.le
        have := hh hps.le
        linarith
      · have := hg hps.le
        have := hh hps.le
        linarith

/-- The jump of the indicator-weighted product, at a point left of the right endpoint. -/
theorem grid_jump_fall {N : ℕ} {gv hv : Fin N → ℝ} (hg : Monotone gv) (hh : Monotone hv)
    (hg01 : ∀ r, gv r ∈ Icc (0 : ℝ) 1) (hh01 : ∀ r, hv r ∈ Icc (0 : ℝ) 1) (b s : Fin N) :
    -(gridJump gv s + gridJump hv s) ≤
        gridJump (fun a => if a < b then (gv b - gv a) * (hv b - hv a) else 0) s ∧
      gridJump (fun a => if a < b then (gv b - gv a) * (hv b - hv a) else 0) s ≤ 0 := by
  by_cases hs : s.val = 0
  · rw [gridJump_eq_zero_of_val gv hs, gridJump_eq_zero_of_val hv hs,
      gridJump_eq_zero_of_val (fun a => if a < b then (gv b - gv a) * (hv b - hv a) else 0) hs]
    simp
  · obtain ⟨p, hp⟩ : ∃ p : Fin N, p.val + 1 = s.val := ⟨⟨s.val - 1, by omega⟩, by simp; omega⟩
    have hps : p < s := Fin.lt_def.mpr (by omega)
    rw [grid_jump_of (fun a => if a < b then (gv b - gv a) * (hv b - hv a) else 0) s p hp,
      grid_jump_of gv s p hp, grid_jump_of hv s p hp]
    have hgp : gv p ≤ gv s := hg hps.le
    have hhp : hv p ≤ hv s := hh hps.le
    have hgj : 0 ≤ gv s - gv p := by linarith
    have hhj : 0 ≤ hv s - hv p := by linarith
    rcases lt_trichotomy s b with hsb | hsb | hsb
    · have hpb : p < b := lt_trans hps hsb
      simp only [hsb, hpb, ↓reduceIte]
      have hR := grid_prod_fall_le (xp := gv p) (xs := gv s) (xb := gv b)
        (yp := hv p) (ys := hv s) (yb := hv b) (hg01 p).1 hgp (hg hsb.le) (hg01 b).2
        (hh01 p).1 hhp (hh hsb.le) (hh01 b).2
      constructor
      · linarith [hR.1]
      · linarith [hR.2]
    · subst hsb
      have hpb : p < s := hps
      simp only [lt_irrefl, hpb, ↓reduceIte, zero_sub]
      have hR := grid_prod_sub_eq (xp := gv p) (xs := gv s) (yp := hv p) (ys := hv s)
        hgp (hh01 p).1 hhp (hh01 s).2
      constructor
      · linarith [hR.1]
      · linarith [hR.2]
    · have hns : ¬ s < b := not_lt.mpr hsb.le
      have hnp : ¬ p < b := fun h => by
        have h1 : b.val < s.val := Fin.lt_def.mp hsb
        have h2 : p.val < b.val := Fin.lt_def.mp h
        omega
      simp only [hns, hnp, ↓reduceIte, sub_zero]
      constructor
      · linarith
      · linarith

/-- The lengths of the pieces of a grid add up to `1`. -/
theorem grid_sum_len {N : ℕ} {c : Fin (N + 1) → ℝ} (hc0 : c 0 = 0)
    (hc1 : c (Fin.last N) = 1) : ∑ r : Fin N, (c r.succ - c r.castSucc) = 1 := by
  have key := grid_sum_telescope c (Fin.last N)
  rw [hc0, hc1] at key
  simp only [Fin.val_last, Fin.is_lt, ↓reduceIte, sub_zero] at key
  exact key

/-- The first cubic sum is bounded by the total weight `G(1) + S`. -/
theorem grid_cubic_prefix_le {N : ℕ} (hN : 0 < N) {c : Fin (N + 1) → ℝ} (hc0 : c 0 = 0)
    (hc1 : c (Fin.last N) = 1) (hcm : Monotone c) {G : Fin (N + 1) → ℝ} (hG0 : G 0 = 0)
    (hGnn : ∀ k, 0 ≤ G k) {gv hv : Fin N → ℝ} (hg : Monotone gv) (hh : Monotone hv)
    (hg01 : ∀ r, gv r ∈ Icc (0 : ℝ) 1) (hh01 : ∀ r, hv r ∈ Icc (0 : ℝ) 1) :
    -(G (Fin.last N) + ∑ r : Fin N, G r.castSucc * (gridJump gv r + gridJump hv r)) ≤
        ∑ a : Fin N, ∑ b : Fin N, (if a < b then
          (c a.succ - c a.castSucc) * ((G b.succ - G b.castSucc) * ((gv b - gv a) * (hv b - hv a)))
          else 0) ∧
      ∑ a : Fin N, ∑ b : Fin N, (if a < b then
          (c a.succ - c a.castSucc) * ((G b.succ - G b.castSucc) * ((gv b - gv a) * (hv b - hv a)))
          else 0) ≤
      G (Fin.last N) + ∑ r : Fin N, G r.castSucc * (gridJump gv r + gridJump hv r) := by
  set S := ∑ r : Fin N, G r.castSucc * (gridJump gv r + gridJump hv r) with hS
  have hGL : 0 ≤ G (Fin.last N) := hGnn _
  have hlen : ∀ a : Fin N, 0 ≤ c a.succ - c a.castSucc := fun a =>
    sub_nonneg.mpr (hcm (Fin.castSucc_lt_succ (i := a)).le)
  have hI : ∀ a : Fin N,
      -(G (Fin.last N) + S) ≤ ∑ b : Fin N, (G b.succ - G b.castSucc) *
          (if a < b then (gv b - gv a) * (hv b - hv a) else 0) ∧
      ∑ b : Fin N, (G b.succ - G b.castSucc) *
          (if a < b then (gv b - gv a) * (hv b - hv a) else 0) ≤ G (Fin.last N) + S := by
    intro a
    have hφ01 : ∀ b : Fin N, 0 ≤ (if a < b then (gv b - gv a) * (hv b - hv a) else 0) ∧
        (if a < b then (gv b - gv a) * (hv b - hv a) else 0) ≤ 1 := by
      intro b
      by_cases hab : a < b
      · simp only [hab, ↓reduceIte]
        have h1 := hg01 b
        have h2 := hg01 a
        have h3 := hh01 b
        have h4 := hh01 a
        have hgab : gv a ≤ gv b := hg hab.le
        have hhab : hv a ≤ hv b := hh hab.le
        have hR := grid_prod_nonneg (xp := gv a) (xs := gv b) (yp := hv a) (ys := hv b)
          hgab h4.1 hhab h3.2
        refine ⟨hR.1, ?_⟩
        have hx1 : gv b - gv a ≤ 1 := by linarith [h1.2, h2.1]
        exact (mul_le_of_le_one_left (sub_nonneg.mpr hhab) hx1).trans (by linarith [h3.2, h4.1])
      · simp [hab]
    have habel := grid_abel hN hG0
      (fun b : Fin N => if a < b then (gv b - gv a) * (hv b - hv a) else 0)
    have hBnn : 0 ≤ ∑ r : Fin N, G r.castSucc * gridJump
        (fun b : Fin N => if a < b then (gv b - gv a) * (hv b - hv a) else 0) r :=
      Finset.sum_nonneg (fun r _ => mul_nonneg (hGnn _)
        ((grid_jump_rise hg hh hg01 hh01 a r).1))
    have hBS : ∑ r : Fin N, G r.castSucc * gridJump
        (fun b : Fin N => if a < b then (gv b - gv a) * (hv b - hv a) else 0) r ≤ S :=
      Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left
        ((grid_jump_rise hg hh hg01 hh01 a r).2) (hGnn _))
    have hA0 := mul_nonneg hGL (hφ01 (⟨N - 1, by omega⟩ : Fin N)).1
    have hA1 := mul_le_of_le_one_right hGL (hφ01 (⟨N - 1, by omega⟩ : Fin N)).2
    constructor <;> linarith
  have hT1eq : (∑ a : Fin N, ∑ b : Fin N, (if a < b then
          (c a.succ - c a.castSucc) * ((G b.succ - G b.castSucc) * ((gv b - gv a) * (hv b - hv a)))
          else 0)) = ∑ a : Fin N, (c a.succ - c a.castSucc) * ∑ b : Fin N,
            (G b.succ - G b.castSucc) * (if a < b then (gv b - gv a) * (hv b - hv a) else 0) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte]
    · simp only [hab, ↓reduceIte, mul_zero]
  have hlen1 := grid_sum_len hc0 hc1
  rw [hT1eq]
  constructor
  · calc -(G (Fin.last N) + S) =
          ∑ a : Fin N, (c a.succ - c a.castSucc) * (-(G (Fin.last N) + S)) := by
          rw [← Finset.sum_mul, hlen1, one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hI a).1 (hlen a))
  · calc _ ≤ ∑ a : Fin N, (c a.succ - c a.castSucc) * (G (Fin.last N) + S) :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hI a).2 (hlen a))
      _ = G (Fin.last N) + S := by rw [← Finset.sum_mul, hlen1, one_mul]

/-- The second cubic sum lies in `[0, S]`. -/
theorem grid_cubic_suffix_le {N : ℕ} (hN : 0 < N) {c : Fin (N + 1) → ℝ} (hc0 : c 0 = 0)
    (hc1 : c (Fin.last N) = 1) (hcm : Monotone c) {G : Fin (N + 1) → ℝ} (hG0 : G 0 = 0)
    (hGnn : ∀ k, 0 ≤ G k) {gv hv : Fin N → ℝ} (hg : Monotone gv) (hh : Monotone hv)
    (hg01 : ∀ r, gv r ∈ Icc (0 : ℝ) 1) (hh01 : ∀ r, hv r ∈ Icc (0 : ℝ) 1) :
    0 ≤ ∑ a : Fin N, ∑ b : Fin N, (if a < b then
          (c b.succ - c b.castSucc) * ((G a.succ - G a.castSucc) * ((gv b - gv a) * (hv b - hv a)))
          else 0) ∧
      ∑ a : Fin N, ∑ b : Fin N, (if a < b then
          (c b.succ - c b.castSucc) * ((G a.succ - G a.castSucc) * ((gv b - gv a) * (hv b - hv a)))
          else 0) ≤ ∑ r : Fin N, G r.castSucc * (gridJump gv r + gridJump hv r) := by
  set S := ∑ r : Fin N, G r.castSucc * (gridJump gv r + gridJump hv r) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun r _ =>
    mul_nonneg (hGnn _) (add_nonneg (gridJump_nonneg hg r) (gridJump_nonneg hh r)))
  have hlen : ∀ b : Fin N, 0 ≤ c b.succ - c b.castSucc := fun b =>
    sub_nonneg.mpr (hcm (Fin.castSucc_lt_succ (i := b)).le)
  have hJ : ∀ b : Fin N, 0 ≤ ∑ a : Fin N, (G a.succ - G a.castSucc) *
        (if a < b then (gv b - gv a) * (hv b - hv a) else 0) ∧
      ∑ a : Fin N, (G a.succ - G a.castSucc) *
        (if a < b then (gv b - gv a) * (hv b - hv a) else 0) ≤ S := by
    intro b
    have habel := grid_abel hN hG0
      (fun a : Fin N => if a < b then (gv b - gv a) * (hv b - hv a) else 0)
    have hlast0 : (if (⟨N - 1, by omega⟩ : Fin N) < b then
        (gv b - gv (⟨N - 1, by omega⟩ : Fin N)) * (hv b - hv (⟨N - 1, by omega⟩ : Fin N)) else 0)
        = 0 := by
      have hb := b.isLt
      have hnot : ¬ ((⟨N - 1, by omega⟩ : Fin N) < b) := fun h => by
        have := Fin.lt_def.mp h
        simp only at this
        omega
      simp [hnot]
    have hjlo : ∑ r : Fin N, G r.castSucc * gridJump
        (fun a : Fin N => if a < b then (gv b - gv a) * (hv b - hv a) else 0) r ≤ 0 :=
      Finset.sum_nonpos (fun r _ => mul_nonpos_of_nonneg_of_nonpos (hGnn _)
        ((grid_jump_fall hg hh hg01 hh01 b r).2))
    have hjhi : -S ≤ ∑ r : Fin N, G r.castSucc * gridJump
        (fun a : Fin N => if a < b then (gv b - gv a) * (hv b - hv a) else 0) r := by
      have h1 : ∑ r : Fin N, G r.castSucc * -(gridJump gv r + gridJump hv r) ≤
          ∑ r : Fin N, G r.castSucc * gridJump
            (fun a : Fin N => if a < b then (gv b - gv a) * (hv b - hv a) else 0) r :=
        Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left
          (grid_jump_fall hg hh hg01 hh01 b r).1 (hGnn _))
      have h2 : ∑ r : Fin N, G r.castSucc * -(gridJump gv r + gridJump hv r) = -S := by
        rw [hS, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun r _ => by ring)
      linarith
    rw [hlast0, mul_zero, zero_sub] at habel
    constructor <;> linarith
  have hT2eq : (∑ a : Fin N, ∑ b : Fin N, (if a < b then
          (c b.succ - c b.castSucc) * ((G a.succ - G a.castSucc) * ((gv b - gv a) * (hv b - hv a)))
          else 0)) = ∑ b : Fin N, (c b.succ - c b.castSucc) * ∑ a : Fin N,
            (G a.succ - G a.castSucc) * (if a < b then (gv b - gv a) * (hv b - hv a) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte]
    · simp only [hab, ↓reduceIte, mul_zero]
  have hlen1 := grid_sum_len hc0 hc1
  rw [hT2eq]
  constructor
  · exact Finset.sum_nonneg (fun b _ => mul_nonneg (hlen b) (hJ b).1)
  · calc _ ≤ ∑ b : Fin N, (c b.succ - c b.castSucc) * S :=
          Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hJ b).2 (hlen b))
      _ = S := by rw [← Finset.sum_mul, hlen1, one_mul]

/-- **Replacement bounds by integration by parts**: if `X` and `f` match `Xv, fv` on `c` with
`gridPrim c fv k ≤ gridPrim c Xv k` for all `k`, then:
1. For any `h` matching `hv` on `c`:
   `|∫₀¹ (X t - f t) * h t| ≤ (P 1 - F 1) + ∑ r, (P(c_r) - F(c_r)) * Δh(r)`.
2. For any `g, h` matching `gv, hv` on `c`:
   `|orderedInc3 X g h - orderedInc3 f g h| ≤
     (P 1 - F 1) + 2 * ∑ r, (P(c_r) - F(c_r)) * (Δg(r) + Δh(r))`. -/
theorem grid_replace_bounds {N : ℕ} (hN : 0 < N) {c : Fin (N + 1) → ℝ}
    (hc0 : c 0 = 0) (hc1 : c (Fin.last N) = 1) (hc : StrictMono c)
    {Xv fv : Fin N → ℝ} {X f : ℝ → ℝ} (hX : MatchesGrid c Xv X) (hf : MatchesGrid c fv f)
    (hdom : ∀ k : Fin (N + 1), gridPrim c fv k ≤ gridPrim c Xv k) :
    (∀ {hv : Fin N → ℝ} {h : ℝ → ℝ}, MatchesGrid c hv h →
      |∫ t in (0 : ℝ)..1, (X t - f t) * h t| ≤
        (gridPrim c Xv (Fin.last N) - gridPrim c fv (Fin.last N)) +
          ∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c fv r.castSucc) * gridJump hv r) ∧
    (∀ {gv hv : Fin N → ℝ} {g h : ℝ → ℝ}, MatchesGrid c gv g → MatchesGrid c hv h →
      |orderedInc3 X g h - orderedInc3 f g h| ≤
        (gridPrim c Xv (Fin.last N) - gridPrim c fv (Fin.last N)) +
          2 * ∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c fv r.castSucc) *
            (gridJump gv r + gridJump hv r)) := by
  have hcm : Monotone c := hc.monotone
  obtain ⟨G, hGdef⟩ : ∃ G : Fin (N + 1) → ℝ, ∀ k, G k = gridPrim c Xv k - gridPrim c fv k :=
    ⟨fun k => gridPrim c Xv k - gridPrim c fv k, fun k => rfl⟩
  have hG0 : G 0 = 0 := by
    rw [hGdef, gridPrim_zero, gridPrim_zero]
    ring
  have hGnn : ∀ k, 0 ≤ G k := fun k => by
    rw [hGdef]
    exact sub_nonneg.mpr (hdom k)
  have hΔ : ∀ r : Fin N, G r.succ - G r.castSucc = (c r.succ - c r.castSucc) * (Xv r - fv r) := by
    intro r
    rw [hGdef, hGdef, gridPrim_succ c Xv r, gridPrim_succ c fv r]
    ring
  have hGL : ∀ r : Fin N, gridPrim c Xv r.castSucc - gridPrim c fv r.castSucc = G r.castSucc :=
    fun r => (hGdef _).symm
  have hGLast : gridPrim c Xv (Fin.last N) - gridPrim c fv (Fin.last N) = G (Fin.last N) :=
    (hGdef _).symm
  constructor
  · intro hv h hh
    have hvm : ∀ r : Fin N, ∀ t ∈ Ioo (c r.castSucc) (c r.succ), (X t - f t) * h t =
        (Xv r - fv r) * hv r := by
      intro r t ht
      rw [hX.2.2 r t ht, hf.2.2 r t ht, hh.2.2 r t ht]
    have hYint : ∀ r : Fin N, IntervalIntegrable (fun t => (X t - f t) * h t) volume
        (c r.castSucc) (c r.succ) :=
      fun r => grid_intervalIntegrable_of_const (hcm (Fin.castSucc_lt_succ (i := r)).le) (hvm r)
    have hsum : ∫ t in (0 : ℝ)..1, (X t - f t) * h t =
        ∑ r : Fin N, (G r.succ - G r.castSucc) * hv r := by
      have h1 := grid_integral_prefix hc0 hYint (Fin.last N)
      rw [hc1] at h1
      rw [h1]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have hr : r.val < (Fin.last N).val := by simp
      simp only [hr, ↓reduceIte]
      rw [grid_integral_of_const (hcm (Fin.castSucc_lt_succ (i := r)).le) (hvm r), hΔ r]
      ring
    have habel := grid_abel hN hG0 hv
    rw [hsum, habel]
    have hJnn : ∀ r : Fin N, 0 ≤ gridJump hv r := fun r => gridJump_nonneg hh.1 r
    have hB0 : 0 ≤ ∑ r : Fin N, G r.castSucc * gridJump hv r :=
      Finset.sum_nonneg (fun r _ => mul_nonneg (hGnn _) (hJnn r))
    have hA0 : 0 ≤ G (Fin.last N) * hv ⟨N - 1, by omega⟩ :=
      mul_nonneg (hGnn _) (hh.2.1 _).1
    have hA1 : G (Fin.last N) * hv ⟨N - 1, by omega⟩ ≤ G (Fin.last N) :=
      mul_le_of_le_one_right (hGnn _) (hh.2.1 _).2
    simp only [hGL, hGLast]
    rw [abs_sub_le_iff]
    constructor <;> linarith
  · intro gv hv g h hg hh
    have hK : ∀ a b : Fin N, ∀ u ∈ Ioo (c a.castSucc) (c a.succ),
        ∀ v ∈ Ioo (c b.castSucc) (c b.succ),
        (X v - X u) * (g v - g u) * (h v - h u) =
          (Xv b - Xv a) * (gv b - gv a) * (hv b - hv a) := by
      intro a b u hu v hv'
      rw [hX.2.2 a u hu, hX.2.2 b v hv', hg.2.2 a u hu, hg.2.2 b v hv', hh.2.2 a u hu,
        hh.2.2 b v hv']
    have hK' : ∀ a b : Fin N, ∀ u ∈ Ioo (c a.castSucc) (c a.succ),
        ∀ v ∈ Ioo (c b.castSucc) (c b.succ),
        (f v - f u) * (g v - g u) * (h v - h u) =
          (fv b - fv a) * (gv b - gv a) * (hv b - hv a) := by
      intro a b u hu v hv'
      rw [hf.2.2 a u hu, hf.2.2 b v hv', hg.2.2 a u hu, hg.2.2 b v hv', hh.2.2 a u hu,
        hh.2.2 b v hv']
    have hκ : ∀ a : Fin N, (Xv a - Xv a) * (gv a - gv a) * (hv a - hv a) = 0 :=
      fun a => by ring
    have hκ' : ∀ a : Fin N, (fv a - fv a) * (gv a - gv a) * (hv a - hv a) = 0 :=
      fun a => by ring
    have hKint : ∀ u : ℝ, ∀ b : Fin N, ∃ w : ℝ, ∀ v ∈ Ioo (c b.castSucc) (c b.succ),
        (X v - X u) * (g v - g u) * (h v - h u) = w := by
      intro u b
      refine ⟨(Xv b - X u) * (gv b - g u) * (hv b - h u), fun v hv' => ?_⟩
      rw [hX.2.2 b v hv', hg.2.2 b v hv', hh.2.2 b v hv']
    have hKint' : ∀ u : ℝ, ∀ b : Fin N, ∃ w : ℝ, ∀ v ∈ Ioo (c b.castSucc) (c b.succ),
        (f v - f u) * (g v - g u) * (h v - h u) = w := by
      intro u b
      refine ⟨(fv b - f u) * (gv b - g u) * (hv b - h u), fun v hv' => ?_⟩
      rw [hf.2.2 b v hv', hg.2.2 b v hv', hh.2.2 b v hv']
    have hDX : orderedInc3 X g h = ∑ a : Fin N, ∑ b : Fin N, (if a < b then
        (c a.succ - c a.castSucc) * ((c b.succ - c b.castSucc) *
          ((Xv b - Xv a) * (gv b - gv a) * (hv b - hv a))) else 0) := by
      unfold orderedInc3
      exact grid_double_integral hc0 hc1 hcm
        (K := fun u v => (X v - X u) * (g v - g u) * (h v - h u))
        (κ := fun a b => (Xv b - Xv a) * (gv b - gv a) * (hv b - hv a)) hK hκ hKint
    have hDF : orderedInc3 f g h = ∑ a : Fin N, ∑ b : Fin N, (if a < b then
        (c a.succ - c a.castSucc) * ((c b.succ - c b.castSucc) *
          ((fv b - fv a) * (gv b - gv a) * (hv b - hv a))) else 0) := by
      unfold orderedInc3
      exact grid_double_integral hc0 hc1 hcm
        (K := fun u v => (f v - f u) * (g v - g u) * (h v - h u))
        (κ := fun a b => (fv b - fv a) * (gv b - gv a) * (hv b - hv a)) hK' hκ' hKint'
    have hDiff : orderedInc3 X g h - orderedInc3 f g h =
        (∑ a : Fin N, ∑ b : Fin N, (if a < b then
          (c a.succ - c a.castSucc) * ((G b.succ - G b.castSucc) *
            ((gv b - gv a) * (hv b - hv a))) else 0)) -
        (∑ a : Fin N, ∑ b : Fin N, (if a < b then
          (c b.succ - c b.castSucc) * ((G a.succ - G a.castSucc) *
            ((gv b - gv a) * (hv b - hv a))) else 0)) := by
      rw [hDX, hDF, ← Finset.sum_sub_distrib]
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      by_cases hab : a < b
      · simp only [hab, ↓reduceIte]
        rw [hΔ a, hΔ b]
        ring
      · simp only [hab, ↓reduceIte, sub_self]
    have hT1 := grid_cubic_prefix_le hN hc0 hc1 hcm hG0 hGnn hg.1 hh.1 hg.2.1 hh.2.1
    have hT2 := grid_cubic_suffix_le hN hc0 hc1 hcm hG0 hGnn hg.1 hh.1 hg.2.1 hh.2.1
    rw [hDiff]
    simp only [hGL, hGLast]
    rw [abs_le]
    constructor <;> linarith [hT1.1, hT1.2, hT2.1, hT2.2]

end Percolation
