/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Reduction.PairQuadratic.Compiler
public import Percolation.Undecidability.Syntax.CoefficientBounds

/-!
# Error bounds for a multiplication table

A single error allowance controls every gate, with linear growth in the
number of factors.
See `GUIDE.md` §10, quadratic inequalities in pair probabilities.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws
open scoped Percolation.Partitions

namespace Percolation

local notation "sortedPairs" => List.insertionSort (fun a b : ℕ × ℕ => toLex a ≤ toLex b)

namespace PairQuadratic

/-- The algebra of one gate step: the error of `A ≈ X_e · P` from the error of the two children. -/
private theorem gate_step_alg {A B C Xe Y P H v k : ℝ} (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (hXe0 : 0 ≤ Xe) (hXe1 : Xe ≤ 1) (hH0 : 0 ≤ H)
    (h1 : H * |B - Xe| ≤ v) (h2 : H * |C - Y| ≤ v) (h3 : 0 ≤ A - B * C)
    (h3' : H * (A - B * C) ≤ v) (hrest : H * |Y - P| ≤ 3 * k * v) :
    H * |A - Xe * P| ≤ 3 * (k + 1) * v := by
  have hid : A - Xe * P = (A - B * C) + (B - Xe) * C + Xe * (C - Y) + Xe * (Y - P) := by ring
  have hsplit : |A - Xe * P| ≤ |A - B * C| + |(B - Xe) * C| + |Xe * (C - Y)| + |Xe * (Y - P)| := by
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add_left
      ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
  have hmul := mul_le_mul_of_nonneg_left hsplit hH0
  rw [mul_add, mul_add, mul_add, abs_of_nonneg h3, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg hC0, abs_of_nonneg hXe0] at hmul
  have hB := (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (abs_nonneg (B - Xe)) hC1) hH0).trans h1
  have hC := (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg (C - Y)) hXe1) hH0).trans h2
  have hY := (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg (Y - P)) hXe1) hH0).trans hrest
  linarith only [hmul, h3', hB, hC, hY]

/-- The error of the gate output of a monomial with `k + 1` factors, scaled by `H`, is at most
`3 k v`, under the gate bounds for the table `allPairGates n D`. -/
theorem monomial_error {n D : ℕ} (x : ℕ × ℕ → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    {v H : ℝ} (hH : 2 ≤ H)
    (hG1 : ∀ idx < (allPairGates n D).length,
      H * |x (0, n + 3 + 2 * idx) -
        x (gateOutPair n (allPairGates n D) (((allPairGates n D).getD idx []).take 1))| ≤ v)
    (hG2 : ∀ idx < (allPairGates n D).length,
      H * |x (0, n + 3 + 2 * idx + 1) -
        x (gateOutPair n (allPairGates n D) (((allPairGates n D).getD idx []).drop 1))| ≤ v)
    (hG3 : ∀ idx < (allPairGates n D).length,
      0 ≤ x (n + 3 + 2 * idx, n + 3 + 2 * idx + 1) -
          x (0, n + 3 + 2 * idx) * x (0, n + 3 + 2 * idx + 1) ∧
        H * (x (n + 3 + 2 * idx, n + 3 + 2 * idx + 1) -
          x (0, n + 3 + 2 * idx) * x (0, n + 3 + 2 * idx + 1)) ≤ v) :
    ∀ k : ℕ, ∀ m : List (ℕ × ℕ), m.length = k + 1 → k + 1 ≤ D →
      (∀ e ∈ m, e.1 < e.2 ∧ e.2 < n) →
      H * |x (gateOutPair n (allPairGates n D) m) - (m.map x).prod| ≤ 3 * k * v := by
  intro k
  induction k with
  | zero =>
    intro m hm _ _
    obtain ⟨e, rfl⟩ : ∃ e, m = [e] := by
      rcases m with _ | ⟨e, _ | ⟨e', rest⟩⟩
      · simp at hm
      · exact ⟨e, rfl⟩
      · simp at hm
    rw [gateOutPair_single]
    simp
  | succ k ih =>
    intro m hm hkD hmpairs
    have hsl : (sortedPairs m).length = k + 2 := by rw [List.length_insertionSort, hm]
    obtain ⟨e, e', rest, hs⟩ : ∃ (e e' : ℕ × ℕ) (rest : List (ℕ × ℕ)),
        sortedPairs m = e :: e' :: rest := by
      rcases hsort : sortedPairs m with _ | ⟨e, _ | ⟨e', rest⟩⟩
      · rw [hsort] at hsl; simp at hsl
      · rw [hsort] at hsl; simp at hsl
      · exact ⟨e, e', rest, rfl⟩
    have hmem : sortedPairs m ∈ allPairGates n D :=
      sortedPairs_mem_allPairGates hmpairs (by omega) (by omega)
    rw [hs] at hmem
    obtain ⟨-, -, hoff⟩ := mem_allPairGates_bounds hmem
    have hidx : (allPairGates n D).idxOf (e :: e' :: rest) < (allPairGates n D).length :=
      List.idxOf_lt_length_iff.2 hmem
    have hget : (allPairGates n D).getD ((allPairGates n D).idxOf (e :: e' :: rest)) [] =
        e :: e' :: rest := by
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx]
    have hout := gateOutPair_of_sortedPairs n (allPairGates n D) hs
    have h1 := hG1 _ hidx
    have h2 := hG2 _ hidx
    have h3 := hG3 _ hidx
    rw [hget] at h1 h2
    have htake : (e :: e' :: rest).take 1 = [e] := rfl
    have hdrop : (e :: e' :: rest).drop 1 = e' :: rest := rfl
    rw [htake, gateOutPair_single] at h1
    rw [hdrop] at h2
    have hl : (e :: e' :: rest).length = k + 2 := by rw [← hs, List.length_insertionSort, hm]
    have hl' : (e' :: rest).length = k + 1 := by simp only [List.length_cons] at hl ⊢; omega
    have hrest := ih (e' :: rest) hl' (by omega) (fun y hy => hoff y (List.mem_cons_of_mem _ hy))
    have hprod : ((e :: e' :: rest).map x).prod = x e * ((e' :: rest).map x).prod := by
      simp [List.map_cons, List.prod_cons]
    have hperm : ((sortedPairs m).map x).prod = (m.map x).prod :=
      ((List.perm_insertionSort _ m).map x).prod_eq
    rw [hout, ← hperm, hs, hprod]
    have key := gate_step_alg (A := x (n + 3 + 2 * (allPairGates n D).idxOf (e :: e' :: rest),
        n + 3 + 2 * (allPairGates n D).idxOf (e :: e' :: rest) + 1))
      (B := x (0, n + 3 + 2 * (allPairGates n D).idxOf (e :: e' :: rest)))
      (C := x (0, n + 3 + 2 * (allPairGates n D).idxOf (e :: e' :: rest) + 1))
      (Xe := x e) (Y := x (gateOutPair n (allPairGates n D) (e' :: rest)))
      (P := ((e' :: rest).map x).prod) (H := H) (v := v) (k := (k : ℝ))
      (hx _).1 (hx _).2 (hx e).1 (hx e).2 (by linarith) h1 h2 h3.1 h3.2
      hrest
    push_cast
    linarith only [key]

/-- Square-root-free reduction: an inequality between squares with a common positive factor. -/
theorem sq_mul_lt_of_mul_sq_lt {S H v P : ℝ} (hS : 0 < S)
    (h : (H * S) ^ 2 * P < S ^ 2 * v ^ 2) : H ^ 2 * P < v ^ 2 := by
  have hS2 : 0 < S ^ 2 := by positivity
  have h' : S ^ 2 * (H ^ 2 * P) < S ^ 2 * v ^ 2 := by
    have e : (H * S) ^ 2 * P = S ^ 2 * (H ^ 2 * P) := by ring
    linarith [e]
  exact lt_of_mul_lt_mul_left h' hS2.le

/-- One square of a gate block, scaled by `H`, is strictly below `v`. -/
theorem abs_scaled_lt_of_sq_lt {S H v d T : ℝ} (hS : 0 < S) (hv0 : 0 ≤ v) (hH : 0 < H)
    (hle : d ^ 2 ≤ T) (hlt : (H * S) ^ 2 * T < S ^ 2 * v ^ 2) : H * |d| < v := by
  have h1 : (H * S) ^ 2 * d ^ 2 ≤ (H * S) ^ 2 * T := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  have hP := sq_mul_lt_of_mul_sq_lt hS (lt_of_le_of_lt h1 hlt)
  have hab : |H * d| < v := abs_lt_of_sq_lt_sq (by rw [mul_pow]; exact hP) hv0
  rw [abs_mul, abs_of_pos hH] at hab
  exact hab

/-- A nonnegative gate-block term `D`, scaled by `H ≥ 2`, is at most `v`. -/
theorem scaled_le_of_sq_le {S H v D3 T : ℝ} (hS : 0 < S) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hH : 2 ≤ H) (h3 : 0 ≤ D3) (hle : D3 ≤ T) (hlt : (H * S) ^ 2 * T < S ^ 2 * v ^ 2) :
    H * D3 ≤ v := by
  have h1 : (H * S) ^ 2 * D3 ≤ (H * S) ^ 2 * T := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  have hP := sq_mul_lt_of_mul_sq_lt hS (lt_of_le_of_lt h1 hlt)
  have hH1 : H * D3 ≤ H ^ 2 * D3 := by
    have h := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ H) h3)
      (by linarith : (0 : ℝ) ≤ H - 1)
    linarith [h, show H * D3 * (H - 1) = H ^ 2 * D3 - H * D3 by ring]
  have hv2 : v ^ 2 ≤ v := by nlinarith [hv0, hv1]
  linarith

/-- The tail bound: `t` is close to `1` whenever the pair `(0, n+2)` and the square of `t(1-t)`
are small, as derived from the penalty terms. -/
theorem tail_one_sub_lt {H v t u : ℝ} (hH : 20 ≤ H) (hv : 0 < v) (hv1 : v ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu : 0 ≤ u) (hU : H * |v + u - t| < v)
    (hTt : H ^ 2 * (t - t ^ 2) < v ^ 2) : H * (1 - t) < v := by
  have hHpos : 0 < H := by linarith
  have hlow : (H - 1) * v < H * t := by
    have h2 : H * (v + u - t) < v :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_abs_self _) hHpos.le) hU
    nlinarith [mul_nonneg hHpos.le hu]
  have ht_half : 1 / 2 < t := by
    by_contra hcon
    have hcon' : t ≤ 1 / 2 := not_lt.1 hcon
    have h1 : t / 2 ≤ t * (1 - t) := by nlinarith
    have h2 : H ^ 2 * (t / 2) ≤ H ^ 2 * (t * (1 - t)) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg H)
    have h3 : H ^ 2 * t < 2 * v ^ 2 := by nlinarith
    have h4 : H * ((H - 1) * v) < H * (H * t) := mul_lt_mul_of_pos_left hlow hHpos
    have h5 : H * (H - 1) * v < 2 * v ^ 2 := by nlinarith
    have h6' : (380 : ℝ) ≤ H * (H - 1) := by nlinarith
    have h7' : 380 * v ≤ H * (H - 1) * v := mul_le_mul_of_nonneg_right h6' hv.le
    have h8' : 2 * v ^ 2 ≤ 2 * v := by nlinarith
    linarith
  have h6 : H ^ 2 * (t * (1 - t)) < v ^ 2 := by nlinarith
  have hkey : 2 * H * (t * (1 - t)) < v := by
    have h7 : H * (2 * H * (t * (1 - t))) < H * v := by nlinarith
    exact lt_of_mul_lt_mul_left h7 hHpos.le
  have h8 : 1 - t ≤ 2 * (t * (1 - t)) := by nlinarith
  nlinarith

/-- The final real inequality: a value bounded by `L + C · (3 D v / H)`, with `H (S v + L) < S v`,
is negative. -/
theorem final_neg_of_bounds {H S C D v L Qv : ℝ} (hD : 1 ≤ D)
    (hHdef : H = 10 * (D + 1)) (hS : S = 1 + C) (hC : 0 ≤ C) (hv : 0 < v)
    (hV : H * (S * v + L) < S * v) (hQ : Qv ≤ L + C * (3 * D * v / H)) : Qv < 0 := by
  have hHpos : 0 < H := by rw [hHdef]; positivity
  have hexpr : S - H * S + 3 * D * C < 0 := by
    rw [hS, hHdef]
    nlinarith [mul_nonneg hC (by linarith : (0 : ℝ) ≤ D)]
  have h1 : H * (C * (3 * D * v / H)) = 3 * D * C * v := by
    field_simp
  have h2 : H * Qv ≤ H * L + 3 * D * C * v := by
    have := mul_le_mul_of_nonneg_left hQ hHpos.le
    rw [mul_add, h1] at this
    exact this
  have h3 : H * Qv < 0 := by
    have h4 : v * (S - H * S + 3 * D * C) < 0 := mul_neg_of_pos_of_neg hv hexpr
    nlinarith
  exact neg_of_mul_neg_right h3 hHpos.le


/-- Split the negative budget among all the nonnegative summands. -/
theorem negative_budget {H S v t u L gs : ℝ} (hH : 20 ≤ H) (hS : 0 < S)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u) (hg : 0 ≤ gs)
    (h : gs + H ^ 2 * (S * v + L) ^ 2 + (H * S) ^ 2 * (v + u - t) ^ 2 +
      ((H * S) ^ 2 * t - (H * S) ^ 2 * (t * t)) - S ^ 2 * (v * v) < 0) :
    0 < v ∧ gs < S ^ 2 * v ^ 2 ∧ H * (1 - t) < v ∧ H * (S * v + L) < S * v := by
  have h0 : 0 < H := by linarith only [hH]
  have ha : 0 ≤ H ^ 2 * (S * v + L) ^ 2 := by positivity
  have hb : 0 ≤ (H * S) ^ 2 * (v + u - t) ^ 2 := by positivity
  have hc : 0 ≤ (H * S) ^ 2 * (t - t ^ 2) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (by rw [sq]; exact mul_le_of_le_one_right ht.1 ht.2))
  rw [← mul_sub, ← sq t, ← sq v, sub_neg] at h
  have hp : 0 < S ^ 2 * v ^ 2 := lt_of_le_of_lt
    (add_nonneg (add_nonneg (add_nonneg hg ha) hb) hc) h
  have hv' : 0 < v := hv.1.lt_of_ne fun he => by rw [← he] at hp; simp at hp
  refine ⟨hv', by linarith only [h, ha, hb, hc], ?_, ?_⟩
  · exact tail_one_sub_lt hH hv' hv.2 ht.1 ht.2 hu
      (abs_scaled_lt_of_sq_lt hS hv.1 h0 le_rfl (by linarith only [h, hg, ha, hc]))
      (sq_mul_lt_of_mul_sq_lt hS (by linarith only [h, hg, ha, hb]))
  · apply lt_of_le_of_lt (le_abs_self _)
    apply abs_lt_of_sq_lt_sq _ (mul_nonneg hS.le hv.1)
    rw [mul_pow, mul_pow]
    linarith only [h, hg, hb, hc]

/-- The error in each of the three readings of an individual gate is at most `v / H`. -/
theorem gate_budget {H S v a b c : ℝ} (hS : 0 < S) (hH : 2 ≤ H)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c)
    (h : (H * S) ^ 2 * (a ^ 2 + b ^ 2 + c) < S ^ 2 * v ^ 2) :
    H * |a| ≤ v ∧ H * |b| ≤ v ∧ 0 ≤ c ∧ H * c ≤ v := by
  have hH' : 0 < H := by linarith only [hH]
  exact ⟨(abs_scaled_lt_of_sq_lt hS hv.1 hH'
      ((le_add_of_nonneg_right (sq_nonneg b)).trans (le_add_of_nonneg_right hc)) h).le,
    (abs_scaled_lt_of_sq_lt hS hv.1 hH'
      ((le_add_of_nonneg_left (sq_nonneg a)).trans (le_add_of_nonneg_right hc)) h).le,
    hc, scaled_le_of_sq_le hS hv.1 hv.2 hH hc (le_add_of_nonneg_left (by positivity)) h⟩

end PairQuadratic

end Percolation
