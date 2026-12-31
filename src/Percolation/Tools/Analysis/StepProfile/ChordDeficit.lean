/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.StepProfile.GridReplace
public import Percolation.Tools.Analysis.StepProfile.KnotAnchor

/-!
# Jump-weighted chord deficits and mixed moments

Split jumps by the size of their primitive discrepancy. The anchor estimate on the good
knots and a second-moment estimate on the rest control all four moments.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped Topology

namespace Percolation

/-- **Discrete Markov + chord deficit estimates**: given four monotone `[0, 1]` sequences
`xv : Fin 4 → Fin N → ℝ` on a strictly increasing partition `0 = c 0 < … < c N = 1`, with envelope
sequence `Xv : Fin N → ℝ` satisfying `gridPrim c Xv k = max_i gridPrim c (xv i) k` at all knots,
endpoint closeness `≤ 2 ε`, and jump-weighted `L²` closeness `≤ 3 ε` (`ε ∈ (0, 1]`), both the
cross-jump errors and the envelope-jump errors are `O(ε ^ (1 / 3))`. -/
theorem grid_markov_and_chord_bounds {N : ℕ} (hN : 0 < N) {c : Fin (N + 1) → ℝ}
    (hc0 : c 0 = 0) (hc1 : c (Fin.last N) = 1) (hc : StrictMono c)
    {xv : Fin 4 → Fin N → ℝ} (hxv_mono : ∀ i, Monotone (xv i))
    (hxv_icc : ∀ i r, xv i r ∈ Icc (0 : ℝ) 1)
    {Xv : Fin N → ℝ} (hXv_mono : Monotone Xv) (hXv_icc : ∀ r, Xv r ∈ Icc (0 : ℝ) 1)
    (hP : ∀ k : Fin (N + 1), gridPrim c Xv k =
      max (max (gridPrim c (xv 0) k) (gridPrim c (xv 1) k))
        (max (gridPrim c (xv 2) k) (gridPrim c (xv 3) k)))
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hend : ∀ i l : Fin 4,
      |gridPrim c (xv i) (Fin.last N) - gridPrim c (xv l) (Fin.last N)| ≤ 2 * ε)
    (hmarkov : ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
      ∑ r : Fin N, gridJump (xv j) r *
        (gridPrim c (xv i) r.castSucc - gridPrim c (xv l) r.castSucc) ^ 2 ≤ 3 * ε) :
    (∀ i j : Fin 4, i ≠ j →
      ∑ r : Fin N, gridJump (xv j) r *
        (gridPrim c Xv r.castSucc - gridPrim c (xv i) r.castSucc) ≤ 30 * ε ^ (1 / 3 : ℝ)) ∧
    (∀ i : Fin 4,
      ∑ r : Fin N, gridJump Xv r *
        (gridPrim c Xv r.castSucc - gridPrim c (xv i) r.castSucc) ≤ 80 * ε ^ (1 / 3 : ℝ)) := by
  -- the cube root `η = ε ^ (1/3)` and its basic facts
  set η : ℝ := ε ^ (1 / 3 : ℝ) with hη_def
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := hε.2
  have hη0 : 0 < η := Real.rpow_pos_of_pos hε0 _
  have hη1 : η ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num)
  have hη3 : ε = η ^ 3 := by
    rw [hη_def, ← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
    norm_num
  have hεη : ε ≤ η := by
    nlinarith [mul_nonneg (mul_nonneg hη0.le (sub_nonneg.2 hη1)) (by linarith : (0 : ℝ) ≤ 1 + η)]
  have hend' : ∀ x y : Fin 4,
      |gridPrim c (xv x) (Fin.last N) - gridPrim c (xv y) (Fin.last N)| ≤ 2 * η :=
    fun x y => le_trans (hend x y) (by linarith)
  have hcm : Monotone c := hc.monotone
  have hcle : ∀ q : Fin (N + 1), c q ≤ 1 := fun q => by
    have := hcm (Fin.le_last q)
    linarith
  have hcge : ∀ q : Fin (N + 1), 0 ≤ c q := fun q => by
    have := hcm (Fin.zero_le q)
    linarith
  have hF0 : ∀ m : Fin 4, gridPrim c (xv m) 0 = 0 := fun m => by
    unfold gridPrim
    simp
  have hmin1 : ∀ a b k : Fin (N + 1), min (c k - c a) (c b - c k) ≤ 1 := fun a b k =>
    le_trans (min_le_left _ _) (by linarith [hcge a, hcle k])
  -- chord facts for the index functions `F m = gridPrim c (xv m)`
  have hFcv : ∀ (m : Fin 4) (a b k : Fin (N + 1)), a < b → a ≤ k → k ≤ b →
      gridPrim c (xv m) k ≤ chordG c (gridPrim c (xv m)) a b k :=
    fun m a b k hab hak hkb => gridPrim_le_chordG hN hcm (xv m) (hxv_mono m) hak hkb (hc hab)
  have hFdfmin : ∀ (m : Fin 4) (a b k : Fin (N + 1)), a < b → a ≤ k → k ≤ b →
      chordG c (gridPrim c (xv m)) a b k - gridPrim c (xv m) k ≤
        min (c k - c a) (c b - c k) *
          ∑ r : Fin N, if a.val < r.val ∧ r.val < b.val then gridJump (xv m) r else 0 :=
    fun m a b k hab hak hkb => gridPrim_chordG_sub_le hN hcm (xv m) (hxv_mono m) hak hkb (hc hab)
  have hSnn : ∀ (m : Fin 4) (a b : Fin (N + 1)),
      0 ≤ ∑ r : Fin N, if a.val < r.val ∧ r.val < b.val then gridJump (xv m) r else 0 := by
    intro m a b
    refine Finset.sum_nonneg fun r _ => ?_
    split_ifs
    · exact gridJump_nonneg (hxv_mono m) r
    · exact le_rfl
  have hFdf : ∀ (m : Fin 4) (a b k : Fin (N + 1)), a < b → a ≤ k → k ≤ b →
      chordG c (gridPrim c (xv m)) a b k - gridPrim c (xv m) k ≤
        ∑ r : Fin N, if a.val < r.val ∧ r.val < b.val then gridJump (xv m) r else 0 := by
    intro m a b k hab hak hkb
    have h1 := hFdfmin m a b k hab hak hkb
    have h2 := mul_le_of_le_one_left (hSnn m a b) (hmin1 a b k)
    linarith
  -- chord facts for the envelope `P = gridPrim c Xv`
  have hPcv : ∀ (a b k : Fin (N + 1)), a < b → a ≤ k → k ≤ b →
      gridPrim c Xv k ≤ chordG c (gridPrim c Xv) a b k :=
    fun a b k hab hak hkb => gridPrim_le_chordG hN hcm Xv hXv_mono hak hkb (hc hab)
  have hPmid : ∀ (a b p q : Fin (N + 1)), a < b → a ≤ p → p ≤ b → q ≤ b → q.val = p.val + 1 →
      c p ≤ (c a + c b) / 2 → (c a + c b) / 2 ≤ c q → ∀ lam : ℝ,
      lam * (c q - c p) = (c a + c b) / 2 - c p →
      ∑ r : Fin N, (if a.val < r.val ∧ r.val < b.val then
        gridJump Xv r * min (c r.castSucc - c a) (c b - c r.castSucc) else 0) =
      2 * ((1 - lam) * (chordG c (gridPrim c Xv) a b p - gridPrim c Xv p) +
        lam * (chordG c (gridPrim c Xv) a b q - gridPrim c Xv q)) :=
    fun a b p q hab hap hpb hqb hpq hcp hcq lam hlam =>
      gridPrim_mid_sum hN hcm Xv (hc hab) hap hpb hqb hpq hcp hcq hlam
  -- the envelope is attained by one of the four indices, and dominates each of them
  have hPatt : ∀ q : Fin (N + 1), ∃ m : Fin 4, gridPrim c Xv q = gridPrim c (xv m) q := by
    intro q
    rw [hP q]
    rcases max_choice (max (gridPrim c (xv 0) q) (gridPrim c (xv 1) q))
        (max (gridPrim c (xv 2) q) (gridPrim c (xv 3) q)) with h | h <;> rw [h]
    · rcases max_choice (gridPrim c (xv 0) q) (gridPrim c (xv 1) q) with h' | h'
      · exact ⟨0, h'⟩
      · exact ⟨1, h'⟩
    · rcases max_choice (gridPrim c (xv 2) q) (gridPrim c (xv 3) q) with h' | h'
      · exact ⟨2, h'⟩
      · exact ⟨3, h'⟩
  have hPge : ∀ (q : Fin (N + 1)) (m : Fin 4), gridPrim c (xv m) q ≤ gridPrim c Xv q := by
    intro q m
    rw [hP q]
    fin_cases m
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hPle : ∀ q : Fin (N + 1), gridPrim c Xv q ≤ 1 := fun q =>
    (chord_gridPrim_mem_Icc hN hcm hc0 hc1 hXv_icc q).2
  have hFge : ∀ (m : Fin 4) (q : Fin (N + 1)), 0 ≤ gridPrim c (xv m) q := fun m q =>
    (chord_gridPrim_mem_Icc hN hcm hc0 hc1 (hxv_icc m) q).1
  -- jump facts
  have hJ0 : ∀ (m : Fin 4) (r : Fin N), r.val = 0 → gridJump (xv m) r = 0 := fun m r h =>
    gridJump_eq_zero_of_val (xv m) h
  have hJnn : ∀ (m : Fin 4) (r : Fin N), 0 ≤ gridJump (xv m) r := fun m r =>
    gridJump_nonneg (hxv_mono m) r
  have hJsum : ∀ m : Fin 4, ∑ r : Fin N, gridJump (xv m) r ≤ 1 := fun m =>
    gridJump_sum_le_one (hxv_icc m) hN
  have hJPnn : ∀ r : Fin N, 0 ≤ gridJump Xv r := fun r => gridJump_nonneg hXv_mono r
  have hJPsum : ∑ r : Fin N, gridJump Xv r ≤ 1 := gridJump_sum_le_one hXv_icc hN
  have hmk : ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
      ∑ r : Fin N, gridJump (xv j) r * (gridPrim c (xv i) r.castSucc -
        gridPrim c (xv l) r.castSucc) ^ 2 ≤ 3 * ε :=
    fun i j l h1 h2 h3 => hmarkov i j l h1 h2 h3
  -- the bad-knot mass of each index is at most `9 η`
  have hS : ∀ (k : Fin 4) (a b : Fin (N + 1)),
      (∀ s : Fin N, a.val < s.val → s.val < b.val →
        ¬ PairClose (fun m => gridPrim c (xv m)) η k s.castSucc) →
      ∑ r : Fin N, (if a.val < r.val ∧ r.val < b.val then gridJump (xv k) r else 0) ≤ 9 * η := by
    intro k a b hbad
    obtain ⟨Z, hZ0, hZ1, hZs⟩ := exists_bad_weight (F := fun m => gridPrim c (xv m))
      (J := fun m => gridJump (xv m)) hη0 hη3 hmk k
    refine le_trans (sum_ite_le_weight (fun r => gridJump (xv k) r) Z
      (fun r => a.val < r.val ∧ r.val < b.val) (fun r => hJnn k r) hZ0 ?_) hZs
    intro r hr
    exact hZ1 r (hbad r hr.1 hr.2)
  -- Part 1
  have hPart1 : ∀ i j : Fin 4, i ≠ j →
      ∑ r : Fin N, gridJump (xv j) r * (gridPrim c Xv r.castSucc - gridPrim c (xv i) r.castSucc)
        ≤ 30 * η :=
    fun i j hij => cross_jump_gap_le hc (F := fun m => gridPrim c (xv m)) (P := gridPrim c Xv)
      (J := fun m => gridJump (xv m)) hη0.le hend' hF0 hFcv hFdf hS hPatt hJ0 hJnn hJsum hPle
      hFge hij
      (exists_bad_weight (F := fun m => gridPrim c (xv m)) (J := fun m => gridJump (xv m))
        hη0 hη3 hmk j)
  -- Part 2
  have hPart2 : ∀ i : Fin 4,
      ∑ r : Fin N, gridJump Xv r * (gridPrim c Xv r.castSucc - gridPrim c (xv i) r.castSucc)
        ≤ 80 * η := by
    intro i
    have hSIL : ∀ a b : Fin (N + 1), a < b → KnotAnchor (fun m => gridPrim c (xv m)) η i a →
        KnotAnchor (fun m => gridPrim c (xv m)) η i b →
        (∀ s : Fin (N + 1), a < s → s < b →
          ¬ KnotAnchor (fun m => gridPrim c (xv m)) η i s) →
        ∑ r : Fin N, (if a.val ≤ r.val ∧ r.val < b.val then
            gridJump Xv r * (gridPrim c Xv r.castSucc - gridPrim c (xv i) r.castSucc) else 0) ≤
          12 * η * ∑ r : Fin N, (if a.val ≤ r.val ∧ r.val < b.val then gridJump Xv r else 0) +
            42 * η * ∑ r : Fin N,
              (if a.val ≤ r.val ∧ r.val < b.val then gridJump (xv i) r else 0) := by
      intro a b hab ha hb hbt
      obtain ⟨wa, hwa, hAa⟩ :=
        anchor_P_bound hc hη0.le hend' hF0 hFcv hFdf hS hPatt ha
      obtain ⟨wb, hwb, hAb⟩ :=
        anchor_P_bound hc hη0.le hend' hF0 hFcv hFdf hS hPatt hb
      have hbtw : ∀ s : Fin (N + 1), a < s → s < b → ∀ k : Fin 4, k ≠ i →
          ¬ PairClose (fun m => gridPrim c (xv m)) η k s := by
        intro s has hsb k hki hpc
        apply hbt s has hsb
        right; right
        have h1 : a.val < s.val := Fin.lt_def.mp has
        have h2 : s.val < b.val := Fin.lt_def.mp hsb
        have h3 := b.isLt
        exact ⟨k, hki, by omega, by omega, hpc⟩
      exact anchor_interval_gap_le hc hc0 hc1 hη0.le (F := fun m => gridPrim c (xv m))
        (P := gridPrim c Xv) (J := fun m => gridJump (xv m)) (JP := gridJump Xv)
        hJnn hJPnn hFdfmin hPcv hPge hPmid hS hab hbtw hwa hAa hwb hAb
    have hfin := anchor_induction (F := fun m => gridPrim c (xv m)) (P := gridPrim c Xv)
      (η := η) (i := i) (J := fun m => gridJump (xv m)) (JP := gridJump Xv) hSIL N
      (Fin.last N) (by simp) (Or.inr (Or.inl (by simp)))
    have h1 : ∀ r : Fin N, r.val < (Fin.last N).val := fun r => by simp [r.isLt]
    simp only [h1, ↓reduceIte] at hfin
    have e1 := mul_le_mul_of_nonneg_left hJPsum (by linarith : (0 : ℝ) ≤ 12 * η)
    have e2 := mul_le_mul_of_nonneg_left (hJsum i) (by linarith : (0 : ℝ) ≤ 42 * η)
    linarith
  exact ⟨fun i j hij => hPart1 i j hij, fun i => hPart2 i⟩

/-- Moment bounds `d ∈ {1, 2, 3, 4}` for the common envelope `X` from cross-jump and envelope-jump
replacement estimates. -/
theorem grid_moments_of_bounds {N : ℕ} (hN : 0 < N) {c : Fin (N + 1) → ℝ}
    (hc0 : c 0 = 0) (hc1 : c (Fin.last N) = 1) (hc : StrictMono c)
    {x : Fin 4 → ℝ → ℝ} {xv : Fin 4 → Fin N → ℝ} {X : ℝ → ℝ} {Xv : Fin N → ℝ}
    (hmx : ∀ i, MatchesGrid c (xv i) (x i)) (hmX : MatchesGrid c Xv X)
    (hdom : ∀ i : Fin 4, ∀ k : Fin (N + 1), gridPrim c (xv i) k ≤ gridPrim c Xv k)
    {target : ℕ → ℝ} {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hM : ∀ B : Finset (Fin 4), B.Nonempty →
      |(∫ t in (0 : ℝ)..1, ∏ i ∈ B, x i t) - target B.card| ≤ ε)
    (hP_end : ∀ i : Fin 4,
      gridPrim c Xv (Fin.last N) - gridPrim c (xv i) (Fin.last N) ≤ 2 * ε)
    (hcross' : ∀ i j : Fin 4, i ≠ j →
      ∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c (xv i) r.castSucc) *
        gridJump (xv j) r ≤ 30 * ε ^ (1 / 3 : ℝ))
    (henv' : ∀ i : Fin 4,
      ∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c (xv i) r.castSucc) *
        gridJump Xv r ≤ 80 * ε ^ (1 / 3 : ℝ)) :
    ∀ d ∈ ({1, 2, 3, 4} : Finset ℕ),
      |(∫ t in (0 : ℝ)..1, X t ^ d) - target d| ≤ 700 * ε ^ (1 / 3 : ℝ) := by
  have hε3 : ε ≤ ε ^ (1 / 3 : ℝ) := by
    calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ ≤ ε ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by norm_num)
  have hstep_mul : ∀ (i : Fin 4) {hv : Fin N → ℝ} {h : ℝ → ℝ}, MatchesGrid c hv h →
      |(∫ t in (0 : ℝ)..1, X t * h t) - (∫ t in (0 : ℝ)..1, x i t * h t)| ≤
        2 * ε + ∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c (xv i) r.castSucc) *
          gridJump hv r := fun i hv h hmh => by
    rw [grid_integral_mul_sub hc0 hc1 hc hmX (hmx i) hmh]
    linarith [(grid_replace_bounds hN hc0 hc1 hc hmX (hmx i) (hdom i)).1 hmh, hP_end i]
  have hmul_jump : ∀ (i : Fin 4) {av bv : Fin N → ℝ}, Monotone av → (∀ r, av r ∈ Icc (0 : ℝ) 1) →
      Monotone bv → (∀ r, bv r ∈ Icc (0 : ℝ) 1) →
      ∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c (xv i) r.castSucc) *
        gridJump (fun r => av r * bv r) r ≤
      (∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c (xv i) r.castSucc) * gridJump av r) +
      (∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c (xv i) r.castSucc) * gridJump bv r) := by
    intro i av bv ha haI hb hbI
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (gridJump_mul_le ha haI hb hbI r)
      (sub_nonneg.2 (hdom i r.castSucc))
  intro d hd
  have hM10 : |gridPrim c (xv 0) (Fin.last N) - target 1| ≤ ε := by
    have h := hM {0} (Finset.singleton_nonempty 0)
    simp only [Finset.prod_singleton, Finset.card_singleton] at h
    rwa [← grid_integral_knot hc0 hc.monotone (hmx 0).2.2 (Fin.last N), hc1]
  have hX_end : gridPrim c Xv (Fin.last N) = ∫ t in (0 : ℝ)..1, X t := by
    rw [← grid_integral_knot hc0 hc.monotone hmX.2.2 (Fin.last N), hc1]
  have hI2 : |(∫ t in (0 : ℝ)..1, x 0 t * x 1 t) - target 2| ≤ ε := by
    have h := hM {0, 1} (by simp)
    have hprod : ∀ t, (∏ i ∈ ({0, 1} : Finset (Fin 4)), x i t) = x 0 t * x 1 t := fun t => by
      rw [Finset.prod_pair (by decide)]
    have hcard : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    simpa [hprod, hcard] using h
  have hI3m : |(∫ t in (0 : ℝ)..1, x 0 t * x 1 t * x 2 t) - target 3| ≤ ε := by
    have h := hM {0, 1, 2} (by simp)
    have hprod : ∀ t, (∏ i ∈ ({0, 1, 2} : Finset (Fin 4)), x i t) =
        x 0 t * x 1 t * x 2 t := fun t => by
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; ring
    have hcard : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
    simpa [hprod, hcard] using h
  have hI4 : |(∫ t in (0 : ℝ)..1, x 0 t * x 1 t * x 2 t * x 3 t) - target 4| ≤ ε := by
    have h := hM {0, 1, 2, 3} (by simp)
    have hprod : ∀ t, (∏ i ∈ ({0, 1, 2, 3} : Finset (Fin 4)), x i t) =
        x 0 t * x 1 t * x 2 t * x 3 t := fun t => by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_pair (by decide)]; ring
    have hcard : ({0, 1, 2, 3} : Finset (Fin 4)).card = 4 := by decide
    simpa [hprod, hcard] using h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · have h1 : (∫ t in (0 : ℝ)..1, X t ^ 1) - target 1 =
        (gridPrim c Xv (Fin.last N) - gridPrim c (xv 0) (Fin.last N)) +
          (gridPrim c (xv 0) (Fin.last N) - target 1) := by
      simp only [pow_one, ← hX_end]; ring
    rw [h1]
    have h0 : 0 ≤ gridPrim c Xv (Fin.last N) - gridPrim c (xv 0) (Fin.last N) :=
      sub_nonneg.2 (hdom 0 (Fin.last N))
    have hm1 := abs_le.1 hM10
    rw [abs_le]; constructor <;> linarith [hP_end 0, hε3, hε.1]
  · have hs1 := hstep_mul 0 (hmx 1)
    have hs2 := hstep_mul 1 hmX
    have h2eq : (∫ t in (0 : ℝ)..1, X t ^ 2) = ∫ t in (0 : ℝ)..1, X t * X t :=
      intervalIntegral.integral_congr fun t _ => sq (X t)
    have hcomm : (∫ t in (0 : ℝ)..1, x 1 t * X t) = ∫ t in (0 : ℝ)..1, X t * x 1 t :=
      intervalIntegral.integral_congr fun t _ => mul_comm _ _
    rw [h2eq]
    have h1 := abs_le.1 hs1
    have h2 := abs_le.1 hs2
    have h3 := abs_le.1 hI2
    have hc01 := hcross' 0 1 (by decide)
    have he1 := henv' 1
    rw [abs_le]; constructor <;> linarith [hcomm, hε3, hε.1]
  · have h12 := matchesGrid_mul (hmx 1) (hmx 2)
    have hX2 := matchesGrid_mul hmX (hmx 2)
    have hXX := matchesGrid_mul hmX hmX
    have hs1 := hstep_mul 0 h12
    have hs2 := hstep_mul 1 hX2
    have hs3 := hstep_mul 2 hXX
    have hj1 : ∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c (xv 0) r.castSucc) *
        gridJump (fun r => xv 1 r * xv 2 r) r ≤ 60 * ε ^ (1 / 3 : ℝ) := by
      linarith [hmul_jump 0 (hmx 1).1 (hmx 1).2.1 (hmx 2).1 (hmx 2).2.1,
        hcross' 0 1 (by decide), hcross' 0 2 (by decide)]
    have hj2 : ∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c (xv 1) r.castSucc) *
        gridJump (fun r => Xv r * xv 2 r) r ≤ 110 * ε ^ (1 / 3 : ℝ) := by
      linarith [hmul_jump 1 hmX.1 hmX.2.1 (hmx 2).1 (hmx 2).2.1,
        henv' 1, hcross' 1 2 (by decide)]
    have hj3 : ∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c (xv 2) r.castSucc) *
        gridJump (fun r => Xv r * Xv r) r ≤ 160 * ε ^ (1 / 3 : ℝ) := by
      linarith [hmul_jump 2 hmX.1 hmX.2.1 hmX.1 hmX.2.1, henv' 2]
    have e0 : (∫ t in (0 : ℝ)..1, x 0 t * (x 1 t * x 2 t)) =
        ∫ t in (0 : ℝ)..1, x 0 t * x 1 t * x 2 t :=
      intervalIntegral.integral_congr fun t _ => by ring
    have e1 : (∫ t in (0 : ℝ)..1, x 1 t * (X t * x 2 t)) =
        ∫ t in (0 : ℝ)..1, X t * (x 1 t * x 2 t) :=
      intervalIntegral.integral_congr fun t _ => by ring
    have e2 : (∫ t in (0 : ℝ)..1, x 2 t * (X t * X t)) =
        ∫ t in (0 : ℝ)..1, X t * (X t * x 2 t) :=
      intervalIntegral.integral_congr fun t _ => by ring
    have e3 : (∫ t in (0 : ℝ)..1, X t ^ 3) = ∫ t in (0 : ℝ)..1, X t * (X t * X t) :=
      intervalIntegral.integral_congr fun t _ => by ring
    rw [e3]
    have a1 := abs_le.1 hs1
    have a2 := abs_le.1 hs2
    have a3 := abs_le.1 hs3
    have a4 := abs_le.1 hI3m
    rw [abs_le]; constructor <;> linarith [e0, e1, e2, hε3, hε.1]
  · have h23 := matchesGrid_mul (hmx 2) (hmx 3)
    have h123 := matchesGrid_mul (hmx 1) h23
    have hX23 := matchesGrid_mul hmX h23
    have hXX := matchesGrid_mul hmX hmX
    have hXX3 := matchesGrid_mul hXX (hmx 3)
    have hXXX := matchesGrid_mul hmX hXX
    have hs1 := hstep_mul 0 h123
    have hs2 := hstep_mul 1 hX23
    have hs3 := hstep_mul 2 hXX3
    have hs4 := hstep_mul 3 hXXX
    have hj1 : ∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c (xv 0) r.castSucc) *
        gridJump (fun r => xv 1 r * (xv 2 r * xv 3 r)) r ≤ 90 * ε ^ (1 / 3 : ℝ) := by
      linarith [hmul_jump 0 (hmx 1).1 (hmx 1).2.1 h23.1 h23.2.1,
        hmul_jump 0 (hmx 2).1 (hmx 2).2.1 (hmx 3).1 (hmx 3).2.1,
        hcross' 0 1 (by decide), hcross' 0 2 (by decide), hcross' 0 3 (by decide)]
    have hj2 : ∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c (xv 1) r.castSucc) *
        gridJump (fun r => Xv r * (xv 2 r * xv 3 r)) r ≤ 140 * ε ^ (1 / 3 : ℝ) := by
      linarith [hmul_jump 1 hmX.1 hmX.2.1 h23.1 h23.2.1,
        hmul_jump 1 (hmx 2).1 (hmx 2).2.1 (hmx 3).1 (hmx 3).2.1,
        henv' 1, hcross' 1 2 (by decide), hcross' 1 3 (by decide)]
    have hj3 : ∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c (xv 2) r.castSucc) *
        gridJump (fun r => (Xv r * Xv r) * xv 3 r) r ≤ 190 * ε ^ (1 / 3 : ℝ) := by
      linarith [hmul_jump 2 hXX.1 hXX.2.1 (hmx 3).1 (hmx 3).2.1,
        hmul_jump 2 hmX.1 hmX.2.1 hmX.1 hmX.2.1, henv' 2, hcross' 2 3 (by decide)]
    have hj4 : ∑ r : Fin N, (gridPrim c Xv r.castSucc - gridPrim c (xv 3) r.castSucc) *
        gridJump (fun r => Xv r * (Xv r * Xv r)) r ≤ 240 * ε ^ (1 / 3 : ℝ) := by
      linarith [hmul_jump 3 hmX.1 hmX.2.1 hXX.1 hXX.2.1,
        hmul_jump 3 hmX.1 hmX.2.1 hmX.1 hmX.2.1, henv' 3]
    have e0 : (∫ t in (0 : ℝ)..1, x 0 t * (x 1 t * (x 2 t * x 3 t))) =
        ∫ t in (0 : ℝ)..1, x 0 t * x 1 t * x 2 t * x 3 t :=
      intervalIntegral.integral_congr fun t _ => by ring
    have e1 : (∫ t in (0 : ℝ)..1, x 1 t * (X t * (x 2 t * x 3 t))) =
        ∫ t in (0 : ℝ)..1, X t * (x 1 t * (x 2 t * x 3 t)) :=
      intervalIntegral.integral_congr fun t _ => by ring
    have e2 : (∫ t in (0 : ℝ)..1, x 2 t * (X t * X t * x 3 t)) =
        ∫ t in (0 : ℝ)..1, X t * (X t * (x 2 t * x 3 t)) :=
      intervalIntegral.integral_congr fun t _ => by ring
    have e3 : (∫ t in (0 : ℝ)..1, x 3 t * (X t * (X t * X t))) =
        ∫ t in (0 : ℝ)..1, X t * (X t * X t * x 3 t) :=
      intervalIntegral.integral_congr fun t _ => by ring
    have e4 : (∫ t in (0 : ℝ)..1, X t ^ 4) = ∫ t in (0 : ℝ)..1, X t * (X t * (X t * X t)) :=
      intervalIntegral.integral_congr fun t _ => by ring
    rw [e4]
    have a1 := abs_le.1 hs1
    have a2 := abs_le.1 hs2
    have a3 := abs_le.1 hs3
    have a4 := abs_le.1 hs4
    have a5 := abs_le.1 hI4
    rw [abs_le]; constructor <;> linarith [e0, e1, e2, e3, hε3, hε.1]

end Percolation
