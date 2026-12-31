/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.StepProfile.Grid

/-!
# Integral formulas on a common refinement

One refinement suffices for all four profiles. The slope of the interpolated maximum of
their primitives has a nondecreasing sequence of values.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped Topology

namespace Percolation

/-- Iterated integral over the simplex `u < v` of a kernel which is constant on pairs of pieces
(the values on the diagonal pieces vanish): a double sum over the pairs of pieces. -/
theorem grid_double_integral {N : ℕ} {c : Fin (N + 1) → ℝ} (hc0 : c 0 = 0)
    (hc1 : c (Fin.last N) = 1) (hc : Monotone c) {K : ℝ → ℝ → ℝ} {κ : Fin N → Fin N → ℝ}
    (hK : ∀ a b : Fin N, ∀ u ∈ Ioo (c a.castSucc) (c a.succ), ∀ v ∈ Ioo (c b.castSucc) (c b.succ),
      K u v = κ a b)
    (hκ : ∀ a, κ a a = 0)
    (hKint : ∀ u : ℝ, ∀ b : Fin N, ∃ w : ℝ, ∀ v ∈ Ioo (c b.castSucc) (c b.succ), K u v = w) :
    ∫ u in (0 : ℝ)..1, ∫ v in u..1, K u v =
      ∑ a : Fin N, ∑ b : Fin N, if a < b then
        (c a.succ - c a.castSucc) * ((c b.succ - c b.castSucc) * κ a b) else 0 := by
  have hpiece : ∀ u : ℝ, ∀ b : Fin N,
      IntervalIntegrable (K u) volume (c b.castSucc) (c b.succ) := by
    intro u b
    obtain ⟨w, hw⟩ := hKint u b
    exact grid_intervalIntegrable_of_const (hc (Fin.castSucc_lt_succ (i := b)).le) hw
  have hint01 : ∀ u : ℝ, IntervalIntegrable (K u) volume 0 1 := by
    intro u
    have h := grid_intervalIntegrable_prefix hc0 (hpiece u) (Fin.last N)
    rwa [hc1] at h
  have hmem : ∀ a : Fin N, ∀ u ∈ Ioo (c a.castSucc) (c a.succ),
      u ∈ uIcc (0 : ℝ) 1 ∧ c a.succ ∈ uIcc (0 : ℝ) 1 := by
    intro a u hu
    have h0 : c 0 ≤ c a.castSucc := hc (Fin.zero_le _)
    have h0' : c 0 ≤ c a.succ := hc (Fin.zero_le _)
    have h1 : c a.succ ≤ c (Fin.last N) := hc (Fin.le_last _)
    rw [hc0] at h0 h0'
    rw [hc1] at h1
    refine ⟨Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hu.1], by linarith [hu.2]⟩),
      Set.mem_uIcc.mpr (Or.inl ⟨h0', h1⟩)⟩
  have hinner : ∀ a : Fin N, ∀ u ∈ Ioo (c a.castSucc) (c a.succ),
      ∫ v in u..1, K u v = ∑ b : Fin N, if a < b then (c b.succ - c b.castSucc) * κ a b else 0 := by
    intro a u hu
    have hu_in := (hmem a u hu).1
    have hp_in := (hmem a u hu).2
    have one_in : (1 : ℝ) ∈ uIcc (0 : ℝ) 1 := Set.mem_uIcc.mpr (Or.inl ⟨zero_le_one, le_refl _⟩)
    have hA : u ≤ c a.succ := hu.2.le
    have hI1 : IntervalIntegrable (K u) volume u (c a.succ) :=
      (hint01 u).mono_set (Set.uIcc_subset_uIcc hu_in hp_in)
    have hI2 : IntervalIntegrable (K u) volume (c a.succ) 1 :=
      (hint01 u).mono_set (Set.uIcc_subset_uIcc hp_in one_in)
    have hPart1 : ∫ v in u..c a.succ, K u v = 0 := by
      have hz : ∀ v ∈ Ioo u (c a.succ), K u v = 0 := by
        intro v hv
        have hvA : v ∈ Ioo (c a.castSucc) (c a.succ) := ⟨lt_trans hu.1 hv.1, hv.2⟩
        rw [hK a a u hu v hvA, hκ a]
      rw [grid_integral_of_const hA hz, mul_zero]
    have hPart2 : ∫ v in c a.succ..1, K u v =
        ∑ b : Fin N, if a < b then (c b.succ - c b.castSucc) * κ a b else 0 := by
      have hsub := intervalIntegral.integral_interval_sub_left (hint01 u)
        (grid_intervalIntegrable_prefix hc0 (hpiece u) a.succ)
      rw [← hsub]
      have hPS1 := grid_integral_prefix hc0 (hpiece u) (Fin.last N)
      rw [hc1] at hPS1
      have hPS2 := grid_integral_prefix hc0 (hpiece u) a.succ
      rw [hPS1, hPS2]
      simp only [Fin.val_succ]
      rw [grid_sum_split (fun r => ∫ v in c r.castSucc..c r.succ, K u v) a]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases hab : a < b
      · have hab' : a.val < b.val := Fin.lt_def.mp hab
        simp only [hab', hab, ↓reduceIte]
        exact grid_integral_of_const (hc (Fin.castSucc_lt_succ (i := b)).le)
          (fun v hv => hK a b u hu v hv)
      · have hab' : ¬ a.val < b.val := fun h => hab (Fin.lt_def.mpr h)
        simp only [hab', hab, ↓reduceIte]
    rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, hPart1, hPart2, zero_add]
  have hI_int : ∀ a : Fin N, IntervalIntegrable (fun u => ∫ v in u..1, K u v) volume
      (c a.castSucc) (c a.succ) := fun a =>
    grid_intervalIntegrable_of_const (hc (Fin.castSucc_lt_succ (i := a)).le)
      (fun u hu => hinner a u hu)
  have houter : ∫ u in (0 : ℝ)..1, ∫ v in u..1, K u v =
      ∑ a : Fin N, (c a.succ - c a.castSucc) * ∑ b : Fin N,
        if a < b then (c b.succ - c b.castSucc) * κ a b else 0 := by
    have h := grid_integral_prefix hc0 hI_int (Fin.last N)
    rw [hc1] at h
    rw [h]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have ha : a.val < (Fin.last N).val := by simp
    simp only [ha, ↓reduceIte]
    exact grid_integral_of_const (hc (Fin.castSucc_lt_succ (i := a)).le) (fun u hu => hinner a u hu)
  rw [houter]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [mul_ite, mul_zero]

/-- A common refinement grid on which four step profiles are piecewise constant, the knots of the
four profiles sorted together with `0` and `1`; the values of the profiles on the pieces are the
values at the midpoints. -/
theorem grid_common_refinement (x : Fin 4 → ℝ → ℝ) (hx : ∀ i, IsStepProfile (x i)) :
    ∃ (N : ℕ) (c : Fin (N + 1) → ℝ) (xv : Fin 4 → Fin N → ℝ), 0 < N ∧ c 0 = 0 ∧
      c (Fin.last N) = 1 ∧ StrictMono c ∧ ∀ i, MatchesGrid c (xv i) (x i) := by
  classical
  choose m a v hpart using fun i => (hx i).2.2
  -- the common set of knots of the four profiles, together with `0` and `1`
  obtain ⟨K, hKdef⟩ : ∃ K : Finset ℝ, K = insert 0 (insert 1
      (Finset.univ.biUnion fun i => Finset.univ.image (a i))) := ⟨_, rfl⟩
  have hKa : ∀ i j, a i j ∈ K := fun i j => by
    rw [hKdef]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩))
  have h0K : (0 : ℝ) ∈ K := by
    rw [hKdef]
    exact Finset.mem_insert_self _ _
  have h1K : (1 : ℝ) ∈ K := by
    rw [hKdef]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hKmem : ∀ t ∈ K, t = 0 ∨ t = 1 ∨ ∃ i j, a i j = t := by
    intro t ht
    rw [hKdef] at ht
    rcases Finset.mem_insert.mp ht with h | ht
    · exact Or.inl h
    rcases Finset.mem_insert.mp ht with h | ht
    · exact Or.inr (Or.inl h)
    obtain ⟨i, _, ht⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ht
    exact Or.inr (Or.inr ⟨i, j, hj⟩)
  have hKicc : ∀ t ∈ K, t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    rcases hKmem t ht with h | h | ⟨i, j, rfl⟩
    · rw [h]
      exact ⟨le_refl _, zero_le_one⟩
    · rw [h]
      exact ⟨zero_le_one, le_refl _⟩
    · have h0 : a i 0 ≤ a i j := (hpart i).2.2.1.monotone (Fin.zero_le j)
      have h1 : a i j ≤ a i (Fin.last _) := (hpart i).2.2.1.monotone (Fin.le_last j)
      rw [(hpart i).1] at h0
      rw [(hpart i).2.1] at h1
      exact ⟨h0, h1⟩
  have hcard : 1 < K.card := Finset.one_lt_card.mpr ⟨0, h0K, 1, h1K, zero_ne_one⟩
  obtain ⟨N, hKcard⟩ : ∃ N, K.card = N + 1 := ⟨K.card - 1, by omega⟩
  have hN0 : 0 < N := by omega
  -- the sorted enumeration of the knots is the common grid
  obtain ⟨c, hcdef⟩ : ∃ c : Fin (N + 1) → ℝ, c = ⇑(K.orderEmbOfFin hKcard) := ⟨_, rfl⟩
  have hcmono : StrictMono c := by
    rw [hcdef]
    exact (K.orderEmbOfFin hKcard).strictMono
  have hcmem : ∀ k, c k ∈ K := fun k => by
    rw [hcdef]
    exact Finset.orderEmbOfFin_mem K hKcard k
  have hcrange : ∀ t ∈ K, ∃ k, c k = t := by
    intro t ht
    have : t ∈ Set.range c := by
      rw [hcdef, Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr ht
    exact this
  have hc0 : c 0 = 0 := by
    apply le_antisymm
    · obtain ⟨k, hk⟩ := hcrange 0 h0K
      rw [← hk]
      exact hcmono.monotone (Fin.zero_le k)
    · exact (hKicc _ (hcmem 0)).1
  have hc1 : c (Fin.last N) = 1 := by
    apply le_antisymm (hKicc _ (hcmem _)).2
    obtain ⟨k, hk⟩ := hcrange 1 h1K
    rw [← hk]
    exact hcmono.monotone (Fin.le_last k)
  -- no knot lies strictly inside a piece of the grid
  have hfree : ∀ r : Fin N, ∀ t ∈ K, ¬ (c r.castSucc < t ∧ t < c r.succ) := by
    intro r t ht ⟨h1, h2⟩
    obtain ⟨k, rfl⟩ := hcrange t ht
    have hk1 : r.castSucc < k := hcmono.lt_iff_lt.mp h1
    have hk2 : k < r.succ := hcmono.lt_iff_lt.mp h2
    rw [Fin.lt_def] at hk1 hk2
    simp only [Fin.val_castSucc, Fin.val_succ] at hk1 hk2
    omega
  -- each profile is constant on each piece of the grid
  have hconst : ∀ i (r : Fin N), ∃ j : Fin (m i), ∀ t ∈ Ioo (c r.castSucc) (c r.succ),
      a i j.castSucc < t ∧ t < a i j.succ := by
    intro i r
    have hlt : c r.castSucc < c r.succ := hcmono Fin.castSucc_lt_succ
    have h0 := (hKicc _ (hcmem r.castSucc)).1
    have h1 := (hKicc _ (hcmem r.succ)).2
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (c r.castSucc + c r.succ) / 2 := ⟨_, rfl⟩
    have hs_mem : s ∈ Ioo (c r.castSucc) (c r.succ) := ⟨by linarith, by linarith⟩
    obtain ⟨j, hj⟩ := grid_piece_search (M := m i) ((hpart i).1) ((hpart i).2.1)
      (s := s) (by linarith [hs_mem.1]) (by linarith [hs_mem.2])
      (fun j hj => hfree r _ (hKa i j) ⟨by rw [hj]; exact hs_mem.1, by rw [hj]; exact hs_mem.2⟩)
    refine ⟨j, fun t ht => ?_⟩
    have hA : a i j.castSucc ≤ c r.castSucc := by
      by_contra hcon
      exact hfree r _ (hKa i _) ⟨not_le.mp hcon, lt_trans hj.1 hs_mem.2⟩
    have hB : c r.succ ≤ a i j.succ := by
      by_contra hcon
      exact hfree r _ (hKa i _) ⟨lt_trans hs_mem.1 hj.2, not_le.mp hcon⟩
    exact ⟨lt_of_le_of_lt hA ht.1, lt_of_lt_of_le ht.2 hB⟩
  -- the values of the profiles on the pieces
  obtain ⟨xv, hxvdef⟩ : ∃ xv : Fin 4 → Fin N → ℝ,
      ∀ i r, xv i r = x i ((c r.castSucc + c r.succ) / 2) := ⟨_, fun i r => rfl⟩
  have hmid : ∀ r : Fin N, (c r.castSucc + c r.succ) / 2 ∈ Icc (0 : ℝ) 1 := fun r => by
    have h0 := (hKicc _ (hcmem r.castSucc)).1
    have h1 := (hKicc _ (hcmem r.succ)).2
    have hlt : c r.castSucc < c r.succ := hcmono Fin.castSucc_lt_succ
    exact ⟨by linarith, by linarith⟩
  have hxv_const : ∀ i (r : Fin N), ∀ t ∈ Ioo (c r.castSucc) (c r.succ), x i t = xv i r := by
    intro i r t ht
    obtain ⟨j, hj⟩ := hconst i r
    have hlt : c r.castSucc < c r.succ := hcmono Fin.castSucc_lt_succ
    have hmemm : (c r.castSucc + c r.succ) / 2 ∈ Ioo (c r.castSucc) (c r.succ) :=
      ⟨by linarith, by linarith⟩
    rw [hxvdef, (hpart i).2.2.2 j t (hj t ht), (hpart i).2.2.2 j _ (hj _ hmemm)]
  have hxv01 : ∀ i r, xv i r ∈ Icc (0 : ℝ) 1 := fun i r => by
    rw [hxvdef]
    exact (hx i).2.1 _ (hmid r)
  have hxv_mono : ∀ i, Monotone (xv i) := by
    intro i r r' hrr'
    have hv' : r.val ≤ r'.val := Fin.le_def.mp hrr'
    have h1 : c r.castSucc ≤ c r'.castSucc :=
      hcmono.monotone (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; exact hv'))
    have h2 : c r.succ ≤ c r'.succ :=
      hcmono.monotone (Fin.le_def.mpr (by simp only [Fin.val_succ]; omega))
    rw [hxvdef, hxvdef]
    exact (hx i).1 (hmid r) (hmid r') (by linarith)
  have hMG : ∀ i, MatchesGrid c (xv i) (x i) := fun i =>
    ⟨hxv_mono i, fun r => hxv01 i r, fun r t ht => hxv_const i r t ht⟩
  exact ⟨N, c, xv, hN0, hc0, hc1, hcmono, hMG⟩

/-- **Common convex primitive and refined grid**: for four step profiles `x : Fin 4 → ℝ → ℝ`,
there exist a step profile `X` (the derivative of `P = max_i F_i`) and a common strictly increasing
grid `0 = c 0 < … < c N = 1` on which `x 0, …, x 3, X` are piecewise constant with values
`xv 0, …, xv 3, Xv`, `∫₀ᵗ x i ≤ ∫₀ᵗ X` for all `t ∈ [0, 1]`, and `gridPrim c Xv k = max_i
gridPrim c (xv i) k` at every knot `k`. -/
theorem exists_common_max_grid (x : Fin 4 → ℝ → ℝ) (hx : ∀ i, IsStepProfile (x i)) :
    ∃ (X : ℝ → ℝ) (N : ℕ) (_hN : 0 < N) (c : Fin (N + 1) → ℝ)
      (xv : Fin 4 → Fin N → ℝ) (Xv : Fin N → ℝ),
      IsStepProfile X ∧ c 0 = 0 ∧ c (Fin.last N) = 1 ∧ StrictMono c ∧
      (∀ i, MatchesGrid c (xv i) (x i)) ∧ MatchesGrid c Xv X ∧
      (∀ i : Fin 4, ∀ t ∈ Icc (0 : ℝ) 1, (∫ u in (0 : ℝ)..t, x i u) ≤ ∫ u in (0 : ℝ)..t, X u) ∧
      (∀ k : Fin (N + 1), gridPrim c Xv k =
        max (max (gridPrim c (xv 0) k) (gridPrim c (xv 1) k))
          (max (gridPrim c (xv 2) k) (gridPrim c (xv 3) k))) := by
  obtain ⟨N, c, xv, hN0, hc0, hc1, hcmono, hMG⟩ := grid_common_refinement x hx
  -- the pointwise maximum of the four primitives at the knots
  obtain ⟨P, hP⟩ : ∃ P : Fin (N + 1) → ℝ, ∀ k, P k = max (max (gridPrim c (xv 0) k)
      (gridPrim c (xv 1) k)) (max (gridPrim c (xv 2) k) (gridPrim c (xv 3) k)) := ⟨_, fun k => rfl⟩
  have hPge : ∀ i k, gridPrim c (xv i) k ≤ P k := by
    intro i k
    rw [hP]
    fin_cases i <;> simp [le_max_iff]
  have hPeq : ∀ k, ∃ i : Fin 4, P k = gridPrim c (xv i) k := by
    intro k
    rw [hP]
    rcases max_choice (max (gridPrim c (xv 0) k) (gridPrim c (xv 1) k))
      (max (gridPrim c (xv 2) k) (gridPrim c (xv 3) k)) with h | h
    · rw [h]
      rcases max_choice (gridPrim c (xv 0) k) (gridPrim c (xv 1) k) with h' | h'
      · exact ⟨0, by rw [h']⟩
      · exact ⟨1, by rw [h']⟩
    · rw [h]
      rcases max_choice (gridPrim c (xv 2) k) (gridPrim c (xv 3) k) with h' | h'
      · exact ⟨2, by rw [h']⟩
      · exact ⟨3, by rw [h']⟩
  have hP0 : P 0 = 0 := by
    rw [hP]
    simp [gridPrim_zero]
  have hΔpos : ∀ r : Fin N, 0 < c r.succ - c r.castSucc := fun r =>
    sub_pos.mpr (hcmono Fin.castSucc_lt_succ)
  -- the chord slopes of `P` on the pieces
  obtain ⟨Xv, hXvdef⟩ : ∃ Xv : Fin N → ℝ, ∀ r, Xv r =
      (P r.succ - P r.castSucc) / (c r.succ - c r.castSucc) := ⟨_, fun r => rfl⟩
  have hPup : ∀ r : Fin N, P r.castSucc ≤ P r.succ ∧
      P r.succ ≤ P r.castSucc + (c r.succ - c r.castSucc) := by
    intro r
    obtain ⟨i, hi⟩ := hPeq r.castSucc
    obtain ⟨i', hi'⟩ := hPeq r.succ
    have hsi := gridPrim_succ c (xv i) r
    have hsi' := gridPrim_succ c (xv i') r
    have hΔ := hΔpos r
    constructor
    · have h1 := hPge i r.succ
      have h2 := mul_nonneg hΔ.le ((hMG i).2.1 r).1
      linarith
    · have h1 := hPge i' r.castSucc
      have h2 := mul_le_of_le_one_right hΔ.le ((hMG i').2.1 r).2
      linarith
  have hXv01 : ∀ r, Xv r ∈ Icc (0 : ℝ) 1 := by
    intro r
    rw [hXvdef]
    have hΔ := hΔpos r
    obtain ⟨h1, h2⟩ := hPup r
    exact ⟨div_nonneg (by linarith) hΔ.le, (div_le_one hΔ).mpr (by linarith)⟩
  have hXvmono : Monotone Xv := by
    apply grid_monotone_of_consec
    intro r r' hrr'
    have hpe : r'.castSucc = r.succ :=
      Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
    obtain ⟨i, hi⟩ := hPeq r.succ
    have hA := gridPrim_succ c (xv i) r
    have hB := gridPrim_succ c (xv i) r'
    have hB' : gridPrim c (xv i) r'.succ =
        gridPrim c (xv i) r'.castSucc + xv i r' * (c r'.succ - c r'.castSucc) := by
      rw [hB]
      ring
    have hle1 : Xv r ≤ xv i r := by
      rw [hXvdef, div_le_iff₀ (hΔpos r)]
      have h1 := hPge i r.castSucc
      have h2 : P r.succ = gridPrim c (xv i) r.succ := hi
      have h3 : xv i r * (c r.succ - c r.castSucc) =
          (c r.succ - c r.castSucc) * xv i r := mul_comm _ _
      nlinarith
    have hle2 : xv i r' ≤ Xv r' := by
      rw [hXvdef, le_div_iff₀ (hΔpos r')]
      have h1 := hPge i r'.succ
      have e1 : P r'.castSucc = gridPrim c (xv i) r'.castSucc := by
        rw [hpe, hi]
      linarith
    exact le_trans hle1 (le_trans ((hMG i).1 (Fin.le_def.mpr (by omega))) hle2)
  -- the primitive of `Xv` is the maximum
  have hXvG : ∀ k, gridPrim c Xv k = P k := by
    intro k
    unfold gridPrim
    have h1 : (∑ r : Fin N, if r.val < k.val then (c r.succ - c r.castSucc) * Xv r else 0) =
        ∑ r : Fin N, if r.val < k.val then (P r.succ - P r.castSucc) else 0 := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      by_cases hr : r.val < k.val
      · simp only [hr, ↓reduceIte]
        have hne := (hΔpos r).ne'
        rw [hXvdef]
        field_simp
      · simp only [hr, ↓reduceIte]
    rw [h1, grid_sum_telescope P k, hP0, sub_zero]
  obtain ⟨X, hXs, hXm⟩ := grid_step_exists hN0 hc0 hc1 hcmono hXvmono hXv01
  -- comparison of the integrals on each piece
  have hint : ∀ i : Fin 4, ∀ t ∈ Icc (0 : ℝ) 1,
      (∫ u in (0 : ℝ)..t, x i u) ≤ ∫ u in (0 : ℝ)..t, X u := by
    intro i t ht
    obtain ⟨r, hr1, hr2⟩ := grid_piece_closed hN0 hc0 hc1 hcmono.monotone ht
    rw [grid_integral_partial hc0 hcmono.monotone (hMG i).2.2 r
      ⟨hr1, hr2⟩, grid_integral_partial hc0 hcmono.monotone
      (fun r' t' ht' => hXm.2.2 r' t' ht') r ⟨hr1, hr2⟩, hXvG r.castSucc]
    have hΔ := hΔpos r
    have hne := hΔ.ne'
    have hA := hPge i r.castSucc
    have hB := hPge i r.succ
    have hsucc := gridPrim_succ c (xv i) r
    have hXr : (c r.succ - c r.castSucc) * Xv r = P r.succ - P r.castSucc := by
      rw [hXvdef]
      field_simp
    have hs0 : 0 ≤ t - c r.castSucc := sub_nonneg.mpr hr1
    have hs1 : t - c r.castSucc ≤ c r.succ - c r.castSucc := by linarith
    have key1 : ((c r.succ - c r.castSucc) - (t - c r.castSucc)) *
        (gridPrim c (xv i) r.castSucc - P r.castSucc) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have key2 : (t - c r.castSucc) * (gridPrim c (xv i) r.succ - P r.succ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith)
    have e1 : (c r.succ - c r.castSucc) * (P r.castSucc + (t - c r.castSucc) * Xv r) =
        (c r.succ - c r.castSucc) * P r.castSucc +
          (t - c r.castSucc) * (P r.succ - P r.castSucc) := by
      rw [← hXr]
      ring
    have e2 : (c r.succ - c r.castSucc) *
        (gridPrim c (xv i) r.castSucc + (t - c r.castSucc) * xv i r) =
        (c r.succ - c r.castSucc) * gridPrim c (xv i) r.castSucc +
          (t - c r.castSucc) * (gridPrim c (xv i) r.succ - gridPrim c (xv i) r.castSucc) := by
      rw [hsucc]
      ring
    have hmain : (c r.succ - c r.castSucc) *
        (gridPrim c (xv i) r.castSucc + (t - c r.castSucc) * xv i r) ≤
        (c r.succ - c r.castSucc) * (P r.castSucc + (t - c r.castSucc) * Xv r) := by
      rw [e1, e2]
      nlinarith [key1, key2]
    exact le_of_mul_le_mul_left hmain hΔ
  refine ⟨X, N, hN0, c, xv, Xv, hXs, hc0, hc1, hcmono, hMG, hXm, hint, ?_⟩
  intro k
  rw [hXvG k, hP k]

/-- **First ordered increment identity**: `orderedInc1 f = F(1) - 2 ∫₀¹ F(t) dt`. -/
theorem grid_orderedInc1_eq {N : ℕ} {c : Fin (N + 1) → ℝ}
    (hc0 : c 0 = 0) (hc1 : c (Fin.last N) = 1) (hc : StrictMono c)
    {fv : Fin N → ℝ} {f : ℝ → ℝ} (hf : MatchesGrid c fv f) :
    orderedInc1 f = gridPrim c fv (Fin.last N) -
      2 * ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..t, f u := by
  have hcm : Monotone c := hc.monotone
  have hg : ∀ r : Fin N, ∀ t ∈ Ioo (c r.castSucc) (c r.succ), f t = fv r :=
    fun r t ht => hf.2.2 r t ht
  have hpiece : ∀ r : Fin N, IntervalIntegrable f volume (c r.castSucc) (c r.succ) := fun r =>
    grid_intervalIntegrable_of_const (hcm (Fin.castSucc_lt_succ (i := r)).le) (hg r)
  have hint01 : IntervalIntegrable f volume 0 1 := by
    have h := grid_intervalIntegrable_prefix hc0 hpiece (Fin.last N)
    rwa [hc1] at h
  have hmemc : ∀ k : Fin (N + 1), c k ∈ uIcc (0 : ℝ) 1 := by
    intro k
    have h0 : c 0 ≤ c k := hcm (Fin.zero_le _)
    have h1 : c k ≤ c (Fin.last N) := hcm (Fin.le_last _)
    rw [hc0] at h0
    rw [hc1] at h1
    exact Set.mem_uIcc.mpr (Or.inl ⟨h0, h1⟩)
  set F : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, f u with hF
  have hFc : ContinuousOn F (uIcc (0 : ℝ) 1) :=
    intervalIntegral.continuousOn_primitive_interval' hint01 Set.left_mem_uIcc
  have hF0 : F 0 = 0 := by simp [hF]
  have hF1 : F 1 = gridPrim c fv (Fin.last N) := by
    have h := grid_integral_knot hc0 hcm hg (Fin.last N)
    rw [hc1] at h
    exact h
  have hinner : ∀ u ∈ uIcc (0 : ℝ) 1, ∫ v in u..1, (f v - f u) = (F 1 - F u) - f u * (1 - u) := by
    intro u hu
    have hu0 : IntervalIntegrable f volume 0 u :=
      hint01.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hu)
    have hu1 : IntervalIntegrable f volume u 1 :=
      hint01.mono_set (Set.uIcc_subset_uIcc hu Set.right_mem_uIcc)
    have hkey : ∫ v in u..1, f v = F 1 - F u := by
      simp only [hF]
      exact (intervalIntegral.integral_interval_sub_left hint01 hu0).symm
    rw [intervalIntegral.integral_sub hu1 intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul, hkey]
    ring
  have hstep1 : orderedInc1 f = ∫ u in (0 : ℝ)..1, ((F 1 - F u) - f u * (1 - u)) := by
    unfold orderedInc1
    exact intervalIntegral.integral_congr (fun u hu => hinner u hu)
  have hFint : IntervalIntegrable F volume 0 1 := hFc.intervalIntegrable
  have hprod : IntervalIntegrable (fun u => f u * (1 - u)) volume 0 1 :=
    hint01.mul_continuousOn (by fun_prop)
  have hA : IntervalIntegrable (fun u => F 1 - F u) volume 0 1 := intervalIntegrable_const.sub hFint
  have hsplit : ∫ u in (0 : ℝ)..1, ((F 1 - F u) - f u * (1 - u)) =
      (F 1 - ∫ u in (0 : ℝ)..1, F u) - ∫ u in (0 : ℝ)..1, f u * (1 - u) := by
    rw [intervalIntegral.integral_sub hA hprod,
      intervalIntegral.integral_sub intervalIntegrable_const hFint, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  have hφint : IntervalIntegrable (fun u => f u * (1 - u) - F u) volume 0 1 := hprod.sub hFint
  have hφp : ∀ r : Fin N, IntervalIntegrable (fun u => f u * (1 - u) - F u) volume
      (c r.castSucc) (c r.succ) := fun r =>
    hφint.mono_set (Set.uIcc_subset_uIcc (hmemc _) (hmemc _))
  have hpieces : ∀ r : Fin N, ∫ u in c r.castSucc..c r.succ, (f u * (1 - u) - F u) =
      (1 - c r.succ) * F (c r.succ) - (1 - c r.castSucc) * F (c r.castSucc) := by
    intro r
    have hsub : Icc (c r.castSucc) (c r.succ) ⊆ uIcc (0 : ℝ) 1 :=
      Set.Icc_subset_uIcc.trans (Set.uIcc_subset_uIcc (hmemc _) (hmemc _))
    have hcont : ContinuousOn (fun u => (1 - u) * F u) (Icc (c r.castSucc) (c r.succ)) :=
      ((continuous_const.sub continuous_id).continuousOn.mul hFc).mono hsub
    have hderiv : ∀ x ∈ Ioo (c r.castSucc) (c r.succ),
        HasDerivAt (fun u => (1 - u) * F u) (f x * (1 - x) - F x) x := by
      intro x hx
      have hAff : ∀ t ∈ Ioo (c r.castSucc) (c r.succ),
          F t = gridPrim c fv r.castSucc + (t - c r.castSucc) * fv r :=
        fun t ht => grid_integral_partial hc0 hcm hg r ⟨ht.1.le, ht.2.le⟩
      have hFd : HasDerivAt F (fv r) x := by
        have h1 : HasDerivAt (fun t => gridPrim c fv r.castSucc + (t - c r.castSucc) * fv r)
            (fv r) x := by
          have := (((hasDerivAt_id x).sub_const (c r.castSucc)).mul_const (fv r)).const_add
            (gridPrim c fv r.castSucc)
          simpa using this
        exact h1.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) hAff)
      have h2 : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      have h3 := h2.mul hFd
      have hfx : f x = fv r := hg r x hx
      convert h3 using 1
      rw [hfx]
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (hcm (Fin.castSucc_lt_succ (i := r)).le) hcont hderiv (hφp r)
  have hsum : ∫ u in (0 : ℝ)..1, (f u * (1 - u) - F u) = 0 := by
    have h := grid_integral_prefix hc0 hφp (Fin.last N)
    rw [hc1] at h
    rw [h]
    have hterm : ∀ r : Fin N, (if r.val < (Fin.last N).val
        then ∫ u in c r.castSucc..c r.succ, (f u * (1 - u) - F u) else 0) =
        (if r.val < (Fin.last N).val then
          (1 - c r.succ) * F (c r.succ) - (1 - c r.castSucc) * F (c r.castSucc) else 0) := by
      intro r
      rw [hpieces r]
    rw [Finset.sum_congr rfl (fun r _ => hterm r)]
    have htel := grid_sum_telescope (fun k => (1 - c k) * F (c k)) (Fin.last N)
    rw [htel, hc1, hc0, hF0]
    simp
  have hIBP : ∫ u in (0 : ℝ)..1, f u * (1 - u) = ∫ u in (0 : ℝ)..1, F u := by
    have h := hsum
    rw [intervalIntegral.integral_sub hprod hFint] at h
    linarith
  rw [hstep1, hsplit, hIBP, hF1]
  ring

/-- **Primitive contrast identity**: `primitiveContrast xj (xi - xl)` equals the jump-weighted
sum `∑ r, Δx_j(r) * D(c_r) * (D(c_r) - D(1))` where `D = F_i - F_l`. -/
theorem grid_primitiveContrast_eq {N : ℕ} {c : Fin (N + 1) → ℝ}
    (hc0 : c 0 = 0) (hc1 : c (Fin.last N) = 1) (hc : StrictMono c)
    {xvi xvj xvl : Fin N → ℝ} {xi xj xl : ℝ → ℝ}
    (hi : MatchesGrid c xvi xi) (hj : MatchesGrid c xvj xj) (hl : MatchesGrid c xvl xl) :
    primitiveContrast xj (fun t => xi t - xl t) =
      ∑ r : Fin N, gridJump xvj r *
        (gridPrim c xvi r.castSucc - gridPrim c xvl r.castSucc) *
        ((gridPrim c xvi r.castSucc - gridPrim c xvl r.castSucc) -
          (gridPrim c xvi (Fin.last N) - gridPrim c xvl (Fin.last N))) := by
  have hcm : Monotone c := hc.monotone
  have hg : ∀ r : Fin N, ∀ t ∈ Ioo (c r.castSucc) (c r.succ),
      xi t - xl t = xvi r - xvl r := fun r t ht => by
    rw [hi.2.2 r t ht, hl.2.2 r t ht]
  have hxj : ∀ r : Fin N, ∀ t ∈ Ioo (c r.castSucc) (c r.succ), xj t = xvj r :=
    fun r t ht => hj.2.2 r t ht
  have hK : ∀ a b : Fin N, ∀ u ∈ Ioo (c a.castSucc) (c a.succ), ∀ v ∈ Ioo (c b.castSucc) (c b.succ),
      (xi u - xl u) * (xi v - xl v) * (xj v - xj u) =
        (xvi a - xvl a) * (xvi b - xvl b) * (xvj b - xvj a) := by
    intro a b u hu v hv
    rw [hg a u hu, hg b v hv, hxj b v hv, hxj a u hu]
  have hκ : ∀ a : Fin N, (xvi a - xvl a) * (xvi a - xvl a) * (xvj a - xvj a) = 0 :=
    fun a => by ring
  have hKint : ∀ u : ℝ, ∀ b : Fin N, ∃ w : ℝ, ∀ v ∈ Ioo (c b.castSucc) (c b.succ),
      (xi u - xl u) * (xi v - xl v) * (xj v - xj u) = w := by
    intro u b
    refine ⟨(xi u - xl u) * (xvi b - xvl b) * (xvj b - xj u), fun v hv => ?_⟩
    rw [hg b v hv, hxj b v hv]
  have hint := grid_double_integral hc0 hc1 hcm
    (K := fun u v => (xi u - xl u) * (xi v - xl v) * (xj v - xj u))
    (κ := fun a b => (xvi a - xvl a) * (xvi b - xvl b) * (xvj b - xvj a)) hK hκ hKint
  beta_reduce at hint
  set A : Fin N → ℝ := fun a => (c a.succ - c a.castSucc) * (xvi a - xvl a) with hA
  have hsum_eq : (∑ a : Fin N, ∑ b : Fin N, if a < b then
      (c a.succ - c a.castSucc) * ((c b.succ - c b.castSucc) *
        ((xvi a - xvl a) * (xvi b - xvl b) * (xvj b - xvj a))) else 0) =
      ∑ a : Fin N, ∑ b : Fin N, if a < b then A a * A b * (xvj b - xvj a) else 0 := by
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte, hA]
      ring
    · simp only [hab, ↓reduceIte]
  have halg := grid_alg_double A xvj
  have hD : ∀ k : Fin (N + 1), gridPrim c xvi k - gridPrim c xvl k =
      ∑ a : Fin N, if a.val < k.val then A a else 0 := by
    intro k
    unfold gridPrim
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : a.val < k.val
    · simp only [h, ↓reduceIte, hA]
      ring
    · simp only [h, ↓reduceIte, sub_self]
  have hrhs : ∀ r : Fin N, gridPrim c xvi r.castSucc - gridPrim c xvl r.castSucc =
      ∑ a : Fin N, if a.val < r.val then A a else 0 := fun r => by
    rw [hD r.castSucc, Fin.val_castSucc]
  have hlast : gridPrim c xvi (Fin.last N) - gridPrim c xvl (Fin.last N) = ∑ b : Fin N, A b := by
    rw [hD (Fin.last N)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have hb : b.val < (Fin.last N).val := by simp
    simp only [hb, ↓reduceIte]
  have hR : (∑ r : Fin N, gridJump xvj r *
        (gridPrim c xvi r.castSucc - gridPrim c xvl r.castSucc) *
        ((gridPrim c xvi r.castSucc - gridPrim c xvl r.castSucc) -
          (gridPrim c xvi (Fin.last N) - gridPrim c xvl (Fin.last N)))) =
      ∑ r : Fin N, gridJump xvj r * ((∑ a : Fin N, if a.val < r.val then A a else 0) *
        ((∑ a : Fin N, if a.val < r.val then A a else 0) - ∑ b : Fin N, A b)) := by
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [hrhs r, hlast]
    ring
  rw [hR]
  unfold primitiveContrast
  beta_reduce
  rw [hint, hsum_eq, halg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  ring

end Percolation
