/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.StepProfile.Basic

/-!
# Primitives and jumps on a finite grid

Open cells allow arbitrary values at the knots. Prefix integration and discrete summation by
parts use the same indexing convention: the jump at index zero is zero.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped Topology

namespace Percolation

/-- Discrete primitive at knot `k : Fin (N + 1)` of a step sequence `v : Fin N → ℝ` on a partition
`c : Fin (N + 1) → ℝ`. -/
def gridPrim {N : ℕ} (c : Fin (N + 1) → ℝ) (v : Fin N → ℝ) (k : Fin (N + 1)) : ℝ :=
  ∑ r : Fin N, if r.val < k.val then (c r.succ - c r.castSucc) * v r else 0

/-- Interior jump of a step sequence `v : Fin N → ℝ` at `r : Fin N` (`0` at `r = 0`). -/
def gridJump {N : ℕ} (v : Fin N → ℝ) (r : Fin N) : ℝ :=
  if h : 0 < r.val then v r - v ⟨r.val - 1, by omega⟩ else 0

/-- A step function `f` matches a monotone `[0, 1]` sequence `v : Fin N → ℝ` on partition `c`. -/
def MatchesGrid {N : ℕ} (c : Fin (N + 1) → ℝ) (v : Fin N → ℝ) (f : ℝ → ℝ) : Prop :=
  Monotone v ∧ (∀ r : Fin N, v r ∈ Icc (0 : ℝ) 1) ∧
  ∀ r : Fin N, ∀ t ∈ Ioo (c r.castSucc) (c r.succ), f t = v r

/-- Sums over `Fin N` restricted to the indices below `k`: one step of the partial sum. -/
theorem grid_sum_succ {N : ℕ} (A : Fin N → ℝ) (k : Fin N) :
    (∑ r : Fin N, if r.val < k.val + 1 then A r else 0) =
      (∑ r : Fin N, if r.val < k.val then A r else 0) + A k := by
  have h : ∀ r : Fin N, (if r.val < k.val + 1 then A r else 0) =
      (if r.val < k.val then A r else 0) + (if r = k then A r else 0) := by
    intro r
    by_cases hr : r = k
    · subst hr
      simp
    · have hne : r.val ≠ k.val := fun e => hr (Fin.ext e)
      by_cases hlt : r.val < k.val
      · simp [hlt, show r.val < k.val + 1 by omega, hr]
      · simp [hlt, show ¬ r.val < k.val + 1 by omega, hr]
  rw [Finset.sum_congr rfl (fun r _ => h r), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- Telescoping of the partial sums of increments of `Q` on the knots. -/
theorem grid_sum_telescope {N : ℕ} (Q : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    (∑ r : Fin N, if r.val < k.val then Q r.succ - Q r.castSucc else 0) = Q k - Q 0 := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    simp only [Fin.val_castSucc] at ih
    simp only [Fin.val_succ]
    rw [grid_sum_succ (fun r => Q r.succ - Q r.castSucc) i, ih]
    ring

/-- Integrability on `[0, c k]` from integrability on every piece. -/
theorem grid_intervalIntegrable_prefix {N : ℕ} {c : Fin (N + 1) → ℝ} (hc0 : c 0 = 0)
    {φ : ℝ → ℝ} (hφ : ∀ r : Fin N, IntervalIntegrable φ volume (c r.castSucc) (c r.succ))
    (k : Fin (N + 1)) : IntervalIntegrable φ volume 0 (c k) := by
  induction k using Fin.induction with
  | zero => simp [hc0]
  | succ i ih => exact ih.trans (hφ i)

/-- Prefix integrals of an integrable function as partial sums over the pieces. -/
theorem grid_integral_prefix {N : ℕ} {c : Fin (N + 1) → ℝ} (hc0 : c 0 = 0)
    {φ : ℝ → ℝ} (hφ : ∀ r : Fin N, IntervalIntegrable φ volume (c r.castSucc) (c r.succ))
    (k : Fin (N + 1)) :
    ∫ t in (0 : ℝ)..c k, φ t = ∑ r : Fin N, if r.val < k.val then
      ∫ t in c r.castSucc..c r.succ, φ t else 0 := by
  induction k using Fin.induction with
  | zero => simp [hc0]
  | succ i ih =>
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (grid_intervalIntegrable_prefix hc0 hφ i.castSucc) (hφ i)
    rw [← hadd, ih]
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [grid_sum_succ (fun r => ∫ t in c r.castSucc..c r.succ, φ t) i, add_comm]

/-- The primitive of a grid function at the knots (`gridPrim` is the Riemann sum). -/
@[simp] theorem gridPrim_succ {N : ℕ} (c : Fin (N + 1) → ℝ) (v : Fin N → ℝ) (k : Fin N) :
    gridPrim c v k.succ = gridPrim c v k.castSucc + (c k.succ - c k.castSucc) * v k := by
  unfold gridPrim
  rw [Fin.val_succ, Fin.val_castSucc]
  exact grid_sum_succ (fun r => (c r.succ - c r.castSucc) * v r) k

/-- The primitive starts at zero. -/
@[simp] theorem gridPrim_zero {N : ℕ} (c : Fin (N + 1) → ℝ) (v : Fin N → ℝ) :
    gridPrim c v 0 = 0 := by
  unfold gridPrim
  simp

/-- The primitive of a piecewise constant function, evaluated at the knots. -/
theorem grid_integral_knot {N : ℕ} {c : Fin (N + 1) → ℝ} (hc0 : c 0 = 0)
    (hc : Monotone c) {v : Fin N → ℝ} {g : ℝ → ℝ}
    (hg : ∀ r : Fin N, ∀ t ∈ Ioo (c r.castSucc) (c r.succ), g t = v r) (k : Fin (N + 1)) :
    ∫ t in (0 : ℝ)..c k, g t = gridPrim c v k := by
  rw [grid_integral_prefix hc0 (fun r => grid_intervalIntegrable_of_const
    (hc (Fin.castSucc_lt_succ (i := r)).le) (hg r)) k]
  unfold gridPrim
  refine Finset.sum_congr rfl (fun r _ => ?_)
  split_ifs
  · exact grid_integral_of_const (hc (Fin.castSucc_lt_succ (i := r)).le) (hg r)
  · rfl

/-- The primitive of a piecewise constant function inside a piece is affine. -/
theorem grid_integral_partial {N : ℕ} {c : Fin (N + 1) → ℝ} (hc0 : c 0 = 0)
    (hc : Monotone c) {v : Fin N → ℝ} {g : ℝ → ℝ}
    (hg : ∀ r : Fin N, ∀ t ∈ Ioo (c r.castSucc) (c r.succ), g t = v r) (r : Fin N)
    {t : ℝ} (ht : t ∈ Icc (c r.castSucc) (c r.succ)) :
    ∫ s in (0 : ℝ)..t, g s = gridPrim c v r.castSucc + (t - c r.castSucc) * v r := by
  have hint : ∀ r' : Fin N, IntervalIntegrable g volume (c r'.castSucc) (c r'.succ) := fun r' =>
    grid_intervalIntegrable_of_const (hc (Fin.castSucc_lt_succ (i := r')).le) (hg r')
  have h0 : IntervalIntegrable g volume 0 (c r.castSucc) :=
    grid_intervalIntegrable_prefix hc0 hint r.castSucc
  have hgt : ∀ s ∈ Ioo (c r.castSucc) t, g s = v r := fun s hs =>
    hg r s ⟨hs.1, hs.2.trans_le ht.2⟩
  have hrt : IntervalIntegrable g volume (c r.castSucc) t :=
    grid_intervalIntegrable_of_const ht.1 hgt
  rw [← intervalIntegral.integral_add_adjacent_intervals h0 hrt,
    grid_integral_knot hc0 hc hg r.castSucc, grid_integral_of_const ht.1 hgt]

/-- Abel summation on the grid, with `G 0 = 0`:
`∑ (G_{r+1} - G_r) h_r = G_N h_{N-1} - ∑ G_r Δh_r`. -/
theorem grid_abel {N : ℕ} (hN : 0 < N) {G : Fin (N + 1) → ℝ} (hG0 : G 0 = 0)
    (h : Fin N → ℝ) :
    ∑ r : Fin N, (G r.succ - G r.castSucc) * h r =
      G (Fin.last N) * h ⟨N - 1, by omega⟩ - ∑ r : Fin N, G r.castSucc * gridJump h r := by
  set H : Fin (N + 1) → ℝ := fun k =>
    if 0 < k.val then h ⟨k.val - 1, by have := k.isLt; omega⟩ else 0 with hH
  have hHs : ∀ r : Fin N, H r.succ = h r := by
    intro r
    simp [hH]
  have hHc : ∀ r : Fin N, G r.castSucc * (H r.succ - H r.castSucc) =
      G r.castSucc * gridJump h r := by
    intro r
    by_cases hr : r.val = 0
    · have h0 : r.castSucc = 0 := Fin.ext (by simp [hr])
      rw [h0, hG0]
      simp
    · have hpos : 0 < r.val := Nat.pos_of_ne_zero hr
      have h1 : H r.castSucc = h ⟨r.val - 1, by omega⟩ := by
        simp only [hH, hpos, Fin.val_castSucc, ↓reduceIte]
      have h2 : gridJump h r = h r - h ⟨r.val - 1, by omega⟩ := by
        simp [gridJump, hpos]
      rw [hHs r, h1, h2]
  have hsplit : ∀ r : Fin N, (G r.succ - G r.castSucc) * h r =
      (G r.succ * H r.succ - G r.castSucc * H r.castSucc) -
        G r.castSucc * (H r.succ - H r.castSucc) := by
    intro r
    rw [hHs r]
    ring
  have htel : ∑ r : Fin N, (G r.succ * H r.succ - G r.castSucc * H r.castSucc) =
      G (Fin.last N) * H (Fin.last N) - G 0 * H 0 := by
    have key := grid_sum_telescope (fun k => G k * H k) (Fin.last N)
    rw [← key]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp [r.isLt]
  have hlast : H (Fin.last N) = h ⟨N - 1, by omega⟩ := by
    simp only [hH, Fin.val_last, hN, ↓reduceIte]
  rw [Finset.sum_congr rfl (fun r _ => hsplit r), Finset.sum_sub_distrib, htel,
    Finset.sum_congr rfl (fun r _ => hHc r), hG0, hlast]
  ring

/-- Consecutive increments of a function on `Fin N` give monotonicity. -/
theorem grid_monotone_of_consec {N : ℕ} {f : Fin N → ℝ}
    (h : ∀ r r' : Fin N, r.val + 1 = r'.val → f r ≤ f r') : Monotone f := by
  have key : ∀ n : ℕ, ∀ r r' : Fin N, r.val + n = r'.val → f r ≤ f r' := by
    intro n
    induction n with
    | zero =>
      intro r r' hrr
      have : r = r' := Fin.ext (by omega)
      subst this
      exact le_refl _
    | succ n ih =>
      intro r r' hrr
      have hlt : r.val + 1 < N := by have := r'.isLt; omega
      exact le_trans (h r ⟨r.val + 1, hlt⟩ rfl) (ih ⟨r.val + 1, hlt⟩ r' (by simp only; omega))
  intro r r' hle
  exact key (r'.val - r.val) r r' (by have := Fin.le_def.mp hle; omega)

/-- A point strictly between `0` and `1` that is not a knot lies in a piece of the partition. -/
theorem grid_piece_search {M : ℕ} {a : Fin (M + 1) → ℝ}
    (ha0 : a 0 = 0) (haM : a (Fin.last M) = 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hs : ∀ j, a j ≠ s) :
    ∃ j : Fin M, a j.castSucc < s ∧ s < a j.succ := by
  classical
  have hne : (Finset.univ.filter fun k : Fin (M + 1) => a k < s).Nonempty :=
    ⟨0, by simp [ha0, hs0]⟩
  obtain ⟨k, hkS, hkmax⟩ :=
    Finset.exists_max_image (Finset.univ.filter fun k : Fin (M + 1) => a k < s) (fun k => k) hne
  have hak : a k < s := (Finset.mem_filter.mp hkS).2
  have hkM : k ≠ Fin.last M := by
    intro h
    rw [h, haM] at hak
    linarith
  have hkval : k.val < M := Fin.val_lt_last hkM
  refine ⟨⟨k.val, hkval⟩, ?_, ?_⟩
  · have hc : (⟨k.val, hkval⟩ : Fin M).castSucc = k := Fin.ext rfl
    rw [hc]
    exact hak
  · have hge : s ≤ a (⟨k.val, hkval⟩ : Fin M).succ := by
      by_contra hlt
      have hlt' : a (⟨k.val, hkval⟩ : Fin M).succ < s := not_le.mp hlt
      have hmem : (⟨k.val, hkval⟩ : Fin M).succ ∈
          Finset.univ.filter fun k : Fin (M + 1) => a k < s :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩
      have hle := hkmax _ hmem
      have hv : ((⟨k.val, hkval⟩ : Fin M).succ : Fin (M + 1)).val = k.val + 1 := rfl
      have hle' : ((⟨k.val, hkval⟩ : Fin M).succ : Fin (M + 1)).val ≤ k.val := Fin.le_def.mp hle
      omega
    exact lt_of_le_of_ne hge (fun h => hs _ h.symm)

/-- Every point of `[0, 1]` lies in a closed piece of the partition. -/
theorem grid_piece_closed {N : ℕ} (hN : 0 < N) {c : Fin (N + 1) → ℝ} (hc0 : c 0 = 0)
    (hc1 : c (Fin.last N) = 1) (hc : Monotone c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ r : Fin N, c r.castSucc ≤ t ∧ t ≤ c r.succ := by
  classical
  have hne : (Finset.univ.filter fun k : Fin (N + 1) => c k ≤ t).Nonempty :=
    ⟨0, by simp [hc0, ht.1]⟩
  obtain ⟨k, hkS, hkmax⟩ :=
    Finset.exists_max_image (Finset.univ.filter fun k : Fin (N + 1) => c k ≤ t) (fun k => k) hne
  have hkt : c k ≤ t := (Finset.mem_filter.mp hkS).2
  by_cases hkl : k = Fin.last N
  · have ht1 : t = 1 := by
      rw [hkl, hc1] at hkt
      linarith [ht.2]
    refine ⟨⟨N - 1, by omega⟩, ?_, ?_⟩
    · have : (⟨N - 1, by omega⟩ : Fin N).castSucc ≤ Fin.last N := Fin.le_def.mpr (by simp)
      have := hc this
      rw [hc1] at this
      linarith
    · have hsucc : (⟨N - 1, by omega⟩ : Fin N).succ = Fin.last N := Fin.ext (by simp; omega)
      rw [hsucc, hc1, ht1]
  · have hkval : k.val < N := Fin.val_lt_last hkl
    refine ⟨⟨k.val, hkval⟩, ?_, ?_⟩
    · have hck : (⟨k.val, hkval⟩ : Fin N).castSucc = k := Fin.ext rfl
      rw [hck]
      exact hkt
    · by_contra hlt
      have hlt' : c (⟨k.val, hkval⟩ : Fin N).succ < t := not_le.mp hlt
      have hmem : (⟨k.val, hkval⟩ : Fin N).succ ∈
          Finset.univ.filter fun k : Fin (N + 1) => c k ≤ t :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hlt'⟩
      have hle := hkmax _ hmem
      have hle' : ((⟨k.val, hkval⟩ : Fin N).succ : Fin (N + 1)).val ≤ k.val := Fin.le_def.mp hle
      have hv : ((⟨k.val, hkval⟩ : Fin N).succ : Fin (N + 1)).val = k.val + 1 := rfl
      omega

/-- The step profile with values `Xv` on the grid `c`: the supremum of the activated values. -/
theorem grid_step_exists {N : ℕ} (hN : 0 < N) {c : Fin (N + 1) → ℝ} (hc0 : c 0 = 0)
    (hc1 : c (Fin.last N) = 1) (hc : StrictMono c) {Xv : Fin N → ℝ} (hXm : Monotone Xv)
    (hXv : ∀ r, Xv r ∈ Icc (0 : ℝ) 1) :
    ∃ X : ℝ → ℝ, IsStepProfile X ∧ MatchesGrid c Xv X := by
  classical
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  set T : ℝ → Fin N → ℝ := fun t r => if c r.castSucc ≤ t then Xv r else 0 with hT
  have hT0 : ∀ t r, 0 ≤ T t r := by
    intro t r
    simp only [hT]
    split_ifs
    · exact (hXv r).1
    · exact le_refl _
  have hT1 : ∀ t r, T t r ≤ 1 := by
    intro t r
    simp only [hT]
    split_ifs
    · exact (hXv r).2
    · exact zero_le_one
  have hTmono : ∀ s t : ℝ, s ≤ t → ∀ r, T s r ≤ T t r := by
    intro s t hst r
    simp only [hT]
    split_ifs with h1 h2 h2
    · exact le_refl _
    · exact absurd (le_trans h1 hst) h2
    · exact (hXv r).1
    · exact le_refl _
  set X : ℝ → ℝ := fun t => Finset.univ.sup' hne (fun r => T t r) with hX
  have hXT : ∀ t r, T t r ≤ X t := fun t r => Finset.le_sup' (fun r => T t r) (Finset.mem_univ r)
  have hX0 : ∀ t, 0 ≤ X t := fun t => le_trans (hT0 t ⟨0, hN⟩) (hXT t _)
  have hX1 : ∀ t, X t ≤ 1 := fun t => Finset.sup'_le hne _ (fun r _ => hT1 t r)
  have hXmono : Monotone X := fun s t hst =>
    Finset.sup'_le hne _ (fun r _ => le_trans (hTmono s t hst r) (hXT t r))
  have hXconst : ∀ r : Fin N, ∀ t ∈ Ioo (c r.castSucc) (c r.succ), X t = Xv r := by
    intro r t ht
    apply le_antisymm
    · refine Finset.sup'_le hne _ (fun r' _ => ?_)
      simp only [hT]
      split_ifs with h1
      · have hlt : r'.castSucc < r.succ := hc.lt_iff_lt.mp (lt_of_le_of_lt h1 ht.2)
        have hle : r' ≤ r := Fin.le_def.mpr (by
          have : r'.castSucc.val < r.succ.val := Fin.lt_def.mp hlt
          simp only [Fin.val_castSucc, Fin.val_succ] at this
          omega)
        exact hXm hle
      · exact (hXv r).1
    · have hTr : T t r = Xv r := by simp [hT, ht.1.le]
      calc Xv r = T t r := hTr.symm
        _ ≤ X t := hXT t r
  exact ⟨X, ⟨hXmono.monotoneOn _, fun t _ => ⟨hX0 t, hX1 t⟩, N, c, Xv, hc0, hc1, hc,
    fun j t ht => hXconst j t ht⟩, hXm, hXv, fun r t ht => hXconst r t ht⟩

/-- Telescoping of the jumps: `x b - x a` is the sum of the jumps strictly after `a`, up to `b`. -/
theorem gridJump_sum_interval {N : ℕ} (x : Fin N → ℝ) :
    ∀ n : ℕ, ∀ hn : n < N, ∀ a : Fin N, a.val ≤ n →
      x ⟨n, hn⟩ - x a = ∑ r : Fin N, if a.val < r.val ∧ r.val ≤ n then gridJump x r else 0 := by
  intro n
  induction n with
  | zero =>
    intro hn a ha
    have hA : x ⟨0, hn⟩ = x a := congrArg x (Fin.ext (by simp only; omega))
    rw [hA, sub_self]
    symm
    apply Finset.sum_eq_zero
    intro r _
    split_ifs with h
    · exfalso
      have h1 := h.1
      have h2 := h.2
      omega
    · rfl
  | succ n ih =>
    intro hn a ha
    by_cases hA : a.val = n + 1
    · have hae : x ⟨n + 1, hn⟩ = x a := congrArg x (Fin.ext (by simp only; omega))
      rw [hae, sub_self]
      symm
      apply Finset.sum_eq_zero
      intro r _
      split_ifs with h
      · exfalso
        have h1 := h.1
        have h2 := h.2
        omega
      · rfl
    · have ha' : a.val ≤ n := by omega
      have IH := ih (by omega) a ha'
      have hsplit : ∀ r : Fin N, (if a.val < r.val ∧ r.val ≤ n + 1 then gridJump x r else 0) =
          (if a.val < r.val ∧ r.val ≤ n then gridJump x r else 0) +
            (if r = ⟨n + 1, hn⟩ then gridJump x r else 0) := by
        intro r
        by_cases hr : r.val = n + 1
        · have hre : r = ⟨n + 1, hn⟩ := Fin.ext hr
          subst hre
          have h1 : a.val < n + 1 := by omega
          simp [h1]
        · have hre : ¬ r = ⟨n + 1, hn⟩ := fun h => hr (by rw [h])
          have h2 : (a.val < r.val ∧ r.val ≤ n + 1) ↔ (a.val < r.val ∧ r.val ≤ n) := by
            constructor
            · intro h; exact ⟨h.1, by omega⟩
            · intro h; exact ⟨h.1, by omega⟩
          simp only [hre, h2, ↓reduceIte, add_zero]
      have hje : gridJump x ⟨n + 1, hn⟩ = x ⟨n + 1, hn⟩ - x ⟨n, by omega⟩ := by
        simp [gridJump]
      rw [Finset.sum_congr rfl (fun r _ => hsplit r), Finset.sum_add_distrib,
        Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [← IH, hje]
      ring

/-- Telescoping of the jumps for `a ≤ b`. -/
theorem gridJump_sum_sub {N : ℕ} (x : Fin N → ℝ) (a b : Fin N) (hab : a.val ≤ b.val) :
    x b - x a = ∑ r : Fin N, if a.val < r.val ∧ r.val ≤ b.val then gridJump x r else 0 := by
  have h := gridJump_sum_interval x b.val b.isLt a hab
  simpa using h

/-- Splitting the sum of increments over the pieces above and below `a`. -/
theorem grid_sum_split {N : ℕ} (A : Fin N → ℝ) (a : Fin N) :
    (∑ r : Fin N, if r.val < (Fin.last N).val then A r else 0) -
      (∑ r : Fin N, if r.val < a.val + 1 then A r else 0) =
      ∑ r : Fin N, if a.val < r.val then A r else 0 := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have h2 : r.val < (Fin.last N).val := by simp
  by_cases h : a.val < r.val
  · have h1 : ¬ r.val < a.val + 1 := by omega
    simp [h, h1]
  · have h1 : r.val < a.val + 1 := by omega
    simp [h, h1]

/-- Nonnegativity of the jump of a nondecreasing sequence. -/
theorem gridJump_nonneg {N : ℕ} {gv : Fin N → ℝ} (hg : Monotone gv) (r : Fin N) :
    0 ≤ gridJump gv r := by
  unfold gridJump
  split_ifs with h
  · exact sub_nonneg.2 (hg (Fin.le_def.mpr (Nat.sub_le _ _)))
  · exact le_rfl

/-- The jump at index `0` vanishes. -/
lemma gridJump_eq_zero_of_val {N : ℕ} (v : Fin N → ℝ) {r : Fin N} (hr : r.val = 0) :
    gridJump v r = 0 := by
  unfold gridJump
  simp [hr]

/-- Telescoping: `v k = v 0 + ∑_{r ≤ k} gridJump v r` for `k < N`. -/
lemma gridJump_telescope {N : ℕ} (v : Fin N → ℝ) (hN : 0 < N) (k : ℕ) (hk : k < N) :
    v ⟨k, hk⟩ = v ⟨0, hN⟩ + ∑ r : Fin N, if r.val ≤ k then gridJump v r else 0 := by
  have h := gridJump_sum_sub v ⟨0, hN⟩ ⟨k, hk⟩ (Nat.zero_le k)
  have hsum : (∑ r : Fin N, if (⟨0, hN⟩ : Fin N).val < r.val ∧
        r.val ≤ (⟨k, hk⟩ : Fin N).val then gridJump v r else 0) =
      ∑ r : Fin N, if r.val ≤ k then gridJump v r else 0 := by
    refine Finset.sum_congr rfl (fun r _ => ?_)
    by_cases hr : r.val = 0
    · rw [gridJump_eq_zero_of_val v hr]
      simp
    · have hiff : ((⟨0, hN⟩ : Fin N).val < r.val ∧ r.val ≤ (⟨k, hk⟩ : Fin N).val) ↔
          r.val ≤ k :=
        ⟨fun h => h.2, fun h => ⟨Nat.pos_of_ne_zero hr, h⟩⟩
      rw [if_congr hiff rfl rfl]
  rw [hsum] at h
  linarith

/-- The jumps of a `[0,1]`-valued sequence sum to at most `1`. -/
lemma gridJump_sum_le_one {N : ℕ} {v : Fin N → ℝ}
    (h01 : ∀ r, v r ∈ Icc (0 : ℝ) 1) (hN : 0 < N) :
    ∑ r : Fin N, gridJump v r ≤ 1 := by
  have h := gridJump_telescope v hN (N - 1) (by omega)
  have hall : ∀ r : Fin N, r.val ≤ N - 1 := fun r => by omega
  simp only [hall, ite_true] at h
  have h1 := (h01 ⟨N - 1, by omega⟩).2
  have h2 := (h01 ⟨0, hN⟩).1
  linarith

/-- Pointwise product of two monotone `[0, 1]` profiles matching `c`. -/
theorem matchesGrid_mul {N : ℕ} {c : Fin (N + 1) → ℝ} {av bv : Fin N → ℝ}
    {a b : ℝ → ℝ} (ha : MatchesGrid c av a) (hb : MatchesGrid c bv b) :
    MatchesGrid c (fun r => av r * bv r) (fun t => a t * b t) :=
  ⟨fun _ _ h => mul_le_mul (ha.1 h) (hb.1 h) (hb.2.1 _).1 (ha.2.1 _).1,
    fun r => ⟨mul_nonneg (ha.2.1 r).1 (hb.2.1 r).1,
      (mul_le_of_le_one_left (hb.2.1 r).1 (ha.2.1 r).2).trans (hb.2.1 r).2⟩,
    fun r t ht => by dsimp only; rw [ha.2.2 r t ht, hb.2.2 r t ht]⟩

/-- Discrete product rule bound for jumps of monotone `[0, 1]` grid sequences. -/
theorem gridJump_mul_le {N : ℕ} {av bv : Fin N → ℝ} (ha : Monotone av)
    (haI : ∀ r, av r ∈ Icc (0 : ℝ) 1) (hb : Monotone bv) (hbI : ∀ r, bv r ∈ Icc (0 : ℝ) 1)
    (r : Fin N) : gridJump (fun k => av k * bv k) r ≤ gridJump av r + gridJump bv r := by
  by_cases hr : 0 < r.val
  · simp only [gridJump, hr, ↓reduceDIte]
    set p : Fin N := ⟨r.val - 1, by omega⟩
    have hpr : p ≤ r := by change r.val - 1 ≤ r.val; omega
    have h1 : 0 ≤ av r - av p := sub_nonneg.2 (ha hpr)
    have h2 : 0 ≤ bv r - bv p := sub_nonneg.2 (hb hpr)
    have hid : av r * bv r - av p * bv p = av r * (bv r - bv p) + (av r - av p) * bv p := by ring
    rw [hid]
    nlinarith [(haI r).2, (hbI p).2]
  · simp only [gridJump, hr, ↓reduceDIte, add_zero, le_rfl]

/-- Grid primitive values of a `[0, 1]` sequence on `[0, 1]` lie in `[0, 1]`. -/
theorem gridPrim_mem_Icc {N : ℕ} {c : Fin (N + 1) → ℝ} (hc0 : c 0 = 0)
    (hc1 : c (Fin.last N) = 1) (hc : StrictMono c) {v : Fin N → ℝ}
    (hv : ∀ r, v r ∈ Icc (0 : ℝ) 1) (k : Fin (N + 1)) : gridPrim c v k ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun r _ => ?_, ?_⟩
  · split_ifs
    · exact mul_nonneg (sub_nonneg.2 (hc (Fin.castSucc_lt_succ (i := r))).le) (hv r).1
    · exact le_rfl
  · calc gridPrim c v k
        ≤ ∑ r : Fin N, if r.val < k.val then c r.succ - c r.castSucc else 0 :=
          Finset.sum_le_sum fun r _ => by
            split_ifs
            · exact mul_le_of_le_one_right
                (sub_nonneg.2 (hc (Fin.castSucc_lt_succ (i := r))).le) (hv r).2
            · exact le_rfl
      _ = c k - c 0 := grid_sum_telescope c k
      _ ≤ 1 := by
          rw [hc0, sub_zero, ← hc1]
          exact hc.monotone (Fin.le_last k)

/-- The double sum of products of increments, rearranged along the jumps. -/
theorem grid_alg_double {N : ℕ} (A x : Fin N → ℝ) :
    (∑ a : Fin N, ∑ b : Fin N, if a < b then A a * A b * (x b - x a) else 0) =
      ∑ r : Fin N, gridJump x r * ((∑ a : Fin N, if a.val < r.val then A a else 0) *
        ((∑ b : Fin N, A b) - ∑ b : Fin N, if b.val < r.val then A b else 0)) := by
  have hpt : ∀ a b : Fin N, (if a < b then A a * A b * (x b - x a) else 0) =
      ∑ r : Fin N, if a.val < r.val ∧ r.val ≤ b.val then A a * A b * gridJump x r else 0 := by
    intro a b
    by_cases hab : a < b
    · have hle : a.val ≤ b.val := (Fin.lt_def.mp hab).le
      simp only [hab, ↓reduceIte]
      rw [gridJump_sum_sub x a b hle, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      simp only [mul_ite, mul_zero]
    · simp only [hab, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro r _
      split_ifs with hr
      · exact absurd (Fin.lt_def.mpr (by have := hr.1; have := hr.2; omega)) hab
      · rfl
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hpt a b))]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hU : (∑ b : Fin N, A b) - ∑ b : Fin N, (if b.val < r.val then A b else 0) =
      ∑ b : Fin N, (if r.val ≤ b.val then A b else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases h : b.val < r.val
    · have h' : ¬ r.val ≤ b.val := by omega
      simp [h, h']
    · have h' : r.val ≤ b.val := by omega
      simp [h, h']
  have key : ∀ a b : Fin N,
      (if a.val < r.val ∧ r.val ≤ b.val then A a * A b * gridJump x r else 0) =
      gridJump x r * ((if a.val < r.val then A a else 0) * (if r.val ≤ b.val then A b else 0)) := by
    intro a b
    by_cases h1 : a.val < r.val
    · by_cases h2 : r.val ≤ b.val
      · simp only [h1, h2, and_self, ↓reduceIte]
        ring
      · simp [h1, h2]
    · simp [h1]
  rw [hU, Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => key a b)),
    Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]


end Percolation
