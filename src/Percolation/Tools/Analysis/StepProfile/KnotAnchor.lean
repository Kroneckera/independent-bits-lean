/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.StepProfile.Hinge

/-!
# Controlling gaps between successive anchors

Knots where three of four primitives agree up to tolerance serve as anchors. Between two
anchors the deficit of their envelope is bounded by jump masses.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped Topology

namespace Percolation

/-- Among the four indices there is `k` avoiding a given index and two further ones. -/
lemma fin4_avoid : ∀ j w₁ w₂ : Fin 4, ∃ k : Fin 4, k ≠ j ∧ k ≠ w₁ ∧ k ≠ w₂ := by
  decide

/-- Position of a knot inside `[0, 1]` (monotone version used for `λ ∈ [0, 1]`). -/
lemma chordFraction_mem_Icc {N : ℕ} {c : Fin (N + 1) → ℝ} (hc : Monotone c) {a b q : Fin (N + 1)}
    (hab : c a < c b) (haq : a ≤ q) (hqb : q ≤ b) :
    0 ≤ (c q - c a) / (c b - c a) ∧ (c q - c a) / (c b - c a) ≤ 1 := by
  have hD : 0 < c b - c a := sub_pos.mpr hab
  have h1 : c a ≤ c q := hc haq
  have h2 : c q ≤ c b := hc hqb
  exact ⟨div_nonneg (by linarith) hD.le, (div_le_one hD).mpr (by linarith)⟩

/-- At the knot `q`, any two of the three indices different from `j` are `η`-close. -/
def PairClose {N : ℕ} (F : Fin 4 → Fin (N + 1) → ℝ) (η : ℝ) (j : Fin 4)
    (q : Fin (N + 1)) : Prop :=
  ∀ i l : Fin 4, i ≠ j → l ≠ j → |F i q - F l q| ≤ η

/-- An interior knot at which the indices other than `j` are pairwise `η`-close. -/
def KnotGood {N : ℕ} (F : Fin 4 → Fin (N + 1) → ℝ) (η : ℝ) (j : Fin 4)
    (q : Fin (N + 1)) : Prop :=
  0 < q.val ∧ q.val < N ∧ PairClose F η j q

/-- An anchor for `j`: an endpoint of `[0, N]`, or an interior knot good for some `w ≠ j`. -/
def KnotAnchor {N : ℕ} (F : Fin 4 → Fin (N + 1) → ℝ) (η : ℝ) (j : Fin 4)
    (q : Fin (N + 1)) : Prop :=
  q.val = 0 ∨ q.val = N ∨ ∃ w : Fin 4, w ≠ j ∧ KnotGood F η w q

/-- The previous anchor: below a knot `q > 0` there is an anchor with no anchor in between. -/
lemma exists_prev_anchor {N : ℕ} (A : Fin (N + 1) → Prop) (h0 : A 0) (q : Fin (N + 1))
    (hq : 0 < q) : ∃ a, a < q ∧ A a ∧ ∀ s, a < s → s < q → ¬ A s := by
  classical
  set S := Finset.univ.filter fun s : Fin (N + 1) => s < q ∧ A s with hS
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq, h0⟩⟩
  have hmem := Finset.max'_mem S hne
  obtain ⟨-, hq1, hA1⟩ := Finset.mem_filter.mp hmem
  refine ⟨S.max' hne, hq1, hA1, fun s has hsq hAs => ?_⟩
  have hs_mem : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq, hAs⟩
  exact absurd has (not_lt.mpr (Finset.le_max' S s hs_mem))

/-- The next anchor: above a knot `q < N` there is an anchor with no anchor in between. -/
lemma exists_next_anchor {N : ℕ} (A : Fin (N + 1) → Prop) (hL : A (Fin.last N))
    (q : Fin (N + 1)) (hq : q < Fin.last N) :
    ∃ b, q < b ∧ A b ∧ ∀ s, q < s → s < b → ¬ A s := by
  classical
  set S := Finset.univ.filter fun s : Fin (N + 1) => q < s ∧ A s with hS
  have hne : S.Nonempty := ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq, hL⟩⟩
  have hmem := Finset.min'_mem S hne
  obtain ⟨-, hq1, hA1⟩ := Finset.mem_filter.mp hmem
  refine ⟨S.min' hne, hq1, hA1, fun s hsq hsb hAs => ?_⟩
  have hs_mem : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq, hAs⟩
  exact absurd hsb (not_lt.mpr (Finset.min'_le S s hs_mem))

/-- Endpoint control at an anchor: some index `w ≠ j` makes the four values at the anchor
pairwise `2η`-close on the other three. -/
lemma anchor_pair_close {N : ℕ} {F : Fin 4 → Fin (N + 1) → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hF0 : ∀ m, F m 0 = 0) (hend : ∀ x y, |F x (Fin.last N) - F y (Fin.last N)| ≤ 2 * η)
    {j : Fin 4} {a : Fin (N + 1)} (ha : KnotAnchor F η j a) :
    ∃ w, w ≠ j ∧ ∀ x y, x ≠ w → y ≠ w → |F x a - F y a| ≤ 2 * η := by
  rcases ha with h | h | ⟨w, hwj, hw⟩
  · obtain ⟨w, hw⟩ := exists_ne j
    have ha0 : a = 0 := Fin.ext (by simpa using h)
    refine ⟨w, hw, fun x y _ _ => ?_⟩
    rw [ha0, hF0 x, hF0 y, sub_self, abs_zero]
    linarith
  · obtain ⟨w, hw⟩ := exists_ne j
    have haL : a = Fin.last N := Fin.ext (by simpa using h)
    exact ⟨w, hw, fun x y _ _ => by rw [haL]; exact hend x y⟩
  · obtain ⟨_, _, hpc⟩ := hw
    exact ⟨w, hwj, fun x y hx hy => (hpc x y hx hy).trans (by linarith)⟩

/-- **Gap bound.** At a knot good for `j`, the primitive of index `P` exceeds every other index
by at most `12 η`. -/
lemma gap_bound {N : ℕ} {c : Fin (N + 1) → ℝ} (hcs : StrictMono c)
    {F : Fin 4 → Fin (N + 1) → ℝ} {P : Fin (N + 1) → ℝ} {η : ℝ} (hη : 0 ≤ η)
    {J : Fin 4 → Fin N → ℝ}
    (hend : ∀ x y, |F x (Fin.last N) - F y (Fin.last N)| ≤ 2 * η)
    (hF0 : ∀ m, F m 0 = 0)
    (hFcv : ∀ m a b k, a < b → a ≤ k → k ≤ b → F m k ≤ chordG c (F m) a b k)
    (hFdf : ∀ m a b k, a < b → a ≤ k → k ≤ b →
      chordG c (F m) a b k - F m k ≤
        ∑ r : Fin N, if a.val < r.val ∧ r.val < b.val then J m r else 0)
    (hS : ∀ (k : Fin 4) (a b : Fin (N + 1)),
      (∀ s : Fin N, a.val < s.val → s.val < b.val → ¬ PairClose F η k s.castSucc) →
      ∑ r : Fin N, (if a.val < r.val ∧ r.val < b.val then J k r else 0) ≤ 9 * η)
    (hPatt : ∀ q, ∃ m, P q = F m q)
    {i j : Fin 4} (hij : i ≠ j) {q : Fin (N + 1)} (hq : KnotGood F η j q) :
    P q - F i q ≤ 12 * η := by
  obtain ⟨hq0, hqN, hqpc⟩ := hq
  obtain ⟨m, hm⟩ := hPatt q
  by_cases h1 : ∃ w, w ≠ j ∧ KnotGood F η w q
  · obtain ⟨w, hwj, _, _, hwpc⟩ := h1
    obtain ⟨k, hkj, hkw, -⟩ := fin4_avoid j w w
    have hmk : |F m q - F k q| ≤ η := by
      by_cases hmj : m = j
      · rw [hmj]; exact hwpc j k (Ne.symm hwj) hkw
      · exact hqpc m k hmj hkj
    have hik : |F i q - F k q| ≤ η := hqpc i k hij hkj
    have h2 := (abs_le.mp hmk).2
    have h3 := (abs_le.mp hik).1
    linarith
  · have hnot : ¬ KnotAnchor F η j q := by
      rintro (h | h | ⟨w, hwj, hw⟩)
      · omega
      · omega
      · exact h1 ⟨w, hwj, hw⟩
    have hq0' : (0 : Fin (N + 1)) < q := Fin.lt_def.mpr (by simpa using hq0)
    have hqL : q < Fin.last N := Fin.lt_def.mpr (by simpa using hqN)
    obtain ⟨a, haq, ha_anc, ha_btw⟩ :=
      exists_prev_anchor (KnotAnchor F η j) (Or.inl (by simp)) q hq0'
    obtain ⟨b, hqb, hb_anc, hb_btw⟩ :=
      exists_next_anchor (KnotAnchor F η j) (Or.inr (Or.inl (by simp))) q hqL
    have hbtw : ∀ s, a < s → s < b → ¬ KnotAnchor F η j s := by
      intro s has hsb hs
      rcases lt_trichotomy s q with h | h | h
      · exact ha_btw s has h hs
      · rw [h] at hs; exact hnot hs
      · exact hb_btw s h hsb hs
    have hab : a < b := lt_trans haq hqb
    have hinner : ∀ k, k ≠ j → ∀ s : Fin N, a.val < s.val → s.val < b.val →
        ¬ PairClose F η k s.castSucc := by
      intro k hkj s has hsb hpc
      exact hbtw s.castSucc (Fin.lt_def.mpr has) (Fin.lt_def.mpr hsb)
        (Or.inr (Or.inr ⟨k, hkj, by change 0 < s.val; omega,
          by change s.val < N; exact s.isLt, hpc⟩))
    obtain ⟨wa, hwa, hAa⟩ := anchor_pair_close hη hF0 hend ha_anc
    obtain ⟨wb, hwb, hAb⟩ := anchor_pair_close hη hF0 hend hb_anc
    obtain ⟨k, hkj, hkwa, hkwb⟩ := fin4_avoid j wa wb
    have hkaj : |F j a - F k a| ≤ 2 * η := hAa j k (Ne.symm hwa) hkwa
    have hkbj : |F j b - F k b| ≤ 2 * η := hAb j k (Ne.symm hwb) hkwb
    obtain ⟨hl0, hl1⟩ := chordFraction_mem_Icc hcs.monotone (hcs hab) haq.le hqb.le
    have hchord : chordG c (F j) a b q - chordG c (F k) a b q ≤ 2 * η := by
      unfold chordG
      have e1 := (abs_le.mp hkaj).2
      have e2 := (abs_le.mp hkbj).2
      nlinarith [mul_le_mul_of_nonneg_right e1 (sub_nonneg.2 hl1),
        mul_le_mul_of_nonneg_right e2 hl0]
    have hS' := hS k a b (hinner k hkj)
    have hD := hFdf k a b q hab haq.le hqb.le
    have hC := hFcv j a b q hab haq.le hqb.le
    have hFj : F j q ≤ F k q + 11 * η := by linarith
    have hPk : P q ≤ F k q + 11 * η := by
      by_cases hmj : m = j
      · rw [hm, hmj]; exact hFj
      · have hmk : |F m q - F k q| ≤ η := hqpc m k hmj hkj
        have := (abs_le.mp hmk).2
        rw [hm]; linarith
    have hik : |F i q - F k q| ≤ η := hqpc i k hij hkj
    have := (abs_le.mp hik).1
    linarith

/-- Endpoint control of the chord difference: if `G - H ≤ B` at both ends, so is the chord. -/
lemma chordG_sub_le {N : ℕ} {c : Fin (N + 1) → ℝ} (hc : Monotone c)
    {G H : Fin (N + 1) → ℝ} {a b t : Fin (N + 1)} {B : ℝ} (hab : c a < c b) (hat : a ≤ t)
    (htb : t ≤ b) (ha : G a - H a ≤ B) (hb : G b - H b ≤ B) :
    chordG c G a b t - chordG c H a b t ≤ B := by
  obtain ⟨hl0, hl1⟩ := chordFraction_mem_Icc hc hab hat htb
  unfold chordG
  nlinarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.2 hl1),
    mul_le_mul_of_nonneg_right hb hl0]

/-- A sum of a nonnegative weight restricted by a condition is dominated by a weighted sum. -/
lemma sum_ite_le_weight {N : ℕ} (J Z : Fin N → ℝ) (cond : Fin N → Prop)
    [DecidablePred cond] (hJ : ∀ r, 0 ≤ J r) (hZ0 : ∀ r, 0 ≤ Z r)
    (hZ1 : ∀ r, cond r → 1 ≤ Z r) :
    ∑ r : Fin N, (if cond r then J r else 0) ≤ ∑ r : Fin N, J r * Z r := by
  refine Finset.sum_le_sum fun r _ => ?_
  split_ifs with h
  · exact le_mul_of_one_le_right (hJ r) (hZ1 r h)
  · exact mul_nonneg (hJ r) (hZ0 r)

/-- Splitting a sum over the jump indices at a knot value `a ≤ b`. -/
lemma sum_split_lt {N : ℕ} (f : Fin N → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ r : Fin N, (if r.val < b then f r else 0) =
      ∑ r : Fin N, (if r.val < a then f r else 0) +
        ∑ r : Fin N, (if a ≤ r.val ∧ r.val < b then f r else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> first | (exfalso; omega) | simp

/-- Upper bound for the endpoint values of the primitive `P` at an anchor, for the
Part 2 argument: the bound holds on all indices except one. -/
lemma anchor_P_bound {N : ℕ} {c : Fin (N + 1) → ℝ} (hcs : StrictMono c)
    {F : Fin 4 → Fin (N + 1) → ℝ} {P : Fin (N + 1) → ℝ} {η : ℝ} (hη : 0 ≤ η)
    {J : Fin 4 → Fin N → ℝ}
    (hend : ∀ x y, |F x (Fin.last N) - F y (Fin.last N)| ≤ 2 * η)
    (hF0 : ∀ m, F m 0 = 0)
    (hFcv : ∀ m a b k, a < b → a ≤ k → k ≤ b → F m k ≤ chordG c (F m) a b k)
    (hFdf : ∀ m a b k, a < b → a ≤ k → k ≤ b →
      chordG c (F m) a b k - F m k ≤
        ∑ r : Fin N, if a.val < r.val ∧ r.val < b.val then J m r else 0)
    (hS : ∀ (k : Fin 4) (a b : Fin (N + 1)),
      (∀ s : Fin N, a.val < s.val → s.val < b.val → ¬ PairClose F η k s.castSucc) →
      ∑ r : Fin N, (if a.val < r.val ∧ r.val < b.val then J k r else 0) ≤ 9 * η)
    (hPatt : ∀ q, ∃ m, P q = F m q)
    {j : Fin 4} {a : Fin (N + 1)} (ha : KnotAnchor F η j a) :
    ∃ w, w ≠ j ∧ ∀ l, l ≠ w → P a - F l a ≤ 12 * η := by
  rcases ha with h | h | ⟨w, hwj, hw⟩
  · obtain ⟨w, hw⟩ := exists_ne j
    have ha0 : a = 0 := Fin.ext (by simpa using h)
    refine ⟨w, hw, fun l _ => ?_⟩
    obtain ⟨m, hm⟩ := hPatt a
    rw [hm, ha0, hF0 m, hF0 l]
    linarith
  · obtain ⟨w, hw⟩ := exists_ne j
    have haL : a = Fin.last N := Fin.ext (by simpa using h)
    refine ⟨w, hw, fun l _ => ?_⟩
    obtain ⟨m, hm⟩ := hPatt a
    have := (abs_le.mp (hend m l)).2
    rw [hm, haL]
    linarith
  · exact ⟨w, hwj, fun l hl => gap_bound hcs hη hend hF0 hFcv hFdf hS hPatt hl hw⟩

/-- Bad-knot weight. For each index `j` there is a nonnegative weight `Z` on the jumps, at least
`1` at every knot which is not `η`-close for `j`, with `∑ J j r * Z r ≤ 9 η`. -/
lemma exists_bad_weight {N : ℕ} {F : Fin 4 → Fin (N + 1) → ℝ} {J : Fin 4 → Fin N → ℝ}
    {ε η : ℝ} (hη : 0 < η) (hεη : ε = η ^ 3)
    (hmk : ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
      ∑ r : Fin N, J j r * (F i r.castSucc - F l r.castSucc) ^ 2 ≤ 3 * ε)
    (j : Fin 4) :
    ∃ Z : Fin N → ℝ, (∀ r, 0 ≤ Z r) ∧ (∀ r : Fin N, ¬ PairClose F η j r.castSucc → 1 ≤ Z r) ∧
      ∑ r : Fin N, J j r * Z r ≤ 9 * η := by
  have hcard : ∀ j : Fin 4, (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
      p.1 ≠ j ∧ p.2 ≠ j ∧ p.1 ≠ p.2).card = 6 := by decide
  set S := Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 ≠ j ∧ p.2 ≠ j ∧ p.1 ≠ p.2 with hS
  have hS6 : S.card = 6 := hcard j
  refine ⟨fun r => (1 / (2 * η ^ 2)) * ∑ p ∈ S, (F p.1 r.castSucc - F p.2 r.castSucc) ^ 2,
    ?_, ?_, ?_⟩
  · intro r
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => sq_nonneg _)
  · intro r hbad
    obtain ⟨i, l, hij, hlj, hlt⟩ : ∃ i l : Fin 4, i ≠ j ∧ l ≠ j ∧
        η < |F i r.castSucc - F l r.castSucc| := by
      by_contra hcon
      exact hbad fun i l hij hlj => not_lt.mp fun hlt => hcon ⟨i, l, hij, hlj, hlt⟩
    have hil : i ≠ l := by
      rintro rfl
      simp only [sub_self, abs_zero] at hlt
      linarith
    have hsq : η ^ 2 < (F i r.castSucc - F l r.castSucc) ^ 2 := by
      have h1 : η ^ 2 < |F i r.castSucc - F l r.castSucc| ^ 2 :=
        pow_lt_pow_left₀ hlt hη.le two_ne_zero
      rwa [sq_abs] at h1
    have hmem1 : (i, l) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hlj, hil⟩
    have hmem2 : (l, i) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlj, hij, hil.symm⟩
    have hsub : ({(i, l), (l, i)} : Finset (Fin 4 × Fin 4)) ⊆ S := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hmem1
      · rw [Finset.mem_singleton.mp hp]; exact hmem2
    have hpair : ∑ p ∈ ({(i, l), (l, i)} : Finset (Fin 4 × Fin 4)),
        (F p.1 r.castSucc - F p.2 r.castSucc) ^ 2 =
          2 * (F i r.castSucc - F l r.castSucc) ^ 2 := by
      rw [Finset.sum_pair (by simp [hil])]
      dsimp only
      ring
    have hle : ∑ p ∈ ({(i, l), (l, i)} : Finset (Fin 4 × Fin 4)),
        (F p.1 r.castSucc - F p.2 r.castSucc) ^ 2 ≤
          ∑ p ∈ S, (F p.1 r.castSucc - F p.2 r.castSucc) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => sq_nonneg _)
    change 1 ≤ (1 / (2 * η ^ 2)) * ∑ p ∈ S, (F p.1 r.castSucc - F p.2 r.castSucc) ^ 2
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have hterm : ∀ p ∈ S, ∑ r : Fin N, J j r * (F p.1 r.castSucc - F p.2 r.castSucc) ^ 2
        ≤ 3 * ε := by
      intro p hp
      obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp hp
      exact hmk p.1 j p.2 h1 h3 (fun h => h2 h.symm)
    have e : ∀ r : Fin N, J j r * ((1 / (2 * η ^ 2)) *
        ∑ p ∈ S, (F p.1 r.castSucc - F p.2 r.castSucc) ^ 2) =
        (1 / (2 * η ^ 2)) * ∑ p ∈ S, J j r * (F p.1 r.castSucc - F p.2 r.castSucc) ^ 2 := by
      intro r
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    calc ∑ r : Fin N, J j r * ((1 / (2 * η ^ 2)) *
          ∑ p ∈ S, (F p.1 r.castSucc - F p.2 r.castSucc) ^ 2)
        = (1 / (2 * η ^ 2)) * ∑ p ∈ S, ∑ r : Fin N,
            J j r * (F p.1 r.castSucc - F p.2 r.castSucc) ^ 2 := by
          rw [Finset.sum_congr rfl fun r _ => e r, ← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (1 / (2 * η ^ 2)) * ∑ p ∈ S, 3 * ε :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = 9 * η := by
          have hη0 : η ≠ 0 := hη.ne'
          rw [Finset.sum_const, hS6, nsmul_eq_mul, hεη]
          field_simp
          ring

/-- **Part 1 bound.** For `i ≠ j`, the jump-weighted gap of the envelope over `F i`
is at most `30 η`. -/
lemma cross_jump_gap_le {N : ℕ} {c : Fin (N + 1) → ℝ} (hcs : StrictMono c)
    {F : Fin 4 → Fin (N + 1) → ℝ} {P : Fin (N + 1) → ℝ} {η : ℝ} (hη : 0 ≤ η)
    {J : Fin 4 → Fin N → ℝ}
    (hend : ∀ x y, |F x (Fin.last N) - F y (Fin.last N)| ≤ 2 * η)
    (hF0 : ∀ m, F m 0 = 0)
    (hFcv : ∀ m a b k, a < b → a ≤ k → k ≤ b → F m k ≤ chordG c (F m) a b k)
    (hFdf : ∀ m a b k, a < b → a ≤ k → k ≤ b →
      chordG c (F m) a b k - F m k ≤
        ∑ r : Fin N, if a.val < r.val ∧ r.val < b.val then J m r else 0)
    (hS : ∀ (k : Fin 4) (a b : Fin (N + 1)),
      (∀ s : Fin N, a.val < s.val → s.val < b.val → ¬ PairClose F η k s.castSucc) →
      ∑ r : Fin N, (if a.val < r.val ∧ r.val < b.val then J k r else 0) ≤ 9 * η)
    (hPatt : ∀ q, ∃ m, P q = F m q)
    (hJ0 : ∀ m (r : Fin N), r.val = 0 → J m r = 0) (hJnn : ∀ m r, 0 ≤ J m r)
    (hJsum : ∀ m, ∑ r : Fin N, J m r ≤ 1) (hPle : ∀ q, P q ≤ 1)
    (hFge : ∀ m q, 0 ≤ F m q) {j i : Fin 4} (hij : i ≠ j)
    (hZ : ∃ Z : Fin N → ℝ, (∀ r, 0 ≤ Z r) ∧
      (∀ r : Fin N, ¬ PairClose F η j r.castSucc → 1 ≤ Z r) ∧
      ∑ r : Fin N, J j r * Z r ≤ 9 * η) :
    ∑ r : Fin N, J j r * (P r.castSucc - F i r.castSucc) ≤ 30 * η := by
  obtain ⟨Z, hZ0, hZ1, hZs⟩ := hZ
  have pt : ∀ r : Fin N, J j r * (P r.castSucc - F i r.castSucc) ≤
      12 * η * J j r + J j r * Z r := by
    intro r
    have hJr := hJnn j r
    have hJZ : 0 ≤ J j r * Z r := mul_nonneg hJr (hZ0 r)
    have hη12 : 0 ≤ 12 * η * J j r := mul_nonneg (mul_nonneg (by norm_num) hη) hJr
    by_cases hr0 : r.val = 0
    · rw [hJ0 j r hr0]
      simp
    · by_cases hpc : PairClose F η j r.castSucc
      · have hgood : KnotGood F η j r.castSucc :=
          ⟨by change 0 < r.val; omega, by change r.val < N; exact r.isLt, hpc⟩
        have hg := gap_bound hcs hη hend hF0 hFcv hFdf hS hPatt hij hgood
        have e : J j r * (12 * η) = 12 * η * J j r := by ring
        have := mul_le_mul_of_nonneg_left hg hJr
        linarith
      · have h1 := hZ1 r hpc
        have hPF : P r.castSucc - F i r.castSucc ≤ 1 := by
          have := hPle r.castSucc
          have := hFge i r.castSucc
          linarith
        have := mul_le_mul_of_nonneg_left hPF hJr
        have := mul_le_mul_of_nonneg_left h1 hJr
        linarith
  calc ∑ r : Fin N, J j r * (P r.castSucc - F i r.castSucc)
      ≤ ∑ r : Fin N, (12 * η * J j r + J j r * Z r) := Finset.sum_le_sum fun r _ => pt r
    _ = 12 * η * ∑ r : Fin N, J j r + ∑ r : Fin N, J j r * Z r := by
        rw [Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 30 * η := by
        have := mul_le_mul_of_nonneg_left (hJsum j) (by linarith : (0 : ℝ) ≤ 12 * η)
        linarith

/-- One anchor interval. For consecutive anchors `a < b` of the index `i`, the gap of the envelope
over `F i` on the jumps `a ≤ r < b` is bounded by `12 η` times the envelope mass plus `42 η`
times the mass of `J i`. -/
lemma anchor_interval_gap_le {N : ℕ} {c : Fin (N + 1) → ℝ} (hcs : StrictMono c)
    (hc0 : c 0 = 0) (hc1 : c (Fin.last N) = 1)
    {F : Fin 4 → Fin (N + 1) → ℝ} {P : Fin (N + 1) → ℝ} {η : ℝ} (hη : 0 ≤ η)
    {J : Fin 4 → Fin N → ℝ} {JP : Fin N → ℝ}
    (hJnn : ∀ m r, 0 ≤ J m r) (hJPnn : ∀ r, 0 ≤ JP r)
    (hFdfmin : ∀ m (a b k : Fin (N + 1)), a < b → a ≤ k → k ≤ b →
      chordG c (F m) a b k - F m k ≤
        min (c k - c a) (c b - c k) *
          ∑ r : Fin N, if a.val < r.val ∧ r.val < b.val then J m r else 0)
    (hPcv : ∀ a b k : Fin (N + 1), a < b → a ≤ k → k ≤ b → P k ≤ chordG c P a b k)
    (hPge : ∀ q m, F m q ≤ P q)
    (hPmid : ∀ a b p q : Fin (N + 1), a < b → a ≤ p → p ≤ b → q ≤ b → q.val = p.val + 1 →
      c p ≤ (c a + c b) / 2 → (c a + c b) / 2 ≤ c q → ∀ lam : ℝ,
      lam * (c q - c p) = (c a + c b) / 2 - c p →
      ∑ r : Fin N, (if a.val < r.val ∧ r.val < b.val then
        JP r * min (c r.castSucc - c a) (c b - c r.castSucc) else 0) =
      2 * ((1 - lam) * (chordG c P a b p - P p) + lam * (chordG c P a b q - P q)))
    (hS : ∀ (k : Fin 4) (a b : Fin (N + 1)),
      (∀ s : Fin N, a.val < s.val → s.val < b.val → ¬ PairClose F η k s.castSucc) →
      ∑ r : Fin N, (if a.val < r.val ∧ r.val < b.val then J k r else 0) ≤ 9 * η)
    {i : Fin 4} {a b : Fin (N + 1)} (hab : a < b)
    (hbtw : ∀ s : Fin (N + 1), a < s → s < b → ∀ k : Fin 4, k ≠ i → ¬ PairClose F η k s)
    {wa wb : Fin 4} (hwa : wa ≠ i) (hAa : ∀ l, l ≠ wa → P a - F l a ≤ 12 * η)
    (hwb : wb ≠ i) (hAb : ∀ l, l ≠ wb → P b - F l b ≤ 12 * η) :
    ∑ r : Fin N, (if a.val ≤ r.val ∧ r.val < b.val then
        JP r * (P r.castSucc - F i r.castSucc) else 0) ≤
      12 * η * ∑ r : Fin N, (if a.val ≤ r.val ∧ r.val < b.val then JP r else 0) +
        42 * η * ∑ r : Fin N, (if a.val ≤ r.val ∧ r.val < b.val then J i r else 0) := by
  obtain ⟨k, hki, hkwa, hkwb⟩ := fin4_avoid i wa wb
  have hmono : Monotone c := hcs.monotone
  have hab_c : c a < c b := hcs hab
  have hcb1 : c b ≤ 1 := by
    have := hmono (Fin.le_last b)
    linarith
  have hca0 : 0 ≤ c a := by
    have := hmono (Fin.zero_le a)
    linarith
  have hmin1 : ∀ t : Fin (N + 1), a ≤ t → t ≤ b → min (c t - c a) (c b - c t) ≤ 1 := by
    intro t hat htb
    have := hmono htb
    exact le_trans (min_le_left _ _) (by linarith)
  have hSnn : ∀ m, 0 ≤ ∑ r : Fin N, (if a.val < r.val ∧ r.val < b.val then J m r else 0) := by
    intro m
    refine Finset.sum_nonneg fun r _ => ?_
    split_ifs
    · exact hJnn m r
    · exact le_rfl
  have hSk : ∑ r : Fin N, (if a.val < r.val ∧ r.val < b.val then J k r else 0) ≤ 9 * η :=
    hS k a b fun s hs1 hs2 hpc =>
      hbtw s.castSucc (Fin.lt_def.mpr hs1) (Fin.lt_def.mpr hs2) k hki hpc
  have hDk : ∀ t : Fin (N + 1), a ≤ t → t ≤ b → chordG c (F k) a b t - F k t ≤ 9 * η := by
    intro t hat htb
    have h1 := hFdfmin k a b t hab hat htb
    have h2 := mul_le_of_le_one_left (hSnn k) (hmin1 t hat htb)
    linarith
  have hchordPk : ∀ t : Fin (N + 1), a ≤ t → t ≤ b → chordG c P a b t - P t ≤ 21 * η := by
    intro t hat htb
    have h1 := chordG_sub_le hmono hab_c hat htb (hAa k hkwa) (hAb k hkwb)
    have h2 := hDk t hat htb
    have h3 := hPge t k
    linarith
  have hT : ∑ r : Fin N, (if a.val < r.val ∧ r.val < b.val then
      JP r * min (c r.castSucc - c a) (c b - c r.castSucc) else 0) ≤ 42 * η := by
    obtain ⟨p, q, hap, hpb, hqb, hpq, hcp, hcq⟩ := exists_mid_bracket hcs hab
    have hpq_lt : p < q := Fin.lt_def.mpr (by omega)
    have hcpq : c p < c q := hcs hpq_lt
    have hne : c q - c p ≠ 0 := (sub_pos.mpr hcpq).ne'
    have hlam : ((c a + c b) / 2 - c p) / (c q - c p) * (c q - c p) = (c a + c b) / 2 - c p :=
      div_mul_cancel₀ _ hne
    have hl0 : 0 ≤ ((c a + c b) / 2 - c p) / (c q - c p) :=
      div_nonneg (by linarith) (by linarith)
    have hl1 : ((c a + c b) / 2 - c p) / (c q - c p) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    rw [hPmid a b p q hab hap hpb.le hqb hpq hcp hcq _ hlam]
    have hDp := hchordPk p hap hpb.le
    have hDq := hchordPk q (le_trans hap (Fin.le_iff_val_le_val.mpr (by omega))) hqb
    nlinarith [mul_le_mul_of_nonneg_left hDp (sub_nonneg.2 hl1),
      mul_le_mul_of_nonneg_left hDq hl0]
  have hBa_i : P a - F i a ≤ 12 * η := hAa i (Ne.symm hwa)
  have hBb_i : P b - F i b ≤ 12 * η := hAb i (Ne.symm hwb)
  have hSi_nn := hSnn i
  have hpt : ∀ r : Fin N,
      (if a.val ≤ r.val ∧ r.val < b.val then JP r * (P r.castSucc - F i r.castSucc) else 0) ≤
        (if a.val ≤ r.val ∧ r.val < b.val then 12 * η * JP r else 0) +
          (if a.val < r.val ∧ r.val < b.val then
            JP r * min (c r.castSucc - c a) (c b - c r.castSucc) else 0) *
            ∑ s : Fin N, (if a.val < s.val ∧ s.val < b.val then J i s else 0) := by
    intro r
    by_cases hA : a.val ≤ r.val ∧ r.val < b.val
    · by_cases hI : a.val < r.val ∧ r.val < b.val
      · have hrt : a ≤ r.castSucc := Fin.le_iff_val_le_val.mpr hA.1
        have hrb : r.castSucc ≤ b := Fin.le_iff_val_le_val.mpr hA.2.le
        have hPc := hPcv a b r.castSucc hab hrt hrb
        have hch := chordG_sub_le hmono hab_c hrt hrb hBa_i hBb_i
        have hfd := hFdfmin i a b r.castSucc hab hrt hrb
        have hdiff : P r.castSucc - F i r.castSucc ≤ 12 * η +
            min (c r.castSucc - c a) (c b - c r.castSucc) *
              ∑ s : Fin N, (if a.val < s.val ∧ s.val < b.val then J i s else 0) := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left hdiff (hJPnn r)
        have e : JP r * (12 * η +
            min (c r.castSucc - c a) (c b - c r.castSucc) *
              ∑ s : Fin N, (if a.val < s.val ∧ s.val < b.val then J i s else 0)) =
            12 * η * JP r + JP r * min (c r.castSucc - c a) (c b - c r.castSucc) *
              ∑ s : Fin N, (if a.val < s.val ∧ s.val < b.val then J i s else 0) := by
          ring
        simp only [hA, hI, and_self, ↓reduceIte]
        linarith
      · have hI' : ¬ a.val < r.val := fun h => hI ⟨h, hA.2⟩
        have hra : r.castSucc = a := Fin.ext (show r.val = a.val by omega)
        simp only [hA, hI', and_self, false_and, ↓reduceIte, zero_mul, add_zero]
        rw [hra]
        calc JP r * (P a - F i a) ≤ JP r * (12 * η) :=
              mul_le_mul_of_nonneg_left hBa_i (hJPnn r)
          _ = 12 * η * JP r := by ring
    · have hI : ¬ (a.val < r.val ∧ r.val < b.val) := fun h => hA ⟨h.1.le, h.2⟩
      simp only [hA, hI, ↓reduceIte, zero_mul, add_zero, le_refl]
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ (Finset.univ : Finset (Fin N))) => hpt r
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have e1 : ∑ r : Fin N, (if a.val ≤ r.val ∧ r.val < b.val then 12 * η * JP r else 0) =
      12 * η * ∑ r : Fin N, (if a.val ≤ r.val ∧ r.val < b.val then JP r else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
  have hS_le : ∑ s : Fin N, (if a.val < s.val ∧ s.val < b.val then J i s else 0) ≤
      ∑ s : Fin N, (if a.val ≤ s.val ∧ s.val < b.val then J i s else 0) := by
    refine Finset.sum_le_sum fun s _ => ?_
    split_ifs <;> first | exact hJnn i s | exact le_rfl | (exfalso; omega)
  have hTS : (∑ r : Fin N, (if a.val < r.val ∧ r.val < b.val then
        JP r * min (c r.castSucc - c a) (c b - c r.castSucc) else 0)) *
      (∑ s : Fin N, (if a.val < s.val ∧ s.val < b.val then J i s else 0)) ≤
      42 * η * ∑ s : Fin N, (if a.val ≤ s.val ∧ s.val < b.val then J i s else 0) := by
    calc _ ≤ 42 * η * ∑ s : Fin N, (if a.val < s.val ∧ s.val < b.val then J i s else 0) :=
          mul_le_mul_of_nonneg_right hT hSi_nn
      _ ≤ _ := mul_le_mul_of_nonneg_left hS_le (by linarith)
  linarith [hsum, e1, hTS]

/-- Sum the gap estimates over successive anchor intervals. -/
lemma anchor_induction {N : ℕ} {F : Fin 4 → Fin (N + 1) → ℝ} {P : Fin (N + 1) → ℝ}
    {η : ℝ} {i : Fin 4} {J : Fin 4 → Fin N → ℝ} {JP : Fin N → ℝ}
    (hSIL : ∀ a b : Fin (N + 1), a < b → KnotAnchor F η i a → KnotAnchor F η i b →
      (∀ s : Fin (N + 1), a < s → s < b → ¬ KnotAnchor F η i s) →
      ∑ r : Fin N, (if a.val ≤ r.val ∧ r.val < b.val then
          JP r * (P r.castSucc - F i r.castSucc) else 0) ≤
        12 * η * ∑ r : Fin N, (if a.val ≤ r.val ∧ r.val < b.val then JP r else 0) +
          42 * η * ∑ r : Fin N, (if a.val ≤ r.val ∧ r.val < b.val then J i r else 0)) :
    ∀ n : ℕ, ∀ b : Fin (N + 1), b.val = n → KnotAnchor F η i b →
      ∑ r : Fin N, (if r.val < b.val then JP r * (P r.castSucc - F i r.castSucc) else 0) ≤
        12 * η * ∑ r : Fin N, (if r.val < b.val then JP r else 0) +
          42 * η * ∑ r : Fin N, (if r.val < b.val then J i r else 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b hbn hb
    rcases Nat.eq_zero_or_pos b.val with h0 | hpos
    · have hz : ∀ r : Fin N, ¬ r.val < b.val := fun r => by omega
      simp [hz]
    · have hb0 : (0 : Fin (N + 1)) < b := Fin.lt_def.mpr (by simpa using hpos)
      obtain ⟨a, hab, ha_anc, ha_btw⟩ :=
        exists_prev_anchor (KnotAnchor F η i) (Or.inl (by simp)) b hb0
      have hlt : a.val < b.val := Fin.lt_def.mp hab
      have hA := ih a.val (by omega) a rfl ha_anc
      have hS := hSIL a b hab ha_anc hb ha_btw
      have e1 := sum_split_lt (fun r => JP r * (P r.castSucc - F i r.castSucc)) hlt.le
      have e2 := sum_split_lt JP hlt.le
      have e3 := sum_split_lt (fun r => J i r) hlt.le
      rw [e1, e2, e3, mul_add, mul_add]
      linarith

end Percolation
