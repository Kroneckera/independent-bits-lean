/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.MidpointQuantization.ArcBound

/-!
# A partition into monotonicity arcs

Insert the CDF values into the support grid and group consecutive intervals of equal sign.
Each group gives an oriented arc and the integral is additive over the resulting partition.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped Topology

namespace Percolation

/-- No atom of `S` in `(x, y]` makes the discrete CDF constant on `[x, y]`. -/
private theorem discreteCDF_eq_of_no_atom (S : Finset ℝ) (w : ℝ → ℝ) {x y : ℝ} (hxy : x ≤ y)
    (h : ∀ a ∈ S, ¬(x < a ∧ a ≤ y)) : discreteCDF S w y = discreteCDF S w x := by
  unfold discreteCDF
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases hax : a ≤ x
  · have hay : a ≤ y := hax.trans hxy
    simp [hax, hay]
  · have hay : ¬a ≤ y := fun hay => h a ha ⟨not_le.mp hax, hay⟩
    simp [hax, hay]

/-- Speed of a falling arc `x ↦ (A + x) - F (A + x)`, `A = t a`, in index form. -/
private theorem isArcSpeed_of_fall_knots (F : ℝ → ℝ) (hF : Monotone F) (t : ℕ → ℝ) (a b : ℕ)
    (hab : a < b) (ht : ∀ i j, a ≤ i → i < j → j ≤ b → t i < t j)
    (hconst : ∀ k, a ≤ k → k < b → ∀ x, t k ≤ x → x < t (k + 1) → F x = F (t k))
    (hfall : ∀ k, a ≤ k → k < b → F (t k) ≤ t k) (hstart : F (t a) = t a) :
    IsArcSpeed (t b - t a) (fun x => (t a + x) - F (t a + x)) := by
  have htle : ∀ i j, a ≤ i → i ≤ j → j ≤ b → t i ≤ t j := by
    intro i j hi hij hjb
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (ht i j hi h hjb).le
  refine ⟨by linarith [ht a b le_rfl hab le_rfl], b - a,
    fun i => t (a + (i : ℕ)) - t a, fun j => t (a + (j : ℕ)) - F (t (a + (j : ℕ))),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp only [Fin.val_last, Nat.add_sub_of_le hab.le]
  · intro i j hij
    have hij' : (i : ℕ) < j := hij
    have hjb : (j : ℕ) ≤ b - a := Nat.le_of_lt_succ j.isLt
    have h := ht (a + i) (a + j) (by omega) (by omega) (by omega)
    simp only
    linarith
  · intro j
    have hj : (j : ℕ) < b - a := j.isLt
    have h := hfall (a + (j : ℕ)) (by omega) (by omega)
    simp only
    linarith
  · intro j x hx
    have hj : (j : ℕ) < b - a := j.isLt
    obtain ⟨hx1, hx2⟩ := hx
    simp only [Fin.val_castSucc, Fin.val_succ] at hx1 hx2 ⊢
    have e : a + ((j : ℕ) + 1) = a + (j : ℕ) + 1 := by omega
    rw [e] at hx2
    have hc := hconst (a + (j : ℕ)) (by omega) (by omega) (t a + x) (by linarith) (by linarith)
    rw [hc]
    ring
  · intro h0
    simp [hstart]
  · intro j hj
    have hjm : (j : ℕ) < b - a := j.isLt
    have hmono := hF (htle (a + (j : ℕ)) (a + ((j : ℕ) + 1)) (by omega) (by omega) (by omega))
    simp only [Fin.val_castSucc, Fin.val_succ]
    linarith

/-- Speed of a rising arc `x ↦ F (B - x) - (B - x)`, `B = t b`, in index form. -/
private theorem isArcSpeed_of_rise_knots (F : ℝ → ℝ) (hF : Monotone F) (t : ℕ → ℝ) (a b : ℕ)
    (hab : a < b) (ht : ∀ i j, a ≤ i → i < j → j ≤ b → t i < t j)
    (hconst : ∀ k, a ≤ k → k < b → ∀ x, t k ≤ x → x < t (k + 1) → F x = F (t k))
    (hrise : ∀ k, a ≤ k → k < b → t (k + 1) ≤ F (t k)) (hend : F (t (b - 1)) = t b) :
    IsArcSpeed (t b - t a) (fun x => F (t b - x) - (t b - x)) := by
  have htle : ∀ i j, a ≤ i → i ≤ j → j ≤ b → t i ≤ t j := by
    intro i j hi hij hjb
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (ht i j hi h hjb).le
  refine ⟨by linarith [ht a b le_rfl hab le_rfl], b - a,
    fun i => t b - t (b - (i : ℕ)), fun j => F (t (b - 1 - (j : ℕ))) - t (b - (j : ℕ)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp only [Fin.val_last, Nat.sub_sub_self hab.le]
  · intro i j hij
    have hij' : (i : ℕ) < j := hij
    have hjb : (j : ℕ) ≤ b - a := Nat.le_of_lt_succ j.isLt
    have hib : (i : ℕ) ≤ b - a := Nat.le_of_lt_succ i.isLt
    have h := ht (b - (j : ℕ)) (b - (i : ℕ)) (by omega) (by omega) (by omega)
    simp only
    linarith
  · intro j
    have hj : (j : ℕ) < b - a := j.isLt
    have h := hrise (b - 1 - (j : ℕ)) (by omega) (by omega)
    have e : b - 1 - (j : ℕ) + 1 = b - (j : ℕ) := by omega
    rw [e] at h
    simp only
    linarith
  · intro j x hx
    have hj : (j : ℕ) < b - a := j.isLt
    obtain ⟨hx1, hx2⟩ := hx
    simp only [Fin.val_castSucc, Fin.val_succ] at hx1 hx2 ⊢
    have e1 : b - ((j : ℕ) + 1) = b - 1 - (j : ℕ) := by omega
    have e2 : b - (j : ℕ) = b - 1 - (j : ℕ) + 1 := by omega
    rw [e1] at hx2
    rw [e2] at hx1
    have hc := hconst (b - 1 - (j : ℕ)) (by omega) (by omega) (t b - x)
      (by linarith) (by linarith)
    rw [hc]
    ring
  · intro h0
    simp [hend]
  · intro j hj
    have hjm : (j : ℕ) < b - a := j.isLt
    have hmono := hF (htle (b - 1 - ((j : ℕ) + 1)) (b - 1 - (j : ℕ)) (by omega) (by omega)
      (by omega))
    simp only [Fin.val_castSucc, Fin.val_succ]
    linarith

/-- An arc with falling speed gives an energy arc datum. -/
private theorem exists_arc_data_fall (F : ℝ → ℝ) (hF : Monotone F) (s a b : ℝ)
    (hab : a < b) (hw : IsArcSpeed (b - a) (fun x => (a + x) - F (a + x))) :
    ∃ e : EnergyArcData F s, e.a = a ∧ e.b = b ∧ e.falling = true := by
  classical
  have hintV : ∀ c d : ℝ, IntervalIntegrable (energyV F) volume c d := fun c d => by
    unfold energyV
    exact hF.intervalIntegrable.sub (continuous_id.intervalIntegrable c d)
  have hU : ∀ t1 t2 : ℝ, energyU F s t2 - energyU F s t1 = ∫ y in t1..t2, energyV F y := by
    intro t1 t2
    have h := intervalIntegral.integral_interval_sub_left (hintV 0 t2) (hintV 0 t1)
    unfold energyU
    linarith
  have hwv : ∀ x : ℝ, (a + x) - F (a + x) = -energyV F (a + x) := fun x => by
    unfold energyV
    ring
  have hwint : ∫ x in (0 : ℝ)..(b - a), ((a + x) - F (a + x)) = -∫ y in a..b, energyV F y := by
    simp only [hwv]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_add_left (energyV F) a,
      add_zero, show a + (b - a) = b by ring]
  have hwx : ∀ x : ℝ, ∫ y in (0 : ℝ)..x, ((a + y) - F (a + y)) =
      energyU F s a - energyU F s (a + x) := by
    intro x
    simp only [hwv]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_add_left (energyV F) a,
      add_zero]
    linarith [hU a (a + x)]
  have hS := single_arc_energy_bound (H := energyU F s a) (h := s / 2) hw
  dsimp only at hS
  obtain ⟨hd0, hdl, hd2, hl1s, hen⟩ := hS
  generalize √(2 * ∫ y in (0 : ℝ)..(b - a), ((a + y) - F (a + y))) = d
    at hd0 hdl hd2 hl1s hen
  have hlow : energyU F s b = energyU F s a - d ^ 2 / 2 := by
    rw [hd2, hwint]
    linarith [hU a b]
  have hl1 : ∫ t in a..b, |energyV F t - -(t - a)| = ((b - a) ^ 2 - d ^ 2) / 2 := by
    rw [← hl1s]
    have h := intervalIntegral.integral_comp_add_left
      (fun t => |energyV F t - -(t - a)|) a (a := 0) (b := b - a)
    beta_reduce at h
    rw [add_zero, show a + (b - a) = b by ring] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [energyV]
    congr 1
    ring
  have key2 : ∫ x in (0 : ℝ)..(b - a),
      ((energyU F s a - ∫ y in (0 : ℝ)..x, ((a + y) - F (a + y))) ^ 2
        - 2 * (s / 2) ^ 2 / 15 * ((a + x) - F (a + x)) ^ 2 + (s / 2) ^ 4 / 45) =
      ∫ t in a..b, (energyU F s t ^ 2 - 2 * (s / 2) ^ 2 / 15 * energyV F t ^ 2 +
        (s / 2) ^ 4 / 45) := by
    have h := intervalIntegral.integral_comp_add_left
      (fun t => energyU F s t ^ 2 - 2 * (s / 2) ^ 2 / 15 * energyV F t ^ 2 + (s / 2) ^ 4 / 45)
      a (a := 0) (b := b - a)
    beta_reduce at h
    rw [add_zero, show a + (b - a) = b by ring] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [hwx x, hwv x]
    ring
  refine ⟨⟨⟨a, b, true, d⟩, ⟨hab, hd0, hdl, ?_, ?_, ?_⟩⟩, rfl, rfl, rfl⟩
  · exact hlow
  · exact hl1
  · exact hen.trans_eq key2

/-- An arc with rising speed gives an energy arc datum. -/
private theorem exists_arc_data_rise (F : ℝ → ℝ) (hF : Monotone F) (s a b : ℝ)
    (hab : a < b) (hw : IsArcSpeed (b - a) (fun x => F (b - x) - (b - x))) :
    ∃ e : EnergyArcData F s, e.a = a ∧ e.b = b ∧ e.falling = false := by
  classical
  have hintV : ∀ c d : ℝ, IntervalIntegrable (energyV F) volume c d := fun c d => by
    unfold energyV
    exact hF.intervalIntegrable.sub (continuous_id.intervalIntegrable c d)
  have hU : ∀ t1 t2 : ℝ, energyU F s t2 - energyU F s t1 = ∫ y in t1..t2, energyV F y := by
    intro t1 t2
    have h := intervalIntegral.integral_interval_sub_left (hintV 0 t2) (hintV 0 t1)
    unfold energyU
    linarith
  have hwv : ∀ x : ℝ, F (b - x) - (b - x) = energyV F (b - x) := fun x => rfl
  have hwint : ∫ x in (0 : ℝ)..(b - a), (F (b - x) - (b - x)) = ∫ y in a..b, energyV F y := by
    simp only [hwv]
    rw [intervalIntegral.integral_comp_sub_left (energyV F) b, sub_zero,
      show b - (b - a) = a by ring]
  have hwx : ∀ x : ℝ, ∫ y in (0 : ℝ)..x, (F (b - y) - (b - y)) =
      energyU F s b - energyU F s (b - x) := by
    intro x
    simp only [hwv]
    rw [intervalIntegral.integral_comp_sub_left (energyV F) b, sub_zero]
    linarith [hU (b - x) b]
  have hS := single_arc_energy_bound (H := energyU F s b) (h := s / 2) hw
  dsimp only at hS
  obtain ⟨hd0, hdl, hd2, hl1s, hen⟩ := hS
  generalize √(2 * ∫ y in (0 : ℝ)..(b - a), (F (b - y) - (b - y))) = d
    at hd0 hdl hd2 hl1s hen
  have hlow : energyU F s a = energyU F s b - d ^ 2 / 2 := by
    rw [hd2, hwint]
    linarith [hU a b]
  have hl1 : ∫ t in a..b, |energyV F t - (b - t)| = ((b - a) ^ 2 - d ^ 2) / 2 := by
    rw [← hl1s]
    have h := intervalIntegral.integral_comp_sub_left
      (fun t => |energyV F t - (b - t)|) b (a := 0) (b := b - a)
    beta_reduce at h
    rw [show b - (b - a) = a by ring, sub_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [energyV]
    rw [← abs_neg]
    congr 1
    ring
  have key2 : ∫ x in (0 : ℝ)..(b - a),
      ((energyU F s b - ∫ y in (0 : ℝ)..x, (F (b - y) - (b - y))) ^ 2
        - 2 * (s / 2) ^ 2 / 15 * (F (b - x) - (b - x)) ^ 2 + (s / 2) ^ 4 / 45) =
      ∫ t in a..b, (energyU F s t ^ 2 - 2 * (s / 2) ^ 2 / 15 * energyV F t ^ 2 +
        (s / 2) ^ 4 / 45) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun t => energyU F s t ^ 2 - 2 * (s / 2) ^ 2 / 15 * energyV F t ^ 2 + (s / 2) ^ 4 / 45)
      b (a := 0) (b := b - a)
    beta_reduce at h
    rw [show b - (b - a) = a by ring, sub_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [hwx x, hwv x]
    ring
  refine ⟨⟨⟨a, b, false, d⟩, ⟨hab, hd0, hdl, ?_, ?_, ?_⟩⟩, rfl, rfl, rfl⟩
  · exact hlow
  · exact hl1
  · exact hen.trans_eq key2

/-- Telescoping the midpoint-energy integral along a partition `0 = q 0, …, q K = 1`. -/
private theorem midpointEnergy_eq_sum_partition (F : ℝ → ℝ) (hF : Monotone F)
    (hF0 : ∀ x, 0 ≤ F x) (s : ℝ) {K : ℕ} (q : ℕ → ℝ) (hq0 : q 0 = 0) (hqK : q K = 1)
    (hqI : ∀ k ≤ K, q k ∈ Icc (0 : ℝ) 1) (arcs : Fin K → EnergyArcData F s)
    (harcs : ∀ i : Fin K, (arcs i).a = q i.val ∧ (arcs i).b = q (i.val + 1)) :
    midpointEnergy F s =
      ∑ i : Fin K, ∫ t in (arcs i).a..(arcs i).b,
        (energyU F s t ^ 2 - 2 * (s / 2) ^ 2 / 15 * energyV F t ^ 2 + (s / 2) ^ 4 / 45) := by
  have hintV : ∀ c d : ℝ, IntervalIntegrable (energyV F) volume c d := fun c d => by
    unfold energyV
    exact hF.intervalIntegrable.sub (continuous_id.intervalIntegrable c d)
  have hUc : Continuous (energyU F s) := by
    have hc := intervalIntegral.continuous_primitive (fun c d => hintV c d) 0
    have e : energyU F s = fun t => (s / 2) ^ 2 / 6 + ∫ y in (0 : ℝ)..t, energyV F y := rfl
    rw [e]
    exact continuous_const.add hc
  have hFsq : Monotone (fun x => F x ^ 2) := fun x y hxy =>
    pow_le_pow_left₀ (hF0 x) (hF hxy) 2
  have hv2 : IntervalIntegrable (fun x => energyV F x ^ 2) volume 0 1 := by
    have h1 : IntervalIntegrable (fun x => F x ^ 2 - 2 * (F x * x) + x ^ 2) volume 0 1 :=
      (hFsq.intervalIntegrable.sub
        ((hF.intervalIntegrable.mul_continuousOn continuous_id'.continuousOn).const_mul 2)).add
        ((continuous_id'.pow 2).intervalIntegrable 0 1)
    refine h1.congr ?_
    intro x _
    change F x ^ 2 - 2 * (F x * x) + x ^ 2 = energyV F x ^ 2
    unfold energyV
    ring
  have hΦint : IntervalIntegrable
      (fun t => energyU F s t ^ 2 - 2 * (s / 2) ^ 2 / 15 * energyV F t ^ 2 + (s / 2) ^ 4 / 45)
      volume 0 1 :=
    (((hUc.pow 2).intervalIntegrable 0 1).sub (hv2.const_mul (2 * (s / 2) ^ 2 / 15))).add
      intervalIntegrable_const
  have hsub : ∀ k, k < K → IntervalIntegrable
      (fun t => energyU F s t ^ 2 - 2 * (s / 2) ^ 2 / 15 * energyV F t ^ 2 + (s / 2) ^ 4 / 45)
      volume (q k) (q (k + 1)) := fun k hk =>
    hΦint.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (hqI k hk.le).1 (hqI k hk.le).2)
      (Set.mem_uIcc_of_le (hqI (k + 1) (by omega)).1 (hqI (k + 1) (by omega)).2))
  have hsa := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun t => energyU F s t ^ 2 - 2 * (s / 2) ^ 2 / 15 * energyV F t ^ 2 +
      (s / 2) ^ 4 / 45)
    (a := q) (n := K) hsub
  beta_reduce at hsa
  have hA : ∑ i : Fin K, ∫ x in (arcs i).a..(arcs i).b,
      (energyU F s x ^ 2 - 2 * (s / 2) ^ 2 / 15 * energyV F x ^ 2 + (s / 2) ^ 4 / 45) =
      ∑ i : Fin K, ∫ x in q i.val..q (i.val + 1),
        (energyU F s x ^ 2 - 2 * (s / 2) ^ 2 / 15 * energyV F x ^ 2 + (s / 2) ^ 4 / 45) :=
    Finset.sum_congr rfl fun i _ => by rw [(harcs i).1, (harcs i).2]
  have hfin : ∑ i : Fin K, ∫ x in q i.val..q (i.val + 1),
      (energyU F s x ^ 2 - 2 * (s / 2) ^ 2 / 15 * energyV F x ^ 2 + (s / 2) ^ 4 / 45) =
      ∑ k ∈ Finset.range K, ∫ x in q k..q (k + 1),
        (energyU F s x ^ 2 - 2 * (s / 2) ^ 2 / 15 * energyV F x ^ 2 + (s / 2) ^ 4 / 45) :=
    Fin.sum_univ_eq_sum_range (fun k => ∫ x in q k..q (k + 1),
      (energyU F s x ^ 2 - 2 * (s / 2) ^ 2 / 15 * energyV F x ^ 2 + (s / 2) ^ 4 / 45)) K
  rw [hA, hfin, hsa]
  change (∫ x in (0 : ℝ)..1, (energyU F s x ^ 2 - 2 * (s / 2) ^ 2 / 15 * energyV F x ^ 2 +
    (s / 2) ^ 4 / 45)) = ∫ x in q 0..q K,
      (energyU F s x ^ 2 - 2 * (s / 2) ^ 2 / 15 * energyV F x ^ 2 + (s / 2) ^ 4 / 45)
  rw [hq0, hqK]

/-- Enumerating a finite set `T ⊆ [0, 1]` containing `0` and `1` in strictly increasing order. -/
private theorem exists_sorted_knots (T : Finset ℝ) (h0T : (0 : ℝ) ∈ T) (h1T : (1 : ℝ) ∈ T)
    (hTb : ∀ x ∈ T, 0 ≤ x ∧ x ≤ 1) :
    ∃ (M : ℕ) (t : ℕ → ℝ), 1 ≤ M ∧ t 0 = 0 ∧ t M = 1 ∧
      (∀ i j, i ≤ M → j ≤ M → (t i < t j ↔ i < j)) ∧
      (∀ j ≤ M, t j ∈ T) ∧ (∀ x ∈ T, ∃ j ≤ M, t j = x) := by
  have hT2 : 1 < T.card := Finset.one_lt_card.mpr ⟨0, h0T, 1, h1T, zero_ne_one⟩
  obtain ⟨M, hM⟩ : ∃ M, T.card = M + 1 := ⟨T.card - 1, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ j (hj : j ≤ M), t j = T.orderEmbOfFin hM ⟨j, by omega⟩ :=
    ⟨fun j => T.orderEmbOfFin hM ⟨min j M, by omega⟩, fun j hj => by simp [min_eq_left hj]⟩
  have ht_lt : ∀ i j, i ≤ M → j ≤ M → (t i < t j ↔ i < j) := by
    intro i j hi hj
    rw [ht i hi, ht j hj, OrderEmbedding.lt_iff_lt, Fin.mk_lt_mk]
  have ht_le : ∀ i j, i ≤ M → j ≤ M → (t i ≤ t j ↔ i ≤ j) := by
    intro i j hi hj
    rw [ht i hi, ht j hj, OrderEmbedding.le_iff_le, Fin.mk_le_mk]
  have ht_mem : ∀ j ≤ M, t j ∈ T := fun j hj => by
    rw [ht j hj]; exact T.orderEmbOfFin_mem hM _
  have ht_cover : ∀ x ∈ T, ∃ j ≤ M, t j = x := by
    intro x hx
    have hx' : x ∈ Set.range (T.orderEmbOfFin hM) := by rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, hi⟩ := hx'
    refine ⟨i.val, by have := i.isLt; omega, ?_⟩
    rw [ht i.val (by have := i.isLt; omega), Fin.eta]
    exact hi
  have ht0 : t 0 = 0 := by
    obtain ⟨j, hj, hjv⟩ := ht_cover 0 h0T
    have h2 : t 0 ≤ t j := (ht_le 0 j (Nat.zero_le _) hj).mpr (Nat.zero_le _)
    rw [hjv] at h2
    exact le_antisymm h2 (hTb _ (ht_mem 0 (Nat.zero_le _))).1
  have htM : t M = 1 := by
    obtain ⟨j, hj, hjv⟩ := ht_cover 1 h1T
    have h2 : t j ≤ t M := (ht_le j M hj le_rfl).mpr hj
    rw [hjv] at h2
    exact le_antisymm (hTb _ (ht_mem M le_rfl)).2 h2
  exact ⟨M, t, by omega, ht0, htM, ht_lt, ht_mem, ht_cover⟩

/-- Splitting `{0, …, M}` at the sign changes of a predicate `fal : ℕ → Prop`. -/
private theorem exists_sign_breakpoints (M : ℕ) (hM1 : 1 ≤ M) (fal : ℕ → Prop) :
    ∃ (K : ℕ) (P : ℕ → ℕ), 1 ≤ K ∧ P 0 = 0 ∧ P K = M ∧
      (∀ j ≤ K, P j ≤ M) ∧
      (∀ i j, i ≤ K → j ≤ K → (P i < P j ↔ i < j)) ∧
      (∀ j < K, ∀ c, P j ≤ c → c < P (j + 1) → (fal c ↔ fal (P j))) ∧
      (∀ j < K, 0 < P j → ¬(fal (P j - 1) ↔ fal (P j))) := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : Finset ℕ, ∀ j, j ∈ B ↔ j ≤ M ∧
      (j = 0 ∨ j = M ∨ ¬(fal (j - 1) ↔ fal j)) :=
    ⟨(Finset.range (M + 1)).filter (fun j => j = 0 ∨ j = M ∨ ¬(fal (j - 1) ↔ fal j)),
      fun j => by simp [Finset.mem_filter, Finset.mem_range]⟩
  have h0B : 0 ∈ B := (hB 0).mpr ⟨Nat.zero_le _, Or.inl rfl⟩
  have hMB : M ∈ B := (hB M).mpr ⟨le_rfl, Or.inr (Or.inl rfl)⟩
  have hB2 : 1 < B.card := Finset.one_lt_card.mpr ⟨0, h0B, M, hMB, by omega⟩
  obtain ⟨K, hK⟩ : ∃ K, B.card = K + 1 := ⟨B.card - 1, by omega⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ, ∀ j (hj : j ≤ K), P j = B.orderEmbOfFin hK ⟨j, by omega⟩ :=
    ⟨fun j => B.orderEmbOfFin hK ⟨min j K, by omega⟩, fun j hj => by simp [min_eq_left hj]⟩
  have hPlt : ∀ i j, i ≤ K → j ≤ K → (P i < P j ↔ i < j) := by
    intro i j hi hj
    rw [hP i hi, hP j hj, OrderEmbedding.lt_iff_lt, Fin.mk_lt_mk]
  have hPle : ∀ i j, i ≤ K → j ≤ K → (P i ≤ P j ↔ i ≤ j) := by
    intro i j hi hj
    rw [hP i hi, hP j hj, OrderEmbedding.le_iff_le, Fin.mk_le_mk]
  have hPmem : ∀ j ≤ K, P j ∈ B := fun j hj => by rw [hP j hj]; exact B.orderEmbOfFin_mem hK _
  have hBcov : ∀ c ∈ B, ∃ j ≤ K, P j = c := by
    intro c hc
    have hc' : c ∈ Set.range (B.orderEmbOfFin hK) := by rw [Finset.range_orderEmbOfFin]; exact hc
    obtain ⟨i, hi⟩ := hc'
    refine ⟨i.val, by have := i.isLt; omega, ?_⟩
    rw [hP i.val (by have := i.isLt; omega), Fin.eta]
    exact hi
  have hPM : ∀ j ≤ K, P j ≤ M := fun j hj => ((hB _).mp (hPmem j hj)).1
  have hP0 : P 0 = 0 := by
    obtain ⟨j, hj, hjv⟩ := hBcov 0 h0B
    have h2 : P 0 ≤ P j := (hPle 0 j (Nat.zero_le _) hj).mpr (Nat.zero_le _)
    rw [hjv] at h2
    exact Nat.le_zero.mp h2
  have hPK : P K = M := by
    obtain ⟨j, hj, hjv⟩ := hBcov M hMB
    have h2 : P j ≤ P K := (hPle j K hj le_rfl).mpr hj
    rw [hjv] at h2
    exact le_antisymm (hPM K le_rfl) h2
  have hPgap : ∀ j < K, ∀ c ∈ B, ¬(P j < c ∧ c < P (j + 1)) := by
    intro j hj c hc hcon
    obtain ⟨k, hk, hkc⟩ := hBcov c hc
    rw [← hkc] at hcon
    have h1 := (hPlt j k (by omega) hk).mp hcon.1
    have h2 := (hPlt k (j + 1) hk (by omega)).mp hcon.2
    omega
  have hrun : ∀ j < K, ∀ c, P j ≤ c → c < P (j + 1) → (fal c ↔ fal (P j)) := by
    intro j hj c hc1
    induction c, hc1 using Nat.le_induction with
    | base => intro _; exact Iff.rfl
    | succ c hc ih =>
      intro hc2
      have hcM : c + 1 ≤ M := le_trans hc2.le (hPM (j + 1) (by omega))
      have hnot : ¬(c + 1 = 0 ∨ c + 1 = M ∨ ¬(fal c ↔ fal (c + 1))) := fun hor =>
        hPgap j hj (c + 1) ((hB _).mpr ⟨hcM, hor⟩) ⟨by omega, hc2⟩
      have hiff : fal c ↔ fal (c + 1) := by by_contra hn; exact hnot (Or.inr (Or.inr hn))
      exact hiff.symm.trans (ih (by omega))
  refine ⟨K, P, by omega, hP0, hPK, hPM, hPlt, hrun, fun j hj hpos => ?_⟩
  have hlt : P j < P (j + 1) := (hPlt j (j + 1) (by omega) (by omega)).mpr (by omega)
  have hPjM : P j < M := lt_of_lt_of_le hlt (hPM (j + 1) (by omega))
  rcases ((hB _).mp (hPmem j (by omega))).2 with h0 | hMe | hn
  · omega
  · omega
  · exact hn

/-- **Core of the arc decomposition.** For a monotone `F` whose jumps lie in a finite knot set `T`
(containing `0` and `1`, with values in `T` on `[0, ∞)`), `[0, 1]` splits into maximal sign-runs
of `F(t) - t`, each giving an energy arc. -/
private theorem exists_energy_arcs_core (F : ℝ → ℝ) (hF : Monotone F) (hF0 : ∀ x, 0 ≤ F x)
    (hF1 : ∀ x, F x ≤ 1) (T : Finset ℝ) (h0T : (0 : ℝ) ∈ T) (h1T : (1 : ℝ) ∈ T)
    (hTb : ∀ x ∈ T, 0 ≤ x ∧ x ≤ 1) (hFT : ∀ x, 0 ≤ x → F x ∈ T)
    (hFc : ∀ x y, x ≤ y → (∀ u ∈ T, ¬(x < u ∧ u ≤ y)) → F y = F x)
    (s : ℝ) :
    ∃ (K : ℕ) (hK : 0 < K) (arcs : Fin K → EnergyArcData F s),
      (arcs ⟨0, hK⟩).a = 0 ∧
      (arcs ⟨K - 1, Nat.sub_lt hK one_pos⟩).b = 1 ∧
      (∀ i : Fin K, ∀ hi : i.val + 1 < K, (arcs i).b = (arcs ⟨i.val + 1, hi⟩).a) ∧
      midpointEnergy F s =
        ∑ i : Fin K, ∫ t in (arcs i).a..(arcs i).b,
          (energyU F s t ^ 2 - 2 * (s / 2) ^ 2 / 15 * energyV F t ^ 2 + (s / 2) ^ 4 / 45) := by
  classical
  obtain ⟨M, t, hM1, ht0, htM, ht_lt, ht_mem, ht_cover⟩ := exists_sorted_knots T h0T h1T hTb
  have ht_mono : ∀ i j, i ≤ j → j ≤ M → t i ≤ t j := fun i j hij hj => by
    rcases eq_or_lt_of_le hij with rfl | h
    · exact le_rfl
    · exact ((ht_lt i j (hij.trans hj) hj).mpr h).le
  have ht_strict : ∀ i j, i < j → j ≤ M → t i < t j :=
    fun i j hij hj => (ht_lt i j (by omega) hj).mpr hij
  have hdich : ∀ j < M, F (t j) ≤ t j ∨ t (j + 1) ≤ F (t j) := by
    intro j hj
    by_contra hcon
    simp only [not_or, not_le] at hcon
    obtain ⟨k, hkM, hk⟩ := ht_cover _ (hFT (t j) (hTb _ (ht_mem j hj.le)).1)
    have h1' := (ht_lt j k hj.le hkM).mp (by rw [hk]; exact hcon.1)
    have h2' := (ht_lt k (j + 1) hkM (by omega)).mp (by rw [hk]; exact hcon.2)
    omega
  have hconst : ∀ k < M, ∀ x, t k ≤ x → x < t (k + 1) → F x = F (t k) := by
    intro k hk x hx1 hx2
    refine hFc (t k) x hx1 ?_
    rintro u hu ⟨h1, h2⟩
    obtain ⟨j, hjM, hj⟩ := ht_cover u hu
    rw [← hj] at h1 h2
    have h1' := (ht_lt k j (by omega) hjM).mp h1
    have h3 := (ht_lt j (k + 1) hjM (by omega)).mp (lt_of_le_of_lt h2 hx2)
    omega
  obtain ⟨K, P, hK1, hP0, hPK, hPM, hPlt, hrun, hchg⟩ :=
    exists_sign_breakpoints M hM1 (fun j => F (t j) ≤ t j)
  have hstartF : ∀ j < K, F (t (P j)) ≤ t (P j) → F (t (P j)) = t (P j) := by
    intro j hj hfj
    rcases Nat.eq_zero_or_pos (P j) with h0 | hpos
    · exact le_antisymm hfj (by rw [h0, ht0]; exact hF0 _)
    · have hlt : P j < P (j + 1) := (hPlt j (j + 1) (by omega) (by omega)).mpr (by omega)
      have hPjM : P j < M := lt_of_lt_of_le hlt (hPM (j + 1) (by omega))
      have hnfal : ¬(F (t (P j - 1)) ≤ t (P j - 1)) := fun h =>
        hchg j hj hpos ⟨fun _ => hfj, fun _ => h⟩
      have hd' : t (P j) ≤ F (t (P j - 1)) := by
        rcases hdich (P j - 1) (by omega) with h | h
        · exact absurd h hnfal
        · rwa [show P j - 1 + 1 = P j by omega] at h
      have hmono := hF (ht_mono (P j - 1) (P j) (by omega) (hPM j (by omega)))
      exact le_antisymm hfj (le_trans hd' hmono)
  have hendR : ∀ j < K, ¬(F (t (P j)) ≤ t (P j)) → F (t (P (j + 1) - 1)) = t (P (j + 1)) := by
    intro j hj hnf
    have hlt : P j < P (j + 1) := (hPlt j (j + 1) (by omega) (by omega)).mpr (by omega)
    have hbM : P (j + 1) ≤ M := hPM (j + 1) (by omega)
    have hcnf : ¬(F (t (P (j + 1) - 1)) ≤ t (P (j + 1) - 1)) := fun h =>
      hnf ((hrun j hj (P (j + 1) - 1) (by omega) (by omega)).mp h)
    have hd' : t (P (j + 1)) ≤ F (t (P (j + 1) - 1)) := by
      rcases hdich (P (j + 1) - 1) (by omega) with h | h
      · exact absurd h hcnf
      · rwa [show P (j + 1) - 1 + 1 = P (j + 1) by omega] at h
    have hle : F (t (P (j + 1) - 1)) ≤ t (P (j + 1)) := by
      rcases Nat.lt_or_ge (j + 1) K with hltK | hgeK
      · have hfb : F (t (P (j + 1))) ≤ t (P (j + 1)) := by
          by_contra hnb
          exact hchg (j + 1) hltK (by omega) ⟨fun h => absurd h hcnf, fun h => absurd h hnb⟩
        exact le_trans (hF (ht_mono (P (j + 1) - 1) (P (j + 1)) (by omega) hbM)) hfb
      · have hjK : j + 1 = K := by omega
        rw [hjK, hPK, htM]
        exact hF1 _
    exact le_antisymm hle hd'
  have hall : ∀ i : Fin K, ∃ e : EnergyArcData F s,
      e.a = t (P i.val) ∧ e.b = t (P (i.val + 1)) := by
    intro i
    have hlt : P i.val < P (i.val + 1) :=
      (hPlt i.val (i.val + 1) (by omega) (by omega)).mpr (by omega)
    have hbM : P (i.val + 1) ≤ M := hPM (i.val + 1) (by omega)
    have htab : t (P i.val) < t (P (i.val + 1)) := ht_strict _ _ hlt hbM
    have hsp : ∀ a k, P i.val ≤ a → a < k → k ≤ P (i.val + 1) → t a < t k :=
      fun a k _ h2 h3 => ht_strict a k h2 (by omega)
    have hcs : ∀ k, P i.val ≤ k → k < P (i.val + 1) →
        ∀ x, t k ≤ x → x < t (k + 1) → F x = F (t k) := fun k _ h2 => hconst k (by omega)
    by_cases hfj : F (t (P i.val)) ≤ t (P i.val)
    · have hw := isArcSpeed_of_fall_knots F hF t (P i.val) (P (i.val + 1)) hlt hsp hcs
        (fun k h1 h2 => (hrun i.val i.isLt k h1 h2).mpr hfj) (hstartF i.val i.isLt hfj)
      obtain ⟨e, he1, he2, -⟩ :=
        exists_arc_data_fall F hF s (t (P i.val)) (t (P (i.val + 1))) htab hw
      exact ⟨e, he1, he2⟩
    · have hrise : ∀ k, P i.val ≤ k → k < P (i.val + 1) → t (k + 1) ≤ F (t k) := fun k h1 h2 =>
        (hdich k (by omega)).resolve_left fun h => hfj ((hrun i.val i.isLt k h1 h2).mp h)
      have hw := isArcSpeed_of_rise_knots F hF t (P i.val) (P (i.val + 1)) hlt hsp hcs hrise
        (hendR i.val i.isLt hfj)
      obtain ⟨e, he1, he2, -⟩ :=
        exists_arc_data_rise F hF s (t (P i.val)) (t (P (i.val + 1))) htab hw
      exact ⟨e, he1, he2⟩
  choose arcs harcs using hall
  refine ⟨K, hK1, arcs, ?_, ?_, fun i hi => by rw [(harcs i).2, (harcs ⟨i.val + 1, hi⟩).1], ?_⟩
  · rw [(harcs ⟨0, hK1⟩).1]
    change t (P 0) = 0
    rw [hP0, ht0]
  · rw [(harcs ⟨K - 1, Nat.sub_lt hK1 one_pos⟩).2]
    change t (P (K - 1 + 1)) = 1
    rw [Nat.sub_add_cancel hK1, hPK, htM]
  · exact midpointEnergy_eq_sum_partition F hF hF0 s (fun k => t (P k)) (by rw [hP0, ht0])
      (by rw [hPK, htM]) (fun k hk => hTb _ (ht_mem _ (hPM k hk))) arcs harcs

/-- **Decomposition into maximal monotonicity arcs.** Any finitely supported probability law
`(S, w)` on `[0, 1]` and `s : ℝ` decompose `[0, 1]` into `K ≥ 1` consecutive arcs
`arcs : Fin K → EnergyArcData (discreteCDF S w) s` covering `[0, 1]` whose energy integrals sum
to `midpointEnergy (discreteCDF S w) s`. -/
theorem exists_energy_arcs (S : Finset ℝ) (w : ℝ → ℝ)
    (hS : ∀ a ∈ S, a ∈ Icc (0 : ℝ) 1) (hw : ∀ a ∈ S, 0 ≤ w a) (hsum : ∑ a ∈ S, w a = 1)
    (s : ℝ) :
    ∃ (K : ℕ) (hK : 0 < K) (arcs : Fin K → EnergyArcData (discreteCDF S w) s),
      (arcs ⟨0, hK⟩).a = 0 ∧
      (arcs ⟨K - 1, Nat.sub_lt hK one_pos⟩).b = 1 ∧
      (∀ i : Fin K, ∀ hi : i.val + 1 < K, (arcs i).b = (arcs ⟨i.val + 1, hi⟩).a) ∧
      midpointEnergy (discreteCDF S w) s =
        ∑ i : Fin K, ∫ t in (arcs i).a..(arcs i).b,
          (energyU (discreteCDF S w) s t ^ 2 - 2 * (s / 2) ^ 2 / 15 *
            energyV (discreteCDF S w) t ^ 2 + (s / 2) ^ 4 / 45) := by
  classical
  have hmono := discreteCDF_monotone_of_nonneg S w hw
  have hnn := discreteCDF_nonneg_of_nonneg S w hw
  have hle1 := discreteCDF_le_one_of_sum S w hw hsum
  set T : Finset ℝ := insert 0 (insert 1 (S ∪ (insert 0 S).image (discreteCDF S w)))
  have hST : ∀ a ∈ S, a ∈ T := fun a ha =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha))
  have hTb : ∀ x ∈ T, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl, zero_le_one⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨zero_le_one, le_rfl⟩
    rcases Finset.mem_union.mp hx with hxS | hxI
    · exact hS x hxS
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hxI
      exact ⟨hnn c, hle1 c⟩
  have hFT : ∀ x, 0 ≤ x → discreteCDF S w x ∈ T := by
    intro x hx
    have hne : ((insert (0 : ℝ) S).filter (fun c => c ≤ x)).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hx⟩⟩
    obtain ⟨c, hcC, hmax⟩ : ∃ c ∈ (insert (0 : ℝ) S).filter (fun c => c ≤ x),
        ∀ a ∈ (insert (0 : ℝ) S).filter (fun c => c ≤ x), a ≤ c :=
      ⟨_, Finset.max'_mem _ hne, fun a ha => Finset.le_max' _ a ha⟩
    have hcS : c ∈ insert (0 : ℝ) S := (Finset.mem_filter.mp hcC).1
    have hcx : c ≤ x := (Finset.mem_filter.mp hcC).2
    have heq : discreteCDF S w x = discreteCDF S w c := by
      refine discreteCDF_eq_of_no_atom S w hcx ?_
      intro a ha hca
      have haC : a ∈ (insert (0 : ℝ) S).filter (fun c => c ≤ x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ha, hca.2⟩
      exact absurd (hmax a haC) (not_le.mpr hca.1)
    rw [heq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hcS, rfl⟩)))
  exact exists_energy_arcs_core (discreteCDF S w) hmono hnn hle1 T
    (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hTb hFT
    (fun x y hxy hno => discreteCDF_eq_of_no_atom S w hxy (fun a ha h => hno a (hST a ha) h))
    s

end Percolation
