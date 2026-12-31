/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Sound.GoodSample

/-!
# Simultaneous sample bounds

See `GUIDE.md` §10. Sum the fixed-index error bounds over all assignments and ports. The
resulting estimate controls both ordinary samples and samples with two output tests.
-/

@[expose] public section

open Finset Real

namespace Percolation.SiteRuler

open scoped Classical in
private lemma badSample_pointwise_union {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) {n : ℕ} (hn : 0 < n) (s w : ℝ)
    (z : ce.Env) (S : SampleTuple ce n z) :
    (if GoodSample ce n s w z S then (0 : ℝ) else 1) ≤
    (∑ idx : Port18 → Fin n, if GoodTuple ce z (pickTuple S idx) then (0 : ℝ) else 1) +
    (∑ x : Port18, ∑ idxO : {p : Port18 // p.1 ≠ x.1} → Fin n,
      if oppMatchEvent (wordGraph ce z (pickTuple S (extOppIdx hn idxO))) x.1 ∧
         (w ≤ |tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).1 - s| ∨
          w ≤ |tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).2 - s|)
      then (1 : ℝ) else 0) +
    (∑ x : Port18, ∑ idxO : {p : Port18 // p.1 ≠ x.1} → Fin n,
      ((if w ≤ |((fiberSet S (extOppIdx hn idxO) x (opponents x.1).1).card : ℝ) / (n : ℝ) -
            tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).1|
        then (1 : ℝ) else 0) +
       (if w ≤ |((fiberSet S (extOppIdx hn idxO) x (opponents x.1).2).card : ℝ) / (n : ℝ) -
            tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).2|
        then (1 : ℝ) else 0))) := by
  have hnn1 : (0 : ℝ) ≤ ∑ idx : Port18 → Fin n,
      if GoodTuple ce z (pickTuple S idx) then (0 : ℝ) else 1 :=
    sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hnn2 : (0 : ℝ) ≤ ∑ x : Port18, ∑ idxO : {p : Port18 // p.1 ≠ x.1} → Fin n,
      if oppMatchEvent (wordGraph ce z (pickTuple S (extOppIdx hn idxO))) x.1 ∧
         (w ≤ |tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).1 - s| ∨
          w ≤ |tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).2 - s|)
      then (1 : ℝ) else 0 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hnn3 : (0 : ℝ) ≤ ∑ x : Port18, ∑ idxO : {p : Port18 // p.1 ≠ x.1} → Fin n,
      ((if w ≤ |((fiberSet S (extOppIdx hn idxO) x (opponents x.1).1).card : ℝ) / (n : ℝ) -
            tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).1|
        then (1 : ℝ) else 0) +
       (if w ≤ |((fiberSet S (extOppIdx hn idxO) x (opponents x.1).2).card : ℝ) / (n : ℝ) -
            tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).2|
        then (1 : ℝ) else 0)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  by_cases hGS : GoodSample ce n s w z S
  · rw [ite_eq_left hGS]; linarith only [hnn1, hnn2, hnn3]
  · rw [ite_eq_right hGS]
    by_cases h1 : ∀ idx : Port18 → Fin n, GoodTuple ce z (pickTuple S idx)
    · have h2 : ∃ (idx : Port18 → Fin n) (x : Port18),
          oppMatchEvent (wordGraph ce z (pickTuple S idx)) x.1 ∧
          (2 * w < |((fiberSet S idx x (opponents x.1).1).card : ℝ) / (n : ℝ) - s| ∨
           2 * w < |((fiberSet S idx x (opponents x.1).2).card : ℝ) / (n : ℝ) - s|) := by
        by_contra hno; push Not at hno
        exact hGS ⟨h1, fun idx x hopp => ⟨(hno idx x hopp).1, (hno idx x hopp).2⟩⟩
      obtain ⟨idx, x, hopp, hfar⟩ := h2
      let idxO : {p : Port18 // p.1 ≠ x.1} → Fin n := fun p => idx p.val
      have hopp' : oppMatchEvent (wordGraph ce z (pickTuple S (extOppIdx hn idxO))) x.1 :=
        (oppMatchEvent_iff_of_eq ce z fun p hp => by
          simp [pickTuple, extOppIdx, idxO, hp]).1 hopp
      have hfib_eq : ∀ R, R ≠ x.1 →
          fiberSet S idx x R = fiberSet S (extOppIdx hn idxO) x R := fun R hRx => by
        ext k; simp only [fiberSet, mem_filter, mem_univ, true_and]
        have hsel : selectSign (wordGraph ce z (Function.update (pickTuple S idx)
              (port18Equiv x) (S (port18Equiv x) k))) x R =
            selectSign (wordGraph ce z (Function.update (pickTuple S (extOppIdx hn idxO))
              (port18Equiv x) (S (port18Equiv x) k))) x R := by
          refine selectSign_eq_of_eq ce z (by simp) fun p hp => ?_
          have hpne : p.1 ≠ x.1 := by rw [mem_groupPorts.1 hp]; exact hRx
          have hpx : port18Equiv p ≠ port18Equiv x :=
            port18Equiv.injective.ne fun he => hpne (congrArg Prod.fst he)
          simp [Function.update, hpx, pickTuple, extOppIdx, idxO, hpne]
        rw [hsel]
      obtain ⟨_, hx1, hx2⟩ := opponents_spec x.1
      rw [hfib_eq _ hx1.symm, hfib_eq _ hx2.symm] at hfar
      have hcases :
          (w ≤ |tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).1 - s| ∨
            w ≤ |tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).2 - s|) ∨
          (w ≤ |((fiberSet S (extOppIdx hn idxO) x (opponents x.1).1).card : ℝ) / (n : ℝ) -
              tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).1| ∨
           w ≤ |((fiberSet S (extOppIdx hn idxO) x (opponents x.1).2).card : ℝ) / (n : ℝ) -
              tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).2|) := by
        by_contra hno; push Not at hno
        rcases hfar with hf | hf
        · have htr : |((fiberSet S (extOppIdx hn idxO) x (opponents x.1).1).card : ℝ) /
              (n : ℝ) - s| ≤
            |((fiberSet S (extOppIdx hn idxO) x (opponents x.1).1).card : ℝ) / (n : ℝ) -
              tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).1| +
            |tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).1 - s| := by
            simpa [sub_add_sub_cancel] using abs_add_le
              (((fiberSet S (extOppIdx hn idxO) x (opponents x.1).1).card : ℝ) / (n : ℝ) -
                tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).1)
              (tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).1 - s)
          linarith only [hf, htr, hno.1.1, hno.2.1]
        · have htr : |((fiberSet S (extOppIdx hn idxO) x (opponents x.1).2).card : ℝ) /
              (n : ℝ) - s| ≤
            |((fiberSet S (extOppIdx hn idxO) x (opponents x.1).2).card : ℝ) / (n : ℝ) -
              tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).2| +
            |tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).2 - s| := by
            simpa [sub_add_sub_cancel] using abs_add_le
              (((fiberSet S (extOppIdx hn idxO) x (opponents x.1).2).card : ℝ) / (n : ℝ) -
                tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).2)
              (tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).2 - s)
          linarith only [hf, htr, hno.1.2, hno.2.2]
      rcases hcases with hA | hB
      · have hle1 : (1 : ℝ) ≤ ∑ idxO' : {p : Port18 // p.1 ≠ x.1} → Fin n,
            if oppMatchEvent (wordGraph ce z (pickTuple S (extOppIdx hn idxO'))) x.1 ∧
               (w ≤ |tieProbAt ce z (pickTuple S (extOppIdx hn idxO')) x (opponents x.1).1 - s| ∨
                w ≤ |tieProbAt ce z (pickTuple S (extOppIdx hn idxO')) x (opponents x.1).2 - s|)
            then (1 : ℝ) else 0 := by
          have := single_le_sum (f := fun idxO' : {p : Port18 // p.1 ≠ x.1} → Fin n =>
            if oppMatchEvent (wordGraph ce z (pickTuple S (extOppIdx hn idxO'))) x.1 ∧
               (w ≤ |tieProbAt ce z (pickTuple S (extOppIdx hn idxO')) x (opponents x.1).1 - s| ∨
                w ≤ |tieProbAt ce z (pickTuple S (extOppIdx hn idxO')) x (opponents x.1).2 - s|)
            then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (mem_univ idxO)
          rwa [ite_eq_left ⟨hopp', hA⟩] at this
        have hle2 := single_le_sum (f := fun y : Port18 =>
          ∑ idxO' : {p : Port18 // p.1 ≠ y.1} → Fin n,
            if oppMatchEvent (wordGraph ce z (pickTuple S (extOppIdx hn idxO'))) y.1 ∧
               (w ≤ |tieProbAt ce z (pickTuple S (extOppIdx hn idxO')) y (opponents y.1).1 - s| ∨
                w ≤ |tieProbAt ce z (pickTuple S (extOppIdx hn idxO')) y (opponents y.1).2 - s|)
            then (1 : ℝ) else 0)
          (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num) (mem_univ x)
        linarith only [hle1, hle2, hnn1, hnn3]
      · have hterm1 : (1 : ℝ) ≤
            (if w ≤ |((fiberSet S (extOppIdx hn idxO) x (opponents x.1).1).card : ℝ) / (n : ℝ) -
                  tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).1|
             then (1 : ℝ) else 0) +
            (if w ≤ |((fiberSet S (extOppIdx hn idxO) x (opponents x.1).2).card : ℝ) / (n : ℝ) -
                  tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).2|
             then (1 : ℝ) else 0) := by
          rcases hB with hB1 | hB2
          · rw [ite_eq_left hB1]; split_ifs <;> norm_num
          · rw [ite_eq_left hB2]; split_ifs <;> norm_num
        have hle1 := single_le_sum (f := fun idxO' : {p : Port18 // p.1 ≠ x.1} → Fin n =>
          (if w ≤ |((fiberSet S (extOppIdx hn idxO') x (opponents x.1).1).card : ℝ) / (n : ℝ) -
                tieProbAt ce z (pickTuple S (extOppIdx hn idxO')) x (opponents x.1).1|
           then (1 : ℝ) else 0) +
          (if w ≤ |((fiberSet S (extOppIdx hn idxO') x (opponents x.1).2).card : ℝ) / (n : ℝ) -
                tieProbAt ce z (pickTuple S (extOppIdx hn idxO')) x (opponents x.1).2|
           then (1 : ℝ) else 0))
          (fun _ _ => add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
          (mem_univ idxO)
        have hle2 := single_le_sum (f := fun y : Port18 =>
          ∑ idxO' : {p : Port18 // p.1 ≠ y.1} → Fin n,
            ((if w ≤ |((fiberSet S (extOppIdx hn idxO') y (opponents y.1).1).card : ℝ) / (n : ℝ) -
                  tieProbAt ce z (pickTuple S (extOppIdx hn idxO')) y (opponents y.1).1|
              then (1 : ℝ) else 0) +
             (if w ≤ |((fiberSet S (extOppIdx hn idxO') y (opponents y.1).2).card : ℝ) / (n : ℝ) -
                  tieProbAt ce z (pickTuple S (extOppIdx hn idxO')) y (opponents y.1).2|
              then (1 : ℝ) else 0)))
          (fun _ _ => sum_nonneg fun _ _ =>
            add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
          (mem_univ x)
        linarith only [hterm1, hle1, hle2, hnn1, hnn2]
    · obtain ⟨idx₀, hidx₀⟩ := not_forall.1 h1
      have hle := single_le_sum (f := fun idx : Port18 → Fin n =>
        if GoodTuple ce z (pickTuple S idx) then (0 : ℝ) else 1)
        (fun _ _ => by split_ifs <;> norm_num) (mem_univ idx₀)
      rw [ite_eq_right hidx₀] at hle
      linarith only [hle, hnn2, hnn3]

open scoped Classical in
/-- Union bound: for `n = ⌈a ^ (-1 / 64)⌉₊` and `w = a ^ (1 / 512)`, `GoodSample` fails with
probability at most `(3 / 4) * a ^ (1 / 8)`. -/
lemma badSample_prob_le {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce) :
    let n : ℕ := ⌈a ^ (-(1 : ℝ) / 64)⌉₊
    let w : ℝ := a ^ ((1 : ℝ) / 512)
    sampExp ce n (fun z S => if GoodSample ce n s w z S then 0 else 1) ≤
      (3 / 4 : ℝ) * a ^ ((1 : ℝ) / 8) := by
  intro n w
  have hp := h.params
  have htp : ∀ _ : Fin 18, 0 < a ^ 2 := fun _ => hp.t_pos
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  have ha_neg64_ge1 : (1 : ℝ) ≤ a ^ (-(1 : ℝ) / 64) := by
    rw [show -(1 : ℝ) / 64 = -((1 : ℝ) / 64) by ring, Real.rpow_neg hp.a_pos.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hp.a_pos _)).2
      (Real.rpow_le_one hp.a_pos.le hp.a_lt_one.le (by norm_num))
  have hn_pos : 0 < n := Nat.ceil_pos.2 (by linarith only [ha_neg64_ge1])
  have hn_le : (n : ℝ) ≤ 2 * a ^ (-(1 : ℝ) / 64) := by
    have hlt : (n : ℝ) < a ^ (-(1 : ℝ) / 64) + 1 :=
      Nat.ceil_lt_add_one (by linarith only [ha_neg64_ge1])
    linarith only [hlt, ha_neg64_ge1]
  have hw0 : 0 < w := Real.rpow_pos_of_pos hp.a_pos _
  have hw1 : w ≤ 1 := Real.rpow_le_one hp.a_pos.le hp.a_lt_one.le (by norm_num)
  have h4inv : (2 : ℝ) ^ 2 * (1 / 4 : ℝ) = 1 := by norm_num
  have hstep := sampExp_mono ce ht n (badSample_pointwise_union ce hn_pos s w)
  rw [sampExp_add, sampExp_add, sampExp_finset_sum, sampExp_finset_sum, sampExp_finset_sum] at hstep
  have hS1 : (∑ idx : Port18 → Fin n,
      sampExp ce n (fun z S => if GoodTuple ce z (pickTuple S idx) then 0 else 1)) ≤
      (1 / 4 : ℝ) * a ^ ((1 : ℝ) / 8) := by
    have hcard : Fintype.card (Port18 → Fin n) = n ^ 18 := by
      rw [Fintype.card_fun, Fintype.card_fin, card_port18]
    have hpow18 : (n : ℝ) ^ 18 ≤ (2 : ℝ) ^ 18 * a ^ (-(9 : ℝ) / 32) := by
      calc (n : ℝ) ^ 18 ≤ (2 * a ^ (-(1 : ℝ) / 64)) ^ 18 :=
            pow_le_pow_left₀ (by positivity) hn_le 18
        _ = (2 : ℝ) ^ 18 * (a ^ (-(1 : ℝ) / 64)) ^ (18 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast (a ^ (-(1 : ℝ) / 64)) 18, Nat.cast_ofNat]
        _ = (2 : ℝ) ^ 18 * a ^ (-(9 : ℝ) / 32) := by
            rw [← Real.rpow_mul hp.a_pos.le,
              show (-(1 : ℝ) / 64) * 18 = -(9 : ℝ) / 32 by norm_num]
    have hkill : (2 : ℝ) ^ 55 * a ^ ((3 : ℝ) / 32) ≤ 1 :=
      a_rpow_mul_two_pow_le_one hp (k := 55) (r := 3 / 32) (by norm_num)
        (by rw [two_pow_20_eq]; norm_num)
    calc _ ≤ ∑ _ : Port18 → Fin n, ((2 : ℝ) ^ 35 * √a) :=
          sum_le_sum fun idx _ => badSample_B1_one_le h idx
      _ = (n : ℝ) ^ 18 * ((2 : ℝ) ^ 35 * a ^ ((1 : ℝ) / 2)) := by
          simp only [sum_const, card_univ, hcard, nsmul_eq_mul, Nat.cast_pow, Real.sqrt_eq_rpow]
      _ ≤ ((2 : ℝ) ^ 18 * a ^ (-(9 : ℝ) / 32)) * ((2 : ℝ) ^ 35 * a ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hpow18 (by positivity [hp.a_pos])
      _ = ((2 : ℝ) ^ 55 * a ^ ((3 : ℝ) / 32)) * ((1 / 4 : ℝ) * a ^ ((1 : ℝ) / 8)) := by
          have h1 : a ^ (-(9 : ℝ) / 32) * a ^ ((1 : ℝ) / 2) =
              a ^ ((3 : ℝ) / 32) * a ^ ((1 : ℝ) / 8) := by
            rw [← Real.rpow_add hp.a_pos, ← Real.rpow_add hp.a_pos]; congr 1; norm_num
          have h2 : (2 : ℝ) ^ 18 * (2 : ℝ) ^ 35 = (2 : ℝ) ^ 55 * (1 / 4 : ℝ) := by
            rw [← pow_add, show (55 : ℕ) = (18 + 35) + 2 by decide,
              pow_add (2 : ℝ) (18 + 35) 2, mul_assoc, h4inv, mul_one]
          calc ((2 : ℝ) ^ 18 * a ^ (-(9 : ℝ) / 32)) * ((2 : ℝ) ^ 35 * a ^ ((1 : ℝ) / 2))
              = ((2 : ℝ) ^ 18 * (2 : ℝ) ^ 35) * (a ^ (-(9 : ℝ) / 32) * a ^ ((1 : ℝ) / 2)) := by ring
            _ = ((2 : ℝ) ^ 55 * (1 / 4 : ℝ)) * (a ^ ((3 : ℝ) / 32) * a ^ ((1 : ℝ) / 8)) := by
                rw [h1, h2]
            _ = _ := by ring
      _ ≤ 1 * ((1 / 4 : ℝ) * a ^ ((1 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_right hkill (by positivity [hp.a_pos])
      _ = (1 / 4 : ℝ) * a ^ ((1 : ℝ) / 8) := one_mul _
  have hpow12 : (n : ℝ) ^ 12 ≤ (2 : ℝ) ^ 12 * a ^ (-(3 : ℝ) / 16) := by
    calc (n : ℝ) ^ 12 ≤ (2 * a ^ (-(1 : ℝ) / 64)) ^ 12 :=
          pow_le_pow_left₀ (by positivity) hn_le 12
      _ = (2 : ℝ) ^ 12 * (a ^ (-(1 : ℝ) / 64)) ^ (12 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (a ^ (-(1 : ℝ) / 64)) 12, Nat.cast_ofNat]
      _ = (2 : ℝ) ^ 12 * a ^ (-(3 : ℝ) / 16) := by
          rw [← Real.rpow_mul hp.a_pos.le, show (-(1 : ℝ) / 64) * 12 = -(3 : ℝ) / 16 by norm_num]
  have hS2 : (∑ x : Port18, sampExp ce n (fun z S => ∑ idxO : {p : Port18 // p.1 ≠ x.1} → Fin n,
      if oppMatchEvent (wordGraph ce z (pickTuple S (extOppIdx hn_pos idxO))) x.1 ∧
         (w ≤ |tieProbAt ce z (pickTuple S (extOppIdx hn_pos idxO)) x (opponents x.1).1 - s| ∨
          w ≤ |tieProbAt ce z (pickTuple S (extOppIdx hn_pos idxO)) x (opponents x.1).2 - s|)
      then 1 else 0)) ≤ (1 / 4 : ℝ) * a ^ ((1 : ℝ) / 8) := by
    have hkill : (2 : ℝ) ^ 59 * a ^ ((175 : ℝ) / 256) ≤ 1 :=
      a_rpow_mul_two_pow_le_one hp (k := 59) (r := 175 / 256) (by norm_num)
        (by rw [two_pow_20_eq]; norm_num)
    have hx_sum : ∀ x : Port18, sampExp ce n (fun z S => ∑ idxO : {p : Port18 // p.1 ≠ x.1} → Fin n,
        if oppMatchEvent (wordGraph ce z (pickTuple S (extOppIdx hn_pos idxO))) x.1 ∧
           (w ≤ |tieProbAt ce z (pickTuple S (extOppIdx hn_pos idxO)) x (opponents x.1).1 - s| ∨
            w ≤ |tieProbAt ce z (pickTuple S (extOppIdx hn_pos idxO)) x (opponents x.1).2 - s|)
        then 1 else 0) ≤ (n : ℝ) ^ 12 * ((2 : ℝ) ^ 40 * a / w ^ 2) := fun x => by
      rw [sampExp_finset_sum]
      have hcard : Fintype.card ({p : Port18 // p.1 ≠ x.1} → Fin n) = n ^ 12 := by
        rw [Fintype.card_fun, Fintype.card_fin, card_oppPorts]
      calc _ ≤ ∑ _ : {p : Port18 // p.1 ≠ x.1} → Fin n, ((2 : ℝ) ^ 40 * a / w ^ 2) :=
            sum_le_sum fun idxO _ => badSample_B2a_one_le h hn_pos hw0 x idxO
        _ = (n : ℝ) ^ 12 * ((2 : ℝ) ^ 40 * a / w ^ 2) := by
            simp only [sum_const, card_univ, hcard, nsmul_eq_mul, Nat.cast_pow]
    have hw2_eq : a / w ^ 2 = a ^ ((255 : ℝ) / 256) := by
      dsimp [w]
      rw [← Real.rpow_natCast (a ^ ((1 : ℝ) / 512)) 2, ← Real.rpow_mul hp.a_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hp.a_pos.le]
      conv_lhs => arg 1; rw [← Real.rpow_one a]
      rw [← Real.rpow_add hp.a_pos]; congr 1; norm_num
    calc _ ≤ ∑ _ : Port18, ((n : ℝ) ^ 12 * ((2 : ℝ) ^ 40 * a / w ^ 2)) :=
          sum_le_sum fun x _ => hx_sum x
      _ = 18 * ((n : ℝ) ^ 12 * ((2 : ℝ) ^ 40 * a ^ ((255 : ℝ) / 256))) := by
          simp only [sum_const, card_univ, card_port18, nsmul_eq_mul]
          rw [mul_div_assoc, hw2_eq]; ring
      _ ≤ (2 : ℝ) ^ 5 * (((2 : ℝ) ^ 12 * a ^ (-(3 : ℝ) / 16)) *
            ((2 : ℝ) ^ 40 * a ^ ((255 : ℝ) / 256))) := by
          refine mul_le_mul (by norm_num)
            (mul_le_mul_of_nonneg_right hpow12 (by positivity [hp.a_pos]))
            (by positivity [hp.a_pos]) (by norm_num)
      _ = ((2 : ℝ) ^ 59 * a ^ ((175 : ℝ) / 256)) * ((1 / 4 : ℝ) * a ^ ((1 : ℝ) / 8)) := by
          have h1 : a ^ (-(3 : ℝ) / 16) * a ^ ((255 : ℝ) / 256) =
              a ^ ((175 : ℝ) / 256) * a ^ ((1 : ℝ) / 8) := by
            rw [← Real.rpow_add hp.a_pos, ← Real.rpow_add hp.a_pos]; congr 1; norm_num
          have h2 : (2 : ℝ) ^ 5 * (2 : ℝ) ^ 12 * (2 : ℝ) ^ 40 = (2 : ℝ) ^ 59 * (1 / 4 : ℝ) := by
            rw [← pow_add, ← pow_add, show (59 : ℕ) = (5 + 12 + 40) + 2 by decide,
              pow_add (2 : ℝ) (5 + 12 + 40) 2, mul_assoc, h4inv, mul_one]
          calc (2 : ℝ) ^ 5 * (((2 : ℝ) ^ 12 * a ^ (-(3 : ℝ) / 16)) *
                  ((2 : ℝ) ^ 40 * a ^ ((255 : ℝ) / 256)))
              = ((2 : ℝ) ^ 5 * (2 : ℝ) ^ 12 * (2 : ℝ) ^ 40) *
                  (a ^ (-(3 : ℝ) / 16) * a ^ ((255 : ℝ) / 256)) := by ring
            _ = ((2 : ℝ) ^ 59 * (1 / 4 : ℝ)) * (a ^ ((175 : ℝ) / 256) * a ^ ((1 : ℝ) / 8)) := by
                rw [h1, h2]
            _ = _ := by ring
      _ ≤ 1 * ((1 / 4 : ℝ) * a ^ ((1 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_right hkill (by positivity [hp.a_pos])
      _ = (1 / 4 : ℝ) * a ^ ((1 : ℝ) / 8) := one_mul _
  have hS3 : (∑ x : Port18, sampExp ce n (fun z S => ∑ idxO : {p : Port18 // p.1 ≠ x.1} → Fin n,
      ((if w ≤ |((fiberSet S (extOppIdx hn_pos idxO) x (opponents x.1).1).card : ℝ) / (n : ℝ) -
            tieProbAt ce z (pickTuple S (extOppIdx hn_pos idxO)) x (opponents x.1).1|
        then (1 : ℝ) else 0) +
       (if w ≤ |((fiberSet S (extOppIdx hn_pos idxO) x (opponents x.1).2).card : ℝ) / (n : ℝ) -
            tieProbAt ce z (pickTuple S (extOppIdx hn_pos idxO)) x (opponents x.1).2|
        then (1 : ℝ) else 0)))) ≤ (1 / 4 : ℝ) * a ^ ((1 : ℝ) / 8) := by
    have hkill : (2 : ℝ) ^ 245 * a ^ ((1 : ℝ) / 16) ≤ 1 :=
      a_rpow_mul_two_pow_le_one hp (k := 245) (r := 1 / 16) (by norm_num)
        (by rw [two_pow_20_eq]; norm_num)
    have hx_sum : ∀ x : Port18, sampExp ce n (fun z S => ∑ idxO : {p : Port18 // p.1 ≠ x.1} → Fin n,
        ((if w ≤ |((fiberSet S (extOppIdx hn_pos idxO) x (opponents x.1).1).card : ℝ) / (n : ℝ) -
              tieProbAt ce z (pickTuple S (extOppIdx hn_pos idxO)) x (opponents x.1).1|
          then (1 : ℝ) else 0) +
         (if w ≤ |((fiberSet S (extOppIdx hn_pos idxO) x (opponents x.1).2).card : ℝ) / (n : ℝ) -
              tieProbAt ce z (pickTuple S (extOppIdx hn_pos idxO)) x (opponents x.1).2|
          then (1 : ℝ) else 0))) ≤ (n : ℝ) ^ 12 * (4 * Real.exp (-(n : ℝ) * w ^ 2 / 4)) := by
      intro x
      rw [sampExp_finset_sum]
      have hcard : Fintype.card ({p : Port18 // p.1 ≠ x.1} → Fin n) = n ^ 12 := by
        rw [Fintype.card_fun, Fintype.card_fin, card_oppPorts]
      obtain ⟨_, hx1, hx2⟩ := opponents_spec x.1
      calc _ ≤ ∑ _ : {p : Port18 // p.1 ≠ x.1} → Fin n, (4 * Real.exp (-(n : ℝ) * w ^ 2 / 4)) := by
            refine sum_le_sum fun idxO _ => ?_
            rw [sampExp_add]
            have h1 := badSample_B2b_one_le ce htp hn_pos hw0 hw1 x (opponents x.1).1 hx1.symm idxO
            have h2 := badSample_B2b_one_le ce htp hn_pos hw0 hw1 x (opponents x.1).2 hx2.symm idxO
            linarith only [h1, h2]
        _ = (n : ℝ) ^ 12 * (4 * Real.exp (-(n : ℝ) * w ^ 2 / 4)) := by
            simp only [sum_const, card_univ, hcard, nsmul_eq_mul, Nat.cast_pow]
    calc _ ≤ ∑ _ : Port18, ((n : ℝ) ^ 12 * (4 * Real.exp (-(n : ℝ) * w ^ 2 / 4))) :=
          sum_le_sum fun x _ => hx_sum x
      _ = 72 * ((n : ℝ) ^ 12 * Real.exp (-(n : ℝ) * w ^ 2 / 4)) := by
          simp only [sum_const, card_univ, card_port18, nsmul_eq_mul]; ring
      _ ≤ (2 : ℝ) ^ 7 * (((2 : ℝ) ^ 12 * a ^ (-(3 : ℝ) / 16)) *
            ((2 : ℝ) ^ 224 * a ^ ((3 : ℝ) / 8))) := by
          refine mul_le_mul (by norm_num)
            (mul_le_mul hpow12 (badSample_exp_tail_le hp) (Real.exp_pos _).le
              (by positivity [hp.a_pos]))
            (by positivity [Real.exp_pos]) (by norm_num)
      _ = ((2 : ℝ) ^ 245 * a ^ ((1 : ℝ) / 16)) * ((1 / 4 : ℝ) * a ^ ((1 : ℝ) / 8)) := by
          have h1 : a ^ (-(3 : ℝ) / 16) * a ^ ((3 : ℝ) / 8) =
              a ^ ((1 : ℝ) / 16) * a ^ ((1 : ℝ) / 8) := by
            rw [← Real.rpow_add hp.a_pos, ← Real.rpow_add hp.a_pos]; congr 1; norm_num
          have h2 : (2 : ℝ) ^ 7 * (2 : ℝ) ^ 12 * (2 : ℝ) ^ 224 = (2 : ℝ) ^ 245 * (1 / 4 : ℝ) := by
            rw [← pow_add, ← pow_add, show (245 : ℕ) = (7 + 12 + 224) + 2 by decide,
              pow_add (2 : ℝ) (7 + 12 + 224) 2, mul_assoc, h4inv, mul_one]
          calc (2 : ℝ) ^ 7 * (((2 : ℝ) ^ 12 * a ^ (-(3 : ℝ) / 16)) *
                  ((2 : ℝ) ^ 224 * a ^ ((3 : ℝ) / 8)))
              = ((2 : ℝ) ^ 7 * (2 : ℝ) ^ 12 * (2 : ℝ) ^ 224) *
                  (a ^ (-(3 : ℝ) / 16) * a ^ ((3 : ℝ) / 8)) := by ring
            _ = ((2 : ℝ) ^ 245 * (1 / 4 : ℝ)) * (a ^ ((1 : ℝ) / 16) * a ^ ((1 : ℝ) / 8)) := by
                rw [h1, h2]
            _ = _ := by ring
      _ ≤ 1 * ((1 / 4 : ℝ) * a ^ ((1 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_right hkill (by positivity [hp.a_pos])
      _ = (1 / 4 : ℝ) * a ^ ((1 : ℝ) / 8) := one_mul _
  linarith only [hstep, hS1, hS2, hS3]

open scoped Classical in
/-- Union bound including Bullet 3 for an output terminal `l` and ports `x₀, y₀`:
`GoodOutputSample` fails with probability at most `a ^ (1 / 8)`. -/
lemma badOutputSample_prob_le {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    (l : L) (x₀ y₀ : Port18) :
    let n : ℕ := ⌈a ^ (-(1 : ℝ) / 64)⌉₊
    let w : ℝ := a ^ ((1 : ℝ) / 512)
    sampExp ce n (fun z S => if GoodOutputSample ce n s w l x₀ y₀ z S then 0 else 1) ≤
      a ^ ((1 : ℝ) / 8) := by
  intro n w
  have hp := h.params
  have htp : ∀ _ : Fin 18, 0 < a ^ 2 := fun _ => hp.t_pos
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  have ha_neg64_ge1 : (1 : ℝ) ≤ a ^ (-(1 : ℝ) / 64) := by
    rw [show -(1 : ℝ) / 64 = -((1 : ℝ) / 64) by ring, Real.rpow_neg hp.a_pos.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hp.a_pos _)).2
      (Real.rpow_le_one hp.a_pos.le hp.a_lt_one.le (by norm_num))
  have hn_pos : 0 < n := Nat.ceil_pos.2 (by linarith)
  have hn_ge : a ^ (-(1 : ℝ) / 64) ≤ (n : ℝ) := Nat.le_ceil _
  have hw0 : 0 < w := Real.rpow_pos_of_pos hp.a_pos _
  have hw1 : w ≤ 1 := Real.rpow_le_one hp.a_pos.le hp.a_lt_one.le (by norm_num)
  have hhit_ch : ∀ x : Port18, sampExp ce n (fun z S =>
      if w ≤ |((hitSet ce z S l x).card : ℝ) / (n : ℝ) - condOutputHit ce l x z|
      then 1 else 0) ≤ 2 * Real.exp (-(n : ℝ) * w ^ 2 / 4) := fun x => by
    let b : (z : ce.Env) → SampleTuple ce n z →
        Finset (Fin (ce.numSites z (port18Equiv x))) → ℝ :=
      fun z _ u => if singlePortHits ce z l x u then 1 else 0
    have hch := sampExp_single_port_chernoff ce htp hn_pos hw0 hw1 (port18Equiv x) b
      (fun _ _ _ => by dsimp [b]; split_ifs <;> norm_num) (fun _ _ _ _ _ => rfl)
    refine le_of_eq_of_le ?_ hch
    congr 1; funext z S
    have hcard_eq : ((hitSet ce z S l x).card : ℝ) = ∑ k : Fin n, b z S (S (port18Equiv x) k) := by
      unfold hitSet
      rw [Finset.card_filter, Nat.cast_sum]
      refine sum_congr rfl fun k _ => ?_
      dsimp [b]; split_ifs <;> simp
    rw [hcard_eq, condOutputHit_eq_sum ce htp l x z]
  have hpt : ∀ z S,
      (if GoodOutputSample ce n s w l x₀ y₀ z S then (0 : ℝ) else 1) ≤
      (if GoodSample ce n s w z S then 0 else 1) +
      (if w ≤ |((hitSet ce z S l x₀).card : ℝ) / (n : ℝ) - condOutputHit ce l x₀ z| then 1 else 0) +
      (if w ≤ |((hitSet ce z S l y₀).card : ℝ) / (n : ℝ) - condOutputHit ce l y₀ z|
        then 1 else 0) :=
    fun z S => by
      have hnn1 : (0 : ℝ) ≤ if GoodSample ce n s w z S then 0 else 1 := by split_ifs <;> norm_num
      have hnn2 : (0 : ℝ) ≤ if w ≤ |((hitSet ce z S l x₀).card : ℝ) / (n : ℝ) -
          condOutputHit ce l x₀ z| then 1 else 0 := by split_ifs <;> norm_num
      have hnn3 : (0 : ℝ) ≤ if w ≤ |((hitSet ce z S l y₀).card : ℝ) / (n : ℝ) -
          condOutputHit ce l y₀ z| then 1 else 0 := by split_ifs <;> norm_num
      by_cases hG : GoodOutputSample ce n s w l x₀ y₀ z S
      · rw [ite_eq_left hG]; linarith only [hnn1, hnn2, hnn3]
      · rw [ite_eq_right hG]
        by_cases h1 : GoodSample ce n s w z S
        · by_cases h2 : |((hitSet ce z S l x₀).card : ℝ) / (n : ℝ) - condOutputHit ce l x₀ z| ≤ w
          · have h3 : w ≤ |((hitSet ce z S l y₀).card : ℝ) / (n : ℝ) -
                condOutputHit ce l y₀ z| := by
              by_contra hlt; exact hG ⟨h1, h2, (not_le.1 hlt).le⟩
            rw [ite_eq_left h3]; linarith only [hnn1, hnn2]
          · rw [ite_eq_left (not_le.1 h2).le]; linarith only [hnn1, hnn3]
        · rw [ite_eq_right h1]; linarith only [hnn2, hnn3]
  have hexp_tail : 4 * Real.exp (-(n : ℝ) * w ^ 2 / 4) ≤ (1 / 4 : ℝ) * a ^ ((1 : ℝ) / 8) := by
    have hkill : (2 : ℝ) ^ 228 * a ^ ((1 : ℝ) / 4) ≤ 1 :=
      a_rpow_mul_two_pow_le_one hp (k := 228) (r := 1 / 4) (by norm_num)
        (by rw [two_pow_20_eq]; norm_num)
    calc 4 * Real.exp (-(n : ℝ) * w ^ 2 / 4)
        ≤ 4 * ((2 : ℝ) ^ 224 * a ^ ((3 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left (badSample_exp_tail_le hp) (by norm_num)
      _ = ((2 : ℝ) ^ 228 * a ^ ((1 : ℝ) / 4)) * ((1 / 4 : ℝ) * a ^ ((1 : ℝ) / 8)) := by
          have h1 : a ^ ((3 : ℝ) / 8) = a ^ ((1 : ℝ) / 4) * a ^ ((1 : ℝ) / 8) := by
            rw [← Real.rpow_add hp.a_pos]; congr 1; norm_num
          have h4 : (2 : ℝ) ^ 4 * (1 / 4 : ℝ) = 4 := by norm_num
          have h2 : 4 * (2 : ℝ) ^ 224 = (2 : ℝ) ^ 228 * (1 / 4 : ℝ) := by
            rw [show (228 : ℕ) = 224 + 4 by decide, pow_add, mul_assoc, h4, mul_comm]
          rw [h1]; linear_combination h2 * a ^ ((1 : ℝ) / 4) * a ^ ((1 : ℝ) / 8)
      _ ≤ 1 * ((1 / 4 : ℝ) * a ^ ((1 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_right hkill (by positivity [hp.a_pos])
      _ = (1 / 4 : ℝ) * a ^ ((1 : ℝ) / 8) := one_mul _
  have hstep := sampExp_mono ce ht n hpt
  rw [sampExp_add, sampExp_add] at hstep
  have hbad := badSample_prob_le h
  have hc1 := hhit_ch x₀; have hc2 := hhit_ch y₀
  linarith only [hstep, hbad, hc1, hc2, hexp_tail]

end Percolation.SiteRuler
