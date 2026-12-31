/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteStars.FourView
public import Percolation.Undecidability.Pair.SiteStars.MonitorSets

/-!
# Directional and cross inequalities for one arm

The failure probabilities of the prescribed endpoint hits control the directional change of the
connection readings under the four coupled configurations. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteStars

variable {m h lL lR N : ℕ} {T L : Type*}

open Classical in
/-- Lower bound on `P(u, v) - P(H, v)` in terms of `A10` for `fourView_ineq3_dir`. -/
private lemma fourView_ineq3_low {t : Fin m → ℝ} (ce : ContactExperiment m L t)
    {iM iH : Fin m} (hne : iM ≠ iH) {ε : ℝ}
    (htM : 0 < t iM) (htH : 0 < t iH) (hx1 : t iM ≤ 1) (hy1 : t iH ≤ 1) (pa pu pv : L)
    (hMa : ce.exp (fun o => if o.fst iM = true ∧ ¬o.snd (.inr iM) (.inl pa)
      then 1 else 0) ≤ 6 * ε ^ 6)
    (hMu : ce.exp (fun o => if o.fst iM = true ∧ ¬o.snd (.inr iM) (.inl pu)
      then 1 else 0) ≤ 6 * ε ^ 6)
    (hHu : ce.exp (fun o => if o.fst iH = true ∧ ¬o.snd (.inr iH) (.inl pu) then 1 else 0) ≤
      6 * ε ^ 6) :
    t iM * (1 - t iH) *
        (fourViewExp ce iM iH fun z σR WM _ =>
          if (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) -
        18 * ε ^ 6 ≤
      ce.exp (fun o => if o.snd (.inl pu) (.inl pv) then 1 else 0) -
      ce.exp (fun o => if o.snd (.inr iH) (.inl pv) then 1 else 0) := by
  set x := t iM
  set y := t iH
  set A10 := fourViewExp ce iM iH fun z σR WM _ =>
    if (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0
  have hmMa := fourViewExp_miss_M_le ce hne htM htH hx1 hy1 pa hMa
  have hmMu := fourViewExp_miss_M_le ce hne htM htH hx1 hy1 pu hMu
  have hpw : ∀ z σ,
      (if (ce.obs z σ).fst iH = false ∧ (ce.obs z σ).fst iM = true then
          (if (ce.obs z σ).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) -
          (if ¬(ce.obs z σ).snd (.inr iM) (.inl pa) then 1 else 0) -
          (if ¬(ce.obs z σ).snd (.inr iM) (.inl pu) then 1 else 0)
        else 0) -
      (if (ce.obs z σ).fst iH = true ∧ ¬(ce.obs z σ).snd (.inr iH) (.inl pu) then 1 else 0) ≤
      (if (ce.obs z σ).snd (.inl pu) (.inl pv) then 1 else 0) -
      (if (ce.obs z σ).snd (.inr iH) (.inl pv) then 1 else 0) := fun z σ => by
    cases hH : (ce.obs z σ).fst iH
    · have hiso := ce_inactive_mark_iso ce z σ hH pv
      simp only [true_and, Bool.false_eq_true, false_and, ↓reduceIte, sub_zero, hiso]
      cases hM : (ce.obs z σ).fst iM
      · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
      · simp only [↓reduceIte]
        by_cases h1 : (ce.obs z σ).snd (.inl pa) (.inl pv) <;>
          by_cases h2 : (ce.obs z σ).snd (.inr iM) (.inl pa) <;>
          by_cases h3 : (ce.obs z σ).snd (.inr iM) (.inl pu)
        · have huv : (ce.obs z σ).snd (.inl pu) (.inl pv) :=
            Setoid.trans' _ (Setoid.symm' _ h3) (Setoid.trans' _ h2 h1)
          simp [h1, h2, h3, huv]
        all_goals (simp [h1, h2, h3]; split_ifs <;> norm_num)
    · simp only [Bool.true_eq_false, false_and, true_and, ↓reduceIte, zero_sub]
      by_cases h1 : (ce.obs z σ).snd (.inr iH) (.inl pu)
      · by_cases h2 : (ce.obs z σ).snd (.inr iH) (.inl pv)
        · have huv : (ce.obs z σ).snd (.inl pu) (.inl pv) :=
            Setoid.trans' _ (Setoid.symm' _ h1) h2
          simp [h1, h2, huv]
        · simp [h1, h2]; split_ifs <;> norm_num
      · simp [h1]; split_ifs <;> norm_num
  have hexp_le : ce.exp (fun o =>
      if o.fst iH = false ∧ o.fst iM = true then
        (if o.snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) -
        (if ¬o.snd (.inr iM) (.inl pa) then 1 else 0) -
        (if ¬o.snd (.inr iM) (.inl pu) then 1 else 0)
      else 0) -
      ce.exp (fun o => if o.fst iH = true ∧ ¬o.snd (.inr iH) (.inl pu) then 1 else 0) ≤
      ce.exp (fun o => if o.snd (.inl pu) (.inl pv) then 1 else 0) -
      ce.exp (fun o => if o.snd (.inr iH) (.inl pv) then 1 else 0) := by
    rw [← ce_exp_sub, ← ce_exp_sub]
    exact ce.envExp_mono fun z => bernExp_mono (ce.isBias_siteBias z) fun σ => hpw z σ
  have hterm1 : ce.exp (fun o =>
      if o.fst iH = false ∧ o.fst iM = true then
        (if o.snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) -
        (if ¬o.snd (.inr iM) (.inl pa) then 1 else 0) -
        (if ¬o.snd (.inr iM) (.inl pu) then 1 else 0)
      else 0) =
      x * (1 - y) * (A10 -
        fourViewExp ce iM iH (fun z σR WM _ =>
          if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl pa) then 1 else 0) -
        fourViewExp ce iM iH (fun z σR WM _ =>
          if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl pu) then 1 else 0)) := by
    change ce.envExp (fun z => bernExp (ce.siteBias z) fun σ => _) = _
    rw [ce_envExp_bernExp_eq_fourView ce hne htM htH]
    have z00 : fourViewExp ce iM iH (fun z σR _ _ =>
        if (ce.obs z (putTwo z hne σR ∅ ∅)).fst iH = false ∧
            (ce.obs z (putTwo z hne σR ∅ ∅)).fst iM = true then
          (if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) -
          (if ¬(ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inr iM) (.inl pa) then 1 else 0) -
          (if ¬(ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inr iM) (.inl pu) then 1 else 0)
        else 0) = 0 :=
      (fourViewExp_congr ce fun z σR _ _ _ _ => by simp [obs_guard_putTwo_iM]).trans
        (fourViewExp_zero ce iM iH)
    have z01 : fourViewExp ce iM iH (fun z σR _ WH =>
        if (ce.obs z (putTwo z hne σR ∅ WH)).fst iH = false ∧
            (ce.obs z (putTwo z hne σR ∅ WH)).fst iM = true then
          (if (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) -
          (if ¬(ce.obs z (putTwo z hne σR ∅ WH)).snd (.inr iM) (.inl pa) then 1 else 0) -
          (if ¬(ce.obs z (putTwo z hne σR ∅ WH)).snd (.inr iM) (.inl pu) then 1 else 0)
        else 0) = 0 :=
      (fourViewExp_congr ce fun z σR _ WH _ hWH => by simp [obs_guard_putTwo_iH, hWH]).trans
        (fourViewExp_zero ce iM iH)
    have z11 : fourViewExp ce iM iH (fun z σR WM WH =>
        if (ce.obs z (putTwo z hne σR WM WH)).fst iH = false ∧
            (ce.obs z (putTwo z hne σR WM WH)).fst iM = true then
          (if (ce.obs z (putTwo z hne σR WM WH)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) -
          (if ¬(ce.obs z (putTwo z hne σR WM WH)).snd (.inr iM) (.inl pa) then 1 else 0) -
          (if ¬(ce.obs z (putTwo z hne σR WM WH)).snd (.inr iM) (.inl pu) then 1 else 0)
        else 0) = 0 :=
      (fourViewExp_congr ce fun z σR WM WH _ hWH => by simp [obs_guard_putTwo_iH, hWH]).trans
        (fourViewExp_zero ce iM iH)
    have z10 : fourViewExp ce iM iH (fun z σR WM _ =>
        if (ce.obs z (putTwo z hne σR WM ∅)).fst iH = false ∧
            (ce.obs z (putTwo z hne σR WM ∅)).fst iM = true then
          (if (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) -
          (if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl pa) then 1 else 0) -
          (if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl pu) then 1 else 0)
        else 0) =
        A10 -
        fourViewExp ce iM iH (fun z σR WM _ =>
          if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl pa) then 1 else 0) -
        fourViewExp ce iM iH (fun z σR WM _ =>
          if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl pu) then 1 else 0) := by
      have hcongr : fourViewExp ce iM iH (fun z σR WM _ =>
          if (ce.obs z (putTwo z hne σR WM ∅)).fst iH = false ∧
              (ce.obs z (putTwo z hne σR WM ∅)).fst iM = true then
            (if (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) -
            (if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl pa) then 1 else 0) -
            (if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl pu) then 1 else 0)
          else 0) =
          fourViewExp ce iM iH (fun z σR WM _ =>
            (if (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) -
            (if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl pa) then 1 else 0) -
            (if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl pu) then 1 else 0)) :=
        fourViewExp_congr ce fun z σR WM _ hWM _ => by
          rw [obs_guard_putTwo_iM, obs_guard_putTwo_iH]
          exact ite_eq_left ⟨rfl, by simpa using hWM⟩
      rw [hcongr, fourViewExp_sub, fourViewExp_sub]
    rw [z00, z01, z11, z10]; ring
  rw [hterm1] at hexp_le
  linarith only [hexp_le, hmMa, hmMu, hHu]

open Classical in
/-- Upper bound on `P(a, v) - P(M, v)` in terms of `A00, A01` for `fourView_ineq3_dir`. -/
private lemma fourView_ineq3_up {t : Fin m → ℝ} (ce : ContactExperiment m L t)
    {iM iH : Fin m} (hne : iM ≠ iH) {ε : ℝ} (htM : 0 < t iM) (htH : 0 < t iH) (pa pv : L)
    (hMa : ce.exp (fun o => if o.fst iM = true ∧ ¬o.snd (.inr iM) (.inl pa) then 1 else 0) ≤
      6 * ε ^ 6) :
    ce.exp (fun o => if o.snd (.inl pa) (.inl pv) then 1 else 0) -
      ce.exp (fun o => if o.snd (.inr iM) (.inl pv) then 1 else 0) ≤
      (1 - t iM) * ((1 - t iH) *
        (fourViewExp ce iM iH fun z σR _ _ =>
          if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) +
        t iH * (fourViewExp ce iM iH fun z σR _ WH =>
          if (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0)) +
      6 * ε ^ 6 := by
  set x := t iM
  set y := t iH
  set A00 := fourViewExp ce iM iH fun z σR _ _ =>
    if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0
  set A01 := fourViewExp ce iM iH fun z σR _ WH =>
    if (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0
  have hpw : ∀ z σ,
      (if (ce.obs z σ).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) -
      (if (ce.obs z σ).snd (.inr iM) (.inl pv) then 1 else 0) ≤
      (if (ce.obs z σ).fst iM = false ∧ (ce.obs z σ).snd (.inl pa) (.inl pv) then 1 else 0) +
      (if (ce.obs z σ).fst iM = true ∧ ¬(ce.obs z σ).snd (.inr iM) (.inl pa) then 1 else 0) :=
    fun z σ => by
      cases hM : (ce.obs z σ).fst iM
      · have hiso := ce_inactive_mark_iso ce z σ hM pv
        simp [hiso]
      · by_cases h1 : (ce.obs z σ).snd (.inr iM) (.inl pa)
        · by_cases h2 : (ce.obs z σ).snd (.inl pa) (.inl pv)
          · have hMv : (ce.obs z σ).snd (.inr iM) (.inl pv) := Setoid.trans' _ h1 h2
            simp [h1, h2, hMv]
          · simp [h1, h2]; split_ifs <;> norm_num
        · simp [h1]; split_ifs <;> norm_num
  have hexp_le : ce.exp (fun o => if o.snd (.inl pa) (.inl pv) then 1 else 0) -
      ce.exp (fun o => if o.snd (.inr iM) (.inl pv) then 1 else 0) ≤
      ce.exp (fun o => if o.fst iM = false ∧ o.snd (.inl pa) (.inl pv) then 1 else 0) +
      ce.exp (fun o => if o.fst iM = true ∧ ¬o.snd (.inr iM) (.inl pa) then 1 else 0) := by
    rw [← ce_exp_sub, ← ce_exp_add]
    exact ce.envExp_mono fun z => bernExp_mono (ce.isBias_siteBias z) fun σ => hpw z σ
  have hterm : ce.exp (fun o => if o.fst iM = false ∧ o.snd (.inl pa) (.inl pv)
    then (1 : ℝ) else 0) =
      (1 - x) * ((1 - y) * A00 + y * A01) := by
    change ce.envExp (fun z => bernExp (ce.siteBias z) fun σ => _) = _
    rw [ce_envExp_bernExp_eq_fourView ce hne htM htH]
    have e00 : fourViewExp ce iM iH (fun z σR _ _ =>
        if (ce.obs z (putTwo z hne σR ∅ ∅)).fst iM = false ∧
            (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) = A00 :=
      fourViewExp_congr ce fun z σR _ _ _ _ => by simp [obs_guard_putTwo_iM]
    have e01 : fourViewExp ce iM iH (fun z σR _ WH =>
        if (ce.obs z (putTwo z hne σR ∅ WH)).fst iM = false ∧
            (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) = A01 :=
      fourViewExp_congr ce fun z σR _ WH _ _ => by simp [obs_guard_putTwo_iM]
    have z10 : fourViewExp ce iM iH (fun z σR WM _ =>
        if (ce.obs z (putTwo z hne σR WM ∅)).fst iM = false ∧
            (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) = 0 :=
      (fourViewExp_congr ce fun z σR WM _ hWM _ => by simp [obs_guard_putTwo_iM, hWM]).trans
        (fourViewExp_zero ce iM iH)
    have z11 : fourViewExp ce iM iH (fun z σR WM WH =>
        if (ce.obs z (putTwo z hne σR WM WH)).fst iM = false ∧
            (ce.obs z (putTwo z hne σR WM WH)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) = 0 :=
      (fourViewExp_congr ce fun z σR WM WH hWM _ => by simp [obs_guard_putTwo_iM, hWM]).trans
        (fourViewExp_zero ce iM iH)
    rw [e00, e01, z10, z11]; ring
  rw [hterm] at hexp_le
  linarith only [hexp_le, hMa]

open Classical in
/-- Generic one-direction inequality `(3)` for two distinct ports `iM ≠ iH` in a contact
experiment: from the residual `(1)` and active-mark miss bounds `≤ 6 ε^6`, deduce
`Δ_1 A_v ≤ y Δ_2 A_v + ε^4`. -/
lemma fourView_ineq3_dir {t : Fin m → ℝ} (ce : ContactExperiment m L t)
    {iM iH : Fin m} (hne : iM ≠ iH) {r ε : ℝ} (hr0 : 0 < r) (hε0 : 0 < ε)
    (htM : 0 < t iM) (htH : 0 < t iH) (htM1 : t iM ≤ 1 / 8) (htH1 : t iH ≤ 1 / 8)
    (hdenom : r ^ 2 / 2 ≤ (1 - t iM) * t iM * (1 - t iH))
    (h34 : 34 * ε ^ 6 ≤ (r ^ 2 / 2) * ε ^ 4)
    (pa pu pv : L)
    (hMa : ce.exp (fun o => if o.fst iM = true ∧ ¬o.snd (.inr iM) (.inl pa)
      then 1 else 0) ≤ 6 * ε ^ 6)
    (hMu : ce.exp (fun o => if o.fst iM = true ∧ ¬o.snd (.inr iM) (.inl pu)
      then 1 else 0) ≤ 6 * ε ^ 6)
    (hHu : ce.exp (fun o => if o.fst iH = true ∧ ¬o.snd (.inr iH) (.inl pu)
      then 1 else 0) ≤ 6 * ε ^ 6)
    (hres : |(1 - t iM) *
        (ce.exp (fun o => if o.snd (.inl pu) (.inl pv) then 1 else 0) -
          ce.exp (fun o => if o.snd (.inr iH) (.inl pv) then 1 else 0)) -
      t iM * (1 - t iH) *
        (ce.exp (fun o => if o.snd (.inl pa) (.inl pv) then 1 else 0) -
          ce.exp (fun o => if o.snd (.inr iM) (.inl pv) then 1 else 0))| ≤ 10 * ε ^ 6) :
    let A00 := fourViewExp ce iM iH fun z σR _ _ =>
      if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0
    let A10 := fourViewExp ce iM iH fun z σR WM _ =>
      if (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0
    let A01 := fourViewExp ce iM iH fun z σR _ WH =>
      if (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0
    A10 - A00 ≤ t iH * (A01 - A00) + ε ^ 4 := by
  dsimp only
  set x := t iM
  set y := t iH
  set A00 := fourViewExp ce iM iH fun z σR _ _ =>
    if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0
  set A10 := fourViewExp ce iM iH fun z σR WM _ =>
    if (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0
  set A01 := fourViewExp ce iM iH fun z σR _ WH =>
    if (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0
  have hx1 : x ≤ 1 := htM1.trans (by norm_num)
  have hy1 : y ≤ 1 := htH1.trans (by norm_num)
  have hlow := fourView_ineq3_low ce hne htM htH hx1 hy1 pa pu pv hMa hMu hHu
  have hup := fourView_ineq3_up ce hne htM htH pa pv hMa
  -- 3. Combine with residual `(1)` and divide by `(1 - x) * x * (1 - y) ≥ r^2 / 2`
  have hL2 := (abs_le.1 hres).2
  have h1x : 0 ≤ 1 - x := by linarith only [hx1]
  have hxy : 0 ≤ x * (1 - y) := mul_nonneg htM.le (by linarith only [hy1])
  have hxy1 : x * (1 - y) ≤ 1 := by nlinarith only [htM, hx1, htH, hy1]
  have h1 : (1 - x) * (x * (1 - y) * A10 - 18 * ε ^ 6) ≤
      (1 - x) * (ce.exp (fun o => if o.snd (.inl pu) (.inl pv) then 1 else 0) -
        ce.exp (fun o => if o.snd (.inr iH) (.inl pv) then 1 else 0)) :=
    mul_le_mul_of_nonneg_left hlow h1x
  have h2 : x * (1 - y) * (ce.exp (fun o => if o.snd (.inl pa) (.inl pv) then 1 else 0) -
        ce.exp (fun o => if o.snd (.inr iM) (.inl pv) then 1 else 0)) ≤
      x * (1 - y) * ((1 - x) * ((1 - y) * A00 + y * A01) + 6 * ε ^ 6) :=
    mul_le_mul_of_nonneg_left hup hxy
  have he6 : 0 ≤ ε ^ 6 := pow_nonneg hε0.le 6
  have hmul18 : (1 - x) * (18 * ε ^ 6) ≤ 18 * ε ^ 6 := by nlinarith only [htM, he6]
  have hmul6 : x * (1 - y) * (6 * ε ^ 6) ≤ 6 * ε ^ 6 := by nlinarith only [hxy1, he6]
  have hident : (1 - x) * (x * (1 - y) * A10) -
      x * (1 - y) * ((1 - x) * ((1 - y) * A00 + y * A01)) =
      (1 - x) * x * (1 - y) * ((A10 - A00) - y * (A01 - A00)) := by ring
  have hprod_le : (1 - x) * x * (1 - y) * ((A10 - A00) - y * (A01 - A00)) ≤ 34 * ε ^ 6 := by
    have hstep : (1 - x) * (x * (1 - y) * A10) -
        x * (1 - y) * ((1 - x) * ((1 - y) * A00 + y * A01)) ≤
        10 * ε ^ 6 + (1 - x) * (18 * ε ^ 6) + x * (1 - y) * (6 * ε ^ 6) := by
      linarith only [hL2, h1, h2]
    rw [hident] at hstep
    linarith only [hstep, hmul18, hmul6]
  nlinarith only [hprod_le, hdenom, h34, pow_pos hr0 2, pow_nonneg hε0.le 4]

open Classical in
/-- Cross-endpoint single-port increment bound via `siteConn_single_add_le`:
`Δ_1 B_v ≤ miss(M, a) + Δ_1 A_b + Δ_1 A_v`. -/
lemma fourView_cross_M_le {t : Fin m → ℝ} (ce : ContactExperiment m L t)
    {iM iH : Fin m} (hne : iM ≠ iH) (htM : 0 ≤ t iM) (htH : 0 ≤ t iH) (pa pb pv : L) :
    fourViewExp ce iM iH (fun z σR WM _ =>
      if (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pb) (.inl pv) then (1 : ℝ) else 0) -
    fourViewExp ce iM iH (fun z σR _ _ =>
      if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pb) (.inl pv) then (1 : ℝ) else 0) ≤
    fourViewExp ce iM iH (fun z σR WM _ =>
      if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl pa) then (1 : ℝ) else 0) +
    (fourViewExp ce iM iH (fun z σR WM _ =>
      if (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pa) (.inl pb) then (1 : ℝ) else 0) -
     fourViewExp ce iM iH (fun z σR _ _ =>
      if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa) (.inl pb) then (1 : ℝ) else 0)) +
    (fourViewExp ce iM iH (fun z σR WM _ =>
      if (ce.obs z (putTwo z hne σR WM ∅)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) -
     fourViewExp ce iM iH (fun z σR _ _ =>
      if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0)) := by
  simp only [← fourViewExp_sub, ← fourViewExp_add]
  refine fourViewExp_mono ce htM htH fun z σR WM _ _ _ => ?_
  set c0 := putTwo z hne σR ∅ ∅
  set c1 := putTwo z hne σR WM ∅
  have hle01 : c0 ≤ c1 := fun ⟨i, s⟩ => by
    by_cases hiM : i = iM
    · subst hiM; simp [c0, c1, putTwo_iM]
    · by_cases hiH : i = iH
      · subst hiH; simp [c0, c1, putTwo_iH]
      · simp [c0, c1, putTwo_other z hne _ _ _ i s hiM hiH]
  have hm := (ce.obs_mono z hle01).2
  by_cases hMa : (ce.obs z c1).snd (.inr iM) (.inl pa)
  · by_cases hbv1 : (ce.obs z c1).snd (.inl pb) (.inl pv)
    · by_cases hbv0 : (ce.obs z c0).snd (.inl pb) (.inl pv)
      · simp only [hMa, not_true_eq_false, hbv1, hbv0, ↓reduceIte, sub_self, zero_add]
        by_cases p1 : (ce.obs z c0).snd (.inl pa) (.inl pb) <;>
          by_cases p2 : (ce.obs z c0).snd (.inl pa) (.inl pv)
        · simp [p1, p2, hm p1, hm p2]
        · simp [p1, p2, hm p1]; split_ifs <;> norm_num
        · simp [p1, p2, hm p2]; split_ifs <;> norm_num
        · simp [p1, p2]; split_ifs <;> norm_num
      · have hconn := siteConn_single_add_le ce z (σ₀ := c0) (σ₁ := c1) (i₀ := iM) (a := pa)
          (fun ⟨i, s⟩ hu => by
            by_cases hiH : i = iH
            · subst hiH; simp [c0, c1, putTwo_iH]
            · simp [c0, c1, putTwo_other z hne _ _ _ i s hu hiH])
          (fun s => by simp [c0, putTwo_iM]) hMa (.inl (.inl pb)) (.inl (.inl pv)) hbv1
        rcases hconn with h0 | ⟨hbA, hvA⟩
        · exact absurd h0 hbv0
        · have hab1 : (ce.obs z c1).snd (.inl pa) (.inl pb) := (ce.obs z c1).snd.symm' hbA
          have hav1 : (ce.obs z c1).snd (.inl pa) (.inl pv) := (ce.obs z c1).snd.symm' hvA
          have hnb : ¬((ce.obs z c0).snd (.inl pa) (.inl pb) ∧
              (ce.obs z c0).snd (.inl pa) (.inl pv)) := fun ⟨h1, h2⟩ =>
            hbv0 (Setoid.trans' _ (Setoid.symm' _ h1) h2)
          simp only [hMa, not_true_eq_false, hbv1, hbv0, hab1, hav1, ↓reduceIte, sub_zero, zero_add]
          by_cases h1 : (ce.obs z c0).snd (.inl pa) (.inl pb)
          · have h2 : ¬(ce.obs z c0).snd (.inl pa) (.inl pv) := fun h2 => hnb ⟨h1, h2⟩
            simp [h1, h2]
          · simp [h1]; split_ifs <;> norm_num
    · have hbv0 : ¬(ce.obs z c0).snd (.inl pb) (.inl pv) := fun h0 => hbv1 (hm h0)
      simp only [hMa, not_true_eq_false, hbv1, hbv0, ↓reduceIte, sub_self, zero_add]
      by_cases p1 : (ce.obs z c0).snd (.inl pa) (.inl pb) <;>
        by_cases p2 : (ce.obs z c0).snd (.inl pa) (.inl pv)
      · simp [p1, p2, hm p1, hm p2]
      · simp [p1, p2, hm p1]; split_ifs <;> norm_num
      · simp [p1, p2, hm p2]; split_ifs <;> norm_num
      · simp [p1, p2]; split_ifs <;> norm_num
  · simp only [hMa, not_false_eq_true, ↓reduceIte]
    have h1 : (0 : ℝ) ≤ (if (ce.obs z c1).snd (.inl pa) (.inl pb) then 1 else 0) -
        (if (ce.obs z c0).snd (.inl pa) (.inl pb) then 1 else 0) := by
      by_cases h : (ce.obs z c0).snd (.inl pa) (.inl pb)
      · simp [h, hm h]
      · simp [h]; split_ifs <;> norm_num
    have h2 : (0 : ℝ) ≤ (if (ce.obs z c1).snd (.inl pa) (.inl pv) then 1 else 0) -
        (if (ce.obs z c0).snd (.inl pa) (.inl pv) then 1 else 0) := by
      by_cases h : (ce.obs z c0).snd (.inl pa) (.inl pv)
      · simp [h, hm h]
      · simp [h]; split_ifs <;> norm_num
    have h3 : (if (ce.obs z c1).snd (.inl pb) (.inl pv) then (1 : ℝ) else 0) -
        (if (ce.obs z c0).snd (.inl pb) (.inl pv) then 1 else 0) ≤ 1 := by
      split_ifs <;> norm_num
    linarith only [h1, h2, h3]

open Classical in
/-- Symmetric cross-endpoint single-port increment bound for port `iH`:
`Δ_2 A_v ≤ miss(H, b) + Δ_2 A_b + Δ_2 B_v`. -/
lemma fourView_cross_H_le {t : Fin m → ℝ} (ce : ContactExperiment m L t)
    {iM iH : Fin m} (hne : iM ≠ iH) (htM : 0 ≤ t iM) (htH : 0 ≤ t iH) (pa pb pv : L) :
    fourViewExp ce iM iH (fun z σR _ WH =>
      if (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) -
    fourViewExp ce iM iH (fun z σR _ _ =>
      if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) ≤
    fourViewExp ce iM iH (fun z σR _ WH =>
      if ¬(ce.obs z (putTwo z hne σR ∅ WH)).snd (.inr iH) (.inl pb) then (1 : ℝ) else 0) +
    (fourViewExp ce iM iH (fun z σR _ WH =>
      if (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inl pa) (.inl pb) then (1 : ℝ) else 0) -
     fourViewExp ce iM iH (fun z σR _ _ =>
      if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pa) (.inl pb) then (1 : ℝ) else 0)) +
    (fourViewExp ce iM iH (fun z σR _ WH =>
      if (ce.obs z (putTwo z hne σR ∅ WH)).snd (.inl pb) (.inl pv) then (1 : ℝ) else 0) -
     fourViewExp ce iM iH (fun z σR _ _ =>
      if (ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inl pb) (.inl pv) then (1 : ℝ) else 0)) := by
  simp only [← fourViewExp_sub, ← fourViewExp_add]
  refine fourViewExp_mono ce htM htH fun z σR _ WH _ _ => ?_
  set c0 := putTwo z hne σR ∅ ∅
  set c1 := putTwo z hne σR ∅ WH
  have hle01 : c0 ≤ c1 := fun ⟨i, s⟩ => by
    by_cases hiH : i = iH
    · subst hiH; simp [c0, c1, putTwo_iH]
    · by_cases hiM : i = iM
      · subst hiM; simp [c0, c1, putTwo_iM]
      · simp [c0, c1, putTwo_other z hne _ _ _ i s hiM hiH]
  have hm := (ce.obs_mono z hle01).2
  by_cases hHb : (ce.obs z c1).snd (.inr iH) (.inl pb)
  · by_cases hav1 : (ce.obs z c1).snd (.inl pa) (.inl pv)
    · by_cases hav0 : (ce.obs z c0).snd (.inl pa) (.inl pv)
      · simp only [hHb, not_true_eq_false, hav1, hav0, ↓reduceIte, sub_self, zero_add]
        by_cases p1 : (ce.obs z c0).snd (.inl pa) (.inl pb) <;>
          by_cases p2 : (ce.obs z c0).snd (.inl pb) (.inl pv)
        · simp [p1, p2, hm p1, hm p2]
        · simp [p1, p2, hm p1]; split_ifs <;> norm_num
        · simp [p1, p2, hm p2]; split_ifs <;> norm_num
        · simp [p1, p2]; split_ifs <;> norm_num
      · have hconn := siteConn_single_add_le ce z (σ₀ := c0) (σ₁ := c1) (i₀ := iH) (a := pb)
          (fun ⟨i, s⟩ hu => by
            by_cases hiM : i = iM
            · subst hiM; simp [c0, c1, putTwo_iM]
            · simp [c0, c1, putTwo_other z hne _ _ _ i s hiM hu])
          (fun s => by simp [c0, putTwo_iH]) hHb (.inl (.inl pa)) (.inl (.inl pv)) hav1
        rcases hconn with h0 | ⟨haB, hvB⟩
        · exact absurd h0 hav0
        · have hab1 : (ce.obs z c1).snd (.inl pa) (.inl pb) := haB
          have hbv1 : (ce.obs z c1).snd (.inl pb) (.inl pv) := (ce.obs z c1).snd.symm' hvB
          have hnb : ¬((ce.obs z c0).snd (.inl pa) (.inl pb) ∧
              (ce.obs z c0).snd (.inl pb) (.inl pv)) := fun ⟨h1, h2⟩ =>
            hav0 (Setoid.trans' _ h1 h2)
          simp only [hHb, not_true_eq_false, hav1, hav0, hab1, hbv1, ↓reduceIte, sub_zero, zero_add]
          by_cases h1 : (ce.obs z c0).snd (.inl pa) (.inl pb)
          · have h2 : ¬(ce.obs z c0).snd (.inl pb) (.inl pv) := fun h2 => hnb ⟨h1, h2⟩
            simp [h1, h2]
          · simp [h1]; split_ifs <;> norm_num
    · have hav0 : ¬(ce.obs z c0).snd (.inl pa) (.inl pv) := fun h0 => hav1 (hm h0)
      simp only [hHb, not_true_eq_false, hav1, hav0, ↓reduceIte, sub_self, zero_add]
      by_cases p1 : (ce.obs z c0).snd (.inl pa) (.inl pb) <;>
        by_cases p2 : (ce.obs z c0).snd (.inl pb) (.inl pv)
      · simp [p1, p2, hm p1, hm p2]
      · simp [p1, p2, hm p1]; split_ifs <;> norm_num
      · simp [p1, p2, hm p2]; split_ifs <;> norm_num
      · simp [p1, p2]; split_ifs <;> norm_num
  · simp only [hHb, not_false_eq_true, ↓reduceIte]
    have h1 : (0 : ℝ) ≤ (if (ce.obs z c1).snd (.inl pa) (.inl pb) then 1 else 0) -
        (if (ce.obs z c0).snd (.inl pa) (.inl pb) then 1 else 0) := by
      by_cases h : (ce.obs z c0).snd (.inl pa) (.inl pb)
      · simp [h, hm h]
      · simp [h]; split_ifs <;> norm_num
    have h2 : (0 : ℝ) ≤ (if (ce.obs z c1).snd (.inl pb) (.inl pv) then 1 else 0) -
        (if (ce.obs z c0).snd (.inl pb) (.inl pv) then 1 else 0) := by
      by_cases h : (ce.obs z c0).snd (.inl pb) (.inl pv)
      · simp [h, hm h]
      · simp [h]; split_ifs <;> norm_num
    have h3 : (if (ce.obs z c1).snd (.inl pa) (.inl pv) then (1 : ℝ) else 0) -
        (if (ce.obs z c0).snd (.inl pa) (.inl pv) then 1 else 0) ≤ 1 := by
      split_ifs <;> norm_num
    linarith only [h1, h2, h3]

/-- Swapping the two ports `iM ≠ iH` in `fourViewExp` for a function of `putTwo`. -/
lemma fourViewExp_swap {t : Fin m → ℝ} (ce : ContactExperiment m L t)
    {iM iH : Fin m} (hne : iM ≠ iH)
    (F : (z : ce.Env) → (ce.SiteIdx z → Bool) → ℝ)
    (selM : (z : ce.Env) → Finset (Fin (ce.numSites z iM)) → Finset (Fin (ce.numSites z iM)))
    (selH : (z : ce.Env) → Finset (Fin (ce.numSites z iH)) → Finset (Fin (ce.numSites z iH))) :
    fourViewExp ce iH iM (fun z σR WH WM => F z (putTwo z hne.symm σR (selH z WH) (selM z WM))) =
      fourViewExp ce iM iH (fun z σR WM WH => F z (putTwo z hne σR (selM z WM) (selH z WH))) := by
  unfold fourViewExp
  simp only [lawExp_apply]
  refine congrArg ce.envExp (funext fun z => ?_)
  let eIdx : {u : ce.SiteIdx z // u.fst ≠ iH ∧ u.fst ≠ iM} ≃
      {u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} :=
    { toFun := fun ⟨u, h1, h2⟩ => ⟨u, h2, h1⟩
      invFun := fun ⟨u, h1, h2⟩ => ⟨u, h2, h1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eR : ({u : ce.SiteIdx z // u.fst ≠ iH ∧ u.fst ≠ iM} → Bool) ≃
      ({u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → Bool) :=
    Equiv.arrowCongr eIdx (Equiv.refl Bool)
  rw [bernExp, bernExp, ← Equiv.sum_comp eR.symm]
  refine sum_congr rfl fun σR _ => ?_
  have hwt : bernWeight (fun u : {u : ce.SiteIdx z // u.fst ≠ iH ∧ u.fst ≠ iM} =>
    ce.siteBias z u.val)
      (eR.symm σR) =
      bernWeight (fun u : {u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} =>
        ce.siteBias z u.val) σR := by
    rw [bernWeight, bernWeight]
    exact Fintype.prod_equiv eIdx _ _ fun u => rfl
  rw [hwt]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun WM _ => sum_congr rfl fun WH _ => ?_
  have hcfg : putTwo z hne.symm (eR.symm σR) (selH z WH) (selM z WM) =
      putTwo z hne σR (selM z WM) (selH z WH) := funext fun ⟨i, s⟩ => by
    by_cases hM : i = iM
    · subst hM; simp [putTwo_iM, putTwo_iH]
    · by_cases hH : i = iH
      · subst hH; simp [putTwo_iM, putTwo_iH]
      · rw [putTwo_other z hne.symm _ _ _ i s hH hM, putTwo_other z hne _ _ _ i s hM hH]
        rfl
  rw [hcfg, mul_comm (ce.activeWordProb z iH WH)]

end Percolation.SiteStars
