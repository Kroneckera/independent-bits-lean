/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Contact.AdjustRates
public import Percolation.Undecidability.Pair.SiteMain.Sound.Roles

/-!
# Controlling covariance after adjusting the port rates

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws PosetLaws.Laws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

private lemma condPatternExp_one_sub {m : ℕ} {L : Type*} {t : Fin m → ℝ}
    (ce : ContactExperiment m L t) (ht : ∀ i, 0 < t i) (S : Finset (Fin m))
    (φ : PortObs m L → ℝ) (z : ce.Env) :
    ce.condPatternExp S (fun y => 1 - φ y) z = 1 - ce.condPatternExp S φ z := by
  unfold ContactExperiment.condPatternExp
  have hw_sum : ∑ W : (i : Fin m) → Finset (Fin (ce.numSites z i)),
      ∏ i, ce.activeWordProb z i (W i) = 1 := by
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun i _ => ce.sum_activeWordProb z i (ht i)
  simp only [mul_sub, mul_one, sum_sub_distrib, hw_sum]

private lemma envCov_perturb_le {m : ℕ} {L : Type*} {t : Fin m → ℝ}
    (ce : ContactExperiment m L t) {F F' G G' : ce.Env → ℝ} {η : ℝ}
    (_hF : ∀ z, |F z| ≤ 1) (hG : ∀ z, |G z| ≤ 1) (hF' : ∀ z, |F' z| ≤ 1) (_hG' : ∀ z, |G' z| ≤ 1)
    (hdF : ∀ z, |F z - F' z| ≤ η) (hdG : ∀ z, |G z - G' z| ≤ η) :
    |ce.envCov F G - ce.envCov F' G'| ≤ 4 * η := by
  unfold ContactExperiment.envCov
  have h1 : |ce.envExp (fun z => F z * G z) - ce.envExp (fun z => F' z * G' z)| ≤ 2 * η := by
    rw [← ce.envExp_sub]
    refine (ce.abs_envExp_le _).trans ?_
    calc ce.envExp (fun z => |F z * G z - F' z * G' z|)
        ≤ ce.envExp (fun _ => 2 * η) := ce.envExp_mono fun z => by
          have hs : F z * G z - F' z * G' z = (F z - F' z) * G z + F' z * (G z - G' z) := by ring
          rw [hs]
          have ha : |(F z - F' z) * G z| ≤ η := by
            rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hG z)).trans (hdF z)
          have hb : |F' z * (G z - G' z)| ≤ η := by
            rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hF' z)).trans (hdG z)
          exact (abs_add_le _ _).trans (by linarith only [ha, hb])
      _ = 2 * η := ce.envExp_const _
  have hE1 : |ce.envExp F - ce.envExp F'| ≤ η := by
    rw [← ce.envExp_sub]
    exact (ce.abs_envExp_le _).trans ((ce.envExp_mono hdF).trans_eq (ce.envExp_const η))
  have hE2 : |ce.envExp G - ce.envExp G'| ≤ η := by
    rw [← ce.envExp_sub]
    exact (ce.abs_envExp_le _).trans ((ce.envExp_mono hdG).trans_eq (ce.envExp_const η))
  have hEF' : |ce.envExp F'| ≤ 1 :=
    (ce.abs_envExp_le _).trans ((ce.envExp_mono hF').trans_eq (ce.envExp_const 1))
  have hEG : |ce.envExp G| ≤ 1 :=
    (ce.abs_envExp_le _).trans ((ce.envExp_mono hG).trans_eq (ce.envExp_const 1))
  have h2 : |ce.envExp F * ce.envExp G - ce.envExp F' * ce.envExp G'| ≤ 2 * η := by
    have hs : ce.envExp F * ce.envExp G - ce.envExp F' * ce.envExp G' =
        (ce.envExp F - ce.envExp F') * ce.envExp G +
          ce.envExp F' * (ce.envExp G - ce.envExp G') := by ring
    rw [hs]
    have ha : |(ce.envExp F - ce.envExp F') * ce.envExp G| ≤ η := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hEG).trans hE1
    have hb : |ce.envExp F' * (ce.envExp G - ce.envExp G')| ≤ η := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hEF').trans hE2
    exact (abs_add_le _ _).trans (by linarith only [ha, hb])
  have hsplit : ce.envExp (fun z => F z * G z) - ce.envExp F * ce.envExp G -
      (ce.envExp (fun z => F' z * G' z) - ce.envExp F' * ce.envExp G') =
      (ce.envExp (fun z => F z * G z) - ce.envExp (fun z => F' z * G' z)) -
        (ce.envExp F * ce.envExp G - ce.envExp F' * ce.envExp G') := by ring
  rw [hsplit]
  exact (abs_sub _ _).trans (by linarith only [h1, h2])

private lemma pattern_lower_bound {a s : ℝ} (hp : RulerParams a s) {t : Fin 18 → ℝ}
    (ht_close : ∀ i, |t i - a ^ 2| ≤ a ^ 480 / 500) :
    ∀ S : Finset (Fin 18), a ^ 36 / (2 : ℝ) ^ 19 ≤ patternProb t S := by
  have ha2_sm : a ^ 2 ≤ (1000000 : ℝ)⁻¹ := a_pow_le_inv_million hp (by omega)
  have ht_ge_half : ∀ i, a ^ 2 / 2 ≤ t i := fun i => by
    have h1 := (abs_le.1 (ht_close i)).1
    have h480 : a ^ 480 ≤ a ^ 2 * a ^ 2 := by
      rw [← pow_add]; exact a_pow_le_pow hp (by omega)
    nlinarith only [h1, h480, ha2_sm, sq_pos_of_pos hp.a_pos]
  have ht_le_two : ∀ i, t i ≤ 2 * a ^ 2 := fun i => by
    have h2 := (abs_le.1 (ht_close i)).2
    have h480 : a ^ 480 ≤ a ^ 2 * a ^ 2 := by
      rw [← pow_add]; exact a_pow_le_pow hp (by omega)
    nlinarith only [h2, h480, ha2_sm, sq_pos_of_pos hp.a_pos]
  have h1mt_ge : ∀ i, (1 - 2 * a ^ 2 : ℝ) ≤ 1 - t i := fun i => by linarith only [ht_le_two i]
  intro S
  unfold patternProb
  have h1 : (a ^ 2 / 2) ^ S.card ≤ ∏ i ∈ S, t i := by
    rw [← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => div_nonneg (sq_nonneg a) (by norm_num))
      fun i _ => ht_ge_half i
  have h2 : (1 - 2 * a ^ 2) ^ Sᶜ.card ≤ ∏ i ∈ Sᶜ, (1 - t i) := by
    rw [← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by linarith only [ha2_sm]) fun i _ => h1mt_ge i
  have h1_le1 : a ^ 2 / 2 ≤ 1 := by linarith only [ha2_sm]
  have hS_le : S.card ≤ 18 := (card_le_univ S).trans_eq (Fintype.card_fin 18)
  have hSc_le : Sᶜ.card ≤ 18 := (card_le_univ Sᶜ).trans_eq (Fintype.card_fin 18)
  have h1' : (a ^ 2 / 2) ^ 18 ≤ (a ^ 2 / 2) ^ S.card :=
    pow_le_pow_of_le_one (div_nonneg (sq_nonneg a) (by norm_num)) h1_le1 hS_le
  have h2' : (1 / 2 : ℝ) ≤ (1 - 2 * a ^ 2) ^ Sᶜ.card := by
    have hbern : 1 - (Sᶜ.card : ℝ) * (2 * a ^ 2) ≤ (1 - 2 * a ^ 2) ^ Sᶜ.card := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (by linarith only [ha2_sm] : (-2 : ℝ) ≤ -(2 *
        a ^ 2)) Sᶜ.card
    have hscR : (Sᶜ.card : ℝ) ≤ 18 := by exact_mod_cast hSc_le
    nlinarith only [hbern, hscR, ha2_sm, sq_nonneg a]
  have hmul := mul_le_mul (h1'.trans h1) (h2'.trans h2) (by norm_num)
    (prod_nonneg fun i _ => (div_nonneg (sq_nonneg a) (by norm_num)).trans (ht_ge_half i))
  have heq : (a ^ 2 / 2) ^ 18 * (1 / 2 : ℝ) = a ^ 36 / (2 : ℝ) ^ 19 := by
    rw [div_pow, ← pow_mul]; ring
  linarith only [hmul, heq]

/-- Rate adjustment preserves the required lower covariance bound for the two views. -/
lemma envCov_adjustRates_ge_neg_a {L : Type*} {a s : ℝ} (hp : RulerParams a s)
    {t : Fin 18 → ℝ} (ce₀ : ContactExperiment 18 L t)
    (ht_close : ∀ i : Fin 18, |t i - a ^ 2| ≤ a ^ 480 / 500)
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) (2 / 3))
    (ht' : ∀ _ : Fin 18, a ^ 2 ∈ Set.Icc (0 : ℝ) (2 / 3))
    (hassoc : ∀ (S₁ S₂ : Finset (Fin 18)) (φ ψ : PortObs 18 L → ℝ),
      Monotone φ → Monotone ψ →
      (∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) → (∀ y, ψ y ∈ Set.Icc (0 : ℝ) 1) →
      -4 * (10000 * (18 : ℝ) ^ 2 * a ^ 80) ≤
        patternProb t S₁ * patternProb t S₂ *
          ce₀.envCov (ce₀.condPatternExp S₁ φ) (ce₀.condPatternExp S₂ ψ))
    (S₁ S₂ : Finset (Fin 18)) {φ ψ : PortObs 18 L → ℝ}
    (hmono : (Monotone φ ∧ Monotone ψ) ∨ (Antitone φ ∧ Antitone ψ))
    (hφ : ∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) (hψ : ∀ y, ψ y ∈ Set.Icc (0 : ℝ) 1) :
    let ce := ce₀.adjustRates ht ht'
    (-a) ≤ ce.envCov (ce.condPatternExp S₁ φ) (ce.condPatternExp S₂ ψ) := by
  dsimp only
  set ce := ce₀.adjustRates ht ht'
  have ha_sm := a_le_inv_million hp
  have ha2_sm : a ^ 2 ≤ (1000000 : ℝ)⁻¹ := a_pow_le_inv_million hp (by omega)
  have ht_pos : ∀ i, 0 < t i := fun i => by
    have h1 := (abs_le.1 (ht_close i)).1
    have h480 : a ^ 480 ≤ a ^ 2 * a ^ 2 := by
      rw [← pow_add]; exact a_pow_le_pow hp (by omega)
    nlinarith only [h1, h480, ha2_sm, sq_pos_of_pos hp.a_pos]
  have hpat_ge := pattern_lower_bound hp ht_close
  -- Bound `ce₀.envCov` directly (handling both monotone and antitone)
  have hcov0_mul : -4 * (10000 * (18 : ℝ) ^ 2 * a ^ 80) ≤
      patternProb t S₁ * patternProb t S₂ *
        ce₀.envCov (ce₀.condPatternExp S₁ φ) (ce₀.condPatternExp S₂ ψ) := by
    rcases hmono with ⟨hφm, hψm⟩ | ⟨hφa, hψa⟩
    · exact hassoc S₁ S₂ φ ψ hφm hψm hφ hψ
    · have h1m : Monotone (fun y => 1 - φ y) := fun y₁ y₂ h => by linarith [hφa h]
      have h2m : Monotone (fun y => 1 - ψ y) := fun y₁ y₂ h => by linarith [hψa h]
      have h1b : ∀ y, 1 - φ y ∈ Set.Icc (0 : ℝ) 1 := fun y =>
        ⟨by linarith [(hφ y).2], by linarith [(hφ y).1]⟩
      have h2b : ∀ y, 1 - ψ y ∈ Set.Icc (0 : ℝ) 1 := fun y =>
        ⟨by linarith [(hψ y).2], by linarith [(hψ y).1]⟩
      have h := hassoc S₁ S₂ _ _ h1m h2m h1b h2b
      have hf1 : ce₀.condPatternExp S₁ (fun y => 1 - φ y) =
          fun z => -ce₀.condPatternExp S₁ φ z + 1 := funext fun z => by
        rw [condPatternExp_one_sub ce₀ ht_pos]; ring
      have hf2 : ce₀.condPatternExp S₂ (fun y => 1 - ψ y) =
          fun z => -ce₀.condPatternExp S₂ ψ z + 1 := funext fun z => by
        rw [condPatternExp_one_sub ce₀ ht_pos]; ring
      rw [hf1, hf2, ce₀.envCov_add_const_left, ce₀.envCov_add_const_right,
        ce₀.envCov_neg_both] at h
      exact h
  have hp1_pos : 0 < patternProb t S₁ := lt_of_lt_of_le (by positivity [hp.a_pos]) (hpat_ge S₁)
  have hp2_pos : 0 < patternProb t S₂ := lt_of_lt_of_le (by positivity [hp.a_pos]) (hpat_ge S₂)
  have hcov0 : -(a / 2) ≤ ce₀.envCov (ce₀.condPatternExp S₁ φ) (ce₀.condPatternExp S₂ ψ) := by
    have hprod_ge : a ^ 72 / (2 : ℝ) ^ 38 ≤ patternProb t S₁ * patternProb t S₂ := by
      have h := mul_le_mul (hpat_ge S₁) (hpat_ge S₂) (by positivity [hp.a_pos])
        (by positivity [hp.a_pos])
      have heq : a ^ 36 / (2 : ℝ) ^ 19 * (a ^ 36 / (2 : ℝ) ^ 19) = a ^ 72 / (2 : ℝ) ^ 38 := by
        rw [div_mul_div_comm, ← pow_add, ← pow_add]
      linarith only [h, heq]
    have hsmall : 4 * (10000 * (18 : ℝ) ^ 2 * a ^ 80) ≤
        (a / 2) * (a ^ 72 / (2 : ℝ) ^ 38) := by
      have hsplit : a ^ 80 = a * a ^ 72 * a ^ 7 := by ring
      have ha7 : a ^ 7 ≤ (1000000 : ℝ)⁻¹ ^ 7 := pow_le_pow_left₀ hp.a_pos.le ha_sm 7
      have hnum : (4 * (10000 * (18 : ℝ) ^ 2)) * ((1000000 : ℝ)⁻¹) ^ 7 ≤ 1 / (2 *
          (2 : ℝ) ^ 38) := by
        norm_num
      have h1 : 4 * (10000 * (18 : ℝ) ^ 2) * a ^ 7 ≤ 1 / (2 * (2 : ℝ) ^ 38) :=
        (mul_le_mul_of_nonneg_left ha7 (by norm_num)).trans hnum
      have hnn : 0 ≤ a * a ^ 72 := by positivity [hp.a_pos]
      have h2 := mul_le_mul_of_nonneg_left h1 hnn
      rw [hsplit]
      have hL : a * a ^ 72 * (4 * (10000 * (18 : ℝ) ^ 2) * a ^ 7) =
          4 * (10000 * (18 : ℝ) ^ 2 * (a * a ^ 72 * a ^ 7)) := by ring
      have hR : a * a ^ 72 * (1 / (2 * (2 : ℝ) ^ 38)) = a / 2 * (a ^ 72 / (2 : ℝ) ^ 38) := by ring
      linarith only [h2, hL, hR]
    have hle : -(a / 2) * (patternProb t S₁ * patternProb t S₂) ≤
        patternProb t S₁ * patternProb t S₂ *
          ce₀.envCov (ce₀.condPatternExp S₁ φ) (ce₀.condPatternExp S₂ ψ) := by
      have h3 : (a / 2) * (a ^ 72 / (2 : ℝ) ^ 38) ≤
          (a / 2) * (patternProb t S₁ * patternProb t S₂) :=
        mul_le_mul_of_nonneg_left hprod_ge (by positivity [hp.a_pos])
      linarith only [hcov0_mul, hsmall, h3]
    have hle' : (patternProb t S₁ * patternProb t S₂) * (-(a / 2)) ≤
        (patternProb t S₁ * patternProb t S₂) *
          ce₀.envCov (ce₀.condPatternExp S₁ φ) (ce₀.condPatternExp S₂ ψ) := by
      linarith only [hle]
    exact le_of_mul_le_mul_left hle' (mul_pos hp1_pos hp2_pos)
  -- Per-environment shift between `ce₀.condPatternExp` and `ce.condPatternExp`
  have hsum_dt : ∑ i : Fin 18, |t i - a ^ 2| ≤ 18 * (a ^ 480 / 500) := by
    calc ∑ i : Fin 18, |t i - a ^ 2| ≤ ∑ _i : Fin 18, (a ^ 480 / 500) :=
          sum_le_sum fun i _ => ht_close i
      _ = 18 * (a ^ 480 / 500) := by simp
  have hshift : ∀ (S : Finset (Fin 18)) (f : PortObs 18 L → ℝ),
      (∀ y, f y ∈ Set.Icc (0 : ℝ) 1) → ∀ z : ce₀.Env,
        |ce₀.condPatternExp S f z - ce.condPatternExp S f z| ≤ a / 8 := fun S f hf z => by
    have hpat' : a ^ 36 / 2 ≤ patternProb (fun _ => a ^ 2) S := by
      rw [patternProb_const_eq]
      have hS_le : S.card ≤ 18 := (card_le_univ S).trans_eq (Fintype.card_fin 18)
      have h1 : (a ^ 2) ^ 18 ≤ (a ^ 2) ^ S.card :=
        pow_le_pow_of_le_one (sq_nonneg a) hp.t_lt_one.le hS_le
      have h2 : (1 / 2 : ℝ) ≤ (1 - a ^ 2) ^ (18 - S.card) := by
        have hbern : 1 - ((18 - S.card : ℕ) : ℝ) * a ^ 2 ≤ (1 - a ^ 2) ^ (18 - S.card) := by
          simpa [sub_eq_add_neg] using one_add_mul_le_pow
            (by linarith only [ha2_sm] : (-2 : ℝ) ≤ -(a ^ 2)) (18 - S.card)
        have hle18 : ((18 - S.card : ℕ) : ℝ) ≤ 18 := by exact_mod_cast Nat.sub_le 18 S.card
        nlinarith only [hbern, hle18, ha2_sm, sq_nonneg a]
      have h3 := mul_le_mul h1 h2 (by norm_num) (pow_nonneg (sq_nonneg a) _)
      have heq : (a ^ 2) ^ 18 * (1 / 2 : ℝ) = a ^ 36 / 2 := by rw [← pow_mul]; ring
      linarith only [h3, heq]
    have hpat'_pos : 0 < patternProb (fun _ => a ^ 2) S :=
      lt_of_lt_of_le (by positivity [hp.a_pos]) hpat'
    have hf_abs : ∀ y, |if y.1 = (fun i => decide (i ∈ S)) then f y else 0| ≤ 1 := fun y => by
      split_ifs
      · rw [abs_of_nonneg (hf y).1]; exact (hf y).2
      · norm_num
    have hce := ce₀.abs_condExp_adjustRates_sub_le ht ht' hf_abs z
    rw [ce₀.condExp_pattern_eq ht_pos S f z,
      ce.condExp_pattern_eq (fun _ => sq_pos_of_pos hp.a_pos) S f z] at hce
    have hdp := abs_patternProb_sub_le (fun i => ⟨(ht i).1, (ht i).2.trans (by norm_num)⟩)
      (fun _ => ⟨sq_nonneg a, hp.t_lt_one.le⟩) S
    have hcp0 := condPatternExp_mem_Icc ce₀ ht_pos S hf z
    have hsplit : patternProb (fun _ => a ^ 2) S *
        (ce₀.condPatternExp S f z - ce.condPatternExp S f z) =
        (patternProb t S * ce₀.condPatternExp S f z -
          patternProb (fun _ => a ^ 2) S * ce.condPatternExp S f z) -
        (patternProb t S - patternProb (fun _ => a ^ 2) S) * ce₀.condPatternExp S f z := by ring
    have hmul_le : patternProb (fun _ => a ^ 2) S *
        |ce₀.condPatternExp S f z - ce.condPatternExp S f z| ≤
        7 * (18 * (a ^ 480 / 500)) := by
      rw [← abs_of_pos hpat'_pos, ← abs_mul, hsplit]
      have h2 : |(patternProb t S - patternProb (fun _ => a ^ 2) S) *
          ce₀.condPatternExp S f z| ≤ 18 * (a ^ 480 / 500) := by
        rw [abs_mul, abs_of_nonneg hcp0.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) hcp0.2).trans (hdp.trans hsum_dt)
      exact (abs_sub _ _).trans (by linarith only [hce, hsum_dt, h2])
    have hrhs : 7 * (18 * (a ^ 480 / 500)) ≤ (a ^ 36 / 2) * (a / 8) := by
      have hsp : a ^ 480 = a ^ 37 * a ^ 443 := by rw [← pow_add]
      have ha443 : a ^ 443 ≤ (1000000 : ℝ)⁻¹ := a_pow_le_inv_million hp (by omega)
      rw [hsp]
      have h1 : 7 * (18 / 500 : ℝ) * a ^ 443 ≤ 1 / 16 := by linarith only [ha443]
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hp.a_pos.le 37)
      have hL : a ^ 37 * (7 * (18 / 500 : ℝ) * a ^ 443) = 7 * (18 * (a ^ 37 * a ^ 443 / 500)) := by
        ring
      have hR : a ^ 37 * (1 / 16 : ℝ) = a ^ 36 / 2 * (a / 8) := by rw [pow_succ]; ring
      linarith only [h2, hL, hR]
    have hfinal : patternProb (fun _ => a ^ 2) S *
        |ce₀.condPatternExp S f z - ce.condPatternExp S f z| ≤
        patternProb (fun _ => a ^ 2) S * (a / 8) :=
      hmul_le.trans (hrhs.trans (mul_le_mul_of_nonneg_right hpat' (by positivity [hp.a_pos])))
    exact le_of_mul_le_mul_left hfinal hpat'_pos
  have hcov_diff := envCov_perturb_le ce₀
    (F := ce₀.condPatternExp S₁ φ) (F' := ce.condPatternExp S₁ φ)
    (G := ce₀.condPatternExp S₂ ψ) (G' := ce.condPatternExp S₂ ψ) (η := a / 8)
    (fun z => by
      have h := condPatternExp_mem_Icc ce₀ ht_pos S₁ hφ z
      rw [abs_of_nonneg h.1]; exact h.2)
    (fun z => by
      have h := condPatternExp_mem_Icc ce₀ ht_pos S₂ hψ z
      rw [abs_of_nonneg h.1]; exact h.2)
    (fun z => by
      have h := condPatternExp_mem_Icc ce (fun _ => sq_pos_of_pos hp.a_pos) S₁ hφ z
      rw [abs_of_nonneg h.1]; exact h.2)
    (fun z => by
      have h := condPatternExp_mem_Icc ce (fun _ => sq_pos_of_pos hp.a_pos) S₂ hψ z
      rw [abs_of_nonneg h.1]; exact h.2)
    (hshift S₁ φ hφ) (hshift S₂ ψ hψ)
  have hcov_eq : ce.envCov (ce.condPatternExp S₁ φ) (ce.condPatternExp S₂ ψ) =
      ce₀.envCov (ce.condPatternExp S₁ φ) (ce.condPatternExp S₂ ψ) := rfl
  rw [hcov_eq]
  linarith only [hcov0, (abs_le.1 hcov_diff).2]

end Percolation.SiteMain
