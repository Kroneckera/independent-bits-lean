/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.CutBounds.Assignments
public import Percolation.Undecidability.Pair.SiteMain.Scalars.AssignEval

/-!
# The positive cut weights and assignment error bounds

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws
open PosetLaws.PolyList (eval_append eval_mul eval_smul eval_sub sum_cons sum_nil)
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### `CutInterpApprox` and uniform cleared-assignment error bounds -/

/-- Uniform approximation between a cut-interpolation reading `interp : AssignId → ℝ` and
weighted cut probabilities `(a ^ 2) ^ v * (1 - a ^ 2) ^ (18 - v) * val (assignCut id)`. -/
structure CutInterpApprox (interp : AssignId → ℝ) (val : RulerCut → ℝ) (a δ : ℝ) : Prop where
  std : ∀ id : AssignId, (∀ g t, id ≠ .tripleSepOmit g t) → (∀ g t, id ≠ .tripleSepOff g t) →
    |interp id - (a ^ 2) ^ assignViewCard id * (1 - a ^ 2) ^ (18 - assignViewCard id) *
      val (assignCut id)| ≤ δ
  tripleSep : ∀ (g : Fin 3) (t : Fin 20),
    |(interp (.tripleSepOmit g t) - interp (.tripleSepOff g t)) -
      (a ^ 2) ^ 3 * (1 - a ^ 2) ^ 15 * val (assignCut (.tripleSepOmit g t))| ≤ 2 * δ

/-- Canonical common scaling factor for cleared cut rows at tolerance exponent `e` and
inactive-port count `l`: `t ^ g * a ^ (M - e) * (1 - r) ^ 4950 * 54! * (1 - t) ^ l`. -/
noncomputable def cutWeight (a : ℝ) (g e l : ℕ) : ℝ :=
  ((a ^ 2) ^ g * a ^ (siteMainM - e)) * (1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ) *
    (1 - a ^ 2) ^ l

private lemma one_sub_pow_ge_half {u : ℝ} {k : ℕ} (hu0 : 0 ≤ u) (huk : (k : ℝ) * u ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ (1 - u) ^ k := by
  by_cases hk : k = 0
  · subst hk; norm_num
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hu_le : u ≤ 1 / 2 := by nlinarith
    have hu2 : (-2 : ℝ) ≤ -u := by linarith
    have h1 : 1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow hu2 k
    linarith

private lemma one_sub_r_pow_4950_ge_half {a s : ℝ} (hp : RulerParams a s) :
    (1 / 2 : ℝ) ≤ (1 - a ^ 2000) ^ 4950 := by
  have ha_sm := a_le_inv_million hp
  have hr_le : a ^ 2000 ≤ (1000000 : ℝ)⁻¹ :=
    (pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega : 1 ≤ 2000)).trans
      (by rw [pow_one]; exact ha_sm)
  exact one_sub_pow_ge_half (pow_nonneg hp.a_pos.le 2000) (by linarith)

private lemma one_sub_t_pow_ge_half {a s : ℝ} (hp : RulerParams a s) {l : ℕ} (hl : l ≤ 18) :
    (1 / 2 : ℝ) ≤ (1 - a ^ 2) ^ l := by
  have ha_sm := a_le_inv_million hp
  have ht_le : a ^ 2 ≤ (1000000 : ℝ)⁻¹ :=
    (pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega : 1 ≤ 2)).trans
      (by rw [pow_one]; exact ha_sm)
  have hl' : (l : ℝ) ≤ 18 := by exact_mod_cast hl
  exact one_sub_pow_ge_half (sq_nonneg a) (by nlinarith)

private lemma lagrangeFact54_pos : 0 < lagrangeFact54 := by
  unfold lagrangeFact54; exact Nat.factorial_pos 54

/-- The multiplier of each ruler residual is strictly positive. -/
lemma cutWeight_pos {a s : ℝ} (hp : RulerParams a s) (g e l : ℕ) :
    0 < cutWeight a g e l := by
  unfold cutWeight
  have h1 : 0 < (a ^ 2) ^ g * a ^ (siteMainM - e) :=
    mul_pos (pow_pos (sq_pos_of_pos hp.a_pos) g) (pow_pos hp.a_pos _)
  have h2 : 0 < (1 - a ^ 2000) ^ 4950 :=
    lt_of_lt_of_le (by norm_num) (one_sub_r_pow_4950_ge_half hp)
  have h3 : (0 : ℝ) < (lagrangeFact54 : ℝ) := Nat.cast_pos.2 lagrangeFact54_pos
  have h4 : 0 < (1 - a ^ 2) ^ l := pow_pos (sub_pos.2 hp.t_lt_one) l
  exact mul_pos (mul_pos (mul_pos h1 h2) h3) h4

private lemma alg_cw_ge {p q r f t e : ℝ} (h : p * e = q) :
    q * (r * f * t) = p * r * f * t * e := by
  rw [← h]; ring

private lemma alg_cw_le {p q r f t e : ℝ} (h : p * e = q) :
    p * r * f * t * e = f * q * (r * t) := by
  rw [← h]; ring

private lemma alg_err_cw1 {tg ad omr f a50 : ℝ} :
    tg * ad * omr * f * a50 = (tg * omr * f) * (ad * a50) := by ring

private lemma alg_err_cw2 {tg ae omr f tl a10 : ℝ} :
    (tg * omr * f) * (tl * (ae * a10)) = (tg * ae) * omr * f * tl * a10 := by ring

private lemma alg_pre_r108 {tg ad omr f r108 : ℝ} :
    (tg * ad) * omr * (f * r108) = tg * (ad * r108) * omr * f := by ring

private lemma alg_pre_r108_omt {omt tg ad omr f r108 : ℝ} :
    omt * (tg * ad) * omr * (f * r108) = omt * (tg * (ad * r108) * omr * f) := by ring

private lemma alg_wt_std {tg ad omr f tv tl v : ℝ} :
    (tg * ad) * omr * f * (tv * tl * v) = tg * (ad * tv) * omr * f * tl * v := by ring

private lemma alg_wt_omt {omt tg ad omr f tv tl v : ℝ} :
    omt * ((tg * ad) * omr * f) * (tv * tl * v) =
      tg * (ad * tv) * omr * f * (omt * tl) * v := by ring

private lemma alg_rhs_base1 {f tg ae omr tl : ℝ} :
    f * (tg * ae * omr * tl) = (tg * ae) * omr * f * tl := by ring

private lemma alg_rhs_base4 {f tg ae omr tl t : ℝ} :
    f * (tg * ae * omr * tl * t) = (tg * ae) * omr * f * tl * t := by ring

private lemma alg_rhs_base0 {f tg ae omr : ℝ} :
    f * (tg * ae * omr) = (tg * ae) * omr * f * 1 := by ring

/-- Factor out the square of the ruler scale from the first-order weight. -/
lemma alg_cw_1_3 {tg a1 a3 omr f tl a2 : ℝ} (h : a1 = a3 * a2) :
    (tg * a1) * omr * f * tl = (tg * a3) * omr * f * tl * a2 := by
  rw [h]; ring

/-- After including the tolerance power, each cut weight dominates a quarter of the reward. -/
lemma cutWeight_mul_a_pow_ge {a s : ℝ} (hp : RulerParams a s) {g e l : ℕ}
    (he : e ≤ siteMainM) (hl : l ≤ 18) :
    ((a ^ 2) ^ g * a ^ siteMainM) / 4 ≤ cutWeight a g e l * a ^ e := by
  have h1 : (1 / 2 : ℝ) ≤ (1 - a ^ 2000) ^ 4950 := one_sub_r_pow_4950_ge_half hp
  have h2 : (1 / 2 : ℝ) ≤ (1 - a ^ 2) ^ l := one_sub_t_pow_ge_half hp hl
  have hfac : (1 : ℝ) ≤ (lagrangeFact54 : ℝ) := Nat.one_le_cast.2 lagrangeFact54_pos
  have hprod : (1 / 4 : ℝ) ≤ (1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ) * (1 - a ^ 2) ^ l := by
    have h1_nn : 0 ≤ (1 - a ^ 2000) ^ 4950 := le_trans (by norm_num) h1
    have ha : (1 / 2 : ℝ) ≤ (1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ) := by
      simpa only [mul_one] using mul_le_mul h1 hfac zero_le_one h1_nn
    have ha_nn : 0 ≤ (1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ) := le_trans (by norm_num) ha
    have hb : (1 / 2 : ℝ) * (1 / 2) ≤
        ((1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ)) * (1 - a ^ 2) ^ l :=
      mul_le_mul ha h2 (by norm_num) ha_nn
    exact le_trans (by norm_num) hb
  have hpow : ((a ^ 2) ^ g * a ^ (siteMainM - e)) * a ^ e = (a ^ 2) ^ g * a ^ siteMainM := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel he]
  have hnn : 0 ≤ (a ^ 2) ^ g * a ^ siteMainM :=
    mul_nonneg (pow_nonneg (sq_nonneg a) g) (pow_nonneg hp.a_pos.le _)
  unfold cutWeight
  calc ((a ^ 2) ^ g * a ^ siteMainM) / 4
      = ((a ^ 2) ^ g * a ^ siteMainM) * (1 / 4) := div_eq_mul_one_div _ _
    _ ≤ ((a ^ 2) ^ g * a ^ siteMainM) *
          ((1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ) * (1 - a ^ 2) ^ l) :=
        mul_le_mul_of_nonneg_left hprod hnn
    _ = ((a ^ 2) ^ g * a ^ (siteMainM - e)) * (1 - a ^ 2000) ^ 4950 *
          (lagrangeFact54 : ℝ) * (1 - a ^ 2) ^ l * a ^ e := alg_cw_ge hpow

/-- Including the tolerance power bounds a cut weight by the factorial times the reward. -/
lemma cutWeight_mul_a_pow_le {a s : ℝ} (hp : RulerParams a s) {g e l : ℕ}
    (he : e ≤ siteMainM) :
    cutWeight a g e l * a ^ e ≤ (lagrangeFact54 : ℝ) * ((a ^ 2) ^ g * a ^ siteMainM) := by
  have hr_le1 : (1 - a ^ 2000) ^ 4950 ≤ 1 :=
    pow_le_one₀ (sub_nonneg.2 (pow_le_one₀ hp.a_pos.le hp.a_lt_one.le))
      (sub_le_self 1 (pow_nonneg hp.a_pos.le 2000))
  have ht_le1 : (1 - a ^ 2) ^ l ≤ 1 :=
    pow_le_one₀ (sub_nonneg.2 hp.t_lt_one.le) (sub_le_self 1 (sq_nonneg a))
  have hpow : ((a ^ 2) ^ g * a ^ (siteMainM - e)) * a ^ e = (a ^ 2) ^ g * a ^ siteMainM := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel he]
  have hnn : 0 ≤ (a ^ 2) ^ g * a ^ siteMainM :=
    mul_nonneg (pow_nonneg (sq_nonneg a) g) (pow_nonneg hp.a_pos.le _)
  have hfac_nn : (0 : ℝ) ≤ (lagrangeFact54 : ℝ) := Nat.cast_nonneg _
  have h1 : (1 - a ^ 2000) ^ 4950 * (1 - a ^ 2) ^ l ≤ 1 :=
    (mul_le_mul_of_nonneg_left ht_le1 (le_trans (by norm_num) (one_sub_r_pow_4950_ge_half
      hp))).trans
      (by rw [mul_one]; exact hr_le1)
  unfold cutWeight
  calc ((a ^ 2) ^ g * a ^ (siteMainM - e)) * (1 - a ^ 2000) ^ 4950 *
        (lagrangeFact54 : ℝ) * (1 - a ^ 2) ^ l * a ^ e
      = (lagrangeFact54 : ℝ) * ((a ^ 2) ^ g * a ^ siteMainM) *
          ((1 - a ^ 2000) ^ 4950 * (1 - a ^ 2) ^ l) := alg_cw_le hpow
    _ ≤ (lagrangeFact54 : ℝ) * ((a ^ 2) ^ g * a ^ siteMainM) * 1 :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hfac_nn hnn)
    _ = (lagrangeFact54 : ℝ) * ((a ^ 2) ^ g * a ^ siteMainM) := mul_one _

private lemma scale_r108_eq {a : ℝ} {d : ℕ} (_hd : d < 37) :
    a ^ (siteMainM - 216037 + d) * (a ^ 2000) ^ 108 = a ^ (siteMainM - 37 + d) := by
  have hM : 216037 ≤ siteMainM := by unfold siteMainM; norm_num
  rw [← pow_mul, ← pow_add]
  congr 1; omega

private lemma scale_t_pow_eq {a : ℝ} {d v e : ℕ} (hsum : d + 2 * v + e = 37) :
    a ^ (siteMainM - 37 + d) * (a ^ 2) ^ v = a ^ (siteMainM - e) := by
  have hM : 37 ≤ siteMainM := by unfold siteMainM; norm_num
  rw [← pow_mul, ← pow_add]
  congr 1; omega

private lemma cleared_approx_alg {C M0 B0 err : ℝ} (hC : 0 ≤ C)
    (h : |M0 - B0| ≤ err) : |C * M0 - C * B0| ≤ C * err := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_left h hC

private lemma err_div_cutWeight_le {a s : ℝ} (hp : RulerParams a s) {g d e l : ℕ}
    (hd : d < 37) (he : e ≤ 3) (hl : l ≤ 18) :
    ((a ^ 2) ^ g * a ^ (siteMainM - 37 + d)) * (1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ) *
        a ^ 50 ≤
      cutWeight a g e l * a ^ 10 := by
  have hM : 37 ≤ siteMainM := by unfold siteMainM; norm_num
  have h1mt : (1 / 2 : ℝ) ≤ (1 - a ^ 2) ^ l := one_sub_t_pow_ge_half hp hl
  have ha_sm := a_le_inv_million hp
  have ha_exp : a ^ (siteMainM - 37 + d) * a ^ 50 ≤ (1 / 2 : ℝ) * (a ^ (siteMainM - e) *
      a ^ 10) := by
    have hsplit : siteMainM - 37 + d + 50 = (siteMainM - e + 10) + (3 + d + e) := by omega
    rw [← pow_add, ← pow_add, hsplit, pow_add]
    have hpow : a ^ (3 + d + e) ≤ 1 / 2 :=
      (pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega : 1 ≤ 3 + d + e)).trans
        (by rw [pow_one]; exact ha_sm.trans (by norm_num))
    calc a ^ (siteMainM - e + 10) * a ^ (3 + d + e)
        ≤ a ^ (siteMainM - e + 10) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hpow (pow_nonneg hp.a_pos.le _)
      _ = (1 / 2 : ℝ) * a ^ (siteMainM - e + 10) := mul_comm _ _
  have hfac_nn : 0 ≤ (a ^ 2) ^ g * (1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ) := by
    have h1 : 0 ≤ (1 - a ^ 2000) ^ 4950 := le_trans (by norm_num) (one_sub_r_pow_4950_ge_half hp)
    have h2 : (0 : ℝ) ≤ (lagrangeFact54 : ℝ) := Nat.cast_nonneg _
    exact mul_nonneg (mul_nonneg (pow_nonneg (sq_nonneg a) g) h1) h2
  unfold cutWeight
  calc ((a ^ 2) ^ g * a ^ (siteMainM - 37 + d)) * (1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ) *
        a ^ 50
      = ((a ^ 2) ^ g * (1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ)) *
          (a ^ (siteMainM - 37 + d) * a ^ 50) := alg_err_cw1
    _ ≤ ((a ^ 2) ^ g * (1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ)) *
          ((1 / 2 : ℝ) * (a ^ (siteMainM - e) * a ^ 10)) :=
        mul_le_mul_of_nonneg_left ha_exp hfac_nn
    _ ≤ ((a ^ 2) ^ g * (1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ)) *
          ((1 - a ^ 2) ^ l * (a ^ (siteMainM - e) * a ^ 10)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1mt
          (mul_nonneg (pow_nonneg hp.a_pos.le _) (pow_nonneg hp.a_pos.le 10))) hfac_nn
    _ = ((a ^ 2) ^ g * a ^ (siteMainM - e)) * (1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ) *
          (1 - a ^ 2) ^ l * a ^ 10 := alg_err_cw2

private lemma err_div_cutWeight_le_with_omt {a s : ℝ} (hp : RulerParams a s) {g d e l : ℕ}
    (hd : d < 37) (he : e ≤ 3) (hl : l ≤ 18) :
    (1 - a ^ 2) * (((a ^ 2) ^ g * a ^ (siteMainM - 37 + d)) * (1 - a ^ 2000) ^ 4950 *
        (lagrangeFact54 : ℝ) * a ^ 50) ≤
      cutWeight a g e l * a ^ 10 := by
  have hbase := err_div_cutWeight_le hp (g := g) hd he hl
  have h1mt_le1 : 1 - a ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg a)
  have hnn : 0 ≤ ((a ^ 2) ^ g * a ^ (siteMainM - 37 + d)) * (1 - a ^ 2000) ^ 4950 *
      (lagrangeFact54 : ℝ) * a ^ 50 := by
    have h1 : 0 ≤ (1 - a ^ 2000) ^ 4950 := le_trans (by norm_num) (one_sub_r_pow_4950_ge_half hp)
    have h2 : (0 : ℝ) ≤ (lagrangeFact54 : ℝ) := Nat.cast_nonneg _
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (pow_nonneg (sq_nonneg a) g) (pow_nonneg hp.a_pos.le _)) h1) h2)
      (pow_nonneg hp.a_pos.le 50)
  exact (mul_le_of_le_one_left hnn h1mt_le1).trans hbase

/-- Approximation of `(clearedAssignPoly (idxCutScale d) id).eval y` by
`cutWeight a g e l * val (assignCut id)` within `cutWeight a g e l * a ^ 10`. -/
theorem eval_clearedAssignPoly_std_approx {n g : ℕ} (hn : siteMainOverhead ≤ n)
    (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H) {μ : Setoid (Fin n) → ℝ}
    (hnn : ∀ π, 0 ≤ μ π) (hsum : ∑ π, μ π = 1)
    {a s : ℝ} (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s) {val : RulerCut → ℝ}
    (happrox : CutInterpApprox (starCutInterp hn (a ^ 2000) μ) val a (a ^ 50))
    {d e l : ℕ} (hd : d < 37) (he : e ≤ 3) (hl : l ≤ 18)
    {id : AssignId} (hoff1 : ∀ g' t, id ≠ .tripleSepOmit g' t)
    (hoff2 : ∀ g' t, id ≠ .tripleSepOff g' t)
    (hsumE : d + 2 * assignViewCard id + e = 37) (hsumL : 18 - assignViewCard id = l) :
    |(clearedAssignPoly (idxCutScale d) id).eval (exactScalarEnv g H (pairConn μ)) -
      cutWeight a g e l * val (assignCut id)| ≤ cutWeight a g e l * a ^ 10 := by
  have ha_pos' : 0 < exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)) := by
    rw [← ha]; exact hp.a_pos
  have hev := eval_clearedAssignPoly_exact hn hg hH hsum hnn ha_pos'
    (scaleIdx := idxCutScale d) (by unfold idxCutScale siteMainUsedScalars; omega) id
  dsimp only at hev
  rw [exactScalarEnv_scalarVar g H (pairConn μ) (by unfold idxCutScale siteMainUsedScalars; omega),
    exactScalarVal_idxCutScale g H _ _ hd, ← ha] at hev
  rw [hev]
  set C : ℝ := ((a ^ 2) ^ g * a ^ (siteMainM - 37 + d)) * (1 - a ^ 2000) ^ 4950 *
    (lagrangeFact54 : ℝ)
  have hC_nn : 0 ≤ C := by
    have h1 : 0 ≤ (1 - a ^ 2000) ^ 4950 := le_trans (by norm_num) (one_sub_r_pow_4950_ge_half hp)
    have h2 : (0 : ℝ) ≤ (lagrangeFact54 : ℝ) := Nat.cast_nonneg _
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (sq_nonneg a) g)
      (pow_nonneg hp.a_pos.le _)) h1) h2
  have hpre : ((a ^ 2) ^ g * a ^ (siteMainM - 216037 + d)) * (1 - a ^ 2000) ^ 4950 *
      ((lagrangeFact54 : ℝ) * (a ^ 2000) ^ 108) = C := by
    dsimp only [C]
    calc ((a ^ 2) ^ g * a ^ (siteMainM - 216037 + d)) * (1 - a ^ 2000) ^ 4950 *
          ((lagrangeFact54 : ℝ) * (a ^ 2000) ^ 108)
        = (a ^ 2) ^ g * (a ^ (siteMainM - 216037 + d) * (a ^ 2000) ^ 108) *
            (1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ) := alg_pre_r108
      _ = ((a ^ 2) ^ g * a ^ (siteMainM - 37 + d)) * (1 - a ^ 2000) ^ 4950 *
            (lagrangeFact54 : ℝ) := by rw [scale_r108_eq hd]
  have hwt_eq : C * ((a ^ 2) ^ assignViewCard id * (1 - a ^ 2) ^ (18 - assignViewCard id) *
      val (assignCut id)) = cutWeight a g e l * val (assignCut id) := by
    rw [hsumL]; dsimp only [C, cutWeight]
    calc ((a ^ 2) ^ g * a ^ (siteMainM - 37 + d)) * (1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ) *
          ((a ^ 2) ^ assignViewCard id * (1 - a ^ 2) ^ l * val (assignCut id))
        = (a ^ 2) ^ g * (a ^ (siteMainM - 37 + d) * (a ^ 2) ^ assignViewCard id) *
            (1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ) * (1 - a ^ 2) ^ l *
            val (assignCut id) := alg_wt_std
      _ = ((a ^ 2) ^ g * a ^ (siteMainM - e)) * (1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ) *
            (1 - a ^ 2) ^ l * val (assignCut id) := by rw [scale_t_pow_eq hsumE]
  rw [hpre, ← hwt_eq]
  exact (cleared_approx_alg hC_nn (happrox.std id hoff1 hoff2)).trans
    (err_div_cutWeight_le hp hd he hl)

/-- Approximation of `(clearedAssignPoly (idxCutScaleOMT w) id).eval y` by
`cutWeight a g e l * val (assignCut id)` within `cutWeight a g e l * a ^ 10` (used for `oneOpp`
and `twoOpp` cuts whose view size is `7` or `13`). -/
theorem eval_clearedAssignPoly_omt_approx {n g : ℕ} (hn : siteMainOverhead ≤ n)
    (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H) {μ : Setoid (Fin n) → ℝ}
    (hnn : ∀ π, 0 ≤ μ π) (hsum : ∑ π, μ π = 1)
    {a s : ℝ} (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s) {val : RulerCut → ℝ}
    (happrox : CutInterpApprox (starCutInterp hn (a ^ 2000) μ) val a (a ^ 50))
    {w e l : ℕ} (hw : w < 3) (he : e ≤ 3) (hl : l ≤ 18)
    {id : AssignId} (hoff1 : ∀ g' t, id ≠ .tripleSepOmit g' t)
    (hoff2 : ∀ g' t, id ≠ .tripleSepOff g' t)
    (hsumE : (if w = 0 then 22 else if w = 1 then 10 else 8) + 2 * assignViewCard id + e = 37)
    (hsumL : 18 - assignViewCard id + 1 = l) :
    |(clearedAssignPoly (idxCutScaleOMT w) id).eval (exactScalarEnv g H (pairConn μ)) -
      cutWeight a g e l * val (assignCut id)| ≤ cutWeight a g e l * a ^ 10 := by
  set d := if w = 0 then 22 else if w = 1 then 10 else 8
  have hd : d < 37 := by dsimp [d]; split_ifs <;> omega
  have ha_pos' : 0 < exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)) := by
    rw [← ha]; exact hp.a_pos
  have hev := eval_clearedAssignPoly_exact hn hg hH hsum hnn ha_pos'
    (scaleIdx := idxCutScaleOMT w) (by unfold idxCutScaleOMT siteMainUsedScalars; omega) id
  dsimp only at hev
  rw [exactScalarEnv_scalarVar g H (pairConn μ)
    (by unfold idxCutScaleOMT siteMainUsedScalars; omega),
    exactScalarVal_idxCutScaleOMT g H _ _ hw, exactScalarVal_idxCutScale g H _ _ hd, ← ha] at hev
  rw [hev]
  set C : ℝ := ((a ^ 2) ^ g * a ^ (siteMainM - 37 + d)) * (1 - a ^ 2000) ^ 4950 *
    (lagrangeFact54 : ℝ)
  have h1mt_nn : 0 ≤ 1 - a ^ 2 := sub_nonneg.2 hp.t_lt_one.le
  have hC_nn : 0 ≤ (1 - a ^ 2) * C := by
    have h1 : 0 ≤ (1 - a ^ 2000) ^ 4950 := le_trans (by norm_num) (one_sub_r_pow_4950_ge_half hp)
    have h2 : (0 : ℝ) ≤ (lagrangeFact54 : ℝ) := Nat.cast_nonneg _
    exact mul_nonneg h1mt_nn (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (sq_nonneg a) g)
      (pow_nonneg hp.a_pos.le _)) h1) h2)
  have hpre : (1 - a ^ 2) * ((a ^ 2) ^ g * a ^ (siteMainM - 216037 + d)) *
      (1 - a ^ 2000) ^ 4950 * ((lagrangeFact54 : ℝ) * (a ^ 2000) ^ 108) = (1 - a ^ 2) * C := by
    dsimp only [C]
    calc (1 - a ^ 2) * ((a ^ 2) ^ g * a ^ (siteMainM - 216037 + d)) *
          (1 - a ^ 2000) ^ 4950 * ((lagrangeFact54 : ℝ) * (a ^ 2000) ^ 108)
        = (1 - a ^ 2) * ((a ^ 2) ^ g * (a ^ (siteMainM - 216037 + d) * (a ^ 2000) ^ 108) *
            (1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ)) := alg_pre_r108_omt
      _ = (1 - a ^ 2) * C := by rw [scale_r108_eq hd]
  have hwt_eq : ((1 - a ^ 2) * C) *
      ((a ^ 2) ^ assignViewCard id * (1 - a ^ 2) ^ (18 - assignViewCard id) *
        val (assignCut id)) = cutWeight a g e l * val (assignCut id) := by
    dsimp only [C, cutWeight]
    have hpow_l : (1 - a ^ 2) * (1 - a ^ 2) ^ (18 - assignViewCard id) = (1 - a ^ 2) ^ l := by
      rw [← hsumL, pow_succ' (1 - a ^ 2)]
    calc (1 - a ^ 2) * (((a ^ 2) ^ g * a ^ (siteMainM - 37 + d)) * (1 - a ^ 2000) ^ 4950 *
          (lagrangeFact54 : ℝ)) *
          ((a ^ 2) ^ assignViewCard id * (1 - a ^ 2) ^ (18 - assignViewCard id) *
            val (assignCut id))
        = (a ^ 2) ^ g * (a ^ (siteMainM - 37 + d) * (a ^ 2) ^ assignViewCard id) *
            (1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ) *
            ((1 - a ^ 2) * (1 - a ^ 2) ^ (18 - assignViewCard id)) * val (assignCut id) :=
            alg_wt_omt
      _ = ((a ^ 2) ^ g * a ^ (siteMainM - e)) * (1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ) *
            (1 - a ^ 2) ^ l * val (assignCut id) := by rw [scale_t_pow_eq hsumE, hpow_l]
  rw [hpre, ← hwt_eq]
  exact (cleared_approx_alg hC_nn (happrox.std id hoff1 hoff2)).trans
    (by rw [mul_assoc]; exact err_div_cutWeight_le_with_omt hp hd he hl)

/-- Approximation of the `tripleSepOmit - tripleSepOff` cleared difference by
`cutWeight a g 3 15 * val (assignCut (.tripleSepOmit g' t))`. -/
theorem eval_clearedAssignPoly_tripleSep_approx {n g : ℕ} (hn : siteMainOverhead ≤ n)
    (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H) {μ : Setoid (Fin n) → ℝ}
    (hnn : ∀ π, 0 ≤ μ π) (hsum : ∑ π, μ π = 1)
    {a s : ℝ} (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s) {val : RulerCut → ℝ}
    (happrox : CutInterpApprox (starCutInterp hn (a ^ 2000) μ) val a (a ^ 50))
    (g' : Fin 3) (t : Fin 20) :
    |((clearedAssignPoly (idxCutScale 28) (.tripleSepOmit g' t)).eval
        (exactScalarEnv g H (pairConn μ)) -
      (clearedAssignPoly (idxCutScale 28) (.tripleSepOff g' t)).eval
        (exactScalarEnv g H (pairConn μ))) -
      cutWeight a g 3 15 * val (assignCut (.tripleSepOmit g' t))| ≤
      2 * (cutWeight a g 3 15 * a ^ 10) := by
  have ha_pos' : 0 < exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)) := by
    rw [← ha]; exact hp.a_pos
  have hev1 := eval_clearedAssignPoly_exact hn hg hH hsum hnn ha_pos'
    (scaleIdx := idxCutScale 28) (by unfold idxCutScale siteMainUsedScalars; omega)
    (.tripleSepOmit g' t)
  have hev2 := eval_clearedAssignPoly_exact hn hg hH hsum hnn ha_pos'
    (scaleIdx := idxCutScale 28) (by unfold idxCutScale siteMainUsedScalars; omega)
    (.tripleSepOff g' t)
  dsimp only at hev1 hev2
  rw [exactScalarEnv_scalarVar g H (pairConn μ) (by unfold idxCutScale siteMainUsedScalars; omega),
    exactScalarVal_idxCutScale g H _ _ (by omega), ← ha] at hev1 hev2
  rw [hev1, hev2, ← mul_sub]
  set C : ℝ := ((a ^ 2) ^ g * a ^ (siteMainM - 37 + 28)) * (1 - a ^ 2000) ^ 4950 *
    (lagrangeFact54 : ℝ)
  have hC_nn : 0 ≤ C := by
    have h1 : 0 ≤ (1 - a ^ 2000) ^ 4950 := le_trans (by norm_num) (one_sub_r_pow_4950_ge_half hp)
    have h2 : (0 : ℝ) ≤ (lagrangeFact54 : ℝ) := Nat.cast_nonneg _
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (sq_nonneg a) g)
      (pow_nonneg hp.a_pos.le _)) h1) h2
  have hpre : ((a ^ 2) ^ g * a ^ (siteMainM - 216037 + 28)) * (1 - a ^ 2000) ^ 4950 *
      ((lagrangeFact54 : ℝ) * (a ^ 2000) ^ 108) = C := by
    dsimp only [C]
    calc ((a ^ 2) ^ g * a ^ (siteMainM - 216037 + 28)) * (1 - a ^ 2000) ^ 4950 *
          ((lagrangeFact54 : ℝ) * (a ^ 2000) ^ 108)
        = (a ^ 2) ^ g * (a ^ (siteMainM - 216037 + 28) * (a ^ 2000) ^ 108) *
            (1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ) := alg_pre_r108
      _ = C := by rw [scale_r108_eq (by omega)]
  have hwt_eq : C * ((a ^ 2) ^ 3 * (1 - a ^ 2) ^ 15 * val (assignCut (.tripleSepOmit g' t))) =
      cutWeight a g 3 15 * val (assignCut (.tripleSepOmit g' t)) := by
    dsimp only [C, cutWeight]
    calc ((a ^ 2) ^ g * a ^ (siteMainM - 37 + 28)) * (1 - a ^ 2000) ^ 4950 *
          (lagrangeFact54 : ℝ) *
          ((a ^ 2) ^ 3 * (1 - a ^ 2) ^ 15 * val (assignCut (.tripleSepOmit g' t)))
        = (a ^ 2) ^ g * (a ^ (siteMainM - 37 + 28) * (a ^ 2) ^ 3) *
            (1 - a ^ 2000) ^ 4950 * (lagrangeFact54 : ℝ) * (1 - a ^ 2) ^ 15 *
            val (assignCut (.tripleSepOmit g' t)) := alg_wt_std
      _ = cutWeight a g 3 15 * val (assignCut (.tripleSepOmit g' t)) := by
          rw [scale_t_pow_eq (d := 28) (v := 3) (e := 3) (by omega)]; rfl
  rw [hpre, ← hwt_eq]
  calc |C * (starCutInterp hn (a ^ 2000) μ (.tripleSepOmit g' t) -
          starCutInterp hn (a ^ 2000) μ (.tripleSepOff g' t)) -
        C * ((a ^ 2) ^ 3 * (1 - a ^ 2) ^ 15 * val (assignCut (.tripleSepOmit g' t)))|
      ≤ C * (2 * a ^ 50) := cleared_approx_alg hC_nn (happrox.tripleSep g' t)
    _ = 2 * (C * a ^ 50) := mul_left_comm C 2 (a ^ 50)
    _ ≤ 2 * (cutWeight a g 3 15 * a ^ 10) :=
        mul_le_mul_of_nonneg_left (err_div_cutWeight_le hp (g := g) (by omega) (by omega)
          (by omega))
          (by norm_num)

/-! ### Exact RHS evaluation lemmas for `fixedCutRows` -/

/-- Evaluate the gate-computed right-hand sides of the cut tests. -/
lemma eval_rhs_base {g : ℕ} {H : ℤ} {base : ℕ × ℕ → ℝ} {a : ℝ}
    (ha : a = exactA g H (base (scalarVar idxS)) (base (scalarVar idxX))) :
    let y := exactScalarEnv g H base
    ((lagrangeFact54 : ℝ) * y (scalarVar (idxRHSBase 0)) = cutWeight a g 3 16) ∧
    ((lagrangeFact54 : ℝ) * y (scalarVar (idxRHSBase 1)) = cutWeight a g 1 12) ∧
    ((lagrangeFact54 : ℝ) * y (scalarVar (idxRHSBase 2)) = cutWeight a g 1 6) ∧
    ((lagrangeFact54 : ℝ) * y (scalarVar (idxRHSBase 3)) = cutWeight a g 3 6) ∧
    ((lagrangeFact54 : ℝ) * y (scalarVar (idxRHSBase 4)) = cutWeight a g 3 6 * a ^ 2) ∧
    ((lagrangeFact54 : ℝ) * y (scalarVar idxRhsLinear) = cutWeight a g 1 0) := by
  dsimp only
  set s := base (scalarVar idxS); set x := base (scalarVar idxX)
  have h0 := exactScalarVal_idxRHSBase g H s x ⟨0, by omega⟩
  have h1 := exactScalarVal_idxRHSBase g H s x ⟨1, by omega⟩
  have h2 := exactScalarVal_idxRHSBase g H s x ⟨2, by omega⟩
  have h3 := exactScalarVal_idxRHSBase g H s x ⟨3, by omega⟩
  have h4 := exactScalarVal_idxRHSBase g H s x ⟨4, by omega⟩
  have hr1 := exactScalarVal_idxRhsLinear g H s x
  have hr3 := exactScalarVal_idxRhsCubic g H s x
  have hsc0 := exactScalarVal_idxScaleE g H s x (i := 0) (by omega)
  have hsc1 := exactScalarVal_idxScaleE g H s x (i := 1) (by omega)
  rw [← ha] at h0 h1 h2 h3 h4 hr1 hr3 hsc0 hsc1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exactScalarEnv_scalarVar g H base (by unfold idxRHSBase siteMainUsedScalars; omega), h0]
    dsimp only; rw [hr3, hsc1]; unfold cutWeight; exact alg_rhs_base1
  · rw [exactScalarEnv_scalarVar g H base (by unfold idxRHSBase siteMainUsedScalars; omega), h1]
    dsimp only; rw [hr1, hsc0]; unfold cutWeight; exact alg_rhs_base1
  · rw [exactScalarEnv_scalarVar g H base (by unfold idxRHSBase siteMainUsedScalars; omega), h2]
    dsimp only; rw [hr1, hsc0]; unfold cutWeight; exact alg_rhs_base1
  · rw [exactScalarEnv_scalarVar g H base (by unfold idxRHSBase siteMainUsedScalars; omega), h3]
    dsimp only; rw [hr3, hsc1]; unfold cutWeight; exact alg_rhs_base1
  · rw [exactScalarEnv_scalarVar g H base (by unfold idxRHSBase siteMainUsedScalars; omega), h4]
    dsimp only; rw [hr3, hsc1]; unfold cutWeight; exact alg_rhs_base4
  · rw [exactScalarEnv_scalarVar g H base (by unfold idxRhsLinear siteMainUsedScalars; omega),
      hr1, hsc0]
    unfold cutWeight; rw [pow_zero]; exact alg_rhs_base0

/-- The exact scalar environment contains the first seventeen powers of the grid step. -/
lemma scalar_power_eq {g j : ℕ} {H : ℤ} {base : ℕ × ℕ → ℝ} {s : ℝ}
    (hs : s = base (scalarVar idxS)) (hj1 : 1 ≤ j) (hj17 : j ≤ 17) :
    exactScalarEnv g H base (scalarVar (idxSPow j)) = s ^ j := by
  rw [exactScalarEnv_scalarVar g H base
    (by unfold idxSPow idxS siteMainUsedScalars; split_ifs <;> omega),
    exactScalarVal_idxSPow g H _ _ hj1 hj17, ← hs]

/-- A cleared row reads a positive multiple of the underlying ruler residual.
The three witnesses are the exponent on the closed-port probability, the clearing
multiplier and the error constant. -/
def CutResidual (a : ℝ) (g e : ℕ) (raw target : ℝ) : Prop :=
  ∃ (l : ℕ) (C K : ℝ), e ≤ 3 ∧ l ≤ 18 ∧ 1 ≤ C ∧ C ≤ 2 ∧ 0 ≤ K ∧ K ≤ 100 ∧
    |raw - C * (cutWeight a g e l * target)| ≤ K * (cutWeight a g e l * a ^ 10)

section

variable {n g : ℕ} (hn : siteMainOverhead ≤ n) (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H)
    {μ : Setoid (Fin n) → ℝ} (hnn : ∀ π, 0 ≤ μ π) (hsum : ∑ π, μ π = 1)
    {a s : ℝ} (hs : s = pairConn μ (scalarVar idxS))
    (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s) {val : RulerCut → ℝ}
    (happrox : CutInterpApprox (starCutInterp hn (a ^ 2000) μ) val a (a ^ 50))

include hg hH hnn hsum ha hp happrox

/-- Cleared-row comparison for the `forbidden` test. -/
theorem residual_forbidden (pq : Fin 3) (ch : Bool) (r₁ r₂ : ZMod 3) :
    let y := exactScalarEnv g H (pairConn μ)
    CutResidual a g 3 ((PolyList.sub (clearedAssignPoly (idxCutScale 30) (.forbidden pq ch r₁ r₂))
        (PolyList.smul (lagrangeFact54 : ℤ) (sVar (idxRHSBase 0)))).eval y)
      (val (assignCut (.forbidden pq ch r₁ r₂)) - 1) := by
  intro y
  have hrhs := eval_rhs_base (g := g) (H := H) (base := pairConn μ) ha
  have happ := eval_clearedAssignPoly_std_approx hn hg hH hnn hsum ha hp happrox (d := 30) (e := 3)
    (l := 16) (by omega) (by omega) (by omega) (id := .forbidden pq ch r₁ r₂)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  refine ⟨16, 1, 1, by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [eval_sub, eval_smul, eval_sVar, Int.cast_natCast, one_mul]
  rw [hrhs.1]
  dsimp only [assignCut] at happ ⊢
  rw [show _ - cutWeight a g 3 16 -
        cutWeight a g 3 16 * (val (forbiddenPairCut (((orderedGroupPair pq).1, ch, r₁),
          ((orderedGroupPair pq).2, !(facingChunk (orderedGroupPair pq).1 (orderedGroupPair pq).2
            ch), r₂))) - 1) =
      _ - cutWeight a g 3 16 * val (forbiddenPairCut (((orderedGroupPair pq).1, ch, r₁),
          ((orderedGroupPair pq).2, !(facingChunk (orderedGroupPair pq).1 (orderedGroupPair pq).2
            ch), r₂))) by ring]
  simpa only [one_mul] using happ

/-- Cleared-row comparison for the `triple2` test. -/
theorem residual_triple2 (g' : Fin 3) (idx : Fin 20) :
    let y := exactScalarEnv g H (pairConn μ)
    CutResidual a g 3 ((PolyList.sub (clearedAssignPoly (idxCutScale 28) (.triple2 g' idx))
        (clearedAssignPoly (idxCutScale 28) (.triple1 g' idx))).eval y)
      (val (assignCut (.triple2 g' idx)) - val (assignCut (.triple1 g' idx))) := by
  intro y
  have ha1 := eval_clearedAssignPoly_std_approx hn hg hH hnn hsum ha hp happrox (d := 28) (e := 3)
    (l := 15) (by omega) (by omega) (by omega) (id := .triple1 g' idx)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  have ha2 := eval_clearedAssignPoly_std_approx hn hg hH hnn hsum ha hp happrox (d := 28) (e := 3)
    (l := 15) (by omega) (by omega) (by omega) (id := .triple2 g' idx)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  refine ⟨15, 1, 2, by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [eval_sub, one_mul]
  rw [mul_sub, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith only [ha1, ha2])

/-- Cleared-row comparison for the `triple3` test. -/
theorem residual_triple3 (g' : Fin 3) (idx : Fin 20) :
    let y := exactScalarEnv g H (pairConn μ)
    CutResidual a g 3 ((PolyList.sub (clearedAssignPoly (idxCutScale 28) (.triple3 g' idx))
        (clearedAssignPoly (idxCutScale 28) (.triple1 g' idx))).eval y)
      (val (assignCut (.triple3 g' idx)) - val (assignCut (.triple1 g' idx))) := by
  intro y
  have ha1 := eval_clearedAssignPoly_std_approx hn hg hH hnn hsum ha hp happrox (d := 28) (e := 3)
    (l := 15) (by omega) (by omega) (by omega) (id := .triple1 g' idx)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  have ha3 := eval_clearedAssignPoly_std_approx hn hg hH hnn hsum ha hp happrox (d := 28) (e := 3)
    (l := 15) (by omega) (by omega) (by omega) (id := .triple3 g' idx)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  refine ⟨15, 1, 2, by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [eval_sub, one_mul]
  rw [mul_sub, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith only [ha1, ha3])

/-- Cleared-row comparison for the `tripleSep` test. -/
theorem residual_tripleSep (g' : Fin 3) (idx : Fin 20) :
    let y := exactScalarEnv g H (pairConn μ)
    CutResidual a g 3 ((PolyList.sub (PolyList.sub (clearedAssignPoly (idxCutScale 28)
      (.tripleSepOmit g' idx))
          (clearedAssignPoly (idxCutScale 28) (.tripleSepOff g' idx)))
        (clearedAssignPoly (idxCutScale 28) (.triple1 g' idx))).eval y)
      (val (assignCut (.tripleSepOmit g' idx)) - val (assignCut (.triple1 g' idx))) := by
  intro y
  have ha1 := eval_clearedAssignPoly_std_approx hn hg hH hnn hsum ha hp happrox (d := 28) (e := 3)
    (l := 15) (by omega) (by omega) (by omega) (id := .triple1 g' idx)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  have haSep := eval_clearedAssignPoly_tripleSep_approx hn hg hH hnn hsum ha hp happrox g' idx
  refine ⟨15, 1, 3, by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [eval_sub, one_mul]
  rw [mul_sub, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith only [ha1, haSep])

include hs in
/-- Cleared-row comparison for the `display` test. -/
theorem residual_display (P : Fin 3) :
    let y := exactScalarEnv g H (pairConn μ)
    CutResidual a g 1 ((PolyList.sub (clearedAssignPoly (idxCutScale 24) (.display P))
        (PolyList.smul (lagrangeFact54 : ℤ) (PolyList.mul (sVar (idxRHSBase 1)) (sVar (idxSPow
          5))))).eval y)
      (val (displayCut P) - s ^ 5) := by
  intro y
  have hrhs := eval_rhs_base (g := g) (H := H) (base := pairConn μ) ha
  have hsp : ∀ j, 1 ≤ j → j ≤ 17 → y (scalarVar (idxSPow j)) = s ^ j :=
    fun _ => scalar_power_eq hs
  have happ := eval_clearedAssignPoly_std_approx hn hg hH hnn hsum ha hp happrox (d := 24) (e := 1)
    (l := 12) (by omega) (by omega) (by omega) (id := .display P)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  refine ⟨12, 1, 1, by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [eval_sub, eval_smul, eval_mul, eval_sVar, Int.cast_natCast, one_mul,
    hsp 5 (by omega) (by omega)]
  rw [← mul_assoc (lagrangeFact54 : ℝ), hrhs.2.1]
  rw [show _ - cutWeight a g 1 12 * s ^ 5 - cutWeight a g 1 12 * (val (displayCut P) - s ^ 5) =
    _ - cutWeight a g 1 12 * val (assignCut (.display P)) by dsimp only [assignCut]; ring]
  exact happ

include hs in
/-- Cleared-row comparison for the `twoDisplay` test. -/
theorem residual_twoDisplay (pq : Fin 3) :
    let y := exactScalarEnv g H (pairConn μ)
    CutResidual a g 1 ((PolyList.sub (clearedAssignPoly (idxCutScale 12) (.twoDisplay pq))
        (PolyList.smul (lagrangeFact54 : ℤ) (PolyList.mul (sVar (idxRHSBase 2)) (sVar (idxSPow
          10))))).eval y)
      (val (twoGroupDisplayCut (orderedGroupPair pq).1 (orderedGroupPair pq).2) - s ^ 10) := by
  intro y
  have hrhs := eval_rhs_base (g := g) (H := H) (base := pairConn μ) ha
  have hsp : ∀ j, 1 ≤ j → j ≤ 17 → y (scalarVar (idxSPow j)) = s ^ j :=
    fun _ => scalar_power_eq hs
  have happ := eval_clearedAssignPoly_std_approx hn hg hH hnn hsum ha hp happrox (d := 12) (e := 1)
    (l := 6) (by omega) (by omega) (by omega) (id := .twoDisplay pq)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  refine ⟨6, 1, 1, by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [eval_sub, eval_smul, eval_mul, eval_sVar, Int.cast_natCast, one_mul,
    hsp 10 (by omega) (by omega)]
  rw [← mul_assoc (lagrangeFact54 : ℝ), hrhs.2.2.1]
  rw [show _ - cutWeight a g 1 6 * s ^ 10 -
        cutWeight a g 1 6 * (val (twoGroupDisplayCut (orderedGroupPair pq).1
          (orderedGroupPair pq).2) - s ^ 10) =
    _ - cutWeight a g 1 6 * val (assignCut (.twoDisplay pq)) by
    dsimp only [assignCut]; ring]
  exact happ

/-- Cleared-row comparison for the `isolated` test. -/
theorem residual_isolated (pq : Fin 3) (ch side : Bool) (r : ZMod 3) :
    let y := exactScalarEnv g H (pairConn μ)
    CutResidual a g 3 ((clearedAssignPoly (idxCutScale 10) (.isolated pq ch side r)).eval y)
      (val (assignCut (.isolated pq ch side r))) := by
  intro y
  have happ := eval_clearedAssignPoly_std_approx hn hg hH hnn hsum ha hp happrox (d := 10) (e := 3)
    (l := 6) (by omega) (by omega) (by omega) (id := .isolated pq ch side r)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  refine ⟨6, 1, 1, by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simpa only [one_mul] using happ

/-- Cleared-row comparison for the `treeSum` test. -/
theorem residual_treeSum (pq : Fin 3) (eIdx : Fin 5) :
    let y := exactScalarEnv g H (pairConn μ)
    let P := (orderedGroupPair pq).1
    let Q := (orderedGroupPair pq).2
    let ed := (spanningTreeEdges P)[eIdx.val]'(by have := eIdx.isLt; simp [spanningTreeEdges])
    CutResidual a g 3 ((PolyList.sub (PolyList.sum (([0, 1, 2] : List (ZMod 3)).map fun r =>
          clearedAssignPoly (idxCutScale 10) (.treeEdge pq eIdx r)))
        (clearedAssignPoly (idxCutScale 10) (.twoDisplay pq))).eval y)
      ((∑ r : ZMod 3, val (treeEdgeCut P Q ed r)) - val (twoGroupDisplayCut P Q)) := by
  intro y P Q ed
  have haE : ∀ r : ZMod 3,
      |(clearedAssignPoly (idxCutScale 10) (.treeEdge pq eIdx r)).eval y -
        cutWeight a g 3 6 * val (treeEdgeCut P Q ed r)| ≤ cutWeight a g 3 6 * a ^ 10 := fun r =>
    eval_clearedAssignPoly_std_approx hn hg hH hnn hsum ha hp happrox (d := 10) (e := 3)
      (l := 6) (by omega) (by omega) (by omega) (id := .treeEdge pq eIdx r)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  have haD : |(clearedAssignPoly (idxCutScale 10) (.twoDisplay pq)).eval y -
      cutWeight a g 3 6 * val (twoGroupDisplayCut P Q)| ≤ cutWeight a g 3 6 * a ^ 10 :=
    eval_clearedAssignPoly_std_approx hn hg hH hnn hsum ha hp happrox (d := 10) (e := 3)
      (l := 6) (by omega) (by omega) (by omega) (id := .twoDisplay pq)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  have hsumZ3 : ∀ f : ZMod 3 → ℝ, ∑ r : ZMod 3, f r = f 0 + (f 1 + f 2) := fun f => by
    rw [show (univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
  refine ⟨6, 1, 4, by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [List.map_cons, List.map_nil, sum_cons, sum_nil, eval_sub, eval_append,
    PolyList.eval_nil, add_zero, one_mul, hsumZ3]
  rw [show (clearedAssignPoly (idxCutScale 10) (.treeEdge pq eIdx 0)).eval y +
        ((clearedAssignPoly (idxCutScale 10) (.treeEdge pq eIdx 1)).eval y +
        (clearedAssignPoly (idxCutScale 10) (.treeEdge pq eIdx 2)).eval y) -
        (clearedAssignPoly (idxCutScale 10) (.twoDisplay pq)).eval y -
        cutWeight a g 3 6 * (val (treeEdgeCut P Q ed 0) + (val (treeEdgeCut P Q ed 1) +
          val (treeEdgeCut P Q ed 2)) - val (twoGroupDisplayCut P Q)) =
      (((clearedAssignPoly (idxCutScale 10) (.treeEdge pq eIdx 0)).eval y -
          cutWeight a g 3 6 * val (treeEdgeCut P Q ed 0)) +
        ((clearedAssignPoly (idxCutScale 10) (.treeEdge pq eIdx 1)).eval y -
          cutWeight a g 3 6 * val (treeEdgeCut P Q ed 1))) +
      (((clearedAssignPoly (idxCutScale 10) (.treeEdge pq eIdx 2)).eval y -
          cutWeight a g 3 6 * val (treeEdgeCut P Q ed 2)) -
        ((clearedAssignPoly (idxCutScale 10) (.twoDisplay pq)).eval y -
          cutWeight a g 3 6 * val (twoGroupDisplayCut P Q))) by ring]
  have h0 := haE 0; have h1 := haE 1; have h2 := haE 2
  have t1 := abs_add_le ((clearedAssignPoly (idxCutScale 10) (.treeEdge pq eIdx 0)).eval y -
      cutWeight a g 3 6 * val (treeEdgeCut P Q ed 0))
    ((clearedAssignPoly (idxCutScale 10) (.treeEdge pq eIdx 1)).eval y -
      cutWeight a g 3 6 * val (treeEdgeCut P Q ed 1))
  have t2 := abs_sub ((clearedAssignPoly (idxCutScale 10) (.treeEdge pq eIdx 2)).eval y -
      cutWeight a g 3 6 * val (treeEdgeCut P Q ed 2))
    ((clearedAssignPoly (idxCutScale 10) (.twoDisplay pq)).eval y -
      cutWeight a g 3 6 * val (twoGroupDisplayCut P Q))
  exact (abs_add_le _ _).trans (by linarith only [t1, t2, h0, h1, h2, haD])

end

end Percolation.SiteMain
