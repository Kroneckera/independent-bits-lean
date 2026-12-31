/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.CutBounds.Arithmetic
public import Percolation.Undecidability.Pair.SiteMain.CutBounds.ToRuler
public import Percolation.Undecidability.Pair.SiteMain.RowBounds.Stars
public import Percolation.Undecidability.Pair.SiteMain.Sound.CutApprox
public import Percolation.Undecidability.Pair.SiteMain.Sound.Outputs
public import Percolation.Undecidability.Pair.SiteMain.Sound.Rates
public import Percolation.Undecidability.Pair.SiteStars.SequentialDeletion
public import Percolation.Undecidability.Pair.SiteTrigger.ExistsExperiment
public import Percolation.Undecidability.Ruler.Sound.BoxCounting

/-!
# Rounding the outputs of a violating network to a positive root

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws PosetLaws.Laws Percolation.SiteTrigger
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

private lemma port_leak_bound {n : ℕ} (pm : PortMonitorData 18 (Fin n)) {V E : Type*}
    [Fintype E] [DecidableEq E] (G : Network V E) (f : Fin n → V) {p : E → ℝ} (hp_bias : IsBias p)
    {a : ℝ} (hchyp : pm.toPortTriple.ContactHyp (G.termLaw f p) (a ^ 80)) :
    ∀ j, lawProb (G.termLaw f p) (pm.toPortTriple.leakEvent j) ≤ (a ^ 80) ^ 4 := by
  classical
  let μ := G.termLaw f p
  have hnn := G.termLaw_nonneg f hp_bias
  have hcov_nn : 0 ≤ ∑ j₁ : Fin 18, ∑ j₂ : Fin 18 with j₁ < j₂, pm.toPortTriple.guardCov μ j₁ j₂ :=
    sum_nonneg fun j₁ _ => sum_nonneg fun j₂ _ => by
      rw [PortTriple.guardCov_termLaw]
      have hmono_g : ∀ j : Fin 18, Monotone fun ω => pm.toPortTriple.guardInd j
          (G.termPartition f ω) :=
        fun j ω₁ ω₂ h => by
          change (if G.conn ω₁ (f (pm.B j)) (f (pm.A j)) then (1 : ℝ) else 0) ≤
            (if G.conn ω₂ (f (pm.B j)) (f (pm.A j)) then 1 else 0)
          by_cases h1 : G.conn ω₁ (f (pm.B j)) (f (pm.A j))
          · simp [h1, G.conn_mono h h1]
          · simp [h1]; split_ifs <;> norm_num
      exact bernCov_nonneg hp_bias (hmono_g j₁) (hmono_g j₂)
  intro j
  have h1 := Finset.single_le_sum (f := fun j =>
      lawProb μ (pm.toPortTriple.splitEvent j) + lawProb μ (pm.toPortTriple.leakEvent j))
    (fun k _ => add_nonneg (lawProb_nonneg hnn _) (lawProb_nonneg hnn _)) (mem_univ j)
  have hsp_nn : 0 ≤ lawProb μ (pm.toPortTriple.splitEvent j) := lawProb_nonneg hnn _
  unfold PortTriple.ContactHyp at hchyp
  linarith only [h1, hsp_nn, hcov_nn, hchyp]

private lemma output_sum_le {a s u v x y : ℝ} (hp : RulerParams a s)
    (hox : |x - a ^ 2 * u| ≤ 40 * a ^ 4) (hoy : |y - a ^ 2 * v| ≤ 40 * a ^ 4)
    (hcomp_i : |x + y - a ^ 2| ≤ a ^ 3 / 500) : |u + v - 1| ≤ a := by
  have ha_sm := a_le_inv_million hp
  have hmul : a ^ 2 * |u + v - 1| ≤
      a ^ 2 * a := by
    have hmul_eq : a ^ 2 * |u + v - 1| =
        |a ^ 2 * (u + v - 1)| := by
      rw [abs_mul, abs_of_pos hp.t_pos]
    rw [hmul_eq]
    have hsp : a ^ 2 * (u + v - 1) =
        (x + y - a ^ 2) -
        (x - a ^ 2 * u) -
        (y - a ^ 2 * v) := by ring
    rw [hsp]
    have h1 := abs_sub (x + y - a ^ 2)
      (x - a ^ 2 * u)
    have h2 := abs_sub ((x + y - a ^ 2) -
      (x - a ^ 2 * u))
      (y - a ^ 2 * v)
    have ha4_le : 80 * a ^ 4 ≤ a ^ 3 / 2 := by
      rw [show a ^ 4 = a ^ 3 * a by rw [pow_succ]]
      nlinarith only [ha_sm, pow_nonneg hp.a_pos.le 3]
    have ha3 : a ^ 2 * a = a ^ 3 := by ring
    linarith only [h1, h2, hcomp_i, hox, hoy, ha4_le, ha3, pow_nonneg hp.a_pos.le 3]
  exact le_of_mul_le_mul_left hmul hp.t_pos

private lemma output_div_error_le {a s x u : ℝ} (hp : RulerParams a s)
    (hox : |x - a ^ 2 * u| ≤ 40 * a ^ 4) :
    |(x - a ^ 2 * u) / (a ^ 2 * s)| ≤ a ^ ((1 : ℝ) / 2048) := by
  have ha_sm := a_le_inv_million hp
  rw [abs_div, abs_of_pos (mul_pos hp.t_pos hp.s_pos)]
  have h1 : |x - a ^ 2 * u| /
      (a ^ 2 * s) ≤ 40 * a ^ 2 / s := by
    calc _ ≤ (40 * a ^ 4) / (a ^ 2 * s) :=
          div_le_div_of_nonneg_right hox (mul_pos hp.t_pos hp.s_pos).le
      _ = 40 * a ^ 2 / s := by field_simp [hp.a_pos.ne', hp.s_pos.ne']
  have hs_ge : a ≤ s := by
    have hpow : s ^ rulerScaleExp ≤ s := by
      have h1 : 1 ≤ rulerScaleExp := by unfold rulerScaleExp; exact Nat.one_le_pow 20 2 (by omega)
      exact (pow_le_pow_of_le_one hp.s_pos.le hp.s_le_one h1).trans_eq (pow_one s)
    exact hp.a_le_s_pow.trans hpow
  have h2 : 40 * a ^ 2 / s ≤ 40 * a := by
    rw [div_le_iff₀ hp.s_pos]
    have : 40 * a ^ 2 = (40 * a) * a := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hs_ge (by positivity [hp.a_pos])
  have h3 : 40 * a ≤ a ^ ((1 : ℝ) / 2048) := by
    have ha_half : a ^ ((1 : ℝ) / 2) ≤ a ^ ((1 : ℝ) / 2048) :=
      Real.rpow_le_rpow_of_exponent_ge hp.a_pos hp.a_lt_one.le (by norm_num)
    have hsq : (40 * a) ^ 2 ≤ a := by
      rw [mul_pow, show a ^ 2 = a * a by ring]; nlinarith only [ha_sm, hp.a_pos]
    have hsqrt : 40 * a ≤ √a := by
      rw [← Real.sqrt_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 40) hp.a_pos.le)]
      exact Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_eq_rpow] at hsqrt
    exact hsqrt.trans ha_half
  exact h1.trans (h2.trans h3)

/-- Per-unknown integer rounding from a violating finite hyperedge network. -/
private lemma exists_nat_close_of_violating_network {n b g : ℕ}
    (hg : 1 ≤ g) (hn : b + siteMainOverhead ≤ n) {P : PolyList ℕ} (hdeg : P.degree ≤ g)
    {V E : Type*} [Finite V] [Fintype E] [DecidableEq E]
    (G : Network V E) (f : Fin n → V) {p : E → ℝ} (hp_bias : IsBias p)
    (hneg : (sitePairEquationPoly (b, g, P)).eval (pairConn (G.termLaw f p)) < 0)
    (i : Fin b) :
    let H : ℤ := 1 + (P.coeffSum : ℤ)
    let μ := G.termLaw f p
    let s := pairConn μ (scalarVar idxS)
    let x := pairConn μ (scalarVar idxX)
    let a := exactA g H s x
    ∃ k : ℕ, 0 < k ∧
      |1 + pairConn μ (pairVar (coreB outPortX0) (outLabel i.val)) / (a ^ 2 * s) - (k : ℝ)| ≤
        2 * a ^ ((1 : ℝ) / 2048) := by
  classical
  dsimp only
  have hn_ov : siteMainOverhead ≤ n := by omega
  let μ := G.termLaw f p
  let H : ℤ := 1 + (P.coeffSum : ℤ)
  have hH : 1 ≤ H := by dsimp [H]; omega
  have hnn : ∀ π, 0 ≤ μ π := G.termLaw_nonneg f hp_bias
  have hsum : ∑ π, μ π = 1 := G.sum_termLaw_eq_one f p
  obtain ⟨ha_pos, hx_pos, hx_le, hp, hall⟩ :=
    row_bounds_of_sitePairEquationPoly_neg hg hn hdeg hnn hsum hneg
  generalize hs_eq : pairConn μ (scalarVar idxS) = s
  have h1s : s = pairConn μ (scalarVar idxS) := hs_eq.symm
  rw [hs_eq] at ha_pos hp
  generalize ha_eq : exactA g (1 + (P.coeffSum : ℤ)) s (pairConn μ (scalarVar idxX)) = a
  rw [ha_eq] at ha_pos hp
  have ha_eq' : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)) := by
    rw [← ha_eq, hs_eq]
  have hs_eq' : s = pairConn μ (scalarVar idxS) := h1s
  have hcore : ∀ R ∈ fixedCoreRows, |R.eval (exactScalarEnv g H (pairConn μ))| ≤
      exactScalarEnv g H (pairConn μ) (scalarVar idxW) / 500 := fun R hR =>
    hall R (by unfold allRows fixedRows; simp [hR])
  have hstar : ∀ R ∈ fixedStarRows, |R.eval (exactScalarEnv g H (pairConn μ))| ≤
      exactScalarEnv g H (pairConn μ) (scalarVar idxW) / 500 := fun R hR =>
    hall R (by unfold allRows fixedRows; simp [hR])
  have hcut : ∀ R ∈ fixedCutRows, |R.eval (exactScalarEnv g H (pairConn μ))| ≤
      exactScalarEnv g H (pairConn μ) (scalarVar idxW) / 500 := fun R hR =>
    hall R (by unfold allRows fixedRows; simp [hR])
  have hout : ∀ R ∈ dynOutRows b, |R.eval (exactScalarEnv g H (pairConn μ))| ≤
      exactScalarEnv g H (pairConn μ) (scalarVar idxW) / 500 := fun R hR =>
    hall R (by unfold allRows; simp [hR])
  have hmon := coreMonitorHyp_of_row_bounds hn_ov hsum ha_eq' hp hcore
  have hμ_mem : μ ∈ closure (siteLaws (Fin n)) := by
    rw [siteLaws_eq_hyperLaws]; exact subset_closure (G.termLaw_mem_hyperLaws f hp_bias)
  have hleak_anc := prob_not_noAnchorLeak_le hn_ov hμ_mem hmon
  have hsp := starParams_siteMainStarData hn_ov hp
  have hst := starPairTests_of_row_bounds hn_ov hsum ha_eq' hp hstar
  obtain ⟨bg, _, _, hread, htv_bg⟩ :=
    site_two_stars_sound (siteMainStarData n hn_ov (a ^ 2000)) hsp G f hp_bias hst
  -- Build core `PortMonitorData` with single output terminal `outLabel i`
  let o : Fin n := ⟨outLabel i.val, outLabel_lt i.isLt hn⟩
  have ho_ge : siteMainCoreCount ≤ o.val := by
    dsimp [o, outLabel, siteMainOverhead, siteMainCoreCount]; omega
  obtain ⟨hpt, ht_cal, hq_cal, hcomp⟩ :=
    corePairTests_of_row_bounds hn hnn hsum ha_eq' hp hcore hout (some i)
  let pm := siteMainCoreData n hn_ov (some o) (fun o' h => by cases h; exact ho_ge)
  let t : Fin 18 → ℝ := fun j => connProb μ (pm.B j) (pm.A j)
  change pm.PairTests (by omega) μ (a ^ 480) at hpt
  change ∀ j : Fin 18, |t j - a ^ 2| ≤ a ^ 480 / 500 at ht_cal
  change |connProb μ pm.U (pm.A ⟨0, by omega⟩) - a ^ 128| ≤ a ^ 480 / 500 at hq_cal
  have ha_sm := a_le_inv_million hp
  have ha2_sm : a ^ 2 ≤ (1000000 : ℝ)⁻¹ := a_pow_le_inv_million hp (by omega)
  have ht_mem : ∀ j, t j ∈ Set.Icc (0 : ℝ) (2 / 3) := fun j => by
    refine ⟨connProb_termLaw_nonneg G f hp_bias _ _, ?_⟩
    have h2 := (abs_le.1 (ht_cal j)).2
    have h480 : a ^ 480 ≤ (1000000 : ℝ)⁻¹ := a_pow_le_inv_million hp (by omega)
    linarith only [h2, ha2_sm, h480]
  have ht'_mem : ∀ _ : Fin 18, a ^ 2 ∈ Set.Icc (0 : ℝ) (2 / 3) := fun _ =>
    ⟨sq_nonneg a, ha2_sm.trans (by norm_num)⟩
  have ht_sum : ∑ j : Fin 18, t j ≤ 1 / 16 := by
    calc ∑ j : Fin 18, t j ≤ ∑ _j : Fin 18, (2 * a ^ 2) := sum_le_sum fun j _ => by
          have h2 := (abs_le.1 (ht_cal j)).2
          have h480 : a ^ 480 ≤ a ^ 2 := a_pow_le_pow hp (by omega)
          linarith only [h2, h480, sq_nonneg a]
      _ = 36 * a ^ 2 := by simp; ring
      _ ≤ 1 / 16 := by linarith only [ha2_sm]
  have hδ_le : a ^ 480 ≤ connProb μ pm.U (pm.A ⟨0, by omega⟩) * (a ^ 80) ^ 4 /
      (40 * ((4 * 18 + 2 + pm.L.card : ℕ) : ℝ) ^ 2) := by
    have hcardL : pm.L.card = 1 := by simp [pm, siteMainCoreData]
    rw [hcardL]
    have hq_ge : a ^ 128 / 2 ≤ connProb μ pm.U (pm.A ⟨0, by omega⟩) := by
      have h1 := (abs_le.1 hq_cal).1
      have h480 : a ^ 480 ≤ a ^ 128 := a_pow_le_pow hp (by omega)
      linarith only [h1, h480, pow_nonneg hp.a_pos.le 128]
    have hden_pos : (0 : ℝ) < 40 * ((4 * 18 + 2 + 1 : ℕ) : ℝ) ^ 2 := by norm_num
    rw [le_div_iff₀ hden_pos]
    have hsp : a ^ 480 = a ^ 128 * (a ^ 80) ^ 4 * a ^ 32 := by
      rw [← pow_mul, ← pow_add, ← pow_add]
    have ha32 : a ^ 32 ≤ (1000000 : ℝ)⁻¹ := a_pow_le_inv_million hp (by omega)
    have hnum : a ^ 32 * (40 * ((4 * 18 + 2 + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 2 := by
      have : (40 * ((4 * 18 + 2 + 1 : ℕ) : ℝ) ^ 2) ≤ 250000 := by norm_num
      nlinarith only [ha32, this, pow_nonneg hp.a_pos.le 32]
    have hnn1 : 0 ≤ a ^ 128 * (a ^ 80) ^ 4 := by positivity [hp.a_pos]
    calc a ^ 480 * (40 * ((4 * 18 + 2 + 1 : ℕ) : ℝ) ^ 2)
        = (a ^ 128 * (a ^ 80) ^ 4) * (a ^ 32 * (40 * ((4 * 18 + 2 + 1 : ℕ) : ℝ) ^ 2)) := by
          rw [hsp]; ring
      _ ≤ (a ^ 128 * (a ^ 80) ^ 4) * (1 / 2) := mul_le_mul_of_nonneg_left hnum hnn1
      _ = (a ^ 128 / 2) * (a ^ 80) ^ 4 := by ring
      _ ≤ connProb μ pm.U (pm.A ⟨0, by omega⟩) * (a ^ 80) ^ 4 :=
          mul_le_mul_of_nonneg_right hq_ge (pow_nonneg (pow_nonneg hp.a_pos.le 80) 4)
  have hτ_le : a ^ 80 ≤ 1 / 32 := (a_pow_le_inv_million hp (by omega)).trans (by norm_num)
  have hchyp := pm.contactHyp_of_pairTests (by omega)
    (subset_closure (G.termLaw_mem_hyperLaws f hp_bias))
    (pow_nonneg hp.a_pos.le 480) hδ_le hpt
  obtain ⟨ce₀, hTV, _, hassoc⟩ := exists_contactExperiment_of_pairTests (by omega) pm G f hp_bias
    (pow_pos hp.a_pos 80) hτ_le ht_sum (pow_pos hp.a_pos 480) hδ_le hpt
  set ce := ce₀.adjustRates ht_mem ht'_mem
  have ht_pos : ∀ j, 0 < t j := fun j => by
    have h1 := (abs_le.1 (ht_cal j)).1
    have h480 : a ^ 480 ≤ a ^ 2 * a ^ 2 := by rw [← pow_add]; exact a_pow_le_pow hp (by omega)
    nlinarith only [h1, h480, ha2_sm, sq_pos_of_pos hp.a_pos]
  have happrox : CutInterpApprox (starCutInterp hn_ov (a ^ 2000) μ) (cutProb ce) a (a ^ 50) :=
    cutInterpApprox_of_core_and_stars hn_ov ho_ge G f hp_bias hp hleak_anc bg hread htv_bg ce₀
      ht_cal ht_mem ht'_mem hTV
  -- Assemble `RulerHyp (s := s) ce`
  have hRuler : RulerHyp (s := s) ce :=
    { params := hp
      cuts := rulerCutBounds_of_fixedCutRows hn_ov hg hH hnn hsum hs_eq' ha_eq' hp happrox hcut
      envCov_ge := fun c₁ c₂ =>
        envCov_adjustRates_ge_neg_a hp ce₀ ht_cal ht_mem ht'_mem (hassoc ht_pos) c₁.viewFin
          c₂.viewFin (.inr ⟨fun y₁ y₂ hle => by
              by_cases h2 : c₁.holds y₂
              · simp [h2, c₁.holds_anti hle h2]
              · simp [h2]; split_ifs <;> norm_num,
            fun y₁ y₂ hle => by
              by_cases h2 : c₂.holds y₂
              · simp [h2, c₂.holds_anti hle h2]
              · simp [h2]; split_ifs <;> norm_num⟩)
          (fun y => by split_ifs <;> norm_num) (fun y => by split_ifs <;> norm_num) }
  -- Output reading bounds & covariance at `(outPortX0, outPortY0)`
  have hleak_pair : lawProb μ (pm.toPortTriple.leakEvent (port18Equiv outPortX0)) ≤ (a ^ 80) ^ 4 ∧
      lawProb μ (pm.toPortTriple.leakEvent (port18Equiv outPortY0)) ≤ (a ^ 80) ^ 4 := by
    have hle := port_leak_bound pm G f hp_bias hchyp
    exact ⟨hle _, hle _⟩
  set oL : pm.L := ⟨o, by simp [pm, siteMainCoreData]⟩
  have hox := abs_connProb_out_sub_t_mul_outputHit_le hn_ov ho_ge G f hp_bias hp ce₀ ht_cal
    ht_mem ht'_mem hleak_pair hTV (.inl rfl)
  have hoy := abs_connProb_out_sub_t_mul_outputHit_le hn_ov ho_ge G f hp_bias hp ce₀ ht_cal
    ht_mem ht'_mem hleak_pair hTV (.inr rfl)
  dsimp only at hox hoy
  have hcomp_i := hcomp i
  set bx : Fin n := ⟨coreB outPortX0, (coreB_lt _).trans
      (by dsimp only [siteMainOverhead] at hn_ov; omega)⟩
  set by_ : Fin n := ⟨coreB outPortY0, (coreB_lt _).trans
      (by dsimp only [siteMainOverhead] at hn_ov; omega)⟩
  have hbx_eq : pm.B (port18Equiv outPortX0) = bx := by
    apply Fin.ext; simp [pm, bx, siteMainCoreData]
  have hby_eq : pm.B (port18Equiv outPortY0) = by_ := by
    apply Fin.ext; simp [pm, by_, siteMainCoreData]
  rw [hbx_eq] at hox; rw [hby_eq] at hoy
  change |connProb μ bx o - a ^ 2 * outputHit ce oL outPortX0| ≤ 40 * a ^ 4 at hox
  change |connProb μ by_ o - a ^ 2 * outputHit ce oL outPortY0| ≤ 40 * a ^ 4 at hoy
  change |connProb μ bx o + connProb μ by_ o - a ^ 2| ≤ a ^ 3 / 500 at hcomp_i
  have hsum_out : |outputHit ce oL outPortX0 + outputHit ce oL outPortY0 - 1| ≤ a := by
    exact output_sum_le hp hox hoy hcomp_i
  have hcov_out : -a ≤ ce.envCov (condOutputHit ce oL outPortX0) (condOutputHit ce oL outPortY0) :=
    envCov_adjustRates_ge_neg_a hp ce₀ ht_cal ht_mem ht'_mem (hassoc ht_pos)
      {port18Equiv outPortX0} {port18Equiv outPortY0}
      (.inl ⟨fun y₁ y₂ hle => by
          by_cases h1 : y₁.2 (.inl oL) (.inr (port18Equiv outPortX0))
          · simp [h1, hle.2 h1]
          · simp [h1]; split_ifs <;> norm_num,
        fun y₁ y₂ hle => by
          by_cases h1 : y₁.2 (.inl oL) (.inr (port18Equiv outPortY0))
          · simp [h1, hle.2 h1]
          · simp [h1]; split_ifs <;> norm_num⟩)
      (fun y => by split_ifs <;> norm_num) (fun y => by split_ifs <;> norm_num)
  obtain ⟨j, hj⟩ := ruler_output_dist_le hRuler oL (x₀ := outPortX0) (y₀ := outPortY0)
    rfl (by decide) hsum_out hcov_out
  refine ⟨1 + j, by omega, ?_⟩
  have hpair_eq : pairConn μ (pairVar (coreB outPortX0) (outLabel i.val)) = connProb μ bx o := by
    have hlt : coreB outPortX0 < outLabel i.val := by
      have := coreB_lt outPortX0; unfold outLabel siteMainOverhead; omega
    unfold pairVar; rw [ite_eq_left hlt, pairConn_of_lt]
  rw [hpair_eq]
  have hcast : ((1 + j : ℕ) : ℝ) = 1 + (j : ℝ) := by push_cast; rfl
  rw [hcast, show 1 + connProb μ bx o / (a ^ 2 * s) - (1 + (j : ℝ)) =
    (connProb μ bx o - a ^ 2 * outputHit ce oL outPortX0) / (a ^ 2 * s) +
      (outputHit ce oL outPortX0 / s - (j : ℝ)) by field_simp [hp.a_pos.ne', hp.s_pos.ne']; ring]
  have hdiv_err := output_div_error_le hp hox
  exact (abs_add_le _ _).trans (by linarith only [hdiv_err, hj])

/-! ### Top-level soundness theorem -/

/-- **Soundness of `sitePairEquationPoly`**:
if `sitePairEquationPoly (b, g, P)` is strictly negative at `pairConn μ` for some law
`μ ∈ V ⊆ closure (siteLaws (Fin n))` (with `1 ≤ b`, `b + 276000 ≤ n`, `P.UsesOnly {i | i < b}`,
`P.degree ≤ g`), then `P` has a positive integer root (`P.HasPosRoot`). -/
theorem sound_sitePairEquationPoly {n b g : ℕ}
    (_hb : 1 ≤ b) (hn : b + siteMainOverhead ≤ n)
    {P : PolyList ℕ} (huse : P.UsesOnly {i | i < b}) (hdeg : P.degree ≤ g)
    {V : Set (Setoid (Fin n) → ℝ)} (hV_hi : V ⊆ closure (siteLaws (Fin n)))
    (hneg : ∃ μ ∈ V, (sitePairEquationPoly (b, g, P)).eval (pairConn μ) < 0) :
    P.HasPosRoot := by
  by_cases hg0 : g = 0
  · subst hg0
    obtain ⟨μ, -, hlt⟩ := hneg
    rw [eval_sitePairEquationPoly_zero] at hlt
    have hval_eq : P.eval (fun _ => (1 : ℤ)) = (P.map Prod.fst).sum := by
      clear hlt huse
      induction P with
      | nil => simp [PolyList.eval]
      | cons t ps ih =>
        have hlen0 : t.2.length = 0 := Nat.eq_zero_of_le_zero ((le_max_left _ _).trans hdeg)
        have hnil : t.2 = [] := List.eq_nil_of_length_eq_zero hlen0
        simp only [PolyList.eval, List.map_cons, List.sum_cons, hnil, List.map_nil, List.prod_nil,
          mul_one]
        congr 1
        exact ih ((le_max_right _ _).trans hdeg)
    have hreal : P.eval (fun _ => (1 : ℝ)) = ((P.eval (fun _ => (1 : ℤ)) : ℤ) : ℝ) := by
      rw [hval_eq]
      clear hlt huse hval_eq
      induction P with
      | nil => simp [PolyList.eval]
      | cons t ps ih =>
        have hlen0 : t.2.length = 0 := Nat.eq_zero_of_le_zero ((le_max_left _ _).trans hdeg)
        have hnil : t.2 = [] := List.eq_nil_of_length_eq_zero hlen0
        simp only [PolyList.eval, List.map_cons, List.sum_cons, hnil, List.map_nil, List.prod_nil,
          mul_one, Int.cast_add] at ih ⊢
        rw [ih ((le_max_right _ _).trans hdeg)]
    rw [hreal] at hlt
    have hsq : (((P.eval fun _ => (1 : ℤ)) : ℤ) : ℝ) ^ 2 < 1 / 4 := by linarith only [hlt]
    have habs : |((P.eval fun _ => (1 : ℤ) : ℤ) : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith only [hsq]
    have hzero : P.eval (fun _ => (1 : ℤ)) = 0 :=
      Int.abs_lt_one_iff.1 (by exact_mod_cast habs)
    exact ⟨fun _ => 1, fun _ => Nat.one_pos, hzero⟩
  · have hg : 1 ≤ g := Nat.pos_of_ne_zero hg0
    obtain ⟨μ₀, hμ₀, hlt₀⟩ := hneg
    have hopen : IsOpen {μ : Setoid (Fin n) → ℝ |
        (sitePairEquationPoly (b, g, P)).eval (pairConn μ) < 0} :=
      isOpen_lt ((PolyList.continuous_eval _).comp (continuous_pi fun e => continuous_pairConn e))
        continuous_const
    obtain ⟨μ, hlt, hμ_site⟩ := mem_closure_iff.1 (hV_hi hμ₀) _ hopen hlt₀
    rw [siteLaws_eq_hyperLaws] at hμ_site
    obtain ⟨h_v, m_e, G, p, hp_bias, rfl⟩ := hμ_site
    set μ := G.termLaw Sum.inl p
    set H : ℤ := 1 + (P.coeffSum : ℤ)
    set s := pairConn μ (scalarVar idxS)
    set x := pairConn μ (scalarVar idxX)
    set a := exactA g H s x
    have hnn : ∀ π, 0 ≤ μ π := G.termLaw_nonneg _ hp_bias
    have hsum : ∑ π, μ π = 1 := G.sum_termLaw_eq_one _ p
    obtain ⟨ha_pos, hx_pos, hx_le, hp, hall⟩ :=
      row_bounds_of_sitePairEquationPoly_neg hg hn hdeg hnn hsum hlt
    have hcore : ∀ R ∈ fixedCoreRows, |R.eval (exactScalarEnv g H (pairConn μ))| ≤
        exactScalarEnv g H (pairConn μ) (scalarVar idxW) / 500 := fun R hR =>
      hall R (by unfold allRows fixedRows; simp [hR])
    have hout : ∀ R ∈ dynOutRows b, |R.eval (exactScalarEnv g H (pairConn μ))| ≤
        exactScalarEnv g H (pairConn μ) (scalarVar idxW) / 500 := fun R hR =>
      hall R (by unfold allRows; simp [hR])
    have hcomp := (corePairTests_of_row_bounds hn hnn hsum rfl hp hcore hout none).2.2.2
    have hround : ∀ i : Fin b, ∃ k : ℕ, 0 < k ∧
        |1 + pairConn μ (pairVar (coreB outPortX0) (outLabel i.val)) / (a ^ 2 * s) - (k : ℝ)| ≤
          2 * a ^ ((1 : ℝ) / 2048) :=
      exists_nat_close_of_violating_network hg hn hdeg G Sum.inl hp_bias hlt
    let k : ℕ → ℕ := fun i => if hi : i < b then (hround ⟨i, hi⟩).choose else 1
    have hk_pos : ∀ i, 0 < k i := fun i => by
      dsimp [k]; split_ifs with hi
      · exact (hround ⟨i, hi⟩).choose_spec.1
      · exact Nat.one_pos
    have hk_close : ∀ i < b,
        |1 + pairConn μ (pairVar (coreB outPortX0) (outLabel i)) / (a ^ 2 * s) - (k i : ℝ)| ≤
          2 * a ^ ((1 : ℝ) / 2048) := fun i hi => by
      dsimp [k]; rw [dite_eq_left hi]; exact (hround ⟨i, hi⟩).choose_spec.2
    have hp_mem : ∀ i < b, 0 ≤ pairConn μ (pairVar (coreB outPortX0) (outLabel i)) ∧
        pairConn μ (pairVar (coreB outPortX0) (outLabel i)) ≤ 2 * a ^ 2 := fun i hi => by
      have hn_ov : siteMainOverhead ≤ n := by omega
      have hlt_pair : coreB outPortX0 < outLabel i := by
        have := coreB_lt outPortX0; unfold outLabel siteMainOverhead; omega
      have hpeq : pairConn μ (pairVar (coreB outPortX0) (outLabel i)) =
          connProb μ ⟨coreB outPortX0, (coreB_lt _).trans
            (by dsimp only [siteMainOverhead] at hn_ov; omega)⟩
            ⟨outLabel i, outLabel_lt hi hn⟩ := by
        unfold pairVar; rw [ite_eq_left hlt_pair, pairConn_of_lt]
      rw [hpeq]
      have h1 := connProb_termLaw_nonneg G Sum.inl hp_bias
        ⟨coreB outPortX0, (coreB_lt _).trans (by dsimp only [siteMainOverhead] at hn_ov; omega)⟩
        ⟨outLabel i, outLabel_lt hi hn⟩
      have h2 := connProb_termLaw_nonneg G Sum.inl hp_bias
        ⟨coreB outPortY0, (coreB_lt _).trans (by dsimp only [siteMainOverhead] at hn_ov; omega)⟩
        ⟨outLabel i, outLabel_lt hi hn⟩
      have hc := (abs_le.1 (hcomp ⟨i, hi⟩)).2
      have ha3 : a ^ 3 ≤ a ^ 2 := a_pow_le_pow hp (by omega)
      exact ⟨h1, by linarith only [h2, hc, ha3, sq_nonneg a]⟩
    have harith_raw := hall (arithRow g P) (by unfold allRows; simp)
    rw [eval_arithRow_exact hn huse hdeg hsum rfl rfl ha_pos hp.s_pos,
      exactScalarEnv_scalarVar g H (pairConn μ) (by unfold idxW siteMainUsedScalars; omega),
      exactScalarVal_idxW] at harith_raw
    exact hasPosRoot_of_arithRow_and_rounding hg huse hdeg hp hx_pos hx_le hp_mem hk_pos hk_close
      harith_raw

end Percolation.SiteMain
