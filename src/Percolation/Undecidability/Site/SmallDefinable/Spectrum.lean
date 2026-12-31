/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.SmallDefinable.ContactApproximation
public import Percolation.Undecidability.Site.SmallDefinable.RulerTest
public import Percolation.Undecidability.Ruler.Realize.SecondHit
public import Percolation.Undecidability.Ruler.Sound.BoxCounting

/-!
# The reciprocal spectrum of the site ruler

See `GUIDE.md` §10. Cut approximations apply with guard means t i ≤ 1 / 2. Arbitrarily small
positive scales force an integral reciprocal by closedness of the natural numbers. Conversely, a
deterministic contact network realizes each positive reciprocal.
-/

@[expose] public section

open Filter BernoulliCube Finset PosetLaws.Laws
open Percolation.SiteRuler
open scoped Percolation.Partitions Topology

namespace Percolation.SmallDefinable

private lemma sub_error {x x' y y' u v : ℝ} (hx : |x' - x| ≤ u) (hy : |y' - y| ≤ v) :
    |(x' - y') - (x - y)| ≤ u + v := by
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hx hy)

private lemma add_error {x x' y y' u v : ℝ} (hx : |x' - x| ≤ u) (hy : |y' - y| ≤ v) :
    |(x' + y') - (x + y)| ≤ u + v := by
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

private lemma cutKr_error {val val' : RulerCut → ℝ} {η : ℝ}
    (h : ∀ c : RulerCut, isValidCut c → |val' c - val c| ≤ η)
    (x : Port18) (r : ZMod 3) (S T : Finset (ZMod 3)) :
    |cutKr val' x r S T - cutKr val x r S T| ≤ η := by
  unfold cutKr
  split_ifs
  · exact h _ (treeEdgeCut_isValid (fixedTreeEdge_mem _) _)
  · exact h _ (twoOppCut_isValid x r S T)

/-- Stability of `RulerCutBounds` under a uniform perturbation `η` of every cut value. -/
private lemma rulerCutBounds_of_approx {val val' : RulerCut → ℝ} {a s ε₁ ε₃ η : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : RulerCutBounds val a s ε₁ ε₃) (hη : 0 ≤ η)
    (hdiff : ∀ c : RulerCut, isValidCut c → |val' c - val c| ≤ η) :
    RulerCutBounds val' a s (ε₁ + 16 * η) (ε₃ + 40 * η) := by
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha0 ha1
  have h1 := hdiff
  have hMr (x : Port18) (r : ZMod 3) :
      |cutMr val' (opponents x.1).1 (opponents x.1).2 r -
        cutMr val (opponents x.1).1 (opponents x.1).2 r| ≤ η :=
    h1 _ (treeEdgeCut_isValid (fixedTreeEdge_mem _) _)
  have hbrU (x r S) : |brU val' x r S - brU val x r S| ≤ 2 * η :=
    (sub_error (hMr x r) (cutKr_error h1 x r S ∅)).trans_eq (two_mul _).symm
  have hbrV (x r T) : |brV val' x r T - brV val x r T| ≤ 2 * η :=
    (sub_error (hMr x r) (cutKr_error h1 x r ∅ T)).trans_eq (two_mul _).symm
  have hbrUV (x r S T) : |brUV val' x r S T - brUV val x r S T| ≤ 4 * η :=
    (add_error (sub_error (hbrU x r S) (cutKr_error h1 x r ∅ T))
      (cutKr_error h1 x r S T)).trans_eq (by ring)
  refine
    { forbidden := fun e he => by
        have h := (abs_sub_le _ (val (forbiddenPairCut e)) 1).trans
          (add_le_add (h1 _ (forbiddenPairCut_isValid he)) (hb.forbidden e he))
        linarith
      triple := fun tr htr => by
        have hmem := (mem_filter.1 htr).2
        have h12 : tr.1 ≠ tr.2.1 := fun h => ne_of_lt hmem.2.2.1 (congrArg port18Equiv h)
        have h23 : tr.2.1 ≠ tr.2.2 := fun h => ne_of_lt hmem.2.2.2 (congrArg port18Equiv h)
        have h13 : tr.1 ≠ tr.2.2 := fun h =>
          ne_of_lt (hmem.2.2.1.trans hmem.2.2.2) (congrArg port18Equiv h)
        obtain ⟨v1, v2, v3, vs⟩ := tripleCut_isValid h12 h13 h23
        obtain ⟨b2, b3, bs⟩ := hb.triple tr htr
        have pair {c d : RulerCut} (hc : isValidCut c) (hd : isValidCut d)
            (h : |val c - val d| ≤ ε₃) : |val' c - val' d| ≤ ε₃ + 40 * η := by
          have h' := (abs_sub_le _ (val c) _).trans (add_le_add (h1 _ hc)
            ((abs_sub_le _ (val d) _).trans (add_le_add h ((abs_sub_comm _ _).trans_le (h1 _ hd)))))
          linarith only [hη, h']
        exact ⟨pair v2 v1 b2, pair v3 v1 b3, pair vs v1 bs⟩
      display := fun P => by
        have h := (abs_sub_le _ (val (displayCut P)) _).trans
          (add_le_add (h1 _ (displayCut_isValid P)) (hb.display P)); linarith
      twoDisplay := fun P Q hPQ => by
        have h := (abs_sub_le _ (val (twoGroupDisplayCut P Q)) _).trans
          (add_le_add (h1 _ (twoGroupDisplayCut_isValid P Q)) (hb.twoDisplay P Q hPQ)); linarith
      isolated := fun P Q hPQ c v hv => by
        have h := (abs_sub_le (val' (isolatedBoardCut P Q c v))
            (val (isolatedBoardCut P Q c v)) 0).trans
          (add_le_add (h1 _ (isolatedBoardCut_isValid hPQ c hv))
            (by simpa using hb.isolated P Q hPQ c v hv))
        simpa using h.trans (by linarith)
      treeSum := fun P Q hPQ e he => by
        have hsum : |(∑ r : ZMod 3, val' (treeEdgeCut P Q e r)) -
            ∑ r : ZMod 3, val (treeEdgeCut P Q e r)| ≤ 3 * η := by
          rw [← sum_sub_distrib]
          exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ =>
            h1 _ (treeEdgeCut_isValid he r)).trans (by simp [ZMod.card]))
        have hdiff' := sub_error hsum (h1 _ (twoGroupDisplayCut_isValid P Q))
        have htot := (abs_le.mpr (show -((ε₃ + (3 * η + η))) ≤
            (∑ r : ZMod 3, val' (treeEdgeCut P Q e r)) - val' (twoGroupDisplayCut P Q) ∧
            (∑ r : ZMod 3, val' (treeEdgeCut P Q e r)) - val' (twoGroupDisplayCut P Q) ≤
              ε₃ + (3 * η + η) from by
          have hb' := abs_le.1 (hb.treeSum P Q hPQ e he)
          have hd := abs_le.1 hdiff'
          constructor <;> linarith only [hb'.1, hb'.2, hd.1, hd.2]))
        linarith only [htot, hη]
      mr := fun P Q hPQ r => by
        have h := (abs_sub_le (cutMr val' P Q r) (cutMr val P Q r) _).trans
          (add_le_add (h1 _ (treeEdgeCut_isValid (fixedTreeEdge_mem P) r)) (hb.mr P Q hPQ r))
        linarith
      fullAgree := by
        have h := (abs_sub_le _ (val fullAgreeCut) _).trans
          (add_le_add (h1 _ (isValidCut_ofRed _ _ (subset_univ _))) hb.fullAgree); linarith
      oneOpp := fun x P hP S hSne hSu => by
        have hdiff' := sub_error (h1 _ (displayCut_isValid P)) (h1 _ (oneOppCut_isValid x P S))
        have h := (abs_sub_le _ _ _).trans
          (add_le_add hdiff' (hb.oneOpp x P hP S hSne hSu))
        linarith only [h, hη]
      tieReport := fun x => by
        have h := (abs_sub_le _ (brU val x 0 {0}) _).trans
          (add_le_add (hbrU x 0 {0}) (hb.tieReport x)); linarith
      tieMismatch := fun x => by
        have hd : (brU val' x 0 {0} + brV val' x 0 {0} - 2 * brUV val' x 0 {0} {0}) =
            ((brU val' x 0 {0} - brU val x 0 {0}) + (brV val' x 0 {0} - brV val x 0 {0}) -
              2 * (brUV val' x 0 {0} {0} - brUV val x 0 {0} {0})) +
            (brU val x 0 {0} + brV val x 0 {0} - 2 * brUV val x 0 {0} {0}) := by ring
        rw [hd]
        have h1' := hbrU x 0 {0}; have h2' := hbrV x 0 {0}
        have h3' := hbrUV x 0 {0} {0}
        have h2abs : |2 * (brUV val' x 0 {0} {0} - brUV val x 0 {0} {0})| ≤ 8 * η := by
          rw [abs_mul, abs_of_pos (zero_lt_two (α := ℝ))]; linarith
        have hA : |(brU val' x 0 {0} - brU val x 0 {0}) + (brV val' x 0 {0} - brV val x 0 {0}) -
            2 * (brUV val' x 0 {0} {0} - brUV val x 0 {0} {0})| ≤ 12 * η :=
          (abs_sub _ _).trans
            ((add_le_add ((abs_add_le _ _).trans (add_le_add h1' h2')) h2abs).trans (by linarith))
        have h := (abs_add_le _ _).trans (add_le_add hA (hb.tieMismatch x))
        linarith
      secondHit := fun x => by
        have hH : |rulerH val' x - rulerH val x| ≤ 24 * η :=
          (add_error (add_error
            (add_error (hbrUV x 1 {1} {0, 2}) (hbrUV x 1 {0, 1} {2}))
            (add_error (hbrUV x 2 {0, 2} {1}) (hbrUV x 2 {2} {0, 1})))
            (add_error (hbrUV x 0 {1} {2}) (hbrUV x 0 {2} {1}))).trans_eq (by ring)
        have hJ : |rulerJ val' x - rulerJ val x| ≤ 12 * η :=
          (add_error (add_error (add_error (hbrU x 1 {1}) (hbrV x 1 {2}))
            (add_error (hbrV x 2 {1}) (hbrU x 2 {2})))
            (add_error (hbrU x 0 {1}) (hbrU x 0 {2}))).trans_eq (by ring)
        have hd : (rulerH val' x - a ^ 2 * (rulerJ val' x -
              s ^ 10 * ((1 - s) ^ 2 / 2 + s ^ 2 * (1 - s)))) =
            ((rulerH val' x - rulerH val x) - a ^ 2 * (rulerJ val' x - rulerJ val x)) +
            (rulerH val x - a ^ 2 * (rulerJ val x -
              s ^ 10 * ((1 - s) ^ 2 / 2 + s ^ 2 * (1 - s)))) := by ring
        rw [hd]
        have haJ : |a ^ 2 * (rulerJ val' x - rulerJ val x)| ≤ 12 * η := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
          exact (mul_le_of_le_one_left (abs_nonneg _) ha2).trans hJ
        have h := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hH haJ))
          (hb.secondHit x))
        linarith }

private lemma cutProb_approx {a : ℝ} (ha0 : 0 < a) (ht_half : a ^ 2 ≤ 1 / 2)
    {μ' : Setoid (Fin 18 × Bool) → ℝ} {ce : ContactExperiment 18 Empty (fun _ => a ^ 2)}
    (hL1 : l1Norm (pairLaw ce - μ') < a ^ 39 / (100 * (2 : ℝ) ^ 18)) :
    ∀ c : RulerCut, isValidCut c → |cutProb ce c - cutVal μ' a c| ≤ a ^ 3 / 100 := by
  have hpat_lb : ∀ S : Finset (Fin 18), a ^ 36 / (2 : ℝ) ^ 18 ≤ patternProb (fun _ => a ^ 2) S :=
    fun S => by
    rw [patternProb_eq_patPow, patPow]
    have h1 : a ^ 36 ≤ (a ^ 2) ^ S.card := by
      have hc : S.card ≤ 18 := (card_le_univ S).trans_eq (Fintype.card_fin 18)
      calc a ^ 36 = (a ^ 2) ^ 18 := by ring
        _ ≤ (a ^ 2) ^ S.card := pow_le_pow_of_le_one (sq_nonneg a) (by nlinarith) hc
    have h2 : (1 / 2 : ℝ) ^ 18 ≤ (1 - a ^ 2) ^ (18 - S.card) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le 18 S.card)).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    have : (1 / 2 : ℝ) ^ 18 = ((2 : ℝ) ^ 18)⁻¹ := by rw [one_div, inv_pow]
    rw [div_eq_mul_inv, ← this]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  intro c hc
  have hp_pos : 0 < patternProb (fun _ => a ^ 2) c.viewFin :=
    patternProb_pos (fun _ _ => sq_pos_of_pos ha0) (fun _ _ => by linarith)
  have hN_diff := abs_lawProb_sub_le_l1Norm (pairLaw ce) μ' (rulerCutEvent c)
  have hdiv_eq : cutProb ce c - cutVal μ' a c =
      (lawProb (pairLaw ce) (rulerCutEvent c) - cutMass μ' c) /
        patternProb (fun _ => a ^ 2) c.viewFin := by
    rw [lawProb_pairLaw_rulerCutEvent ce (fun _ => sq_pos_of_pos ha0) hc, cutVal]
    field_simp [hp_pos.ne']
  rw [hdiv_eq, abs_div, abs_of_pos hp_pos]
  calc |lawProb (pairLaw ce) (rulerCutEvent c) - cutMass μ' c| /
        patternProb (fun _ => a ^ 2) c.viewFin
      ≤ (a ^ 39 / (100 * (2 : ℝ) ^ 18)) / (a ^ 36 / (2 : ℝ) ^ 18) :=
        div_le_div₀ (by positivity) (hN_diff.trans hL1.le) (by positivity) (hpat_lb _)
    _ = a ^ 3 / 100 := by field_simp [ha0.ne']

private lemma exists_rulerHyp_of_passes {T : Type*} [Finite T] {ι : Fin 18 × Bool ↪ T}
    {a s : ℝ} (hparams : RulerParams a s) (ha_half : a < 1 / 2)
    {μ : Setoid T → ℝ} (hμ : μ ∈ closure (siteLaws T)) (hpass : SiteRuler36Passes ι s a μ) :
    ∃ ce : ContactExperiment 18 Empty (fun _ => a ^ 2), RulerHyp (s := s) ce := by
  have ha0 := hparams.a_pos
  have ha_lt1 := hparams.a_lt_one
  obtain ⟨-, hsupp_prob, hguards_pat, hcb⟩ :=
    (siteRuler36Passes_iff_rulerCutBounds ι ha0 ha_lt1 μ).1 hpass
  set μ' := lawComap ι μ
  have hμ'_cl := lawComap_mem_closure_siteLaws ι hμ
  have hμ'_nn := nonneg_of_mem_closure
    (closure_siteLaws_subset_closure_finiteImageLaws _ hμ'_cl)
  have hsupp : μ' ∈ zeroFace (pairSupportForbidden 18) :=
    (mem_zeroFace_iff_lawProb_eq_zero hμ'_nn).2 hsupp_prob
  have ht_half : a ^ 2 ≤ 1 / 2 := by nlinarith
  have hguards : ∀ S : Finset (Fin 18),
      lawProb μ' (exactGuardEvent S) = patternProb (fun _ => a ^ 2) S := fun S => by
    rw [patternProb_eq_patPow]; exact hguards_pat S
  -- Approximate `μ'` in `ℓ¹` by a `ContactExperiment` `ce` within `η = a^39 / (100 * 2^18)`.
  have hη_pos : 0 < a ^ 39 / (100 * (2 : ℝ) ^ 18) := by positivity
  obtain ⟨ce, hL1, hposcov⟩ := exists_contactExperiment_of_closure_siteLaws_pairSupport
    hμ'_cl hsupp (fun _ => sq_pos_of_pos ha0) (fun _ => ht_half) hguards hη_pos
  have hcut_diff := cutProb_approx (μ' := μ') (ce := ce) ha0 ht_half hL1
  have ha3_nn : 0 ≤ a ^ 3 := pow_nonneg ha0.le 3
  have hcb_ce := rulerCutBounds_of_approx ha0.le ha_lt1.le hcb (by positivity) hcut_diff
  have ha3_le_a : a ^ 3 ≤ a := by nlinarith
  have hsmall : a ^ 3 / 2 + 40 * (a ^ 3 / 100) ≤ a ^ 3 := by linarith only [ha3_nn]
  have hlarge : a / 2 + 16 * (a ^ 3 / 100) ≤ a := by linarith only [ha0, ha3_le_a]
  have hhyp : RulerHyp (s := s) ce :=
    { params := hparams
      cuts :=
        { forbidden := fun e he => (hcb_ce.forbidden e he).trans hsmall
          triple := fun tr htr =>
            ⟨(hcb_ce.triple tr htr).1.trans hsmall,
             (hcb_ce.triple tr htr).2.1.trans hsmall,
             (hcb_ce.triple tr htr).2.2.trans hsmall⟩
          display := fun P => (hcb_ce.display P).trans hlarge
          twoDisplay := fun P Q hPQ => (hcb_ce.twoDisplay P Q hPQ).trans hlarge
          isolated := fun P Q hPQ c v hv => (hcb_ce.isolated P Q hPQ c v hv).trans hsmall
          treeSum := fun P Q hPQ e he => (hcb_ce.treeSum P Q hPQ e he).trans hsmall
          mr := fun P Q hPQ r => (hcb_ce.mr P Q hPQ r).trans hlarge
          fullAgree := hcb_ce.fullAgree.trans hlarge
          oneOpp := fun x P hP S hSne hSu =>
            (hcb_ce.oneOpp x P hP S hSne hSu).trans hlarge
          tieReport := fun x => (hcb_ce.tieReport x).trans hlarge
          tieMismatch := fun x => (hcb_ce.tieMismatch x).trans hlarge
          secondHit := fun x => (hcb_ce.secondHit x).trans hsmall }
      envCov_ge := fun c₁ c₂ => by
        classical
        have hanti : ∀ c : RulerCut, Antitone fun y : PortObs 18 Empty =>
            if c.holds y then (1 : ℝ) else 0 := fun c y₁ y₂ hle => by
          dsimp only
          by_cases h2 : c.holds y₂
          · rw [ite_eq_left h2, ite_eq_left (c.holds_anti hle h2)]
          · rw [ite_eq_right h2]; split_ifs <;> norm_num
        have h0 := hposcov c₁.viewFin c₂.viewFin _ _ (hanti c₁) (hanti c₂)
        exact (neg_nonpos.2 ha0.le).trans h0 }
  exact ⟨ce, hhyp⟩

private lemma passes_of_contact {T : Type*} [Finite T] {V : Set (Setoid T → ℝ)}
    (h₁ : siteLaws T ⊆ V) (ι : Fin 18 × Bool ↪ T) {a s : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (ce : ContactExperiment 18 Empty (fun _ => a ^ 2))
    (hmem : pairLaw ce ∈ siteLaws (Fin 18 × Bool))
    (hcb : RulerCutBounds (cutProb ce) a s (a / 2) (a ^ 3 / 2)) :
    ∃ μ ∈ V, SiteRuler36Passes ι s a μ := by
  classical
  obtain ⟨μ, hμ_site, hcomap, hiso⟩ := exists_siteLaw_comap_eq ι hmem
  refine ⟨μ, h₁ hμ_site, ?_⟩
  rw [siteRuler36Passes_iff_rulerCutBounds ι ha0 ha1 μ, hcomap]
  refine ⟨hiso, ?_, ?_, ?_⟩
  · rw [lawProb_pairLaw]
    have hzero : (fun y : PortObs 18 Empty =>
        if partOfPortObs y ∈ pairSupportForbidden 18 then (1 : ℝ) else 0) = fun _ => 0 :=
      funext fun y => ite_eq_right (partOfPortObs_notMem_forbidden y)
    rw [hzero, ContactExperiment.exp]
    have hcz : ∀ z : ce.Env, ce.condExp (fun _ => (0 : ℝ)) z = 0 := fun z =>
      bernExp_const _ 0
    rw [show ce.condExp (fun _ => (0 : ℝ)) = fun _ => 0 from funext hcz]
    exact ce.envExp_const 0
  · intro S
    rw [lawProb_pairLaw, ← patternProb_eq_patPow]
    have hobs : ∀ (z : ce.Env) (σ : ce.SiteIdx z → Bool),
        (if partOfPortObs (ce.obs z σ) ∈ exactGuardEvent S then (1 : ℝ) else 0) =
        (if (ce.obs z σ).1 = (fun i => decide (i ∈ S)) then 1 else 0) := fun z σ => by
      have hpat := partOfPortObs_mem_exactGuardEvent (ce.obs z σ) S
      by_cases hp : (ce.obs z σ).1 = (fun i => decide (i ∈ S))
      · rw [ite_eq_left hp, ite_eq_left (hpat.2 hp)]
      · rw [ite_eq_right hp, ite_eq_right (fun h => hp (hpat.1 h))]
    have hcond : ∀ z : ce.Env,
        ce.condExp (fun y => if partOfPortObs y ∈ exactGuardEvent S then (1 : ℝ) else 0) z =
          patternProb (fun _ => a ^ 2) S := fun z => by
      have h1 := ce.condExp_pattern_eq (fun _ => sq_pos_of_pos ha0) S (fun _ => (1 : ℝ)) z
      have h2 : ce.condPatternExp S (fun _ => (1 : ℝ)) z = 1 := by
        unfold ContactExperiment.condPatternExp
        simp only [mul_one, ← Fintype.prod_sum]
        exact prod_eq_one fun i _ => ce.sum_activeWordProb z i (sq_pos_of_pos ha0)
      rw [h2, mul_one] at h1
      rw [← h1]
      exact bernExp_congr _ fun σ => hobs z σ
    unfold ContactExperiment.exp
    rw [show ce.condExp (fun y => if partOfPortObs y ∈ exactGuardEvent S then (1 : ℝ) else 0) =
        fun _ => patternProb (fun _ => a ^ 2) S from funext hcond]
    exact ce.envExp_const _
  · have heq_cut : ∀ c : RulerCut, isValidCut c → cutVal (pairLaw ce) a c = cutProb ce c :=
      fun c hc => by
      have hp_pos : 0 < patternProb (fun _ => a ^ 2) c.viewFin :=
        patternProb_pos (fun _ _ => sq_pos_of_pos ha0) (fun _ _ => by nlinarith)
      unfold cutVal cutMass
      rw [lawProb_pairLaw_rulerCutEvent ce (fun _ => sq_pos_of_pos ha0) hc]
      field_simp [hp_pos.ne']
    have h0 := rulerCutBounds_of_approx (val := cutProb ce) (val' := cutVal (pairLaw ce) a)
      ha0.le ha1.le hcb (le_refl 0)
      (fun c hc => by rw [heq_cut c hc, sub_self, abs_zero])
    simp only [mul_zero, add_zero] at h0
    exact h0

/-- **36-terminal rational spectrum characterization**:
for any `V` with `siteLaws T ⊆ V ⊆ closure (siteLaws T)`, any embedding `ι : Fin 18 × Bool ↪ T`,
and any `s ∈ (0, 1]`, `SiteRuler36Passes ι s a μ` is satisfiable on `V` at arbitrarily small
`a > 0` if and only if `s = 1 / k` for a positive integer `k`. -/
theorem forall_exists_siteRuler36Passes_iff {T : Type*} [Finite T]
    {V : Set (Setoid T → ℝ)} (h₁ : siteLaws T ⊆ V) (h₂ : V ⊆ closure (siteLaws T))
    (ι : Fin 18 × Bool ↪ T) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    (∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ a < ε ∧ ∃ μ ∈ V, SiteRuler36Passes ι s a μ) ↔
      ∃ k : ℕ, 0 < k ∧ s = (k : ℝ)⁻¹ := by
  constructor
  · intro h
    have hclosed : IsClosed (Set.range ((↑) : ℕ → ℝ)) :=
      Nat.isClosedEmbedding_coe_real.isClosed_range
    have hmem : s⁻¹ ∈ Set.range ((↑) : ℕ → ℝ) := by
      rw [← hclosed.closure_eq]
      refine Metric.mem_closure_iff.2 fun δ hδ => ?_
      -- Choose `a` small enough for `RulerParams` and `a ^ (1 / 2048) < δ`.
      have hlim : Tendsto (fun a : ℝ => a ^ ((1 : ℝ) / 2048)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Real.continuousAt_rpow_const (0 : ℝ) ((1 : ℝ) / 2048)
          (Or.inr (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ a : ℝ in 𝓝[>] 0, a ^ ((1 : ℝ) / 2048) < δ :=
        hlim.eventually_lt_const hδ
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨ε₁, hε₁, hball⟩ := hev
      let ε₀ : ℝ := min ε₁ (min (1 / 2) (min ((2 : ℝ) ^ rulerScaleExp)⁻¹ (s ^ rulerScaleExp)))
      have hε₀ : 0 < ε₀ := lt_min hε₁ (lt_min (by norm_num) (lt_min (by positivity) (pow_pos hs _)))
      obtain ⟨a, ha0, haε, μ, hμV, hpass⟩ := h ε₀ hε₀
      have ha_half : a < 1 / 2 := haε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hparams : RulerParams a s :=
        { a_pos := ha0
          a_le := by
            have h1 : a ≤ ((2 : ℝ) ^ rulerScaleExp)⁻¹ :=
              haε.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
            have hpos : (0 : ℝ) < (2 : ℝ) ^ rulerScaleExp := by positivity
            calc a * (2 : ℝ) ^ rulerScaleExp
                ≤ ((2 : ℝ) ^ rulerScaleExp)⁻¹ * (2 : ℝ) ^ rulerScaleExp :=
                  mul_le_mul_of_nonneg_right h1 hpos.le
              _ = 1 := inv_mul_cancel₀ hpos.ne'
          s_pos := hs
          s_le_one := hs1
          a_le_s_pow := haε.le.trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _))) }
      obtain ⟨ce, hhyp⟩ := exists_rulerHyp_of_passes hparams ha_half (h₂ hμV) hpass
      obtain ⟨k, _, hk_dist⟩ := ruler_dist_inv_le hhyp
      have hdist_lt : a ^ ((1 : ℝ) / 2048) < δ :=
        hball (by
          rw [Real.dist_eq, sub_zero, abs_of_pos ha0]
          exact haε.trans_le (min_le_left _ _)) ha0
      refine ⟨(k : ℝ), ⟨k, rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      have : 1 / s = s⁻¹ := one_div s
      rw [this] at hk_dist
      rw [abs_sub_comm]
      exact hk_dist.trans_lt hdist_lt
    obtain ⟨k, hk⟩ := hmem
    refine ⟨k, Nat.pos_of_ne_zero fun h0 => ?_, by rw [hk, inv_inv]⟩
    rw [h0, Nat.cast_zero] at hk
    exact (inv_pos.2 hs).ne hk
  · rintro ⟨k, hk, rfl⟩ ε hε
    let x₀ : Port18 := (0, false, 0)
    let y₀ : Port18 := (0, false, 1)
    have hxy : x₀ ≠ y₀ := by decide
    have hg : x₀.1 = y₀.1 := rfl
    obtain ⟨a₀, ha₀, hreal⟩ := exists_ruler_realization k hk hxy hg
      (fun _ : Empty => ⟨0, by omega⟩) (c := 1 / 2) (by norm_num)
    let a : ℝ := min (a₀ / 2) (min (ε / 2) (1 / 2))
    have ha0 : 0 < a := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
    have haε : a < ε := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have ha1 : a < 1 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
    obtain ⟨hlt, hcuts, -, -, -⟩ := hreal ha0 ((min_le_left _ _).trans (by linarith))
    have hcuts' : RulerCutBounds
        (cutProb (rulerContactExp k hk x₀ y₀ (fun _ : Empty => ⟨0, by omega⟩)
          (a ^ 2) (sq_pos_of_pos ha0) hlt)) a (k : ℝ)⁻¹ (a / 2) (a ^ 3 / 2) := by
      simpa only [one_div, inv_mul_eq_div] using hcuts
    have hce_mem : pairLaw (rulerContactExp k hk x₀ y₀ (fun _ : Empty => ⟨0, by omega⟩)
        (a ^ 2) (sq_pos_of_pos ha0) hlt) ∈ siteLaws (Fin 18 × Bool) :=
      pairLaw_mem_siteLaws_of_unit _ () fun _ => rfl
    obtain ⟨μ, hμV, hpass⟩ := passes_of_contact h₁ ι ha0 ha1 _ hce_mem hcuts'
    exact ⟨a, ha0, haε, μ, hμV, hpass⟩

end Percolation.SmallDefinable
