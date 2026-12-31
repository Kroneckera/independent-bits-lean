/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Clock.Pretrial
public import Percolation.Influence.Clock.Step.Potential
public import Percolation.Influence.BondExponent.Clock.Node
public import Percolation.Influence.Clock.Step.Selection
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The initial bond clock node

Normalize oriented contacts by the connection derivative at the fair rates. The public
potential is its logarithm. For either arm the log-sum inequality bounds the mean surprise
by the logarithm of the mass before the exterior test. See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset ProbabilityTheory Percolation.Influence.Clock

namespace Percolation.Influence.BondExponent

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E] {G : Network V E} {a b : V}

section Surprise

variable {L T : Type*} [Fintype L] [DecidableEq L] {M : ClockModel L V E T}
  (n : ClockNode M G a b) {B : ℝ}

private theorem arm_surprise_le_log (arm : Bool)
    (hB : ∑ γ, n.armDensity arm γ * γ.interiorProb n.state ≤ B) :
    ∑ γ, n.armWeight arm γ * -Real.log (γ.successProb G n.state (if arm then b else a)) ≤
      Real.log B := by
  let q := fun γ => n.armDensity arm γ * γ.interiorProb n.state
  have hq (γ) : 0 ≤ q γ := mul_nonneg (n.armDensity_nonneg arm γ)
    (bernProb_nonneg (isBias_rateBias n.rate_nonneg) _)
  have hw (γ) : n.armWeight arm γ = q γ * γ.successProb G n.state (if arm then b else a) :=
    (mul_assoc ..).symm
  have hpos : 0 < ∑ γ, q γ := by
    refine zero_lt_one.trans_le ?_
    rw [← n.armWeight_sum arm]
    exact sum_le_sum fun γ _ => (hw γ).le.trans (mul_le_of_le_one_right (hq γ)
      (bernProb_le_one (isBias_rateBias n.rate_nonneg) _))
  have h := Real.mul_log_sum_div_le univ (a := n.armWeight arm) (b := q)
    (fun γ _ => n.armWeight_nonneg arm γ) (fun γ _ => hq γ)
    (fun γ _ hγ => by rw [hw, hγ, zero_mul])
  rw [n.armWeight_sum, one_mul, one_div, Real.log_inv] at h
  refine le_trans ?_ (Real.log_le_log hpos hB)
  rw [← neg_le_neg_iff]
  simp only [mul_neg, sum_neg_distrib, neg_neg]
  refine h.trans_eq (sum_congr rfl fun γ _ => ?_)
  rw [hw]
  by_cases hz : q γ = 0
  · rw [hz, zero_mul, zero_mul, zero_mul]
  · rw [mul_div_cancel_left₀ _ hz]

private theorem hbar_le_log_of_interiorMass_le
    (hB : ∀ arm, ∑ γ, n.armDensity arm γ * γ.interiorProb n.state ≤ B) :
    n.hbar ≤ Real.log B := by
  rw [ClockNode.hbar, Fintype.sum_bool, div_le_iff₀ zero_lt_two, mul_two]
  exact add_le_add (arm_surprise_le_log n true (hB true)) (arm_surprise_le_log n false (hB false))

end Surprise

private theorem initial_density_sum (hG : G.IsBond) (a b : V) {I : ℝ} (hI : 0 < I)
    (hd : rateDeriv (fun _ : E => Real.log 2) ({ω | G.conn ω a b}.indicator 1) = I) :
    ∑ j, Real.log 2 / I * (bondModel G a b).labelProb G ⟨⊥, fun _ => Real.log 2⟩ j = 1 := by
  let s : ClockState V E := ⟨⊥, fun _ => Real.log 2⟩
  calc
    _ = (∑ j, (bondModel G a b).intensity G s j) / I := by
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [div_mul_eq_mul_div]
      rfl
    _ = 1 := by
      have he : {ω | (s.eqv ⊔ G.conn ω) a b} = {ω | G.conn ω a b} := by
        ext ω
        change (⊥ ⊔ G.conn ω) a b ↔ G.conn ω a b
        rw [bot_sup_eq]
      rw [sum_intensity_eq_rateDeriv hG, he, show s.rate = fun _ => Real.log 2 from rfl,
        hd, div_self hI.ne']

variable [DecidableEq V]

open Classical in
private noncomputable def initialBondNode (hG : G.IsBond) (a b : V) {I : ℝ} (hI : 0 < I)
    (hd : rateDeriv (fun _ : E => Real.log 2) ({ω | G.conn ω a b}.indicator 1) = I) :
    ClockNode (bondModel G a b) G a b where
  state := ⟨⊥, fun _ => Real.log 2⟩
  rate_nonneg _ := Real.log_nonneg one_le_two
  density _ := Real.log 2 / I
  density_nonneg _ := div_nonneg (Real.log_nonneg one_le_two) hI.le
  normalized := initial_density_sum hG a b hI hd
  support _ _ := Real.log_pos one_lt_two
  armDensity arm γ := if IsBondPretrial G a b arm γ then Real.log 2 / I else 0
  armDensity_nonneg _ _ := by
    split
    · exact div_nonneg (Real.log_nonneg one_le_two) hI.le
    · exact le_rfl
  compatible := by
    intro arm γ h
    split at h
    · exact IsBondPretrial.compatible ‹_›
    · exact (lt_irrefl _ h).elim
  armWeight_coupling := by
    intro arm j ω _
    have he : (⊥ : Setoid V) ⊔ G.conn ω = G.conn ω := bot_sup_eq _
    simp only [ClockModel.labelEvent, he]
    exact bondPretrial_coupling G a b arm j ω (Real.log 2 / I)

private theorem initial_potF (n : ClockNode (bondModel G a b) G a b) {I : ℝ}
    (hr : ∀ e, n.state.rate e = Real.log 2) (hd : ∀ j, n.density j = Real.log 2 / I) :
    (bondModel G a b).potF G n.state n.post = Real.log I := by
  rw [n.potF_eq_sum_density]
  calc
    _ = ∑ j, n.post j * Real.log I := by
      refine sum_congr rfl fun j _ => ?_
      rw [hr, hd, div_div_eq_mul_div, mul_div_cancel_left₀ _ (Real.log_pos one_lt_two).ne']
    _ = _ := by rw [← sum_mul, n.post_sum, one_mul]

open Classical in
private theorem initial_hbar_le (hG : G.IsBond) (n : ClockNode (bondModel G a b) G a b)
    (hm : 1 ≤ Fintype.card E) {I : ℝ} (hI : 0 < I)
    (hd : ∀ arm γ, n.armDensity arm γ = if IsBondPretrial G a b arm γ then Real.log 2 / I else 0) :
    n.hbar ≤ Real.log (2 * Fintype.card E) - Real.log I := by
  have hm' : 0 < (Fintype.card E : ℝ) := Nat.cast_pos.mpr hm
  rw [← Real.log_div (mul_pos zero_lt_two hm').ne' hI.ne']
  refine hbar_le_log_of_interiorMass_le n fun arm => ?_
  calc
    _ = Real.log 2 / I * ∑ γ with IsBondPretrial G a b arm γ, γ.interiorProb n.state := by
      rw [mul_sum, sum_filter]
      exact sum_congr rfl fun γ _ => by rw [hd, ite_mul, zero_mul]
    _ ≤ Real.log 2 / I * Fintype.card E :=
      mul_le_mul_of_nonneg_left (sum_bondPretrial_interiorProb_le_card a b arm hG n.state
        n.rate_nonneg) (div_nonneg (Real.log_nonneg one_le_two) hI.le)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((Real.log_le_sub_one_of_pos zero_lt_two).trans (sub_le_self _ zero_le_one)) hm'.le) hI.le

/-- At fair rates and positive connection derivative `I` there is a normalized bond node
with public potential `log I` and mean surprise at most `log (2 * card E) - log I`. -/
theorem exists_initial_bondNode (hG : G.IsBond) (a b : V) (hm : 1 ≤ Fintype.card E)
    (hI : 0 < rateDeriv (fun _ : E => Real.log 2) ({ω | G.conn ω a b}.indicator 1)) :
    let I := rateDeriv (fun _ : E => Real.log 2) ({ω | G.conn ω a b}.indicator 1)
    ∃ nd : ClockNode (bondModel G a b) G a b, nd.state = ⟨⊥, fun _ => Real.log 2⟩ ∧
      (bondModel G a b).potF G nd.state nd.post = Real.log I ∧
      nd.hbar ≤ Real.log (2 * Fintype.card E) - Real.log I := by
  let nd := initialBondNode hG a b hI rfl
  exact ⟨nd, rfl, initial_potF nd (fun _ => rfl) (fun _ => rfl),
    initial_hbar_le hG nd hm hI (fun _ _ => rfl)⟩

end Percolation.Influence.BondExponent

/-! ### Disintegration at a fixed observation age -/

section

open BernoulliCube MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.BondExponent

variable {V E : Type*}

private theorem high_test {u : ℝ} {F : List (E × ℝ) → ℝ}
    (hp : ∀ w z, List.Perm w z → F w = F z)
    (hl : ∀ w z, (∀ p ∈ z, p.2 ≤ u) → F (w ++ z) = F w) (w : List (E × ℝ)) :
    F w = F (w.filter fun p => decide (u < p.2)) := by
  refine (hp _ _ (List.filter_append_perm (fun p => decide (u < p.2)) w).symm).trans
    (hl _ _ fun p h => ?_)
  simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] using (List.mem_filter.mp h).2

private theorem measurable_prefix {g : List (E × ℝ) → ℝ≥0∞}
    (hg : Measurable fun p : Placement E => g p.word) (m : ℕ) (w : List (E × ℝ))
    (π : Fin m → E) : Measurable fun u : Fin m → ℝ => g (w ++ List.ofFn fun k => (π k, u k)) := by
  rw [← Placement.word_ofWord w]
  exact measurable_marks_append (F := g) (Placement.measurable_iff.mp hg)
    (Placement.ofWord w).2.1 π measurable_const measurable_id

variable [Fintype V] [Fintype E] [DecidableEq E] {G : Network V E} {a b : V}
  {s : ClockState V E} {x : Tick}

private theorem freshAt_of_history (hr : ∀ e, 0 ≤ s.rate e) (hx : 0 ≤ x.age)
    {g : List (E × ℝ) → ℝ} (hg : ∀ w, 0 ≤ g w)
    (hm : Measurable fun p : Placement E => g p.word)
    (hd : ∀ w z, (∀ l ≤ x.age, wbFreezeTime G s.eqv a b l w = wbFreezeTime G s.eqv a b l z) →
      g w = g z) :
    FreshAt s (fun w => (bondModel G a b).exposure s (x.age, x.2.2, w))
      (Real.exp (-x.age)) g := by
  classical
  intro P F hF hp hfm hl
  have hprod (w) : 0 ≤ F w * g w := mul_nonneg (hF w).1 (hg w)
  have ha : FreezeStep.Adapted G s.eqv a b x.age (fun w => ENNReal.ofReal (F w * g w)) := by
    refine ⟨fun _ => ENNReal.ofReal_ne_top, ?_,
      measurable_prefix (g := fun w => ENNReal.ofReal (F w * g w)) ?_⟩
    · intro w z ht _ hhigh
      have he := (high_test hp hl w).trans ((hp _ _ hhigh).trans (high_test hp hl z).symm)
      rw [he, hd w z ht]
    · have hFm : Measurable fun p : Placement E => F p.word := Placement.measurable_iff.mpr hfm
      exact (hFm.mul hm).ennreal_ofReal
  have h := poissonLIntegral_wbFreeze_fresh G s.eqv a b hr hx ha
    (Ψ := fun _ y => if P y then 1 else 0) (fun _ _ => ite_nonneg zero_le_one le_rfl)
  simp only [← ENNReal.ofReal_mul (hprod _)] at h
  have hind (X : E → Bool) : {y | P (X ⊔ y)}.indicator (1 : (E → Bool) → ℝ) =
      fun y => if P (X ⊔ y) then 1 else 0 := by
    funext y
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  simpa only [conditionalTest, bondModel, bernProb_def, hind] using h

omit [Fintype E] [DecidableEq E] in
private theorem measurable_bond_spent [Finite E] (G : Network V E) (a b : V) (s : ClockState V E)
    (j : PortLabel V E) (x : Tick) : Measurable fun p : Placement E =>
      spent (speed G a b s.eqv j) p.word x.1 x.age := by
  have h := (measurable_speed G a b s.eqv j).comp
    (measurable_snd.prodMk (measurable_fst (α := Placement E)))
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioo x.1 x.age))).measurable

private theorem freshAt_endpoint (hr : ∀ e, 0 ≤ s.rate e) (hx : 0 ≤ x.age)
    (j : PortLabel V E) :
    let U := speed G a b s.eqv j
    let d := fun w => (bondModel G a b).exposure s (x.age, x.2.2, w)
    FreshAt s d (Real.exp (-x.age)) (endpointWeight timing U x) ∧
      FreshAt s d (Real.exp (-x.age))
        (fun w => endpointWeight timing U x w * (spent U w x.1 x.age / timing.budget)) := by
  let U := speed G a b s.eqv j
  have hb : 0 ≤ timing.budget := by change 0 ≤ bW; unfold bW; positivity
  have hS (w) : 0 ≤ spent U w x.1 x.age :=
    integral_nonneg fun l => (speed_mem G a b s.eqv j w l).1
  have hW (w) : 0 ≤ endpointWeight timing U x w := by
    unfold endpointWeight
    split
    · exact (Real.exp_pos _).le
    · exact div_nonneg (mul_nonneg (speed_mem G a b s.eqv j w x.age).1 (Real.exp_pos _).le) hb
  have mS := measurable_bond_spent G a b s j x
  have mW : Measurable fun p : Placement E => endpointWeight timing U x p.word := by
    have ms := (mS.neg.div_const timing.budget).exp
    have mu : Measurable fun p : Placement E => U p.word x.age :=
      (measurable_speed G a b s.eqv j).comp (measurable_const.prodMk measurable_id)
    unfold endpointWeight
    split
    · exact ms
    · exact (mu.mul ms).div_const timing.budget
  have hdep (w z) (ht : ∀ l ≤ x.age,
      wbFreezeTime G s.eqv a b l w = wbFreezeTime G s.eqv a b l z) :
      endpointWeight timing U x w = endpointWeight timing U x z ∧
      spent U w x.1 x.age = spent U z x.1 x.age := by
    have hu (l) (hl : l ≤ x.age) : U w l = U z l := by
      rw [show U = speed G a b s.eqv j from rfl, speed_apply, speed_apply, ht l hl]
    have hs : spent U w x.1 x.age = spent U z x.1 x.age :=
      setIntegral_congr_fun measurableSet_Ioo fun l hl => hu l hl.2.le
    exact ⟨by unfold endpointWeight survival; rw [hu _ le_rfl, hs], hs⟩
  refine ⟨freshAt_of_history hr hx hW mW (fun w z ht => (hdep w z ht).1),
    freshAt_of_history hr hx (fun w => mul_nonneg (hW w) (div_nonneg (hS w) hb))
      (mW.mul (mS.div_const timing.budget)) ?_⟩
  intro w z ht
  obtain ⟨h, h'⟩ := hdep w z ht
  exact congrArg₂ (· * ·) h (congrArg (· / timing.budget) h')

private theorem start_pos : ∀ᵐ b ∂timing.offset, 0 < b := by
  change ∀ᵐ b ∂Measure.dirac bL0, 0 < b
  rw [ae_dirac_eq, Filter.eventually_pure]
  unfold bL0
  positivity

variable [DecidableEq V] (nd : ClockNode (bondModel G a b) G a b)

private theorem ae_admissible :
    ∀ᵐ x ∂timing.law nd.state.rate, nd.Admissible ((step nd).obs x) := by
  filter_upwards [timing.ae_law nd.rate_nonneg, Timing.ae_law_start start_pos] with x hx hb
  have hw : 0 < x.1.2.1 ∧ x.1.2.2 = false := hx.1
  refine step_admissible nd (add_pos hb hw.1).le hw.2 fun k => ?_
  exact (hx.2 _ (List.mem_ofFn.mpr ⟨k, rfl⟩)).2

/-- The bond experiment satisfies the two weighted conditional completion identities and
all sampling requirements. The bond hypothesis is only needed for completion on labels. -/
theorem selection (_hG : G.IsBond) :
    Selection timing (bondModel G a b) nd.state (speed G a b nd.state.eqv) where
  prob := by change IsProbabilityMeasure (Measure.dirac bL0); infer_instance
  alpha := by change 0 < bAlpha; unfold bAlpha; positivity
  budget := by change 1 ≤ bW; norm_num [bW]
  cut := by intro H h; cases h
  start := start_pos
  bounds := speed_mem G a b nd.state.eqv
  perm := fun j _ _ hp => speed_perm G a b nd.state.eqv j hp
  measurable := fun j => measurable_speed G a b nd.state.eqv j
  exposure_perm := by
    intro l c w z hp
    exact congrArg₂ Exposure.mk (wbExposed_perm G nd.state.eqv a b l hp)
      (wbFreezeTime_perm G nd.state.eqv a b l hp)
  valid := (ae_admissible nd).mono fun _ ha => ha.valid
  opened := measurable_step_opened nd
  keep := measurable_step_keep nd
  fresh := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae start_pos,
      Measure.quasiMeasurePreserving_snd.ae (ae_durationBase timing.cut)] with x hb hx j
    have hv : 0 < x.2.1 ∧ x.2.2 = false := hx x.1
    exact freshAt_endpoint nd.rate_nonneg (add_pos hb hv.1).le j

/-- Almost sure admissibility and eventual unit speed on every supported successful word. -/
theorem selected (hG : G.IsBond) : Selected nd (selection nd hG) where
  admissible := ae_admissible nd
  eventual := fun _ _ _ hw hj _ => eventually_speed_eq_one hG (fun p hp => (hw p hp).1.1) hj

end Percolation.Influence.BondExponent

end

/-! ### A finite first moment for the onset of unit speed -/

section

open Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open Real (log exp log_nonpos log_one exp_add exp_zero le_log_iff_exp_le)
open scoped ENNReal

namespace Percolation.Influence.BondExponent

variable {E : Type*}

/-- A nonnegative onset age, zero on the empty placement. -/
noncomputable def onset (p : Placement E) : ℝ := ∑ k, max (-log (p.2.2 k)) 0

/-- Evaluate the onset on a fixed word of edge names. -/
@[simp] theorem onset_mk {m : ℕ} (π : Fin m → E) (u : Fin m → ℝ) :
    onset ⟨m, π, u⟩ = ∑ k, max (-log (u k)) 0 := rfl

/-- The onset is nonnegative even outside the support of the placement law. -/
theorem onset_nonneg (p : Placement E) : 0 ≤ onset p := sum_nonneg fun _ _ => le_max_right _ _

/-- The onset is measurable in the placement. -/
theorem measurable_onset : Measurable (onset (E := E)) := by
  refine Placement.measurable_iff.mpr fun m π => ?_
  simp only [onset_mk]
  exact measurable_sum _ fun k _ => (measurable_pi_apply k).log.neg.max measurable_const

private theorem lintegral_log_mark :
    (∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (max (-log u) 0)) = 1 := by
  have hi : IntegrableOn log (Set.Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      intervalIntegral.intervalIntegrable_log'
  have hn (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ -log u :=
    neg_nonneg.mpr (log_nonpos hu.1.le hu.2.le)
  have hv := integral_log_from_zero (b := 1)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, log_one,
    mul_zero, zero_sub] at hv
  rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun u => ENNReal.ofReal (-log u))
    (fun u hu => congrArg ENNReal.ofReal (max_eq_left (hn u hu))),
    ← ofReal_integral_eq_lintegral_ofReal (f := fun u => -log u) hi.neg
      ((ae_restrict_mem measurableSet_Ioo).mono hn), integral_neg, hv, neg_neg, ENNReal.ofReal_one]

private theorem lintegral_onset_cube (m : ℕ) (π : Fin m → E) :
    (∫⁻ u : Fin m → ℝ, ENNReal.ofReal (onset (Placement.ofWord
      (List.ofFn fun i => (π i, u i)))) ∂unitCubeMeas m) = m := by
  have h (u : Fin m → ℝ) : ENNReal.ofReal (onset (Placement.ofWord
      (List.ofFn fun i => (π i, u i)))) = ∑ i, ENNReal.ofReal (max (-log (u i)) 0) := by
    change ENNReal.ofReal (onset (Placement.ofWord (Placement.word ⟨m, π, u⟩))) = _
    rw [Placement.ofWord_word, onset_mk, ENNReal.ofReal_sum_of_nonneg fun _ _ => le_max_right _ _]
  simp_rw [h]
  have hm : Measurable fun u : ℝ => ENNReal.ofReal (max (-log u) 0) :=
    (measurable_id.log.neg.max measurable_const).ennreal_ofReal
  rw [lintegral_finsetSum univ (f := fun i (u : Fin m → ℝ) => ENNReal.ofReal (max (-log (u i)) 0))
    (fun i _ => hm.comp (measurable_pi_apply i))]
  have hi (i : Fin m) : (∫⁻ u : Fin m → ℝ, ENNReal.ofReal (max (-log (u i)) 0)
      ∂unitCubeMeas m) = 1 :=
    ((measurePreserving_eval
      (fun _ : Fin m => volume.restrict (Set.Ioo (0 : ℝ) 1)) i).lintegral_comp hm).trans
        lintegral_log_mark
  simp only [hi, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

section Moment

variable [Fintype E] {r : E → ℝ}

private theorem lintegral_onset (hr : ∀ e, 0 ≤ r e) :
    (∫⁻ p, ENNReal.ofReal (onset p) ∂placementLaw r) = ENNReal.ofReal (∑ e, r e) := by
  have hsum (m : ℕ) : (∑ π : Fin m → E, ENNReal.ofReal (∏ i, r (π i))) =
      ENNReal.ofReal ((∑ e, r e) ^ m) := by
    rw [Fintype.sum_pow r m, ENNReal.ofReal_sum_of_nonneg fun _ _ => prod_nonneg fun _ _ => hr _]
  have h := poissonLIntegral_one hr
  simp only [poissonLIntegral, lintegral_const, measure_univ, mul_one, hsum] at h
  rw [lintegral_placementLaw, poissonLIntegral]
  simp_rw [lintegral_onset_cube, ← sum_mul, hsum]
  rw [tsum_eq_zero_add' CompleteLattice.summable, Nat.cast_zero, mul_zero, mul_zero, zero_add]
  conv_rhs => rw [← mul_one (ENNReal.ofReal _), ← h, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hR : 0 ≤ ∑ e, r e := sum_nonneg fun _ _ => hr _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (pow_nonneg hR _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hR]
  apply congrArg ENNReal.ofReal
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hn : (n + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
  field_simp

/-- The onset has a finite first moment for every nonnegative rate vector. -/
theorem integrable_onset (hr : ∀ e, 0 ≤ r e) : Integrable onset (placementLaw r) := by
  refine ⟨measurable_onset.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ onset_nonneg)).mpr ?_⟩
  rw [lintegral_onset hr]
  exact ENNReal.ofReal_lt_top

/-- The mean onset equals the total rate: each uniform mark contributes mean one. -/
theorem integral_onset (hr : ∀ e, 0 ≤ r e) : (∫ p, onset p ∂placementLaw r) = ∑ e, r e := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ onset_nonneg)
    measurable_onset.aestronglyMeasurable, lintegral_onset hr,
    ENNReal.toReal_ofReal (sum_nonneg fun _ _ => hr _)]

end Moment

variable {V : Type*} [Fintype V] [DecidableEq E] {G : Network V E} {a b : V}
  {s : ClockState V E} {j : PortLabel V E} {p : Placement E} {l : ℝ}

/-- After the onset every successful contact runs at unit speed. The conclusion includes
exact equality at the onset, since all levels strictly below the cut see every atom. -/
theorem speed_eq_one_of_onset_le (hG : G.IsBond) (hp : ∀ q ∈ p.word, 0 < q.2)
    (hj : (bondModel G a b).labelEvent G s j (wordOccupied p.word)) (hl : onset p ≤ l) :
    speed G a b s.eqv j p.word l = 1 := by
  have hall (q) (hq : q ∈ p.word) : exp (-l) ≤ q.2 := by
    apply (le_log_iff_exp_le (hp q hq)).mp
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hq
    exact neg_le.mp ((le_max_left _ _).trans
      ((single_le_sum (fun i _ => le_max_right (-log (p.2.2 i)) 0) (mem_univ k)).trans hl))
  let t := wbFreezeTime G s.eqv a b l p.word j.edge
  have ht : t = exp (-l) := by
    refine le_antisymm (wbFreezeTime_le_exp_neg ..) (le_of_not_gt fun h => ?_)
    have ho : wordOccupied p.word ≤ wbOpen p.word t := by
      intro e
      refine Bool.le_iff_imp.mpr fun he => ?_
      obtain ⟨q, hq, rfl⟩ := of_decide_eq_true he
      exact wbOpen_eq_true.mpr ⟨q, hq, rfl, h.trans_le (hall q hq)⟩
    refine (lt_irrefl t) ((lt_wbFreezeTime_iff G s.eqv a b l p.word j.edge
      (wbFreezeTime_nonneg ..)).mpr ⟨h, wbEdge_mono G s.eqv a b ho le_rfl ?_⟩)
    obtain ⟨hab, ⟨ha, hpa⟩, hb, hpb⟩ := hj
    let P := s.eqv ⊔ G.conn (wordOccupied p.word)
    have hne : j.portA ≠ j.portB := fun he => hab (P.trans' (P.symm' hpa) (he ▸ hpb))
    intro x hx
    rcases hG.eq_or_eq_of_mem ha hb hne hx with rfl | rfl
    · exact Or.inl hpa
    · exact Or.inr (Or.inl hpb)
  change t * exp l = 1
  rw [ht, ← exp_add, neg_add_cancel, exp_zero]

end Percolation.Influence.BondExponent

end
