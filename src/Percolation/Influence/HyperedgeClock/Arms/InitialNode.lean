/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Potential
public import Percolation.Influence.HyperedgeClock.Arms.PretrialSum
public import Percolation.Influence.Clock.Step.Selection
public import Percolation.Influence.HyperedgeClock.Clock.Freshness
public import Percolation.Influence.Clock.Step.DelayPrice
public import Percolation.Influence.HyperedgeClock.Ordinary.BillIntegrals
public import Percolation.Influence.HyperedgeClock.Scalar.Affine
public import Percolation.Influence.Clock.Step.MissMeasure
public import Percolation.Influence.Clock.Step.InteriorScan
public import Percolation.Influence.Clock.Step.SpeedStable
public import Percolation.Influence.Clock.Step.WindowShift

/-!
# The initial first-port clock node

The first-port labels partition each one-edge increment of the terminal connection event.
At fair rates both the public law and the possible hidden histories have constant density
on their respective events. The interior count bounds the mean surprise of the exterior
connection. See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset ProbabilityTheory Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
  (G : Network V E) (a b : V) (n : ℝ)

private theorem sum_port_indicators (P : Setoid V) (e : E) :
    open scoped Classical in
    (∑ j : PortLabel V E with j.edge = e,
      if (hyperedgeModel G a b n).event j P then (1 : ℝ) else 0) =
    (if (P ⊔ Setoid.block (G.members e : Set V)) a b then 1 else 0) -
      (if P a b then 1 else 0) := by
  classical
  by_cases hab : P a b
  · have h := (le_sup_left : P ≤ P ⊔ Setoid.block (G.members e : Set V)) hab
    simp only [hyperedgeModel_event, hab, not_true_eq_false, false_and, h, ↓reduceIte,
      sum_const_zero, sub_self]
  rw [ite_eq_right hab, sub_zero]
  split_ifs with hnew
  · obtain ⟨⟨p, hp, ha⟩, q, hq, hb⟩ := (Setoid.sup_block_iff.mp hnew).resolve_left hab
    obtain ⟨u, hu⟩ := exists_firstPortIn (G := G) (P := P) (e := e) ⟨p, hp, P.symm' ha⟩
    obtain ⟨v, hv⟩ := exists_firstPortIn (G := G) (P := P) (e := e) ⟨q, hq, hb⟩
    have hm : PortLabel.mk e u v ∈ ({j : PortLabel V E | j.edge = e} : Finset _) :=
      mem_filter.mpr ⟨mem_univ _, rfl⟩
    rw [sum_eq_single_of_mem _ hm]
    · exact ite_eq_left ⟨hab, hu, hv⟩
    · rintro ⟨f, u', v'⟩ hf hne
      obtain rfl : f = e := (mem_filter.mp hf).2
      refine ite_eq_right fun h => hne ?_
      rw [PortLabel.mk.injEq]
      exact ⟨rfl, h.2.1.unique hu, h.2.2.unique hv⟩
  · refine sum_eq_zero fun j hj => ite_eq_right fun h => hnew ?_
    rw [← (mem_filter.mp hj).2]
    exact Setoid.sup_block_iff.mpr (Or.inr ⟨⟨_, h.2.1.1, P.symm' h.2.1.2.1⟩,
      ⟨_, h.2.2.1, h.2.2.2.1⟩⟩)

/-- Total label intensity equals the rate derivative on any contracted network. This is
an algebraic identity and requires no positivity hypothesis on the residual rates. -/
theorem sum_intensity_eq_rateDeriv (s : ClockState V E) :
    ∑ j, (hyperedgeModel G a b n).intensity G s j =
      rateDeriv s.rate ({ω | (s.eqv ⊔ G.conn ω) a b}.indicator 1) := by
  classical
  rw [← sum_fiberwise univ PortLabel.edge, rateDeriv]
  refine sum_congr rfl fun e _ => ?_
  let S := univ.filter fun j : PortLabel V E => j.edge = e
  calc
    _ = s.rate e * ∑ j ∈ S, (hyperedgeModel G a b n).labelProb G s j := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [ClockModel.intensity_apply, hyperedgeModel_edge, (mem_filter.mp hj).2]
    _ = _ := by
      simp only [ClockModel.labelProb_apply, bernProb_def]
      rw [← bernExp_finset_sum]
      refine congrArg (s.rate e * ·) (bernExp_congr _ fun ω => ?_)
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      rw [G.conn_update_true_eq_sup, ← sup_assoc]
      exact sum_port_indicators G a b n _ _

-- On a sum of vertex types the label equality need not be the one derived from the order.
variable [DecidableEq (PortLabel V E)]

private theorem pretrial_coupling (arm : Bool) (j : PortLabel V E) (ω : E → Bool) (d : ℝ) :
    open scoped Classical in
    (if (hyperedgeModel G a b n).event j (G.conn ω) then d else 0) =
      ∑ γ : ArmState (PortLabel V E) V E with γ.label = j,
        if γ.Interior ω ∧ γ.Success G ⊥ (if arm then b else a) ω then
          if IsPretrial G a b arm γ then d else 0 else 0 := by
  classical
  by_cases h : (hyperedgeModel G a b n).event j (G.conn ω)
  · obtain ⟨γ, hj, hp, hi, hs⟩ := (event_iff_exists_pretrial n arm).mp h
    rw [ite_eq_left h, sum_eq_single_of_mem γ (mem_filter.mpr ⟨mem_univ _, hj⟩)]
    · rw [ite_eq_left ⟨hi, hs⟩, ite_eq_left hp]
    · intro δ hδ hne
      have hl : δ.label = γ.label := (mem_filter.mp hδ).2.trans hj.symm
      by_cases hd : IsPretrial G a b arm δ
      · rw [ite_eq_left hd]
        refine ite_eq_right fun hh => hne (hd.eq_of_conn hp hh.1 hi (congrArg PortLabel.edge hl) ?_)
        rw [(hd.compatible n).seed, (hp.compatible n).seed, hl]
      · rw [ite_eq_right hd, ite_self]
  · rw [ite_eq_right h]
    symm
    refine sum_eq_zero fun γ hγ => ?_
    by_cases hp : IsPretrial G a b arm γ
    · rw [ite_eq_left hp]
      exact ite_eq_right fun hh => h ((event_iff_exists_pretrial n arm).mpr
        ⟨γ, (mem_filter.mp hγ).2, hp, hh⟩)
    · rw [ite_eq_right hp, ite_self]

private theorem arm_surprise_le (nd : ClockNode (hyperedgeModel G a b n) G a b)
    (arm : Bool) {C : ℝ}
    (hC : ∑ γ, nd.armDensity arm γ * γ.interiorProb nd.state ≤ C) :
    ∑ γ, nd.armWeight arm γ * -Real.log (γ.successProb G nd.state (if arm then b else a)) ≤
      Real.log C := by
  let q (γ : ArmState (PortLabel V E) V E) := γ.successProb G nd.state (if arm then b else a)
  have hw := nd.armWeight_nonneg arm
  have hq (γ) (h : 0 < nd.armWeight arm γ) : 0 < (q γ)⁻¹ := inv_pos.mpr (nd.successProb_pos h)
  have h := Real.sum_mul_log_le univ (w := nd.armWeight arm) (x := fun γ => (q γ)⁻¹)
    (fun γ _ => hw γ) (fun γ _ => hq γ)
  rw [nd.armWeight_sum, one_mul, div_one] at h
  simp only [Real.log_inv] at h
  refine h.trans (Real.log_le_log ?_ ?_)
  · have hs := nd.armWeight_sum arm
    obtain ⟨γ, hγ, hn⟩ := exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
    have hp := (hw γ).lt_of_ne hn.symm
    exact sum_pos' (fun δ _ => mul_nonneg (hw δ) (inv_nonneg.mpr
      (bernProb_nonneg (isBias_rateBias nd.rate_nonneg) _))) ⟨γ, hγ, mul_pos hp (hq γ hp)⟩
  · refine (sum_le_sum fun γ _ => ?_).trans hC
    rcases (hw γ).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
      exact mul_nonneg (nd.armDensity_nonneg _ _)
        (bernProb_nonneg (isBias_rateBias nd.rate_nonneg) _)
    · have hne : q γ ≠ 0 := (nd.successProb_pos hp).ne'
      change nd.armDensity arm γ * (γ.interiorProb nd.state * q γ) * (q γ)⁻¹ ≤ _
      rw [← mul_assoc, mul_inv_cancel_right₀ hne]

/-- Initial first-port node on an arbitrary finite hyperedge network. The mean surprise
costs at most the logarithm of three times the number of edges divided by the derivative. -/
theorem exists_initial_clockNode_of_network
    (hI : 0 < rateDeriv (fun _ : E => Real.log 2) ({ω | G.conn ω a b}.indicator 1)) :
    ∃ nd : ClockNode (hyperedgeModel G a b n) G a b,
      nd.state = ⟨⊥, fun _ => Real.log 2⟩ ∧
      (hyperedgeModel G a b n).potF G nd.state nd.post =
        Real.log (rateDeriv (fun _ : E => Real.log 2) ({ω | G.conn ω a b}.indicator 1)) ∧
      nd.hbar ≤ Real.log (3 * (Fintype.card E : ℝ) /
        rateDeriv (fun _ : E => Real.log 2) ({ω | G.conn ω a b}.indicator 1)) := by
  classical
  let s : ClockState V E := ⟨⊥, fun _ => Real.log 2⟩
  let I := rateDeriv s.rate ({ω | G.conn ω a b}.indicator 1)
  let d := Real.log 2 / I
  have hr : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd : 0 < d := div_pos hr hI
  let nd : ClockNode (hyperedgeModel G a b n) G a b :=
    { state := s
      rate_nonneg := fun _ => hr.le
      density := fun _ => d
      density_nonneg := fun _ => hd.le
      normalized := by
        have heq : ∑ j, (hyperedgeModel G a b n).intensity G s j = I := by
          have hc : {ω | (s.eqv ⊔ G.conn ω) a b} = {ω | G.conn ω a b} := by
            ext ω
            change (⊥ ⊔ G.conn ω) a b ↔ G.conn ω a b
            rw [bot_sup_eq]
          rw [sum_intensity_eq_rateDeriv, hc]
        simp only [d, div_mul_eq_mul_div, ← sum_div]
        exact (div_eq_one_iff_eq hI.ne').mpr heq
      support := fun _ _ => hr
      armDensity := fun arm γ => if IsPretrial G a b arm γ then d else 0
      armDensity_nonneg := fun _ _ => by split <;> [exact hd.le; exact le_rfl]
      compatible := fun arm γ h => by
        split at h
        · next hp => exact hp.compatible n
        · exact (lt_irrefl _ h).elim
      armWeight_coupling := fun arm j ω _ => by
        simp only [ClockModel.labelEvent, s, bot_sup_eq]
        exact pretrial_coupling G a b n arm j ω d }
  refine ⟨nd, rfl, ?_, ?_⟩
  · rw [nd.potF_eq_sum_density]
    have he (j) : nd.state.rate ((hyperedgeModel G a b n).edge j) / nd.density j = I :=
      div_div_cancel₀ hr.ne'
    simp only [he, ← sum_mul, nd.post_sum, one_mul]
    rfl
  · have bound (arm : Bool) : ∑ γ, nd.armDensity arm γ * γ.interiorProb nd.state ≤
        3 * (Fintype.card E : ℝ) / I := by
      change (∑ γ, (if IsPretrial G a b arm γ then d else 0) * γ.interiorProb s) ≤ _
      simp only [ite_mul, zero_mul, ← sum_filter, ← mul_sum]
      refine (mul_le_mul_of_nonneg_left (sum_pretrial_interiorProb_le G a b arm) hd.le).trans ?_
      have hr' : Real.log 2 ≤ 1 :=
        (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans_eq (by norm_num)
      unfold d
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) hr') hI.le
    rw [ClockNode.hbar, Fintype.sum_bool, div_le_iff₀ zero_lt_two, mul_two]
    exact add_le_add (arm_surprise_le G a b n nd true (bound true))
      (arm_surprise_le G a b n nd false (bound false))

/-- Initial node with the site-model surprise budget, for any value of the clock parameter. -/
theorem exists_initial_clockNode {E : Type*} [Fintype E] [DecidableEq E]
    [LinearOrder (Bool ⊕ Sym2 E)] (G : Network (Bool ⊕ Sym2 E) E) (n : ℝ)
    (_hG : IsSiteHypergraph G) (hm : 1 ≤ Fintype.card E)
    (hI : 0 < rateDeriv (fun _ : E => Real.log 2)
      ({ω | G.conn ω (.inl false) (.inl true)}.indicator 1)) :
    ∃ nd : ClockNode (hyperedgeModel G (.inl false) (.inl true) n) G (.inl false) (.inl true),
      nd.state = ⟨⊥, fun _ => Real.log 2⟩ ∧
      (hyperedgeModel G (.inl false) (.inl true) n).potF G nd.state nd.post =
        Real.log (rateDeriv (fun _ : E => Real.log 2)
          ({ω | G.conn ω (.inl false) (.inl true)}.indicator 1)) ∧
      nd.hbar ≤ Real.log (10 * (Fintype.card E : ℝ) / rateDeriv (fun _ : E => Real.log 2)
        ({ω | G.conn ω (.inl false) (.inl true)}.indicator 1)) := by
  obtain ⟨nd, hs, hf, hh⟩ := exists_initial_clockNode_of_network G _ _ n hI
  have hm' : 0 < (Fintype.card E : ℝ) := by exact_mod_cast hm
  exact ⟨nd, hs, hf, hh.trans (Real.log_le_log (div_pos (by positivity) hI)
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 10) hm'.le) hI.le))⟩

end Percolation.Influence.HyperedgeClock

/-! ### Disintegration at a fixed observation age -/

section

open BernoulliCube MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*}

/-! ### Bounded tests of the first disclosure -/

private structure FirstWeight (L B : ℝ) (g : List (E × ℝ) → ℝ) : Prop where
  mem : ∀ w, g w ∈ Set.Icc 0 B
  perm : ∀ w z, List.Perm w z → g w = g z
  meas : ∀ (m : ℕ) (π : Fin m → E),
    Measurable fun u : Fin m → ℝ => g (List.ofFn fun i => (π i, u i))
  dep : ∀ w z, (∀ p ∈ z, p.2 ≤ Real.exp (-L)) → g (w ++ z) = g w

private theorem FirstWeight.mul {L A B : ℝ} {f g : List (E × ℝ) → ℝ}
    (hf : FirstWeight L A f) (hg : FirstWeight L B g) :
    FirstWeight L (A * B) (fun w => f w * g w) where
  mem w := ⟨mul_nonneg (hf.mem w).1 (hg.mem w).1,
    mul_le_mul (hf.mem w).2 (hg.mem w).2 (hg.mem w).1 ((hf.mem w).1.trans (hf.mem w).2)⟩
  perm w z h := congrArg₂ (· * ·) (hf.perm w z h) (hg.perm w z h)
  meas m π := (hf.meas m π).mul (hg.meas m π)
  dep w z h := congrArg₂ (· * ·) (hf.dep w z h) (hg.dep w z h)

private theorem FirstWeight.integral [Fintype E] {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {L B : ℝ} {g : List (E × ℝ) → ℝ} (hg : FirstWeight L B g)
    (f : List (E × ℝ) → ℝ) (hf : ∀ w, f w ∈ Set.Icc 0 1)
    (hm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun u : Fin m → ℝ => f (List.ofFn fun i => (π i, u i))) :
    (poissonLIntegral r fun w => ENNReal.ofReal (g w * f w)) =
      ENNReal.ofReal (markedPoissonExp r fun _ π _ u =>
        let w := List.ofFn fun i => (π i, u i)
        g w * f w) :=
  poissonLIntegral_eq_ofReal_markedPoissonExp hr (f := fun w => g w * f w)
    (fun w => mul_nonneg (hg.mem w).1 (hf w).1)
    (fun w => (mul_le_of_le_one_right (hg.mem w).1 (hf w).2).trans (hg.mem w).2)
    (fun m π => (hg.meas m π).mul (hm m π))

section Completion

variable [Fintype E] [DecidableEq E] (G : Network V E) (a b : V) (s : ClockState V E)
  (n : ℝ) {L : ℝ} (c : Bool)

private theorem measurable_completion (P : (E → Bool) → Prop) (m : ℕ) (π : Fin m → E) :
    Measurable fun u : Fin m → ℝ =>
      conditionalTest s (stepExposure G a b s.eqv n L c π u) P := by
  have h : Measurable fun p : (E → ℝ) × (E → Bool) => bernProb p.1 {y | P (p.2 ⊔ y)} :=
    measurable_from_prod_countable_left fun ω => (continuous_bernProb {y | P (ω ⊔ y)}).measurable
  have hL : Measurable fun x : Fin m → ℝ => (L, x) := measurable_const.prodMk measurable_id
  have hr : Measurable fun u => rateBias (nextState G a b s n L c π u).rate := by
    refine Measurable.of_eval fun e => ?_
    simp only [rateBias_apply, nextState_rate]
    have hk := (measurable_retFrac G a b s.eqv n c π e).comp hL
    exact measurable_const.sub (hk.mul_const (s.rate e)).neg.exp
  have ho := (measurable_stepExposure_opened G a b s.eqv n c π).comp hL
  have hm := h.comp (hr.prodMk ho)
  exact hm

private theorem completion_mem (hr : ∀ e, 0 ≤ s.rate e) (P : (E → Bool) → Prop)
    (w : List (E × ℝ)) :
    conditionalTest s (wordExposure G a b s.eqv n L c w) P ∈ Set.Icc 0 1 := by
  rw [← Placement.word_ofWord w, Placement.word, wordExposure_ofFn]
  have hp := isBias_rateBias (r := (nextState G a b s n L c (Placement.ofWord w).2.1
    (Placement.ofWord w).2.2).rate) fun e => mul_nonneg (retFrac_nonneg ..) (hr e)
  exact ⟨bernProb_nonneg hp _, bernProb_le_one hp _⟩

private theorem freshAt_wordExposure (hr : ∀ e, 0 ≤ s.rate e) (hL : 0 ≤ L)
    {B : ℝ} {g : List (E × ℝ) → ℝ} (hg : FirstWeight L B g) :
    FreshAt s (wordExposure G a b s.eqv n L c) (Real.exp (-L)) g := by
  classical
  intro P F hF hperm hm hdep
  have h := FirstWeight.mul (show FirstWeight L 1 F from ⟨hF, hperm, hm, hdep⟩) hg
  let Ψ (ω : E → Bool) : ℝ := if P ω then 1 else 0
  have hΨ (ω) : Ψ ω ∈ Set.Icc 0 1 := by
    unfold Ψ
    split <;> simp
  have left := h.integral hr _ (completion_mem G a b s n (L := L) c hr P) (by
    intro m π
    simp only [wordExposure_ofFn]
    exact measurable_completion G a b s n c P m π)
  have right := h.integral hr (fun w => Ψ (wordOccupied w)) (fun _ => hΨ _) (by
    intro m π
    simp only [wordOccupied_ofFn]
    exact measurable_const)
  refine left.trans (Eq.trans (congrArg ENNReal.ofReal ?_) right.symm)
  have hreal := markedPoissonExp_hcRetFrac_fresh_or G a b s.eqv hr n hL c
    ((h.mem []).1.trans (h.mem []).2) (fun w => (h.mem w).1) (fun w => (h.mem w).2)
    h.perm h.dep h.meas (Ψ := Ψ) (fun ω => (hΨ ω).1)
  simpa only [conditionalTest, wordExposure_ofFn, wordOccupied_ofFn, stepExposure, Ψ,
    bernExp_ite_one] using hreal

end Completion

/-! ### Endpoint weight and spent hazard -/

section Weights

variable [DecidableEq E] (G : Network V E) (a b : V) (eqv : Setoid V) (j : PortLabel V E)
  (n : ℝ) (x : Tick)

private theorem endpoint_ofFn {m : ℕ} (π : Fin m → E) (u : Fin m → ℝ) :
    endpointWeight (timing n) (speed G a b eqv j) x (List.ofFn fun i => (π i, u i)) =
      clockWeight G a b eqv j π u x.1 x.age x.2.2 := by
  simp only [endpointWeight, survival, spent, speed_ofFn]
  rfl

private theorem firstWeight_endpoint :
    FirstWeight x.age 1 (endpointWeight (timing n) (speed G a b eqv j) x) where
  mem w := by
    rw [← Placement.word_ofWord w, Placement.word, endpoint_ofFn]
    exact clockWeight_mem ..
  perm w z h := by
    unfold endpointWeight survival spent speed
    rw [wordClockSpeed_perm G a b eqv j h]
  meas m π := by
    simp only [endpoint_ofFn]
    have hL : Measurable fun u : Fin m → ℝ => (x.age, u) := measurable_const.prodMk measurable_id
    have hm := (measurable_clockWeight G a b eqv j π x.1 x.2.2).comp hL
    exact hm
  dep w z hz := by
    have hs : survival (timing n) (speed G a b eqv j) (w ++ z) x.1 x.age =
        survival (timing n) (speed G a b eqv j) w x.1 x.age :=
      wordClockSurv_append_le G a b eqv j w z hz
    rw [endpointWeight, endpointWeight, hs]
    unfold speed
    rw [wordClockSpeed_append_le G a b eqv j w z le_rfl hz]

private theorem firstWeight_hazard (hx : x.1 ≤ x.age) :
    FirstWeight x.age ((x.age - x.1) / hW)
      (fun w => spent (speed G a b eqv j) w x.1 x.age / (timing n).budget) where
  mem w := by
    rw [← Placement.word_ofWord w, Placement.word, spent, speed_ofFn]
    exact ⟨div_nonneg (clockCumul_nonneg ..) hW_pos.le,
      div_le_div_of_nonneg_right (clockCumul_le G a b eqv j _ _ hx) hW_pos.le⟩
  perm w z h := by
    unfold spent speed
    rw [wordClockSpeed_perm G a b eqv j h]
  meas m π := by
    simp only [spent, speed_ofFn]
    exact (measurable_clockCumul G a b eqv j π (measurable_const (a := x.1))
      (measurable_const (a := x.age)) measurable_id).div_const hW
  dep w z hz := by
    unfold spent speed
    rw [setIntegral_congr_fun measurableSet_Ioo fun _ hl =>
      wordClockSpeed_append_le G a b eqv j w z hl.2.le hz]

end Weights

/-! ### The actual first-port experiment -/

variable {n : ℝ}

private theorem timing_cut (hn : 10 ^ 5 ≤ n) : ∀ H, (timing n).cut = some H → 0 ≤ H := by
  intro H hH
  rw [← show stepCutoff n = H from Option.some.inj hH, stepCutoff_def]
  exact mul_nonneg (by norm_num) (Real.log_nonneg (le_trans (by norm_num) hn))

private theorem timing_start (n : ℝ) : ∀ᵐ b ∂(timing n).offset, 0 < b :=
  (ae_offsetLaw 12 32).mono fun _ hb => lt_trans (by norm_num) hb.1

variable [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
  {G : Network V E} {a b : V} (nd : ClockNode (hyperedgeModel G a b n) G a b)

private theorem ae_step_admissible (hn : 10 ^ 5 ≤ n) :
    ∀ᵐ x ∂(step nd).law, nd.Admissible ((step nd).obs x) := by
  filter_upwards [(timing n).ae_law nd.rate_nonneg,
    Timing.ae_law_start (t := timing n) (r := nd.state.rate) (timing_start n)] with x hx hb
  refine step_admissible nd (add_nonneg hb.le (hx.1.duration_nonneg (timing_cut hn))) ?_
  intro k
  exact (hx.2 _ (List.mem_ofFn.mpr ⟨k, rfl⟩)).2

/-- The two-stage hyperedge disclosure satisfies both fixed-age completion identities,
including the one weighted by the spent hazard. -/
theorem selection (hn : 10 ^ 5 ≤ n) :
    Selection (timing n) (hyperedgeModel G a b n) nd.state (speed G a b nd.state.eqv) where
  prob := isProbabilityMeasure_offsetLaw (by norm_num : (12 : ℝ) < 32)
  alpha := hAlpha_pos
  budget := by change 1 ≤ hW; norm_num [hW]
  cut := timing_cut hn
  start := timing_start n
  bounds := speed_mem G a b nd.state.eqv
  perm j _ _ h := wordClockSpeed_perm G a b nd.state.eqv j h
  measurable j := measurable_speed G a b nd.state.eqv j
  exposure_perm l c w z h := by
    have hk := wordExposure_keep_perm G a b nd.state.eqv n l c h
    have ho : (wordExposure G a b nd.state.eqv n l c w).opened =
        (wordExposure G a b nd.state.eqv n l c z).opened := by
      rw [wordExposure_opened, wordExposure_opened, hk, wordOccupied_perm (wordAbove_perm _ h)]
    exact congrArg₂ Exposure.mk ho hk
  valid := (ae_step_admissible nd hn).mono fun _ h => h.valid
  opened := measurable_step_opened nd
  keep := measurable_step_keep nd
  fresh := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (timing_start n),
      Measure.quasiMeasurePreserving_snd.ae (ae_durationBase (timing n).cut)] with x hb hd j
    have hx : x.1 ≤ x.age := le_add_of_nonneg_right ((hd x.1).duration_nonneg (timing_cut hn))
    have hw := firstWeight_endpoint G a b nd.state.eqv j n x
    have hh := firstWeight_hazard G a b nd.state.eqv j n x hx
    exact ⟨freshAt_wordExposure G a b nd.state n x.2.2 nd.rate_nonneg (hb.le.trans hx) hw,
      freshAt_wordExposure G a b nd.state n x.2.2 nd.rate_nonneg (hb.le.trans hx) (hw.mul hh)⟩

/-- In the capped first-port experiment every positive-mass label retains a positive rate
almost surely. The finite cutoff makes an eventual speed assumption unnecessary. -/
theorem selected (hn : 10 ^ 5 ≤ n) : Selected nd (selection nd hn) where
  admissible := ae_step_admissible nd hn
  eventual _ _ _ _ _ h := by cases h

end Percolation.Influence.HyperedgeClock

end

/-! ### The port test and its failure probability -/

section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [DecidableEq E] (G : Network V E) (a b : V) (π : Setoid V)

/-- A visible component reaches a terminal or the prescribed atom count. -/
def portTest (z : Bool) (j : PortLabel V E) : Pass E := fun l ξ w =>
  visiblePass G π a b (wordAbove (fun _ => ξ * Real.exp (-l)) w)
    (hThresh ^ 2 * Real.exp (2 * l)) (PortLabel.port z j)

/-- The one-sided miss probability of the first port. -/
noncomputable def miss (z : Bool) (j : PortLabel V E) : ℝ → List (E × ℝ) → ℝ :=
  missProb (offsetLaw 1 (5 / 4)) (portTest G a b π z j)

/-- The visible test is measurable in the threshold, physical age and all marks. -/
theorem measurableSet_portTest [Finite E] (z : Bool) (j : PortLabel V E) :
    MeasurableSet
      {x : (ℝ × Placement E) × ℝ | portTest G a b π z j x.1.1 x.2 x.1.2.word} := by
  have hT : MeasurableSet
      {y : (ℝ × ℝ) × Placement E | portTest G a b π z j y.1.1 y.1.2 y.2.word} := by
    rw [Placement.measurableSet_prod_iff]
    intro m σ
    have hc : MeasurableSet {x : (ℝ × ℝ) × (Fin m → ℝ) |
        compPasses G π a b σ x.2 (x.1.2 * Real.exp (-x.1.1)) (hThresh ^ 2 * Real.exp (2 * x.1.1))
          (PortLabel.port z j)} :=
      measurableSet_compPasses G a b π σ measurable_snd
        ((measurable_snd.comp measurable_fst).mul (measurable_fst.comp measurable_fst).neg.exp)
        (measurable_const.mul ((measurable_fst.comp measurable_fst).const_mul 2).exp) _
    convert hc using 1
    ext x
    simp only [Set.mem_ofPred_eq, portTest, Placement.word_mk, visiblePass_ofFn]
  have hF : Measurable fun x : (ℝ × Placement E) × ℝ => ((x.1.1, x.2), x.1.2) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  have hset : {x : (ℝ × Placement E) × ℝ | portTest G a b π z j x.1.1 x.2 x.1.2.word} =
      (fun x : (ℝ × Placement E) × ℝ => ((x.1.1, x.2), x.1.2)) ⁻¹'
        {y : (ℝ × ℝ) × Placement E | portTest G a b π z j y.1.1 y.1.2 y.2.word} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  rw [hset]
  exact hT.preimage hF

/-- The pass test is independent of the ordering of the atoms. -/
theorem portTest_perm (z : Bool) (j : PortLabel V E) (l ξ : ℝ)
    (w w' : List (E × ℝ)) (h : w.Perm w') :
    portTest G a b π z j l ξ w ↔ portTest G a b π z j l ξ w' := by
  unfold portTest
  exact visiblePass_perm G π a b (wordAbove_perm (fun _ => ξ * Real.exp (-l)) h) _ _

/-- The mean of the two-port test is the clock speed. -/
theorem integral_portTest (j : PortLabel V E) (w : List (E × ℝ)) (l : ℝ) :
    open scoped Classical in
    (∫ ξ, if portTest G a b π true j l ξ w ∧ portTest G a b π false j l ξ w then
      (1 : ℝ) else 0 ∂offsetLaw 1 (5 / 4)) = speed G a b π j w l := by
  obtain ⟨p, rfl⟩ : ∃ p : Placement E, p.word = w := ⟨_, Placement.word_ofWord w⟩
  obtain ⟨m, σ, u⟩ := p
  rw [Placement.word_mk, speed_ofFn, integral_offsetLaw,
    show (1 : ℝ) / (5 / 4 - 1) = 4 by norm_num]
  unfold clockSpeed
  congr 1
  congr 1
  funext ξ
  have hP (z : Bool) : portTest G a b π z j l ξ (List.ofFn fun k => (σ k, u k)) ↔
      compPasses G π a b σ u (ξ * Real.exp (-l)) (hThresh ^ 2 * Real.exp (2 * l))
        (PortLabel.port z j) :=
    visiblePass_ofFn G π a b σ u _ _ _
  congr 1
  rw [hP true, hP false, PortLabel.port_true, PortLabel.port_false, and_comm]

/-- The sum of the two one-sided losses covers the clock loss. -/
theorem cover_misses [Finite E] (j : PortLabel V E) (w : List (E × ℝ)) (l : ℝ) :
    1 - speed G a b π j w l ≤ miss G a b π true j l w + miss G a b π false j l w := by
  have := isProbabilityMeasure_offsetLaw (by norm_num : (1 : ℝ) < 5 / 4)
  have hm (z : Bool) : MeasurableSet {ξ | portTest G a b π z j l ξ w} := by
    have hmap : Measurable fun ξ : ℝ => ((l, Placement.ofWord w), ξ) :=
      (measurable_const.prodMk measurable_const).prodMk measurable_id
    have h := (measurableSet_portTest G a b π z j).preimage hmap
    simpa only [Set.preimage, Set.mem_ofPred_eq, Placement.word_ofWord] using h
  exact one_sub_le_missProb_add (hm true) (hm false) (integral_portTest G a b π j w l).le

end Percolation.Influence.HyperedgeClock

end

/-! ### Lipschitz control of the first-port speed -/

section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [DecidableEq E] (G : Network V E) (a b : V) (π : Setoid V)
  (j : PortLabel V E) {u : ℝ} {pre lo rem : List (E × ℝ)}

open Classical in
/-- The two port tests at a single multiplier. -/
noncomputable def bothPass (w : List (E × ℝ)) (l ξ : ℝ) : ℝ :=
  if portTest G a b π true j l ξ w ∧ portTest G a b π false j l ξ w then 1 else 0

/-- The two-port test takes the values zero and one. -/
private theorem bothPass_mem_Icc (w : List (E × ℝ)) (l ξ : ℝ) :
    bothPass G a b π j w l ξ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold bothPass
  split_ifs <;> simp

/-- The test depends measurably on its multiplier. -/
theorem measurable_bothPass [Finite E] (w : List (E × ℝ)) (l : ℝ) :
    Measurable (bothPass G a b π j w l) := by
  have hm (z : Bool) : MeasurableSet {ξ : ℝ | portTest G a b π z j l ξ w} := by
    have hmap : Measurable fun ξ : ℝ => ((l, Placement.ofWord w), ξ) :=
      (measurable_const.prodMk measurable_const).prodMk measurable_id
    have h := (measurableSet_portTest G a b π z j).preimage hmap
    simpa only [Set.preimage, Set.mem_ofPred_eq, Placement.word_ofWord] using h
  classical
  have hset : MeasurableSet
      {ξ : ℝ | portTest G a b π true j l ξ w ∧ portTest G a b π false j l ξ w} :=
    (hm true).inter (hm false)
  unfold bothPass
  exact Measurable.ite hset measurable_const measurable_const

/-- A promotion cannot reduce the two-port test. -/
theorem bothPass_le_promoted (hu : 0 ≤ u) (hp : ∀ p ∈ pre, p.2 ∈ Set.Ioo (0 : ℝ) 1)
    (l ξ : ℝ) :
    bothPass G a b π j (pre ++ rem) l ξ ≤ bothPass G a b π j (promoted u pre lo rem) l ξ := by
  have hpre : ∀ p ∈ pre, p.2 ≤ 1 := fun p hm => (Set.mem_Ioo.1 (hp p hm)).2.le
  have key : ∀ z : Bool, portTest G a b π z j l ξ (pre ++ rem) →
      portTest G a b π z j l ξ (promoted u pre lo rem) := by
    intro z hz
    unfold portTest at hz ⊢
    exact visiblePass_of_sublist G π a b
      (visibleNames_sublist_promoted hu hpre (ξ * Real.exp (-l))) hz
  unfold bothPass
  by_cases h : portTest G a b π true j l ξ (pre ++ rem) ∧
      portTest G a b π false j l ξ (pre ++ rem)
  · have h' : portTest G a b π true j l ξ (promoted u pre lo rem) ∧
        portTest G a b π false j l ξ (promoted u pre lo rem) :=
      ⟨key true h.1, key false h.2⟩
    simp only [h, h', and_self, ↓reduceIte, le_refl]
  · simp only [h, ↓reduceIte]
    split_ifs <;> norm_num

/-- Above the displacement, use the shifted threshold in the original realization. -/
theorem bothPass_promoted_le (hu : 0 ≤ u) (hp : ∀ p ∈ pre, p.2 ∈ Set.Ioo (0 : ℝ) 1)
    (ho : ∀ p ∈ lo, p.2 ∈ Set.Ioo (0 : ℝ) 1) (l ξ : ℝ) (hξ : 1 + u * Real.exp l < ξ) :
    bothPass G a b π j (promoted u pre lo rem) l ξ ≤
      bothPass G a b π j (pre ++ rem) l (ξ - u * Real.exp l) := by
  have hpre : ∀ p ∈ pre, 0 ≤ p.2 := fun p hm => (Set.mem_Ioo.1 (hp p hm)).1.le
  have hlo : ∀ p ∈ lo, p.2 ≤ 1 := fun p hm => (Set.mem_Ioo.1 (ho p hm)).2.le
  have hv : u ≤ ξ * Real.exp (-l) := by
    have h1 : u * Real.exp l < ξ := by linarith
    have h2 : u = u * Real.exp l * Real.exp (-l) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    calc u = u * Real.exp l * Real.exp (-l) := h2
      _ ≤ ξ * Real.exp (-l) := mul_le_mul_of_nonneg_right h1.le (Real.exp_pos _).le
  have hshift : (ξ - u * Real.exp l) * Real.exp (-l) = ξ * Real.exp (-l) - u := by
    rw [sub_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have key : ∀ z : Bool, portTest G a b π z j l ξ (promoted u pre lo rem) →
      portTest G a b π z j l (ξ - u * Real.exp l) (pre ++ rem) := by
    intro z hz
    unfold portTest at hz ⊢
    rw [hshift]
    exact visiblePass_of_sublist G π a b (promoted_visibleNames_sublist hu hpre hlo hv) hz
  unfold bothPass
  by_cases h : portTest G a b π true j l ξ (promoted u pre lo rem) ∧
      portTest G a b π false j l ξ (promoted u pre lo rem)
  · have h' : portTest G a b π true j l (ξ - u * Real.exp l) (pre ++ rem) ∧
        portTest G a b π false j l (ξ - u * Real.exp l) (pre ++ rem) :=
      ⟨key true h.1, key false h.2⟩
    simp only [h, h', and_self, ↓reduceIte, le_refl]
  · simp only [h, ↓reduceIte]
    split_ifs <;> norm_num

/-- The first-port speed has displacement coefficient four. -/
theorem speed_stable [Finite E] : SpeedStable (speed G a b π j) 4 := by
  unfold SpeedStable
  intro v hv pre lo rem hpre hlo r
  have := isProbabilityMeasure_offsetLaw (by norm_num : (1 : ℝ) < 5 / 4)
  have hspeed : ∀ w l, speed G a b π j w l =
      ∫ ξ, bothPass G a b π j w l ξ ∂offsetLaw 1 (5 / 4) := fun w l =>
    (integral_portTest G a b π j w l).symm
  have hscale : (1 : ℝ) / (5 / 4 - 1) = 4 := by norm_num
  have hint : ∀ w l, Integrable (fun ξ => bothPass G a b π j w l ξ) (offsetLaw 1 (5 / 4)) := by
    intro w l
    refine Integrable.of_bound (measurable_bothPass G a b π j w l).aestronglyMeasurable 1
      (ae_of_all _ fun ξ => ?_)
    have h := bothPass_mem_Icc G a b π j w l ξ
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  constructor
  · rw [hspeed, hspeed]
    exact MeasureTheory.integral_mono (hint _ _) (hint _ _)
      (fun ξ => bothPass_le_promoted G a b π j hv hpre r ξ)
  · rw [hspeed, hspeed, integral_offsetLaw, integral_offsetLaw, hscale]
    have hw := integral_window_le_add (a := 1) (b := 5 / 4) (d := v * Real.exp r)
      (f := bothPass G a b π j (pre ++ rem) r) (g := bothPass G a b π j (promoted v pre lo rem) r)
      (by norm_num) (mul_nonneg hv (Real.exp_pos r).le)
      (measurable_bothPass G a b π j _ r) (measurable_bothPass G a b π j _ r)
      (fun x => bothPass_mem_Icc G a b π j _ r x) (fun x => bothPass_mem_Icc G a b π j _ r x)
      (fun x hx => bothPass_promoted_le G a b π j hv hpre hlo r x hx.1)
    linarith

end Percolation.Influence.HyperedgeClock

end
