/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.AgeDensity
public import Percolation.Tools.Probability.MarkedPoisson.SplitMarks
public import Percolation.Tools.Probability.MarkedPoisson.Scale

/-!
# Elimination of the residual marks in both screening modes

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype E] [DecidableEq E]

variable (G : Network V E) (a b : V) (s : ClockState V E) {n L t : ℝ} {m l : ℕ}

/-! ### Deterministic invariance and elimination of the lower block -/

omit [Fintype E] in
private theorem qualified_perm (eqv : Setoid V) (π : Fin m → E) (u : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (t d : ℝ) (e : E) :
    isQualified G eqv a b (π ∘ σ) (u ∘ σ) t d e ↔ isQualified G eqv a b π u t d e := by
  classical
  have hd : discPart G eqv (π ∘ σ) (u ∘ σ) t = discPart G eqv π u t := by
    unfold discPart
    congr 2
    funext x
    rw [Bool.eq_iff_iff, discOpen_eq_true, discOpen_eq_true]
    exact (σ.surjective.exists (p := fun k => π k = x ∧ t < u k)).symm
  have hm (v : V) : compMass G eqv (π ∘ σ) (u ∘ σ) t v = compMass G eqv π u t v := by
    unfold compMass
    rw [hd, card_filter, card_filter]
    exact Equiv.sum_comp σ (fun j => if t < u j ∧
      ∃ w ∈ G.members (π j), discPart G eqv π u t v w then (1 : ℕ) else 0)
  unfold isQualified compPasses compHasTerm
  simp_rw [hm]
  rw [hd]

/-- A common relabelling of the atoms does not change the cost of a placement. -/
theorem placementBill_perm (n L : ℝ) (c : Bool) (π : Fin m → E) (u : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) :
    placementBill G a b s n L c (π ∘ σ) (u ∘ σ) = placementBill G a b s n L c π u := by
  classical
  have h (e : E) : retFrac G a b s.eqv n L c (π ∘ σ) (u ∘ σ) e =
      retFrac G a b s.eqv n L c π u e := by
    unfold retFrac
    exact if_congr (qualified_perm G a b s.eqv π u σ _ _ e) rfl rfl
  simp only [placementBill, ClockState.totalRate_def, nextState_rate, h]

omit [Fintype E] in
private theorem discPart_blocks (eqv : Setoid V) (π : Fin m → E) (ρ : Fin l → E)
    {u : Fin m → ℝ} {v : Fin l → ℝ} (hu : ∀ k, t < u k) (hv : ∀ j, v j ≤ t) :
    discPart G eqv (Fin.append π ρ) (Fin.append u v) t = eqv ⊔ G.conn (occupied π) := by
  unfold discPart
  congr 2
  funext x
  rw [Bool.eq_iff_iff, discOpen_eq_true, occupied_apply, decide_eq_true_eq]
  constructor
  · rintro ⟨k, h⟩
    revert h
    refine Fin.addCases (fun i hi => ⟨i, ?_⟩) (fun j hj => ?_) k
    · exact (Fin.append_left π ρ i).symm.trans hi.1
    · exact ((hv j).not_gt ((Fin.append_right u v j) ▸ hj.2)).elim
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.castAdd l i, Fin.append_left _ _ _, by rw [Fin.append_left]; exact hu i⟩

omit [Fintype E] in
/-- If the first block is disclosed and the second is not, qualification is exactly the
unmarked test on the first block. Equality at the threshold is allowed in the second block. -/
theorem isQualified_append_iff (eqv : Setoid V) (π : Fin m → E) (ρ : Fin l → E)
    {u : Fin m → ℝ} {v : Fin l → ℝ} (hu : ∀ k, t < u k) (hv : ∀ j, v j ≤ t) (d : ℝ) (e : E) :
    isQualified G eqv a b (Fin.append π ρ) (Fin.append u v) t d e ↔
      isQualOcc G eqv a b d π e := by
  classical
  have hd := discPart_blocks G eqv π ρ hu hv
  have hm (x : V) : compMass G eqv (Fin.append π ρ) (Fin.append u v) t x =
      vertCompMassOcc G eqv π x := by
    unfold compMass vertCompMassOcc
    rw [hd, card_filter, card_filter, Fin.sum_univ_add]
    simp only [Fin.append_right, show ∀ j, ¬ t < v j from fun j => (hv j).not_gt,
      false_and, ite_false, sum_const_zero, add_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [Fin.append_left, Fin.append_left]
    exact if_congr (and_iff_right (hu i)) rfl rfl
  unfold isQualified compPasses compHasTerm isQualOcc
  simp_rw [hm]
  rw [hd]
  simp only [or_assoc]

/-! ### The cost is affine in the qualified rate -/

open scoped Classical in
private noncomputable def qualifiedRate (n L : ℝ) (c : Bool) (π : Fin m → E) : ℝ :=
  ∑ e, if isQualOcc G s.eqv a b (stepThresh n L c) π e then s.rate e else 0

private theorem qualifiedRate_bounds (hs : ∀ e, 0 ≤ s.rate e) (n L : ℝ) (c : Bool)
    (π : Fin m → E) :
    0 ≤ qualifiedRate G a b s n L c π ∧ qualifiedRate G a b s n L c π ≤ s.totalRate := by
  unfold qualifiedRate
  constructor
  · exact sum_nonneg fun e _ => by split_ifs <;> first | exact hs _ | exact le_rfl
  · exact sum_le_sum fun e _ => by split_ifs <;> first | exact le_rfl | exact hs _

private theorem placementBill_blocks (hM : 0 < s.totalRate) (n L : ℝ) (c : Bool)
    (π : Fin m → E) (ρ : Fin l → E) {u : Fin m → ℝ} {v : Fin l → ℝ}
    (hu : ∀ k, Real.exp (-L) < u k) (hv : ∀ j, v j ≤ Real.exp (-L)) :
    placementBill G a b s n L c (Fin.append π ρ) (Fin.append u v) =
      (if c then 1 else 0) + (Real.exp L - if c then 1 else 0) / s.totalRate *
        qualifiedRate G a b s n L c π := by
  classical
  let z : ℝ := if c then 1 else 0
  have term (e : E) : Real.exp (2 * L) *
      (retFrac G a b s.eqv n L c (Fin.append π ρ) (Fin.append u v) e * s.rate e) =
      z * s.rate e + (Real.exp L - z) *
        (if isQualOcc G s.eqv a b (stepThresh n L c) π e then s.rate e else 0) := by
    rw [retFrac, ← mul_assoc]
    simp only [isQualified_append_iff G a b s.eqv π ρ hu hv]
    split_ifs with h hc
    · rw [← Real.exp_add, two_mul, add_neg_cancel_right]
      ring
    · rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
      simp [z, hc]
    · simp [z, hc]
  simp only [placementBill, ClockState.totalRate_def, nextState_rate]
  rw [mul_sum, sum_congr rfl fun e _ => term e, sum_add_distrib, ← mul_sum, ← mul_sum]
  change (z * s.totalRate + (Real.exp L - z) * qualifiedRate G a b s n L c π) / s.totalRate = _
  rw [add_div, mul_div_cancel_right₀ _ hM.ne', div_mul_eq_mul_div]
  rfl

private theorem split_bill (hs : ∀ e, 0 ≤ s.rate e) (hM : 0 < s.totalRate)
    (n : ℝ) (hL : 0 < L) (c : Bool) :
    fixedAgeBill G a b s n L c =
      markedPoissonExp (fun e => (1 - Real.exp (-L)) * s.rate e) (fun _ π _ _ =>
        (if c then 1 else 0) + (Real.exp L - if c then 1 else 0) / s.totalRate *
          qualifiedRate G a b s n L c π) := by
  let t := Real.exp (-L)
  have ht : t < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hL)
  have ht0 : 0 ≤ t := (Real.exp_pos _).le
  have hd := markedPoissonExp_split_marks (t := fun _ => t) hs (fun _ => ⟨ht0, ht.le⟩)
    (fun _ π _ u => placementBill G a b s n L c π u) (C := Real.exp L)
    (fun _ π _ u => ⟨placementBill_nonneg G a b s hs hM n L c π u,
      (placementBill_le_exp G a b s hs hM n hL.le c π u).trans
        (le_mul_of_one_le_right (Real.exp_pos _).le (by simp))⟩)
    (fun _ σ π _ u => placementBill_perm G a b s n L c π u σ)
    (fun _ π => ((measurable_placementBill G a b s n c π).comp
      (measurable_const.prodMk measurable_snd)).aestronglyMeasurable)
  rw [fixedAgeBill_eq, hd]
  rw [markedPoissonExp_def, markedPoissonExp_def]
  refine tsum_congr fun m => ?_
  unfold poissonTerm
  congr 1
  refine sum_congr rfl fun π _ => ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun _ => integral_congr_ae ?_)
  filter_upwards [ae_unitCubeMeas_mem_Ioo m] with u hu
  have hup (k : Fin m) : t < t + (1 - t) * u k :=
    lt_add_of_pos_right _ (mul_pos (sub_pos.mpr ht) (hu k).1)
  refine Eq.trans ?_ (markedPoissonExp_const (fun e => t * s.rate e) _)
  rw [markedPoissonExp_def, markedPoissonExp_def]
  refine tsum_congr fun l => ?_
  unfold poissonTerm
  congr 1
  refine sum_congr rfl fun ρ _ => ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun _ => integral_congr_ae ?_)
  filter_upwards [ae_unitCubeMeas_mem_Ioo l] with v hv
  exact placementBill_blocks G a b s hM n L c π ρ hup fun j =>
    mul_le_of_le_one_right ht0 (hv j).2.le

open scoped Classical in
/-- Both ordinary experiments give an affine function of the expected qualified rate
of the thinned placement. The constant term is exactly the censoring floor. -/
theorem fixedAgeBill_markElim (hs : ∀ e, 0 ≤ s.rate e) (hM : 0 < s.totalRate)
    (n : ℝ) {L : ℝ} (hL : 0 < L) (cens : Bool) :
    fixedAgeBill G a b s n L cens =
      (if cens then 1 else 0) + (Real.exp L - if cens then 1 else 0) / s.totalRate *
        markedPoissonExp (fun e => (1 - Real.exp (-L)) * s.rate e) (fun _ π _ _ =>
          ∑ e, if isQualOcc G s.eqv a b (stepThresh n L cens) π e then s.rate e else 0) := by
  let z : ℝ := if cens then 1 else 0
  let w := (Real.exp L - z) / s.totalRate
  let q := fun e => (1 - Real.exp (-L)) * s.rate e
  have hz : 0 ≤ z ∧ z ≤ 1 := by unfold z; split_ifs <;> simp
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr (hz.2.trans (Real.one_le_exp hL.le))) hM.le
  have hq : ∀ e, 0 ≤ q e := fun e => mul_nonneg
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL.le))) (hs e)
  have hadd := split_markedPoissonExp_add hq (G := fun _ _ => z)
    (H := fun _ π => w * qualifiedRate G a b s n L cens π) (C := max z (w * s.totalRate))
    (fun _ _ => ⟨hz.1, le_max_left _ _⟩) (fun _ π => by
      have h := qualifiedRate_bounds G a b s hs n L cens π
      exact ⟨mul_nonneg hw h.1, (mul_le_mul_of_nonneg_left h.2 hw).trans (le_max_right _ _)⟩)
  refine (split_bill G a b s hs hM n hL cens).trans (hadd.trans ?_)
  rw [markedPoissonExp_const, markedPoissonExp_const_mul]
  rfl

open scoped Classical in
/-- With no censoring only qualified edges contribute. -/
theorem fixedAgeBill_false_markElim (hs : ∀ e, 0 ≤ s.rate e) (hM : 0 < s.totalRate)
    (n : ℝ) {L : ℝ} (hL : 0 < L) :
    fixedAgeBill G a b s n L false =
      (Real.exp L / s.totalRate) *
        markedPoissonExp (fun e => (1 - Real.exp (-L)) * s.rate e) (fun _ π _ _ =>
          ∑ e, if isQualOcc G s.eqv a b (hThresh ^ 2 * Real.exp (2 * L)) π e then s.rate e
            else 0) := by
  have h := fixedAgeBill_markElim G a b s hs hM n hL false
  rw [ite_eq_right Bool.false_ne_true, zero_add, sub_zero] at h
  exact h

open scoped Classical in
/-- A censored step pays one unit in addition to the qualified-rate term. -/
theorem fixedAgeBill_true_markElim (hs : ∀ e, 0 ≤ s.rate e) (hM : 0 < s.totalRate)
    (n : ℝ) {L : ℝ} (hL : 0 < L) :
    fixedAgeBill G a b s n L true =
      1 + ((Real.exp L - 1) / s.totalRate) *
        markedPoissonExp (fun e => (1 - Real.exp (-L)) * s.rate e) (fun _ π _ _ =>
          ∑ e, if isQualOcc G s.eqv a b (stepThresh n L true) π e then s.rate e else 0) :=
  fixedAgeBill_markElim G a b s hs hM n hL true

end Percolation.Influence.HyperedgeClock
