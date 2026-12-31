/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.State
public import Percolation.Tools.Analysis.SurvivalHazard
public import Mathlib.Data.List.OfFn

/-!
# First-port labels and the hyperedge clock

A label reads the completed partition. The clock tests the two named ports without requiring
separation. On the label event separation follows from the completion, so positive speed
certifies qualification. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Finset MeasureTheory Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} {m : ℕ}

/-- A nonterminal port of a site belongs only to a site named in that port. -/
def IsSiteHypergraph (G : Network (Bool ⊕ Sym2 E) E) : Prop :=
  ∀ i t, Sum.inr t ∈ G.members i → i ∈ t

/-- Incidence restriction on the nonterminal ports. -/
theorem isSiteHypergraph_iff (G : Network (Bool ⊕ Sym2 E) E) :
    IsSiteHypergraph G ↔ ∀ i t, Sum.inr t ∈ G.members i → i ∈ t := Iff.rfl

section Ports

variable [LinearOrder V] {G : Network V E} {P : Setoid V} {e : E} {t p q : V}

/-- Strict comparison in the supplied linear order, also when `V` has a separate `LT` instance. -/
def linearLt (p q : V) : Prop := p < q

/-- The test for a port preceding another in the fixed enumeration. -/
theorem linearLt_iff (p q : V) : linearLt p q ↔ p < q := Iff.rfl

/-- `p` is the first port of `e` in the class of `t` in the completed partition `P`. -/
def firstPortIn (G : Network V E) (P : Setoid V) (e : E) (t p : V) : Prop :=
  p ∈ G.members e ∧ P p t ∧ ∀ q ∈ G.members e, P q t → p ≤ q

/-- The first successful port is characterized by failure of all earlier ports. -/
theorem firstPortIn_iff : firstPortIn G P e t p ↔
    p ∈ G.members e ∧ P p t ∧ ∀ q ∈ G.members e, P q t → ¬linearLt q p := by
  simp only [firstPortIn, linearLt_iff, not_lt]

/-- A terminal class meeting an edge has a first port in that edge. -/
theorem exists_firstPortIn (h : ∃ p ∈ G.members e, P p t) : ∃ p, firstPortIn G P e t p := by
  classical
  let S := (G.members e).filter fun p => P p t
  have hs : S.Nonempty := filter_nonempty_iff.mpr h
  obtain ⟨hm, ht⟩ := mem_filter.mp (min'_mem S hs)
  exact ⟨_, hm, ht, fun _ hq hqt => min'_le _ _ (mem_filter.mpr ⟨hq, hqt⟩)⟩

/-- A terminal class determines at most one first port on a given edge. -/
theorem firstPortIn.unique (hp : firstPortIn G P e t p) (hq : firstPortIn G P e t q) : p = q :=
  le_antisymm (hp.2.2 q hq.1 hq.2.1) (hq.2.2 p hp.1 hp.2.1)

end Ports

section Words

variable [DecidableEq E] (G : Network V E) (a b : V) (eqv : Setoid V)

/-- Evaluate the ordinary exposure on a transcript word, without another retention rule. -/
noncomputable def wordExposure (n L : ℝ) (c : Bool) (w : List (E × ℝ)) : Exposure E :=
  List.ofFnRec (C := fun _ => Exposure E) (fun _ f =>
    stepExposure G a b eqv n L c (fun k => (f k).1) (fun k => (f k).2)) w

/-- Indexed atoms recover the ordinary exposure exactly. -/
@[simp] theorem wordExposure_ofFn (n L : ℝ) (c : Bool) (π : Fin m → E) (u : Fin m → ℝ) :
    wordExposure G a b eqv n L c (List.ofFn fun k => (π k, u k)) =
      stepExposure G a b eqv n L c π u := by
  rw [wordExposure, List.ofFnRec_ofFn]

end Words

section Model

variable [LinearOrder V] [DecidableEq E] (G : Network V E) (a b : V) (eqv : Setoid V)

/-- The first-port model, with the age, censoring flag and marked word as transcript. -/
noncomputable def hyperedgeModel (n : ℝ) :
    ClockModel (PortLabel V E) V E (ℝ × Bool × List (E × ℝ)) where
  edge := PortLabel.edge
  port := PortLabel.port
  event j P := ¬P a b ∧ firstPortIn G P j.edge a j.portA ∧ firstPortIn G P j.edge b j.portB
  exposure s τ := wordExposure G a b s.eqv n τ.1 τ.2.1 τ.2.2

/-- The designation and its two ports use the original vertex names. -/
@[simp] theorem hyperedgeModel_edge (n : ℝ) (j : PortLabel V E) :
    (hyperedgeModel G a b n).edge j = j.edge := rfl

/-- Each arm starts at its designated port. -/
@[simp] theorem hyperedgeModel_port (n : ℝ) (arm : Bool) (j : PortLabel V E) :
    (hyperedgeModel G a b n).port arm j = PortLabel.port arm j := rfl

/-- A label selects the least port in each of the two distinct completed classes. -/
@[simp] theorem hyperedgeModel_event (n : ℝ) (j : PortLabel V E) (P : Setoid V) :
    (hyperedgeModel G a b n).event j P ↔
      ¬P a b ∧ firstPortIn G P j.edge a j.portA ∧ firstPortIn G P j.edge b j.portB := Iff.rfl

/-- The model exposes the same edges and retains the same rates as the ordinary step. -/
@[simp] theorem hyperedgeModel_exposure (n : ℝ) (s : ClockState V E) (L : ℝ) (c : Bool)
    (w : List (E × ℝ)) : (hyperedgeModel G a b n).exposure s (L, c, w) =
      wordExposure G a b s.eqv n L c w := rfl

/-- The labelled ports remain separate in every refinement of the completed partition. -/
theorem not_rel_of_hyperedgeModel_event {n : ℝ} {j : PortLabel V E} {P : Setoid V}
    (hj : (hyperedgeModel G a b n).event j P) (hle : eqv ≤ P) : ¬eqv j.portA j.portB :=
  fun h => hj.1 (P.trans' (P.symm' hj.2.1.2.1) (P.trans' (hle h) hj.2.2.2.1))

end Model

variable [DecidableEq E] (G : Network V E) (a b : V) (eqv : Setoid V)
  (j : PortLabel V E) (π : Fin m → E) (u : Fin m → ℝ)

/-- Average of the joint arm test over a uniform multiplier between `1` and `5/4`. -/
noncomputable def clockSpeed (l : ℝ) : ℝ := by
  classical
  exact 4 * ∫ ξ in Set.Ioo (1 : ℝ) (5 / 4),
    if compPasses G eqv a b π u (ξ * Real.exp (-l)) (hThresh ^ 2 * Real.exp (2 * l)) j.portA ∧
       compPasses G eqv a b π u (ξ * Real.exp (-l)) (hThresh ^ 2 * Real.exp (2 * l)) j.portB
    then (1 : ℝ) else 0

/-- Integrated speed from the offset to the observation age, zero before the offset. -/
noncomputable def clockCumul (b₀ L : ℝ) : ℝ :=
  ∫ l in Set.Ioo b₀ L, clockSpeed G a b eqv j π u l

/-- Survival probability for an exponential threshold of mean `hW` in integrated time. -/
noncomputable def clockSurv (b₀ L : ℝ) : ℝ :=
  Real.exp (-clockCumul G a b eqv j π u b₀ L / hW)

/-- The mean exponential threshold is positive. -/
theorem hW_pos : 0 < hW := by norm_num [hW]

/-- The clock never runs backwards. -/
theorem clockSpeed_nonneg (l : ℝ) : 0 ≤ clockSpeed G a b eqv j π u l := by
  unfold clockSpeed
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ => by split <;> simp)

/-- The speed is at most one even off the label event. -/
theorem clockSpeed_le_one (l : ℝ) : clockSpeed G a b eqv j π u l ≤ 1 := by
  unfold clockSpeed
  have h : 4 * (∫ _ in Set.Ioo (1 : ℝ) (5 / 4), (1 : ℝ)) = 1 := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo]
    norm_num
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) h.le
  exact integral_mono_of_nonneg
    (ae_of_all _ fun _ => by dsimp only [Pi.zero_apply]; split <;> simp)
    (integrable_const _) (ae_of_all _ fun _ => by dsimp only; split <;> simp)

/-- The integrated speed is nonnegative, also for an empty observation interval. -/
theorem clockCumul_nonneg (b₀ L : ℝ) : 0 ≤ clockCumul G a b eqv j π u b₀ L :=
  integral_nonneg (clockSpeed_nonneg G a b eqv j π u)

/-- The integrated speed is at most the elapsed time. -/
theorem clockCumul_le {b₀ L : ℝ} (h : b₀ ≤ L) : clockCumul G a b eqv j π u b₀ L ≤ L - b₀ := by
  refine (integral_mono_of_nonneg (ae_of_all _ (clockSpeed_nonneg G a b eqv j π u))
    (integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne)
    (ae_of_all _ (clockSpeed_le_one G a b eqv j π u))).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr h), mul_one]

/-- At and before the offset no part of the exponential budget has been spent. -/
@[simp] theorem clockCumul_of_le {b₀ L : ℝ} (h : L ≤ b₀) :
    clockCumul G a b eqv j π u b₀ L = 0 := by simp [clockCumul, Set.Ioo_eq_empty_of_le h]

/-- Survival is one up to and including the offset. -/
@[simp] theorem clockSurv_of_le {b₀ L : ℝ} (h : L ≤ b₀) :
    clockSurv G a b eqv j π u b₀ L = 1 := by
  rw [clockSurv, clockCumul_of_le G a b eqv j π u h, neg_zero, zero_div, Real.exp_zero]

/-- Survival is strictly positive at every finite age. -/
theorem clockSurv_pos (b₀ L : ℝ) : 0 < clockSurv G a b eqv j π u b₀ L := Real.exp_pos _

/-- The censoring atom is a probability. -/
theorem clockSurv_bounds (b₀ L : ℝ) :
    0 ≤ clockSurv G a b eqv j π u b₀ L ∧ clockSurv G a b eqv j π u b₀ L ≤ 1 :=
  ⟨(clockSurv_pos G a b eqv j π u b₀ L).le, Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (clockCumul_nonneg G a b eqv j π u b₀ L)) hW_pos.le)⟩

/-- A smaller disclosure threshold only enlarges each component and its atom count. -/
theorem compPasses_antitone (s : ℝ) (v : V) :
    Antitone fun t => compPasses G eqv a b π u t s v := by
  classical
  intro t t' ht
  have hle : discPart G eqv π u t' ≤ discPart G eqv π u t := by
    refine sup_le_sup_left (G.conn_mono fun e he => ?_) _
    obtain ⟨k, hk, hu⟩ := (discOpen_eq_true _ _ _ _).mp he
    exact (discOpen_eq_true _ _ _ _).mpr ⟨k, hk, ht.trans_lt hu⟩
  rintro (h | h)
  · exact Or.inl (Or.imp (fun ha => hle ha) (fun hb => hle hb) h)
  · refine Or.inr (h.trans (Nat.cast_le.mpr (card_le_card ?_)))
    intro k hk
    obtain ⟨hku, w, hw, hvw⟩ := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_univ _, ht.trans_lt hku, w, hw, hle hvw⟩

/-- Positive speed supplies both passing tests at the actual disclosure threshold. -/
theorem isQualified_of_clockSpeed_pos (L : ℝ) (ha : j.portA ∈ G.members j.edge)
    (hb : j.portB ∈ G.members j.edge)
    (hsep : ¬discPart G eqv π u (Real.exp (-L)) j.portA j.portB)
    (hU : 0 < clockSpeed G a b eqv j π u L) :
    isQualified G eqv a b π u (Real.exp (-L)) (hThresh ^ 2 * Real.exp (2 * L)) j.edge := by
  classical
  refine ⟨_, ha, _, hb, hsep, ?_⟩
  by_contra h
  apply hU.ne'
  unfold clockSpeed
  refine mul_eq_zero_of_right _ (setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ => ?_)
  have ht := le_mul_of_one_le_left (Real.exp_pos (-L)).le hξ.1.le
  exact ite_eq_right fun hξ' => h ⟨compPasses_antitone G a b eqv π u _ _ ht hξ'.1,
    compPasses_antitone G a b eqv π u _ _ ht hξ'.2⟩

/-- At a positive-speed uncensored endpoint, a label on any completion of the child
certifies that its edge retains the entire initially undisclosed interval. -/
theorem retFrac_eq_of_labelEvent [LinearOrder V] (s : ClockState V E) (n : ℝ) {L : ℝ}
    (hL : 0 ≤ L) {ω : E → Bool}
    (hj : (hyperedgeModel G a b n).labelEvent G (nextState G a b s n L false π u) j ω)
    (hU : 0 < clockSpeed G a b s.eqv j π u L) :
    retFrac G a b s.eqv n L false π u j.edge = Real.exp (-L) := by
  have hle : discPart G s.eqv π u (Real.exp (-L)) ≤ (nextState G a b s n L false π u).eqv := by
    refine sup_le_sup_left (G.conn_mono fun e he => ?_) _
    obtain ⟨k, hk, hu⟩ := (discOpen_eq_true _ _ _ _).mp he
    exact (stepExposure_opened G a b s.eqv n L false π u e).mpr
      ⟨k, hk, (retFrac_le_exp_neg G a b s.eqv n hL false π u e).trans_lt hu⟩
  have hsep := not_rel_of_hyperedgeModel_event G a b _ hj (hle.trans le_sup_left)
  have hq := isQualified_of_clockSpeed_pos G a b s.eqv j π u L hj.2.1.1 hj.2.2.1 hsep hU
  rw [retFrac, stepThresh_false, ite_eq_left hq]

/-! ### Joint measurability -/

/-- Even with variable thresholds the arm test depends on a finite disclosure mask and a
single comparison with the mass threshold. -/
theorem measurableSet_compPasses {X : Type*} [MeasurableSpace X]
    {mark : X → Fin m → ℝ} {t d : X → ℝ} (hm : Measurable mark) (ht : Measurable t)
    (hd : Measurable d) (v : V) :
    MeasurableSet {x | compPasses G eqv a b π (mark x) (t x) (d x) v} := by
  classical
  let mask (x : X) (k : Fin m) := decide (t x < mark x k)
  let z (A : Fin m → Bool) (k : Fin m) : ℝ := if A k then 1 else 0
  have hmask : Measurable mask := Measurable.of_eval fun k => by
    apply measurable_to_bool
    simp only [Set.preimage, Set.mem_singleton_iff, mask, decide_eq_true_eq]
    exact measurableSet_lt ht ((measurable_pi_apply k).comp hm)
  have heq (x : X) : compPasses G eqv a b π (mark x) (t x) (d x) v ↔
      compPasses G eqv a b π (z (mask x)) 0 (d x) v := by
    have hz (k : Fin m) : 0 < z (mask x) k ↔ t x < mark x k := by
      simp [z, mask, apply_ite (fun a : ℝ => 0 < a)]
    have hp : discPart G eqv π (z (mask x)) 0 = discPart G eqv π (mark x) (t x) := by
      unfold discPart
      congr 2
      funext e
      rw [Bool.eq_iff_iff, discOpen_eq_true, discOpen_eq_true]
      simp only [hz]
    unfold compPasses compHasTerm compMass
    rw [hp]
    refine or_congr Iff.rfl (iff_of_eq (congrArg (fun n : ℕ => d x ≤ (n : ℝ)) ?_))
    congr 1
    ext k
    rw [mem_filter, mem_filter, hz]
  simp_rw [heq]
  have hT := (Set.to_countable {A | compHasTerm G eqv a b π (z A) 0 v}).measurableSet.preimage
    hmask
  have hM := (measurable_of_countable fun A => (compMass G eqv π (z A) 0 v : ℝ)).comp hmask
  exact hT.union (measurableSet_le hd hM)

/-- The speed is jointly measurable in age and marks. -/
theorem measurable_clockSpeed_joint :
    Measurable fun p : ℝ × (Fin m → ℝ) => clockSpeed G a b eqv j π p.2 p.1 := by
  unfold clockSpeed
  have hm (v : V) : MeasurableSet {p : (ℝ × (Fin m → ℝ)) × ℝ |
      compPasses G eqv a b π p.1.2 (p.2 * Real.exp (-p.1.1))
        (hThresh ^ 2 * Real.exp (2 * p.1.1)) v} :=
    measurableSet_compPasses G a b eqv π (measurable_snd.comp measurable_fst)
      (by fun_prop) (by fun_prop) v
  classical
  exact measurable_const.mul (StronglyMeasurable.integral_prod_right'
    (Measurable.ite ((hm j.portA).inter (hm j.portB)) measurable_const
      measurable_const).stronglyMeasurable).measurable

/-- Measurability of the speed path for each realization. -/
theorem measurable_clockSpeed : Measurable (clockSpeed G a b eqv j π u) := by
  have h := (measurable_clockSpeed_joint G a b eqv j π).comp
    (measurable_id.prodMk (measurable_const (a := u)))
  simpa only [Function.comp_def, id_eq] using h

/-- The integrated speed is measurable for arbitrary measurable endpoints and mark vectors. -/
theorem measurable_clockCumul {X : Type*} [MeasurableSpace X] {x y : X → ℝ}
    {mark : X → Fin m → ℝ} (hx : Measurable x) (hy : Measurable y) (hm : Measurable mark) :
    Measurable fun p => clockCumul G a b eqv j π (mark p) (x p) (y p) := by
  let A := {q : X × ℝ | x q.1 < q.2 ∧ q.2 < y q.1}
  have ha : MeasurableSet A := (measurableSet_lt (hx.comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd (hy.comp measurable_fst))
  have h := ((measurable_clockSpeed_joint G a b eqv j π).comp
    (measurable_snd.prodMk (hm.comp (measurable_fst (β := ℝ))))).indicator ha
  simp only [clockCumul, ← integral_indicator measurableSet_Ioo]
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The survival factor is measurable for arbitrary measurable endpoints and mark vectors. -/
theorem measurable_clockSurv_joint {X : Type*} [MeasurableSpace X] {x y : X → ℝ}
    {mark : X → Fin m → ℝ} (hx : Measurable x) (hy : Measurable y) (hm : Measurable mark) :
    Measurable fun p => clockSurv G a b eqv j π (mark p) (x p) (y p) :=
  ((measurable_clockCumul G a b eqv j π hx hy hm).neg.div_const hW).exp

/-- At fixed endpoints, survival is a measurable weight on the marks. -/
theorem measurable_clockSurv (b₀ L : ℝ) :
    Measurable fun u => clockSurv G a b eqv j π u b₀ L :=
  measurable_clockSurv_joint G a b eqv j π measurable_const measurable_const measurable_id

end Percolation.Influence.HyperedgeClock
