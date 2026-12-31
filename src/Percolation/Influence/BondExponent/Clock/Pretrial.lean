/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Clock.Node
public import Percolation.Network.Deletion
public import Percolation.Network.FreshExterior
public import Percolation.Influence.BondExponent.Scalar.Affine
public import Percolation.Influence.BondExponent.Scan.SecondMoment
public import Percolation.Influence.Clock.Step.DelayPrice
public import Percolation.Influence.Clock.Step.MissMeasure
public import Percolation.Influence.Clock.Step.InteriorScan
public import Percolation.Influence.Clock.Step.Shift
public import Percolation.Influence.Clock.Step.ScreenAverage

/-!
# Revealing the opposite terminal cluster

The hidden history of an arm specifies all bits incident to the opposite cluster.
With these bits fixed, the exterior success test completes the oriented contact.
Before testing success, each bond allows at most one history for a given configuration
and arm. See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset ProbabilityTheory Percolation.Influence.Clock

namespace Percolation.Influence.BondExponent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Network V E) (a b : V) (arm : Bool) (j : PortLabel V E) (ω : E → Bool)

/-- Record the states of all edges incident to the opposite terminal cluster. -/
noncomputable def bondPretrial : ArmState (PortLabel V E) V E :=
  let R := G.exploredEdges {if arm then a else b} ω
  ⟨j, R, R.filter (fun e => ω e = false), R.filter (fun e => ω e = true),
    PortLabel.port arm j⟩

/-- The pretrial keeps the designated label. -/
@[simp] theorem bondPretrial_label : (bondPretrial G a b arm j ω).label = j := rfl

/-- The interior test asks precisely for agreement on the explored edges. -/
theorem bondPretrial_interior_iff (ν : E → Bool) :
    (bondPretrial G a b arm j ω).Interior ν ↔
      ∀ e ∈ G.exploredEdges {if arm then a else b} ω, ν e = ω e := by
  simp only [bondPretrial, ArmState.Interior, mem_filter, and_imp]
  constructor
  · rintro ⟨h₁, h₀⟩ e he
    cases h : ω e
    · exact h₀ e he h
    · exact h₁ e he h
  · exact fun h => ⟨fun e he ho => (h e he).trans ho, fun e he hc => (h e he).trans hc⟩

/-- A possible pretrial sees the far port inside the opposite cluster and leaves both
its own terminal and the seed outside. It makes no demand on the exterior. -/
def IsBondPretrial (γ : ArmState (PortLabel V E) V E) : Prop :=
  ∃ ν : E → Bool, γ = bondPretrial G a b arm γ.label ν ∧
    OrientedCut G arm (fun v => G.conn ν v (if arm then a else b)) γ.label ∧
    ¬G.conn ν (if arm then b else a) (if arm then a else b)

variable {G a b arm ω} {γ : ArmState (PortLabel V E) V E}

/-- An interior completion recovers the same history, including the orientation of the cut. -/
theorem isBondPretrial_iff_of_interior (hi : γ.Interior ω) :
    IsBondPretrial G a b arm γ ↔ γ = bondPretrial G a b arm γ.label ω ∧
      OrientedCut G arm (fun v => G.conn ω v (if arm then a else b)) γ.label ∧
      ¬G.conn ω (if arm then b else a) (if arm then a else b) := by
  refine ⟨?_, fun h => ⟨ω, h⟩⟩
  rintro ⟨ν, hγ, hc, ht⟩
  rw [hγ] at hi
  have hag := (bondPretrial_interior_iff G a b arm γ.label ν ω).mp hi
  have he := G.isStoppingSet_exploredEdges {if arm then a else b} ν ω
    (fun e he => (hag e he).symm)
  have hC : G.cluster ω {if arm then a else b} = G.cluster ν {if arm then a else b} :=
    Network.cluster_eq_of_forall_not_disjoint fun e h => hag e (Network.mem_exploredEdges.mpr h)
  have hrel : (fun v => G.conn ω v (if arm then a else b)) =
      fun v => G.conn ν v (if arm then a else b) := by
    funext v
    rw [← Network.mem_cluster_singleton_comm, ← Network.mem_cluster_singleton_comm, hC]
  refine ⟨hγ.trans ?_, hrel.symm ▸ hc, ?_⟩
  · simp only [bondPretrial, he]
    congr 1 <;> exact filter_congr fun e he => by rw [hag e he]
  · exact (congrFun hrel _).symm ▸ ht

variable [DecidableEq E] (G a b arm ω)

private theorem exterior_eq_avoid (y : E → Bool) :
    (fun e => if e ∈ G.exploredEdges {if arm then a else b} ω then false else y e) =
      G.avoid (G.cluster ω {if arm then a else b}) y := by
  funext e
  rw [Bool.eq_iff_iff, Network.avoid_eq_true]
  by_cases he : Disjoint (G.members e) (G.cluster ω {if arm then a else b}) <;>
    simp only [Network.mem_exploredEdges, he, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      and_false, and_true, Bool.false_eq_true]

/-- The unrevealed coordinates are precisely those left by deleting the opposite cluster. -/
theorem bondPretrial_success_iff (P : Setoid V) (t : V) (y : E → Bool) :
    (bondPretrial G a b arm j ω).Success G P t y ↔
      (P ⊔ G.conn (G.avoid (G.cluster ω {if arm then a else b}) y)) (PortLabel.port arm j) t := by
  rw [← exterior_eq_avoid]
  rfl

private theorem pretrial_cut (hc : OrientedCut G arm (fun v => G.conn ω v
    (if arm then a else b)) j) (ht : ¬G.conn ω (if arm then b else a) (if arm then a else b))
    (x y : E → Bool) (hx : ∀ e ∈ (bondPretrial G a b arm j ω).closed, x e = false) :
    (bondPretrial G a b arm j ω).Success G ⊥ (if arm then b else a) (x ⊔ y) ↔
      (bondPretrial G a b arm j ω).Success G (⊥ ⊔ G.conn x) (if arm then b else a) y := by
  let C := G.cluster ω {if arm then a else b}
  have hmask : G.avoid C (x ⊔ y) = G.avoid C (x ⊔ G.avoid C y) := by
    funext e
    by_cases hd : Disjoint (G.members e) C <;> simp [Network.avoid_apply, hd]
  rw [bondPretrial_success_iff, bondPretrial_success_iff, bot_sup_eq, bot_sup_eq,
    ← Network.conn_sup, hmask]
  refine Network.conn_avoid_iff_of_boundary (a := PortLabel.port arm j) ?_
    (fun h => hc.outside (Network.mem_cluster_singleton_comm.mp h))
    (fun h => ht (Network.mem_cluster_singleton_comm.mp h))
  intro e he hd
  have ho : ω e = true := by
    by_contra! h
    have hx' := hx e (mem_filter.mpr
      ⟨Network.mem_exploredEdges.mpr hd, Bool.eq_false_of_not_eq_true h⟩)
    simp only [Pi.sup_apply, Bool.sup_eq_bor, Bool.or_eq_true, hx', Bool.false_eq_true,
      false_or, Network.avoid_eq_true] at he
    exact hd he.2
  exact (G.members_subset_cluster ho hd).trans (subset_insert _ _)

variable {G a b arm ω}

/-- A possible history gives a compatible cut even for disclosures that do not yet
contain every required open edge. -/
theorem IsBondPretrial.compatible (h : IsBondPretrial G a b arm γ) :
    γ.Compatible (bondModel G a b) G ⊥ arm (if arm then b else a) := by
  obtain ⟨ν, hγ, hc, ht⟩ := h
  rw [hγ]
  refine ⟨filter_subset _ _, filter_subset _ _, disjoint_left.mpr ?_, ?_, rfl,
    pretrial_cut G a b arm γ.label ν hc ht⟩
  · intro e h₀ h₁
    exact Bool.false_ne_true ((mem_filter.mp h₀).2.symm.trans (mem_filter.mp h₁).2)
  · have hd : ¬Disjoint (G.members γ.label.edge) (G.cluster ν {if arm then a else b}) :=
      not_disjoint_iff.mpr ⟨_, hc.far_mem, Network.mem_cluster_singleton_comm.mpr hc.within⟩
    refine mem_filter.mpr ⟨Network.mem_exploredEdges.mpr hd, Bool.eq_false_of_not_eq_true ?_⟩
    exact fun he => hc.outside (Network.mem_cluster_singleton_comm.mp
      (G.members_subset_cluster he hd hc.near_mem))

private theorem pretrial_success_iff (h : IsBondPretrial G a b arm γ) (hi : γ.Interior ω) :
    γ.Success G ⊥ (if arm then b else a) ω ↔ (bondModel G a b).event γ.label (G.conn ω) := by
  obtain ⟨hγ, hc, ht⟩ := (isBondPretrial_iff_of_interior hi).mp h
  rw [hγ, bondPretrial_label, bondPretrial_success_iff, bot_sup_eq,
    G.conn_avoid_iff_of_subset_cluster (Subset.refl _)
    (fun h => hc.outside (Network.mem_cluster_singleton_comm.mp h))]
  cases arm
  · exact ⟨fun hn => ⟨ht, ⟨hc.near_mem, hn⟩, hc.far_mem, hc.within⟩, fun he => he.2.1.2⟩
  · exact ⟨fun hn => ⟨fun hab => ht ((G.conn ω).symm' hab), ⟨hc.far_mem, hc.within⟩,
      hc.near_mem, hn⟩, fun he => he.2.2.2⟩

variable (G a b arm ω)

open Classical in
/-- On every completion and for each label, the interior and exterior tests select
exactly the labelled density. -/
theorem bondPretrial_coupling (d : ℝ) :
    (if (bondModel G a b).event j (G.conn ω) then d else 0) =
      ∑ γ : ArmState (PortLabel V E) V E with γ.label = j,
        if γ.Interior ω ∧ γ.Success G ⊥ (if arm then b else a) ω then
          (if IsBondPretrial G a b arm γ then d else 0) else 0 := by
  let δ := bondPretrial G a b arm j ω
  have hi : δ.Interior ω := (bondPretrial_interior_iff ..).mpr fun _ _ => rfl
  have hδ : δ ∈ univ.filter (fun γ : ArmState (PortLabel V E) V E => γ.label = j) :=
    mem_filter.mpr ⟨mem_univ _, rfl⟩
  rw [sum_eq_single_of_mem δ hδ]
  · by_cases h : IsBondPretrial G a b arm δ
    · rw [ite_eq_left h]
      exact if_congr ((and_iff_right hi).trans (pretrial_success_iff h hi)).symm rfl rfl
    have he : ¬(bondModel G a b).event j (G.conn ω) := by
      intro he
      refine h ⟨ω, rfl, orientedCut_of_bondModel_event he arm, ?_⟩
      cases arm
      · exact he.1
      · exact fun hab => he.1 ((G.conn ω).symm' hab)
    rw [ite_eq_right he, ite_eq_right h, ite_self]
  · intro γ hγ hne
    by_cases h : IsBondPretrial G a b arm γ
    · refine ite_eq_right fun hω => hne ?_
      have heq := ((isBondPretrial_iff_of_interior hω.1).mp h).1
      rwa [(mem_filter.mp hγ).2] at heq
    · rw [ite_eq_right h, ite_self]

variable {G}

omit [DecidableEq E] in
open Classical in
private theorem card_bondPretrial_le (hG : G.IsBond) :
    #{γ : ArmState (PortLabel V E) V E | IsBondPretrial G a b arm γ ∧ γ.Interior ω} ≤
      Fintype.card E := by
  rw [← card_univ]
  refine card_le_card_of_injOn (fun γ => γ.label.edge) (fun _ _ => mem_univ _) ?_
  intro γ hγ δ hδ he
  obtain ⟨hg, hi⟩ := (mem_filter.mp hγ).2
  obtain ⟨hd, hj⟩ := (mem_filter.mp hδ).2
  obtain ⟨eg, cg, _⟩ := (isBondPretrial_iff_of_interior hi).mp hg
  obtain ⟨ed, cd, _⟩ := (isBondPretrial_iff_of_interior hj).mp hd
  exact eg.trans ((congrArg (fun j => bondPretrial G a b arm j ω)
    (OrientedCut.unique hG cg cd he)).trans ed.symm)

open Classical in
/-- Before the exterior test, the sum of the interior probabilities is at most one
per edge, for any nonnegative rate vector. -/
theorem sum_bondPretrial_interiorProb_le_card (hG : G.IsBond) (s : ClockState V E)
    (hr : ∀ e, 0 ≤ s.rate e) :
    ∑ γ : ArmState (PortLabel V E) V E with IsBondPretrial G a b arm γ, γ.interiorProb s ≤
      (Fintype.card E : ℝ) := by
  simp only [ArmState.interiorProb, bernProb_def, ← bernExp_finset_sum]
  refine (bernExp_mono (isBias_rateBias hr) (g := fun _ => (Fintype.card E : ℝ)) ?_).trans_eq
    (bernExp_const ..)
  intro ν
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, ← sum_filter, filter_filter,
    sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr (card_bondPretrial_le a b arm ν hG)

end Percolation.Influence.BondExponent

/-! ### The port test and its failure probability -/

section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.BondExponent

variable {V E : Type*} [Fintype V] (G : Network V E) (a b : V) (π : Setoid V)

/-- At a random fraction of the first cut, a port has reached the rank threshold. -/
def portTest (z : Bool) (j : PortLabel V E) : Pass E := fun l ξ w =>
  wbReached G π a b (wbOpen w (ξ * Real.exp (-l))) (bThresh ^ 2 * Real.exp (2 * l))
    (PortLabel.port z j)

/-- The probability of missing the rank threshold on this arm. -/
noncomputable def miss (z : Bool) (j : PortLabel V E) : ℝ → List (E × ℝ) → ℝ :=
  missProb (offsetLaw 0 1) (portTest G a b π z j)

/-- The rank test is measurable in the threshold, physical age and all the marks. -/
theorem measurableSet_portTest [Finite E] (z : Bool) (j : PortLabel V E) :
    MeasurableSet {x : (ℝ × Placement E) × ℝ | portTest G a b π z j x.1.1 x.2 x.1.2.word} := by
  have hf : Measurable fun x : (ℝ × Placement E) × ℝ => ((x.1.1, x.2), x.1.2) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  have hT : MeasurableSet {y : (ℝ × ℝ) × Placement E |
      portTest G a b π z j y.1.1 y.1.2 y.2.word} := by
    refine Placement.measurableSet_prod_iff.mpr fun m σ => measurableSet_setOfPred.mpr ?_
    have hv : Measurable fun q : (ℝ × ℝ) × (Fin m → ℝ) => q.1.2 * Real.exp (-q.1.1) := by
      fun_prop
    have hO : Measurable fun q : (ℝ × ℝ) × (Fin m → ℝ) =>
        wbOpen (List.ofFn fun k => (σ k, q.2 k)) (q.1.2 * Real.exp (-q.1.1)) := by
      refine measurable_pi_iff.mpr fun e => measurable_to_bool ?_
      simp only [Set.preimage, Set.mem_singleton_iff, measurableSet_setOfPred, wbOpen_ofFn]
      exact Measurable.exists fun k => measurable_const.and
        (measurable_lt.comp (hv.prodMk ((measurable_pi_apply k).comp measurable_snd)))
    have hs : Measurable fun q : (ℝ × ℝ) × (Fin m → ℝ) =>
        bThresh ^ 2 * Real.exp (2 * q.1.1) := by
      fun_prop
    have hr : Measurable fun q : (ℝ × ℝ) × (Fin m → ℝ) =>
        (wbRank G π (wbOpen (List.ofFn fun k => (σ k, q.2 k)) (q.1.2 * Real.exp (-q.1.1)))
          (PortLabel.port z j) : ℝ) - 1 :=
      (measurable_of_countable fun ω : E → Bool =>
        (wbRank G π ω (PortLabel.port z j) : ℝ) - 1).comp hO
    simp only [Set.mem_ofPred_eq, portTest, wbReached, Placement.word_mk]
    exact ((measurable_of_countable fun ω : E → Bool =>
        (π ⊔ G.conn ω) (PortLabel.port z j) a).comp hO).or
      (((measurable_of_countable fun ω : E → Bool =>
        (π ⊔ G.conn ω) (PortLabel.port z j) b).comp hO).or
        (measurable_le.comp (hs.prodMk hr)))
  exact hf hT

/-- A permutation of the input atoms leaves the rank test unchanged. -/
theorem portTest_perm (z : Bool) (j : PortLabel V E) (l ξ : ℝ)
    (w w' : List (E × ℝ)) (h : w.Perm w') :
    portTest G a b π z j l ξ w ↔ portTest G a b π z j l ξ w' := by
  simp only [portTest, wbOpen_perm h]

/-- On an oriented contact the expected joint test equals the freeze fraction. -/
theorem integral_portTest [DecidableEq E] (hG : G.IsBond) (j : PortLabel V E) (w : List (E × ℝ))
    (hj : (bondModel G a b).event j (π ⊔ G.conn (wordOccupied w))) (l : ℝ) :
    open scoped Classical in
    (∫ ξ, if portTest G a b π true j l ξ w ∧ portTest G a b π false j l ξ w then
      (1 : ℝ) else 0 ∂offsetLaw 0 1) = speed G a b π j w l := by
  classical
  obtain ⟨hab, ⟨ha, hpa⟩, hb, hpb⟩ := hj
  have hne : j.portA ≠ j.portB := fun h =>
    hab ((π ⊔ G.conn (wordOccupied w)).trans' ((π ⊔ G.conn (wordOccupied w)).symm' hpa)
      (h ▸ hpb))
  have hmem : G.members j.edge = {j.portA, j.portB} := hG.members_eq_pair ha hb hne
  have hedge (O : E → Bool) (s : ℝ) : wbEdge G π a b O s j.edge ↔
      wbReached G π a b O s j.portB ∧ wbReached G π a b O s j.portA := by
    rw [wbEdge_iff, hmem]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact and_comm
  have key (ξ : ℝ) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
      (portTest G a b π true j l ξ w ∧ portTest G a b π false j l ξ w) ↔
        ξ < speed G a b π j w l := by
    have hv : 0 ≤ ξ * Real.exp (-l) := mul_nonneg hξ.1.le (Real.exp_pos _).le
    have hlt : ξ * Real.exp (-l) < Real.exp (-l) := mul_lt_of_lt_one_left (Real.exp_pos _) hξ.2
    have hexp : ξ * Real.exp (-l) * Real.exp l = ξ := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    calc (portTest G a b π true j l ξ w ∧ portTest G a b π false j l ξ w)
        ↔ wbEdge G π a b (wbOpen w (ξ * Real.exp (-l)))
            (bThresh ^ 2 * Real.exp (2 * l)) j.edge := by
          simp only [portTest, PortLabel.port_true, PortLabel.port_false]
          rw [hedge]
      _ ↔ ξ * Real.exp (-l) < wbFreezeTime G π a b l w j.edge := by
          rw [lt_wbFreezeTime_iff G π a b l w j.edge hv]
          exact ⟨fun h => ⟨hlt, h⟩, fun h => h.2⟩
      _ ↔ ξ < speed G a b π j w l := by
          rw [speed_apply]
          constructor
          · intro h
            calc ξ = ξ * Real.exp (-l) * Real.exp l := hexp.symm
              _ < wbFreezeTime G π a b l w j.edge * Real.exp l :=
                mul_lt_mul_of_pos_right h (Real.exp_pos l)
          · intro h
            exact lt_of_mul_lt_mul_right (by rw [hexp]; exact h) (Real.exp_pos l).le
  have hs := speed_mem G a b π j w l
  have hcongr : ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
      (if portTest G a b π true j l ξ w ∧ portTest G a b π false j l ξ w then
        (1 : ℝ) else 0) = (Set.Iio (speed G a b π j w l)).indicator (fun _ => (1 : ℝ)) ξ := by
    intro ξ hξ
    rw [Set.indicator_apply]
    simp only [Set.mem_Iio, key ξ hξ]
  rw [integral_offsetLaw, sub_zero, div_one, one_mul,
    setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_indicator measurableSet_Iio,
    Set.Ioo_inter_Iio, min_eq_right hs.2, setIntegral_const, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hs.1)]
  simp

/-- The two missed endpoint tests cover the lost operational time. -/
theorem cover_misses [Finite E] [DecidableEq E] (hG : G.IsBond) (j : PortLabel V E)
    (w : List (E × ℝ)) (hj : (bondModel G a b).event j (π ⊔ G.conn (wordOccupied w))) (l : ℝ) :
    1 - speed G a b π j w l ≤ miss G a b π true j l w + miss G a b π false j l w := by
  have := isProbabilityMeasure_offsetLaw (by norm_num : (0 : ℝ) < 1)
  have hm (z : Bool) : MeasurableSet {ξ | portTest G a b π z j l ξ w} := by
    have h := (measurableSet_portTest G a b π z j).preimage
      (measurable_const.prodMk measurable_id :
        Measurable fun ξ : ℝ => ((l, Placement.ofWord w), ξ))
    convert h using 1
    ext ξ
    simp [Placement.word_ofWord]
  exact one_sub_le_missProb_add (hm true) (hm false) (integral_portTest G a b π hG j w hj l).le

end Percolation.Influence.BondExponent

end

/-! ### Rank in a promoted component -/

section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.BondExponent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Network V E) (π : Setoid V)

omit [Fintype E] [DecidableEq E] in
/-- The number of initial classes met by a reached set is bounded by the component count. -/
private theorem classes_le_rank {A : Finset V} {ω : E → Bool} {x : V}
    (hc : ∀ v ∈ A, (π ⊔ G.conn ω) x v) :
    scanEqvClassCard π A ≤ wbRank G π ω x := by
  rw [wbRank_def]
  unfold scanEqvClassCard
  exact Finset.card_le_card fun q hq => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact hc _ hq

/-- A search through `k` genuine mergers reaches a terminal or discovers rank at least `k`. -/
theorem rank_search_pass (a b v tgt : V) (htgt : tgt = a ∨ tgt = b) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) {k : ℕ} {u d : ℝ} (hu : u < 1) (hd : d ≤ (k : ℝ))
    (W N : ℕ → ℝ) (hW : ∀ i, 0 ≤ W i) (hN : ∀ i, N i ∈ Set.Ioo (0 : ℝ) 1) :
    open scoped Classical in
    let q := scanPrefix G π (frontier G false) false (Fintype.card E) k r
      (univ.filter fun x => π v x) ∅ W N
    ∀ rem : List (E × ℝ), (∀ p ∈ rem, 0 < q.2.1 p.1) →
      (π ⊔ G.conn (wordOccupied (q.1 ++ rem))) v tgt → ∀ lo : List (E × ℝ),
        wbReached G π a b (wbOpen (promoted u q.1 lo rem) u) d v := by
  classical
  intro q rem hrem hc lo
  rw [wbReached_iff]
  have hu1 : (0 : ℝ) < 1 - u := sub_pos.mpr hu
  have hsat : ∀ x ∈ univ.filter (fun x => π v x), ∀ y, π x y →
      y ∈ univ.filter (fun x => π v x) :=
    fun x hx y hxy => mem_filter.mpr ⟨mem_univ _, π.trans' (mem_filter.mp hx).2 hxy⟩
  have hv0 : ∀ x ∈ univ.filter (fun x => π v x),
      (π ⊔ G.conn (wordOccupied ([] : List (E × ℝ)))) v x := fun x hx =>
    (le_sup_left : π ≤ π ⊔ G.conn (wordOccupied ([] : List (E × ℝ)))) (mem_filter.mp hx).2
  have hfr : ∀ S D e, frontier G false S D = some e → ∃ x ∈ G.members e, x ∈ S :=
    fun _ _ _ h => (frontier_some h).2.1
  have hcross : ∀ S D e, frontier G false S D = some e → ∃ w ∈ G.members e, w ∉ S :=
    fun _ _ _ h => (frontier_some h).2.2.resolve_left (by decide)
  have hnew : ∀ S D e, frontier G false S D = some e → e ∉ D :=
    fun _ _ _ h => (frontier_some h).1
  have hnone : ∀ S D, frontier G false S D = none → tgt ∉ S → ∀ e, e ∉ D →
      (∃ x ∈ G.members e, x ∈ S) → (∃ y ∈ G.members e, y ∉ S) → False :=
    fun _ _ hn _ e he hx hy => frontier_none hn e he hx (Or.inr hy)
  have hdone : ∀ f ∈ (∅ : Finset E), r f = 0 := by simp
  have hreach : ∀ x ∈ q.2.2, (π ⊔ G.conn (wordOccupied q.1)) v x :=
    scanPrefix_reached_conn G π (frontier G false) false (Fintype.card E) (v₀ := v) hfr k r _
      ∅ W N hv0
  have hpos : ∀ p ∈ q.1, 0 < p.2 := fun p hp =>
    (scanPrefix_incident_marks G π (frontier G false) hfr false (Fintype.card E) k r _ ∅ W N
      hN p hp).2.1
  have hopen : ∀ p ∈ q.1, wbOpen (promoted u q.1 lo rem) u p.1 = true := by
    intro p hp
    rw [wbOpen_eq_true]
    refine ⟨(p.1, u + (1 - u) * p.2), ?_, rfl, lt_add_of_pos_right _ (mul_pos hu1 (hpos p hp))⟩
    unfold promoted
    exact List.mem_append.mpr
      (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))))
  have hle : wordOccupied q.1 ≤ wbOpen (promoted u q.1 lo rem) u := fun e =>
    Bool.le_iff_imp.2 fun he => by
      simp only [wordOccupied, decide_eq_true_eq] at he
      obtain ⟨p, hp, rfl⟩ := he
      exact hopen p hp
  have hmono : π ⊔ G.conn (wordOccupied q.1) ≤ π ⊔ G.conn (wbOpen (promoted u q.1 lo rem) u) :=
    sup_le_sup_left (G.conn_mono hle) π
  have hcc : scanEqvClassCard π (univ.filter fun x => π v x) + q.1.length ≤
      scanEqvClassCard π q.2.2 :=
    scanPrefix_classes_card_ge G π (frontier G false) (Fintype.card E) hcross k r _ ∅ W N hsat
  have hstart : 1 ≤ scanEqvClassCard π (univ.filter fun x => π v x) := by
    unfold scanEqvClassCard
    exact Finset.card_pos.mpr
      ⟨Quotient.mk π v, mem_filter.mpr ⟨mem_univ _,
      mem_filter.mpr ⟨mem_univ _, π.symm' (Quotient.mk_out (s := π) v)⟩⟩⟩
  by_cases ht : tgt ∈ q.2.2
  · have hc' : (π ⊔ G.conn (wbOpen (promoted u q.1 lo rem) u)) v tgt :=
      hmono (hreach tgt ht)
    exact htgt.elim (fun h => Or.inl (h ▸ hc')) (fun h => Or.inr (Or.inl (h ▸ hc')))
  · have hlen : k ≤ q.1.length := by
      by_contra hl
      exact scanPrefix_exhaust_no_conn (tgt := tgt) G π (frontier G false) false hnew hnone k r
        _ ∅ W N hdone hsat (mem_filter.mpr ⟨mem_univ _, π.refl' v⟩) hr hW (not_le.mp hl) ht
        rem hrem hc
    have hcls : scanEqvClassCard π q.2.2 ≤ wbRank G π (wbOpen (promoted u q.1 lo rem) u) v :=
      classes_le_rank G π (fun w hw => hmono (hreach w hw))
    have hnat : q.1.length + 1 ≤ wbRank G π (wbOpen (promoted u q.1 lo rem) u) v := by
      omega
    have hreal : (q.1.length : ℝ) + 1 ≤ (wbRank G π (wbOpen (promoted u q.1 lo rem) u) v : ℝ) := by
      exact_mod_cast hnat
    have hk : (k : ℝ) ≤ (q.1.length : ℝ) := Nat.cast_le.mpr hlen
    exact Or.inr (Or.inr (by linarith))

end Percolation.Influence.BondExponent

end

/-! ### The promoted exterior search meets the rank threshold -/

section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.BondExponent

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Network V E} {a b : V} (nd : ClockNode (bondModel G a b) G a b)

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The rank of a reached component cannot decrease when more incidences are available. -/
theorem wbReached_inclusion {G₁ G₂ : Network V E} (hle : ∀ e, G₁.members e ⊆ G₂.members e)
    {π : Setoid V} {ω : E → Bool} {d : ℝ} {v : V} :
    wbReached G₁ π a b ω d v → wbReached G₂ π a b ω d v := by
  have hcp : (π ⊔ G₁.conn ω) ≤ (π ⊔ G₂.conn ω) := by
    have hc : G₁.conn ω ≤ G₂.conn ω := by
      intro x y h
      rw [Network.conn_iff_reflTransGen] at h ⊢
      have hj : G₁.Joins ω ≤ G₂.Joins ω := fun p q hpq => by
        obtain ⟨e, he, hp, hq⟩ := hpq
        exact ⟨e, he, hle e hp, hle e hq⟩
      exact Relation.ReflTransGen.mono hj x y h
    exact sup_le_sup_left hc π
  have hrank : wbRank G₁ π ω v ≤ wbRank G₂ π ω v := by
    rw [wbRank_def, wbRank_def]
    exact Finset.card_le_card fun q hq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hcp hq
  intro h
  rw [wbReached_iff] at h ⊢
  rcases h with h | h | h
  · exact Or.inl (hcp h)
  · exact Or.inr (Or.inl (hcp h))
  · exact Or.inr (Or.inr (le_trans h (sub_le_sub_right (by exact_mod_cast hrank) 1)))

/-- A successful completion passes the promoted rank test at the designated port. -/
theorem portTest_promoted {z : Bool} {γ : ArmState (PortLabel V E) V E}
    (hγ : 0 < nd.armDensity z γ) {l ξ : ℝ} (hu : ξ * Real.exp (-l) < 1)
    (W N : ℕ → ℝ) (hW : ∀ i, 0 ≤ W i) (hN : ∀ i, N i ∈ Set.Ioo (0 : ℝ) 1)
    (lo rem : List (E × ℝ)) :
    let q := (γ.search G nd.state false).run (threshIdx bThresh l) W N
    (∀ r ∈ rem, 0 < q.2.1 r.1) →
    γ.Success G nd.state.eqv (if z then b else a) (wordOccupied (q.1 ++ rem)) →
    portTest G a b nd.state.eqv z γ.label l ξ (promoted (ξ * Real.exp (-l)) q.1 lo rem) := by
  intro q hrem hsucc
  have hs : γ.seed = PortLabel.port z γ.label := (nd.compatible z γ hγ).seed
  have htgt : (if z then b else a) = a ∨ (if z then b else a) = b := by
    cases z <;> simp
  have hconn : (nd.state.eqv ⊔ (γ.exterior G).conn (wordOccupied (q.1 ++ rem)))
      γ.seed (if z then b else a) :=
    (γ.success_iff_exterior G nd.state.eqv _ _).mp hsucc
  have hk : bThresh ^ 2 * Real.exp (2 * l) ≤ ((threshIdx bThresh l : ℕ) : ℝ) := by
    rw [threshIdx_def]
    exact Nat.le_ceil _
  have hpass := rank_search_pass (γ.exterior G) nd.state.eqv a b γ.seed (if z then b else a)
    htgt (r := nd.state.rate) nd.rate_nonneg (k := threshIdx bThresh l)
    (u := ξ * Real.exp (-l)) (d := bThresh ^ 2 * Real.exp (2 * l)) hu hk W N hW hN
  have hw := hpass rem hrem hconn lo
  have hle : ∀ e, (γ.exterior G).members e ⊆ G.members e :=
    fun e x hx => ((γ.mem_exterior_members G).mp hx).2
  have hinc := wbReached_inclusion hle hw
  unfold portTest
  rw [← hs]
  exact hinc

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The bond clock uses unit displacement. -/
theorem speed_stable (G : Network V E) (a b : V) (π : Setoid V) (j : PortLabel V E) :
    SpeedStable (speed G a b π j) 1 := by
  intro v hv pre lo rem hpre hlo r
  obtain ⟨h1, h2⟩ := promoted_speed_bounds G π a b j hv hpre hlo r
  refine ⟨h1, ?_⟩
  rw [one_mul]
  exact h2

end Percolation.Influence.BondExponent

end
