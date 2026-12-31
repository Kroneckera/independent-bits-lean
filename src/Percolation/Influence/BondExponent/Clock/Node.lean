/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Freeze.Defs
public import Percolation.Influence.Clock.Node
public import Percolation.Influence.BondExponent.RankBill.ShortReachedBlocks
public import Percolation.Influence.Clock.Step.Reference
public import Percolation.Influence.Clock.Step.Screen

/-!
# Oriented contacts for the bond clock

The designation records one endpoint in each terminal class. A bond crossing the two
classes has exactly one such orientation. Its rate therefore enters the sum of label
intensities exactly once, including after earlier contractions. See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset ProbabilityTheory Percolation.Influence.Clock

namespace Percolation.Influence.BondExponent

variable {V E : Type*} {G : Network V E} {j k : PortLabel V E}

/-- A designation points from outside a cut to inside it, viewed from the given arm. -/
structure OrientedCut (G : Network V E) (arm : Bool) (inside : V → Prop)
    (j : PortLabel V E) : Prop where
  /-- The seed is incident to the designated edge. -/
  near_mem : PortLabel.port arm j ∈ G.members j.edge
  /-- The opposite port is incident to the same edge. -/
  far_mem : PortLabel.port (!arm) j ∈ G.members j.edge
  /-- The seed lies outside the cut. -/
  outside : ¬inside (PortLabel.port arm j)
  /-- The opposite port is inside the cut. -/
  within : inside (PortLabel.port (!arm) j)

/-- On a bond the cut and the edge determine both ports. -/
theorem OrientedCut.unique (hG : G.IsBond) {arm : Bool} {inside : V → Prop}
    (hj : OrientedCut G arm inside j) (hk : OrientedCut G arm inside k)
    (he : j.edge = k.edge) : j = k := by
  have hne : PortLabel.port arm j ≠ PortLabel.port (!arm) j :=
    fun h => hj.outside (h ▸ hj.within)
  have hports {z : V} (hz : z ∈ G.members k.edge) :=
    hG.eq_or_eq_of_mem hj.near_mem hj.far_mem hne (show z ∈ G.members j.edge by rwa [he])
  have hnear := (hports hk.near_mem).resolve_right (fun h => hk.outside (h ▸ hj.within))
  have hfar := (hports hk.far_mem).resolve_left (fun h => hj.outside (h ▸ hk.within))
  cases j
  cases k
  rw [PortLabel.mk.injEq]
  cases arm
  · exact ⟨he, hnear.symm, hfar.symm⟩
  · exact ⟨he, hfar.symm, hnear.symm⟩

variable [Fintype V] (G) (a b : V)

/-- The bond clock uses oriented contacts on the completed partition. Its disclosure
is the bond freeze on the transcript word, independent of the censoring flag. -/
noncomputable def bondModel : ClockModel (PortLabel V E) V E (ℝ × Bool × List (E × ℝ)) where
  edge := PortLabel.edge
  port := PortLabel.port
  event j P := ¬P a b ∧ (j.portA ∈ G.members j.edge ∧ P j.portA a) ∧
    (j.portB ∈ G.members j.edge ∧ P j.portB b)
  exposure s τ := ⟨wbExposed G s.eqv a b τ.1 τ.2.2, wbFreezeTime G s.eqv a b τ.1 τ.2.2⟩

/-- The designated edge keeps its original name. -/
@[simp] theorem bondModel_edge (j : PortLabel V E) : (bondModel G a b).edge j = j.edge := rfl

/-- Each arm starts at the corresponding port. -/
@[simp] theorem bondModel_port (arm : Bool) (j : PortLabel V E) :
    (bondModel G a b).port arm j = PortLabel.port arm j := rfl

/-- The terminals are separated and the designated endpoints lie in their respective classes. -/
@[simp] theorem bondModel_event (j : PortLabel V E) (P : Setoid V) :
    (bondModel G a b).event j P ↔ ¬P a b ∧ (j.portA ∈ G.members j.edge ∧ P j.portA a) ∧
      (j.portB ∈ G.members j.edge ∧ P j.portB b) := Iff.rfl

/-- Exposure on an indexed placement is the one used in the rank estimates. -/
@[simp] theorem bondModel_exposure (s : ClockState V E) (L : ℝ) (c : Bool) {m : ℕ}
    (π : Fin m → E) (u : Fin m → ℝ) :
    (bondModel G a b).exposure s (L, c, List.ofFn fun i => (π i, u i)) =
      bondExposure G s.eqv a b L π u := rfl

variable {G a b}

/-- A contact straddles the opposite terminal class. -/
theorem orientedCut_of_bondModel_event {P : Setoid V} (h : (bondModel G a b).event j P)
    (arm : Bool) : OrientedCut G arm (fun v => P v (if arm then a else b)) j := by
  rcases h with ⟨hab, ⟨ha, hpa⟩, hb, hpb⟩
  cases arm
  · exact ⟨ha, hb, fun h => hab (P.trans' (P.symm' hpa) h), hpb⟩
  · exact ⟨hb, ha, fun h => hab (P.trans' (P.symm' h) hpb), hpa⟩

variable [Fintype E]

open Classical in
private theorem sum_contact_eq_termCrossRate (hG : G.IsBond) (a b : V) (s : ClockState V E)
    (ω : E → Bool) :
    ∑ j with (bondModel G a b).labelEvent G s j ω, s.rate j.edge =
      termCrossRate G s.eqv s.rate ω a b := by
  let P := s.eqv ⊔ G.conn ω
  rw [termCrossRate_def]
  split_ifs with hab
  · exact sum_eq_zero fun j hj => ((mem_filter.mp hj).2.1 hab).elim
  rw [Network.crossingRate_def]
  refine sum_bij (fun j _ => j.edge) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    obtain ⟨_, ⟨ha, hpa⟩, hb, hpb⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _, (G.crosses_mk ..).mpr
      ⟨⟨_, ha, Quotient.sound hpa⟩, _, hb, Quotient.sound hpb⟩⟩
  · intro j hj k hk he
    exact OrientedCut.unique hG
      (orientedCut_of_bondModel_event (P := P) (mem_filter.mp hj).2 false)
      (orientedCut_of_bondModel_event (P := P) (mem_filter.mp hk).2 false) he
  · intro e he
    obtain ⟨⟨x, hx, hxa⟩, y, hy, hyb⟩ := (G.crosses_mk ..).mp (mem_filter.mp he).2
    exact ⟨⟨e, x, y⟩, mem_filter.mpr ⟨mem_univ _, hab, ⟨hx, Quotient.exact hxa⟩,
      hy, Quotient.exact hyb⟩, rfl⟩

/-- At every bond state the total intensity equals the common rate derivative, with
no positivity requirement on the rates. -/
theorem sum_intensity_eq_rateDeriv [DecidableEq E] (hG : G.IsBond) (a b : V)
    (s : ClockState V E) :
    ∑ j, (bondModel G a b).intensity G s j =
      rateDeriv s.rate ({ω | (s.eqv ⊔ G.conn ω) a b}.indicator 1) := by
  classical
  rw [← bernExp_termCrossRate_eq_rateDeriv]
  simp only [ClockModel.intensity_apply, bondModel_edge, ClockModel.labelProb, bernProb_def,
    ← bernExp_const_mul, ← bernExp_finset_sum]
  refine bernExp_congr _ fun ω => ?_
  rw [← sum_contact_eq_termCrossRate hG a b s ω, sum_filter]
  exact sum_congr rfl fun j _ => by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, mul_ite, mul_one, mul_zero]

end Percolation.Influence.BondExponent

open BernoulliCube Finset ProbabilityTheory

namespace Percolation.Influence.BondExponent

variable {V E : Type*} {G : Network V E} {P Q : Setoid V}

private theorem pair_block_le {x y : V} (h : P x y) : Setoid.block {x, y} ≤ P := by
  rw [Setoid.block_le_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro u (rfl | rfl) v (rfl | rfl)
  exacts [P.refl' _, h, P.symm' h, P.refl' _]

section

variable [Finite V]

private theorem quotient_card_anti (h : P ≤ Q) :
    Nat.card (Quotient Q) ≤ Nat.card (Quotient P) :=
  Nat.card_le_card_of_surjective _
    (Quotient.map_surjective (f := id) (fun _ _ hxy => h hxy) Function.surjective_id)

private theorem eq_of_quotient_card_le (h : P ≤ Q)
    (hc : Nat.card (Quotient P) ≤ Nat.card (Quotient Q)) : Q = P := by
  refine le_antisymm (fun x y hxy => ?_) h
  by_contra hn
  have hle : P ⊔ Setoid.block {x, y} ≤ Q := sup_le h (pair_block_le hxy)
  exact (Nat.lt_irrefl _) ((Nat.lt_succ_self _).trans_le
    ((Setoid.card_quotient_sup_block hn).le.trans (hc.trans (quotient_card_anti hle))))

private theorem openRank_le_one_of_terminal {a b : V} {Y : E → Bool}
    (hY : ∀ e, Y e = true → ∀ x ∈ G.members e, P x a ∨ P x b) :
    openRank G P Y ≤ 1 := by
  have hle : P ⊔ G.conn Y ≤ P ⊔ Setoid.block {a, b} := by
    refine sup_le le_sup_left (Setoid.eqvGen_le fun x y ⟨e, he, hx, hy⟩ => ?_)
    exact Setoid.sup_block_pair_iff.mpr (.inr ⟨hY e he x hx, hY e he y hy⟩)
  rw [openRank_eq_card, Nat.sub_le_iff_le_add, add_comm]
  refine le_trans ?_ (Nat.add_le_add_right (quotient_card_anti hle) 1)
  by_cases hab : P a b
  · rw [sup_eq_left.mpr (pair_block_le hab)]
    exact Nat.le_succ _
  · exact (Setoid.card_quotient_sup_block hab).ge

end

variable [Fintype V]

private theorem terminal_of_no_merge {X : E → Bool} (hX : P ⊔ G.conn X = P) {a b x : V}
    {s : ℝ} (hs : 0 < s) (hx : wbReached G P a b X s x) : P x a ∨ P x b := by
  classical
  have hrank : wbRank G P X x = 1 := by
    rw [wbRank_def, hX]
    refine card_eq_one.mpr ⟨Quotient.mk P x, ?_⟩
    ext q
    rw [mem_filter, and_iff_right (mem_univ _), mem_singleton, ← Quotient.eq, q.out_eq]
    exact eq_comm
  rw [wbReached_iff, hX, hrank, Nat.cast_one, sub_self] at hx
  exact hx.imp_right fun h => h.resolve_right hs.not_ge

variable [Fintype E] [DecidableEq E] (G) (P) {r : E → ℝ} (a b : V)

private theorem expOpenRank_le_one_of_no_merge (hr : ∀ e, 0 ≤ r e) (L : ℝ)
    (w : List (E × ℝ)) (hX : P ⊔ G.conn (wbExposed G P a b L w) = P) :
    expOpenRank G P (fun e => wbFreezeTime G P a b L w e * r e) ≤ 1 := by
  let q := fun e => wbFreezeTime G P a b L w e * r e
  have hq (e) : 0 ≤ q e := mul_nonneg (wbFreezeTime_nonneg G P a b L w e) (hr e)
  refine le_trans ?_ (bernExp_const (rateBias q) 1).le
  refine sum_le_sum fun Y _ => ?_
  rcases (bernWeight_nonneg (isBias_rateBias hq) Y).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le_one.mpr
    (openRank_le_one_of_terminal (a := a) (b := b) ?_)) hp.le
  intro e he x hx
  have ht : 0 < wbFreezeTime G P a b L w e := by
    refine (wbFreezeTime_nonneg G P a b L w e).lt_of_ne' fun h => ?_
    have hq0 : q e = 0 := by unfold q; rw [h, zero_mul]
    exact Bool.false_ne_true (((bernWeight_rateBias_pos_iff hq).mp hp e hq0).symm.trans he)
  exact terminal_of_no_merge hX (by unfold bThresh; positivity)
    (wbEdge_wbExposed_of_pos G P a b L w ht x hx)

/-- The number of classes strictly decreases at every child whose expected open rank
is at least the stopping threshold. The reached-edge test also handles ties and zero marks. -/
theorem card_quotient_bondNextState_lt (hr : ∀ e, 0 ≤ r e) (L : ℝ) {m : ℕ}
    (π : Fin m → E) (u : Fin m → ℝ)
    (hZ : bZStar ≤ expOpenRank G (bondNextState G P r a b L π u).1
      (bondNextState G P r a b L π u).2) :
    Nat.card (Quotient (bondNextState G P r a b L π u).1) < Nat.card (Quotient P) := by
  by_contra! hc
  have hX := eq_of_quotient_card_le (show P ≤ (bondNextState G P r a b L π u).1 from
    le_sup_left) hc
  rw [hX] at hZ
  have h := expOpenRank_le_one_of_no_merge G P a b hr L (List.ofFn fun i => (π i, u i)) hX
  exact (Real.one_lt_exp_iff.mpr (by positivity : (0 : ℝ) < 40000)).not_ge (hZ.trans h)

end Percolation.Influence.BondExponent

/-! ### Sampling the observation and accounting for its cost -/

open BernoulliCube Filter Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock

namespace Percolation.Influence.BondExponent

/-- A fixed offset followed by an uncensored exponential reference duration. -/
noncomputable def timing : Timing := ⟨Measure.dirac bL0, bAlpha, bW, none⟩

/-- Parameters of the uncensored reference experiment. -/
theorem timing_def : timing = ⟨Measure.dirac bL0, bAlpha, bW, none⟩ := rfl

variable {V E : Type*} [Fintype V]

section Speed

variable (G : Network V E) (a b : V) (eqv : Setoid V) (j : PortLabel V E)

/-- Operational speed of a designated bond on a completed word. -/
noncomputable def speed : Speed E := fun w l => wbFreezeTime G eqv a b l w j.edge * Real.exp l

/-- At age `l` divide the retained length by the initial cut `exp (-l)`. -/
theorem speed_apply (w : List (E × ℝ)) (l : ℝ) :
    speed G a b eqv j w l = wbFreezeTime G eqv a b l w j.edge * Real.exp l := rfl

/-- On indexed placements the speed is the retained fraction used in the rank bill. -/
@[simp] theorem speed_ofFn {m : ℕ} (π : Fin m → E) (u : Fin m → ℝ) (l : ℝ) :
    speed G a b eqv j (List.ofFn fun k => (π k, u k)) l =
      bondFreezeFrac G eqv a b l π u j.edge := rfl

/-- The speed is independent of the order of atoms. -/
theorem speed_perm {w z : List (E × ℝ)} (h : w.Perm z) :
    speed G a b eqv j w = speed G a b eqv j z := by
  funext l
  rw [speed_apply, speed_apply, wbFreezeTime_perm G eqv a b l h]

/-- The speed is in the unit interval, even for words outside the support. -/
theorem speed_mem (w : List (E × ℝ)) (l : ℝ) : speed G a b eqv j w l ∈ Set.Icc 0 1 := by
  rw [← Placement.word_ofWord w]
  exact bondFreezeFrac_mem G eqv a b (Placement.ofWord w).2.1 (Placement.ofWord w).2.2 l j.edge

/-- Joint measurability in age and the placement, with arbitrary edge names. -/
theorem measurable_speed [Finite E] :
    Measurable fun p : ℝ × Placement E => speed G a b eqv j p.2.word p.1 :=
  Placement.measurable_prod_iff.mpr fun _ π => measurable_bondFreezeFrac G eqv a b π j.edge

variable {G a b j}

/-- Once every mark is above the initial cut, a successful contact is reached at the cut
itself. The empty word is allowed. -/
theorem eventually_speed_eq_one [DecidableEq E] (hG : G.IsBond) {s : ClockState V E}
    {w : List (E × ℝ)} (hw : ∀ p ∈ w, 0 < p.2)
    (hj : (bondModel G a b).labelEvent G s j (wordOccupied w)) :
    ∀ᶠ l in atTop, speed G a b s.eqv j w l = 1 := by
  let P := s.eqv ⊔ G.conn (wordOccupied w)
  obtain ⟨hab, ⟨ha, hpa⟩, hb, hpb⟩ := hj
  have hne : j.portA ≠ j.portB := fun h => hab (P.trans' (P.symm' hpa) (h ▸ hpb))
  have hall : ∀ᶠ l : ℝ in atTop, ∀ p ∈ w, Real.exp (-l) < p.2 :=
    (eventually_all_finite w.finite_toSet).mpr fun p hp =>
      Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (hw p hp)
  filter_upwards [hall] with l hl
  have ho : wordOccupied w ≤ wbOpen w (Real.exp (-l)) := by
    intro e
    refine Bool.le_iff_imp.mpr fun he => ?_
    obtain ⟨p, hp, rfl⟩ := of_decide_eq_true he
    exact wbOpen_eq_true.mpr ⟨p, hp, rfl, hl p hp⟩
  have he : wbEdge G s.eqv a b (wbOpen w (Real.exp (-l)))
      (bThresh ^ 2 * Real.exp (2 * l)) j.edge := by
    refine wbEdge_mono G s.eqv a b ho le_rfl fun x hx => ?_
    rcases hG.eq_or_eq_of_mem ha hb hne hx with rfl | rfl
    · exact Or.inl hpa
    · exact Or.inr (Or.inl hpb)
  have ht : wbFreezeTime G s.eqv a b l w j.edge = Real.exp (-l) := by
    refine le_antisymm (wbFreezeTime_le_exp_neg ..) ?_
    rw [wbFreezeTime_def]
    refine le_csSup ⟨Real.exp (-l), ?_⟩ (.inl ⟨(Real.exp_pos _).le, le_rfl, he⟩)
    rintro v (⟨_, hv, _⟩ | rfl)
    · exact hv
    · exact (Real.exp_pos _).le
  rw [speed_apply, ht, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

end Speed

variable [DecidableEq V] [Fintype E] [DecidableEq E] {G : Network V E} {a b : V}
  (nd : ClockNode (bondModel G a b) G a b)

/-- The rank bill's outgoing volume on a reference sample. -/
noncomputable def outgoingVolume (x : Sample E) : ℝ :=
  bondOutVol G nd.state.eqv nd.state.rate a b x.1.age x.2.2.1 x.2.2.2

/-- Read the volume on an indexed placement. -/
theorem outgoingVolume_apply (x : Sample E) : outgoingVolume nd x =
    bondOutVol G nd.state.eqv nd.state.rate a b x.1.age x.2.2.1 x.2.2.2 := rfl

/-- The positive part of the log derivative is charged only on a long stop. -/
noncomputable def loss (x : Sample E) : ℝ :=
  if bondLongCutoff (expOpenRank G nd.state.eqv nd.state.rate) < x.1.age then
    max (Real.log (bondChildDeriv G nd.state.eqv nd.state.rate a b x.1.age x.2.2.1 x.2.2.2)) 0
  else 0

/-- The age at the cutoff itself is short. -/
theorem loss_apply (x : Sample E) : loss nd x =
    if bondLongCutoff (expOpenRank G nd.state.eqv nd.state.rate) < x.1.age then
      max (Real.log (bondChildDeriv G nd.state.eqv nd.state.rate a b x.1.age x.2.2.1 x.2.2.2)) 0
    else 0 := rfl

/-- The excess log cost of observing the selected bond, beyond the physical age. -/
noncomputable def cost (x : Sample E) (j : PortLabel V E) : ℝ :=
  bAlpha * x.1.2.1 - spent (speed G a b nd.state.eqv j) x.2.word x.1.1 x.1.age / bW -
    Real.log (bAlpha * bW)

/-- Express the cost in terms of elapsed and operational time. -/
theorem cost_apply (x : Sample E) (j : PortLabel V E) : cost nd x j =
    bAlpha * x.1.2.1 - spent (speed G a b nd.state.eqv j) x.2.word x.1.1 x.1.age / bW -
      Real.log (bAlpha * bW) := rfl

/-- The uncensored reference experiment at a bond node. -/
noncomputable def step : Experiment (PortLabel V E) E (Sample E) :=
  experiment timing (bondModel G a b) nd.state (speed G a b nd.state.eqv)
    (outgoingVolume nd) (loss nd) (cost nd)

/-- The bond experiment specializes the common reference construction. -/
theorem step_def : step nd =
    experiment timing (bondModel G a b) nd.state (speed G a b nd.state.eqv)
      (outgoingVolume nd) (loss nd) (cost nd) := rfl

/-- The law samples the clock tick and the ordinary placement independently. -/
@[simp] theorem step_law : (step nd).law = timing.law nd.state.rate := rfl

/-- The observation exposes exactly the same atoms as the rank bill. -/
theorem step_exposure (x : Sample E) : ((step nd).obs x).exposure =
    bondExposure G nd.state.eqv a b x.1.age x.2.2.1 x.2.2.2 := rfl

/-- The factor is a density ratio on the ordinary experiment. -/
theorem step_factor (x : Sample E) (j : PortLabel V E) : ((step nd).obs x).factor j =
    endpointWeight timing (speed G a b nd.state.eqv j) x.1 x.2.word / refDensity bAlpha x.1 := rfl

/-- Both public state coordinates agree with the child used in the ordinary rank bill. -/
theorem step_residual (x : Sample E) : nd.residual ((step nd).obs x) =
    let st := bondNextState G nd.state.eqv nd.state.rate a b x.1.age x.2.2.1 x.2.2.2
    ⟨st.1, st.2⟩ := rfl

/-- Without censoring, the factor is the retained length times the exponential of the
full log cost. This identity also holds when the length is zero. -/
theorem step_factor_eq {x : Sample E} (hc : x.1.2.2 = false) (j : PortLabel V E) :
    ((step nd).obs x).factor j = ((step nd).obs x).exposure.keep j.edge *
      Real.exp ((step nd).age x + (step nd).cost x j) := by
  let k := ((step nd).obs x).exposure.keep j.edge
  let S := spent (speed G a b nd.state.eqv j) x.2.word x.1.1 x.1.age
  simp only [step_factor, endpointWeight, refDensity, hc, Bool.false_eq_true, ↓reduceIte]
  change k * Real.exp x.1.age * Real.exp (-S / bW) / bW /
      (bAlpha * Real.exp (-bAlpha * x.1.2.1)) =
    k * Real.exp (x.1.age + (bAlpha * x.1.2.1 - S / bW - Real.log (bAlpha * bW)))
  have hp : 0 < bAlpha * bW := by unfold bAlpha bW; positivity
  rw [Real.exp_add, Real.exp_sub _ (Real.log _), Real.exp_log hp, sub_eq_add_neg, ← neg_div,
    Real.exp_add, neg_mul, Real.exp_neg]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

variable {nd} {x : Sample E} {j : PortLabel V E}

private theorem step_keep_ne_zero (hc : x.1.2.2 = false)
    (hj : 0 < nd.labelMass ((step nd).obs x) j) : ((step nd).obs x).exposure.keep j.edge ≠ 0 := by
  have hf : ((step nd).obs x).factor j ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hj.ne')
  rw [step_factor_eq nd hc] at hf
  exact left_ne_zero_of_mul hf

/-- The bound required for the cost payment is an equality on every contributing label. -/
theorem step_cost_eq (hc : x.1.2.2 = false) (hj : 0 < nd.labelMass ((step nd).obs x) j) :
    Real.log (((step nd).obs x).factor j / ((step nd).obs x).exposure.keep j.edge) =
      (step nd).age x + (step nd).cost x j := by
  rw [step_factor_eq nd hc, mul_div_cancel_left₀ _ (step_keep_ne_zero hc hj), Real.log_exp]

omit [DecidableEq V] in
private theorem parent_rate_pos {L T : Type*} [Fintype L] [DecidableEq L]
    {M : ClockModel L V E T} {n : ClockNode M G a b} {o : Observation L E} {i : L}
    (hd : o.exposure.Valid n.state) (hi : 0 < n.labelMass o i) : 0 < n.state.rate (M.edge i) := by
  classical
  have hp : M.labelProb G (n.residual o) i ≠ 0 := right_ne_zero_of_mul hi.ne'
  rw [ClockModel.labelProb, bernProb_setOf_eq_sum] at hp
  obtain ⟨ω, hω, hw⟩ := exists_ne_zero_of_sum_ne_zero hp
  have hr := hd.nonneg (G := G) n.rate_nonneg
  have hpos := (bernWeight_nonneg (isBias_rateBias hr) ω).lt_of_ne' hw
  have hs := hd.support ((bernWeight_rateBias_pos_iff hr).mp hpos)
  have he := (M.labelEvent_child G n.state o.exposure i ω).mp (mem_filter.mp hω).2
  refine n.support i (mul_pos ((n.density_nonneg i).lt_of_ne' ?_) ?_)
  · exact left_ne_zero_of_mul (left_ne_zero_of_mul hi.ne')
  · exact bernProb_pos_of_mem (isBias_rateBias n.rate_nonneg) he
      ((bernWeight_rateBias_pos_iff n.rate_nonneg).mpr hs)

variable (nd)

/-- Pointwise form of the cost payment for the bond experiment. -/
theorem step_cost_le (hc : x.1.2.2 = false) (j : PortLabel V E)
    (hj : 0 < nd.labelMass ((step nd).obs x) j) :
    Real.log (((step nd).obs x).factor j / ((step nd).obs x).exposure.keep
      ((bondModel G a b).edge j)) ≤ (step nd).age x + (step nd).cost x j :=
  (step_cost_eq hc hj).le

/-- At a nonnegative uncensored age, support of the atom names suffices for admissibility.
There is no condition on the marks. -/
theorem step_admissible (hL : 0 ≤ x.1.age) (hc : x.1.2.2 = false)
    (hπ : ∀ k, 0 < nd.state.rate (x.2.2.1 k)) : nd.Admissible ((step nd).obs x) := by
  have hd : ((step nd).obs x).exposure.Valid nd.state :=
    bondExposure_valid G nd.state.eqv a b x.2.2.1 x.2.2.2 hL fun k => (hπ k).ne'
  refine ⟨hd, fun i => ?_, fun i hi => ?_⟩
  · rw [step_factor_eq nd hc]
    exact mul_nonneg (hd.1 _).1 (Real.exp_pos _).le
  · exact mul_pos ((hd.1 i.edge).1.lt_of_ne' (step_keep_ne_zero hc hi)) (parent_rate_pos hd hi)

/-- Both branches of the volume are nonnegative at every sample. -/
theorem step_volume_nonneg (x : Sample E) : 0 ≤ (step nd).volume x :=
  bondOutVol_nonneg G nd.state.eqv a b x.2.2.1 x.2.2.2 nd.rate_nonneg x.1.age

/-- At a positive-mass observation the child has positive total intensity, hence a positive
connection derivative and positive expected rank. -/
theorem step_volume_pos (hG : G.IsBond) (hx : nd.Admissible ((step nd).obs x))
    (hm : 0 < nd.mass ((step nd).obs x)) : 0 < (step nd).volume x := by
  let m := hx.node hm
  have hI := m.sum_intensity_pos
  rw [sum_intensity_eq_rateDeriv hG] at hI
  change 0 < bondOutVol G nd.state.eqv nd.state.rate a b x.1.age x.2.2.1 x.2.2.2
  rw [bondOutVol_def]
  split
  · have hr := hI.trans_le (rateDeriv_le_half_sqrt_expOpenRank hG m.state.eqv m.rate_nonneg a b)
    exact Real.sqrt_pos.mp ((div_pos_iff_of_pos_right zero_lt_two).mp hr)
  · exact sq_pos_of_pos hI

/-- The volume and loss always select the same branch. On the short branch a child
above the stopping threshold has strictly fewer classes. -/
theorem step_outgoing (x : Sample E) :
    let s := nd.residual ((step nd).obs x)
    let Z := expOpenRank G s.eqv s.rate
    let I := rateDeriv s.rate ({ω | (s.eqv ⊔ G.conn ω) a b}.indicator 1)
    ((step nd).volume x = Z ∧ (step nd).loss x = 0 ∧
      (bZStar ≤ Z → Nat.card (Quotient s.eqv) < Nat.card (Quotient nd.state.eqv))) ∨
      ((step nd).volume x = I ^ 2 ∧ (step nd).loss x = max (Real.log I) 0) := by
  dsimp only
  change (outgoingVolume nd x = _ ∧ loss nd x = _ ∧ _) ∨ (outgoingVolume nd x = _ ∧ loss nd x = _)
  rw [outgoingVolume_apply, bondOutVol_def, loss_apply]
  rcases le_or_gt x.1.age (bondLongCutoff (expOpenRank G nd.state.eqv nd.state.rate)) with h | h
  · rw [ite_eq_left h, ite_eq_right h.not_gt]
    exact Or.inl ⟨rfl, rfl, card_quotient_bondNextState_lt G nd.state.eqv a b nd.rate_nonneg
      x.1.age x.2.2.1 x.2.2.2⟩
  · rw [ite_eq_right h.not_ge, ite_eq_left h]
    exact Or.inr ⟨rfl, rfl⟩

section Measurability

private theorem measurable_age_fst {X : Type*} [MeasurableSpace X] :
    Measurable fun x : Tick × X => x.1.age := measurable_fst.fst.add measurable_fst.snd.fst

/-- The entire configuration of exposed bonds is measurable. -/
theorem measurable_step_opened : Measurable fun x => ((step nd).obs x).exposure.opened := by
  refine Placement.measurable_prod_iff.mpr fun m π => ?_
  exact (measurable_wbExposed_append_joint G nd.state.eqv a b [] π).comp
    (f := fun z : Tick × (Fin m → ℝ) => (z.1.age, z.2)) (measurable_age_fst.prodMk measurable_snd)

/-- The retained lengths form a measurable vector. -/
theorem measurable_step_keep : Measurable fun x => ((step nd).obs x).exposure.keep := by
  refine Placement.measurable_prod_iff.mpr fun _ π => measurable_pi_iff.mpr fun e => ?_
  exact (measurable_bondFreezeTime G nd.state.eqv a b π e).comp
    (measurable_age_fst.prodMk measurable_snd)

private theorem measurable_step_spent (j : PortLabel V E) :
    Measurable fun x : Sample E => spent (speed G a b nd.state.eqv j) x.2.word x.1.1 x.1.age := by
  let A := {q : Sample E × ℝ | q.1.1.1 < q.2 ∧ q.2 < q.1.1.age}
  have hA : MeasurableSet A := (measurableSet_lt measurable_fst.fst.fst measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_age_fst.comp measurable_fst))
  have h := ((measurable_speed G a b nd.state.eqv j).comp
    (measurable_snd.prodMk measurable_fst.snd)).indicator hA
  simp only [spent, ← integral_indicator measurableSet_Ioo]
  exact (h.stronglyMeasurable.integral_prod_right' (ν := MeasureTheory.volume)).measurable

/-- The observation multiplier is measurable on the whole sample space, including the
unused censoring branch. -/
theorem measurable_step_factor : Measurable fun x => ((step nd).obs x).factor := by
  refine measurable_pi_iff.mpr fun j => ?_
  have hc : MeasurableSet {x : Sample E | x.1.2.2 = true} :=
    measurableSet_eq_fun measurable_fst.snd.snd measurable_const
  have hU := (measurable_speed G a b nd.state.eqv j).comp
    (measurable_age_fst.prodMk measurable_snd)
  have hS := ((measurable_step_spent nd j).neg.div_const bW).exp
  exact (Measurable.ite hc hS ((hU.mul hS).div_const bW)).div
    ((Measurable.ite hc measurable_const measurable_const).mul
      (measurable_const.mul measurable_fst.snd.fst).exp)

/-- The outgoing volume is measurable on samples. -/
theorem measurable_step_volume : Measurable (step nd).volume := by
  refine Placement.measurable_prod_iff.mpr fun _ π => ?_
  exact (measurable_bondOutVol G nd.state.eqv a b (r := nd.state.rate) π).comp
    (measurable_age_fst.prodMk measurable_snd)

/-- The long-stop loss is measurable, also at a vanishing child derivative. -/
theorem measurable_step_loss : Measurable (step nd).loss := by
  have hI : Measurable fun x : Sample E =>
      bondChildDeriv G nd.state.eqv nd.state.rate a b x.1.age x.2.2.1 x.2.2.2 := by
    refine Placement.measurable_prod_iff.mpr fun m π => ?_
    exact (measurable_bondChildDeriv G nd.state.eqv a b (r := nd.state.rate) π).comp
      (f := fun z : Tick × (Fin m → ℝ) => (z.1.age, z.2))
      (measurable_age_fst.prodMk measurable_snd)
  exact Measurable.ite (measurableSet_lt measurable_const measurable_age_fst)
    (hI.log.max measurable_const) measurable_const

/-- The vector of designation costs is measurable in the sample. -/
theorem measurable_step_cost : Measurable (step nd).cost := by
  refine measurable_pi_iff.mpr fun j => ?_
  exact ((measurable_const.mul measurable_fst.snd.fst).sub
    ((measurable_step_spent nd j).div_const bW)).sub measurable_const

end Measurability

end Percolation.Influence.BondExponent

/-! ### Stability of the freeze under promotion -/

section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.BondExponent

variable {V E : Type*} [Fintype V] (G : Network V E) (π : Setoid V) (a b : V)
  {u : ℝ} {pre lo rem : List (E × ℝ)}

omit [Fintype V] in
/-- Promotion preserves previously visible edges. -/
private theorem open_le_promoted (hu : 0 ≤ u) (hpre : ∀ p ∈ pre, p.2 ≤ 1) (v : ℝ) :
    wbOpen (pre ++ rem) v ≤ wbOpen (promoted u pre lo rem) v := by
  unfold promoted
  intro e
  refine Bool.le_iff_imp.mpr fun he => ?_
  obtain ⟨p, hp, rfl, hv⟩ := wbOpen_eq_true.mp he
  rcases List.mem_append.mp hp with hp | hp
  · refine wbOpen_eq_true.mpr ⟨(p.1, u + (1 - u) * p.2), ?_, rfl, ?_⟩
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨p, hp, rfl⟩))
    · have h1 : 0 ≤ u * (1 - p.2) := mul_nonneg hu (sub_nonneg.mpr (hpre p hp))
      change v < u + (1 - u) * p.2
      linarith
  · exact wbOpen_eq_true.mpr ⟨p, List.mem_append_right _ hp, rfl, hv⟩

omit [Fintype V] in
/-- Above the displacement, every visible edge was visible at the shifted level. -/
private theorem promoted_open_le (hu : 0 ≤ u) (hpre : ∀ p ∈ pre, 0 ≤ p.2)
    (hlo : ∀ p ∈ lo, p.2 ≤ 1) {v : ℝ} (hv : u < v) :
    wbOpen (promoted u pre lo rem) v ≤ wbOpen (pre ++ rem) (v - u) := by
  unfold promoted
  intro e
  refine Bool.le_iff_imp.mpr fun he => ?_
  obtain ⟨p, hp, rfl, hvp⟩ := wbOpen_eq_true.mp he
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      refine wbOpen_eq_true.mpr ⟨q, List.mem_append_left _ hq, rfl, ?_⟩
      have h2 : 0 ≤ u * q.2 := mul_nonneg hu (hpre q hq)
      change v - u < q.2
      have hvq : v < u + (1 - u) * q.2 := hvp
      linarith
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have h3 : u * q.2 ≤ u := mul_le_of_le_one_right hu (hlo q hq)
      exact (lt_asymm hv (hvp.trans_le h3)).elim
  · exact wbOpen_eq_true.mpr ⟨p, List.mem_append_right _ hp, rfl, by linarith⟩

/-- Every freeze level increases by at most the displacement of the marks. -/
theorem promoted_freeze_bounds (hu : 0 ≤ u) (hpre : ∀ p ∈ pre, p.2 ∈ Set.Ioo (0 : ℝ) 1)
    (hlo : ∀ p ∈ lo, p.2 ∈ Set.Ioo (0 : ℝ) 1) (l : ℝ) (e : E) :
    wbFreezeTime G π a b l (pre ++ rem) e ≤ wbFreezeTime G π a b l (promoted u pre lo rem) e ∧
    wbFreezeTime G π a b l (promoted u pre lo rem) e ≤ wbFreezeTime G π a b l (pre ++ rem) e +
      u := by
  have hpre' : ∀ p ∈ pre, p.2 ≤ 1 := fun p hp => (hpre p hp).2.le
  have hpre0 : ∀ p ∈ pre, 0 ≤ p.2 := fun p hp => (hpre p hp).1.le
  have hlo' : ∀ p ∈ lo, p.2 ≤ 1 := fun p hp => (hlo p hp).2.le
  have hO : ∀ v, wbOpen (pre ++ rem) v ≤ wbOpen (promoted u pre lo rem) v :=
    open_le_promoted hu hpre'
  constructor
  · by_contra! h
    obtain ⟨v, hv1, hv2⟩ := exists_between h
    have hv0 : 0 ≤ v := le_of_lt (lt_of_le_of_lt (wbFreezeTime_nonneg G π a b l _ e) hv1)
    obtain ⟨hvexp, hedge⟩ := (lt_wbFreezeTime_iff G π a b l (pre ++ rem) e hv0).mp hv2
    have hedge' := wbEdge_mono G π a b (hO v) le_rfl hedge
    exact lt_asymm hv1 ((lt_wbFreezeTime_iff G π a b l _ e hv0).mpr ⟨hvexp, hedge'⟩)
  · by_contra! h
    obtain ⟨v, hv1, hv2⟩ := exists_between h
    have hT := wbFreezeTime_nonneg G π a b l (pre ++ rem) e
    have huv : u < v := by linarith
    have hv0 : 0 ≤ v := by linarith
    obtain ⟨hvexp, hedge⟩ := (lt_wbFreezeTime_iff G π a b l _ e hv0).mp hv2
    have hedge' := wbEdge_mono G π a b (promoted_open_le hu hpre0 hlo' huv) le_rfl hedge
    have h1 : v - u < wbFreezeTime G π a b l (pre ++ rem) e :=
      (lt_wbFreezeTime_iff G π a b l (pre ++ rem) e (by linarith)).mpr
        ⟨by linarith, hedge'⟩
    linarith

/-- Pointwise speed comparison for the bond clock. -/
theorem promoted_speed_bounds (j : PortLabel V E) (hu : 0 ≤ u)
    (hpre : ∀ p ∈ pre, p.2 ∈ Set.Ioo (0 : ℝ) 1) (hlo : ∀ p ∈ lo, p.2 ∈ Set.Ioo (0 : ℝ) 1)
    (l : ℝ) :
    speed G a b π j (pre ++ rem) l ≤ speed G a b π j (promoted u pre lo rem) l ∧
    speed G a b π j (promoted u pre lo rem) l ≤ speed G a b π j (pre ++ rem) l +
      u * Real.exp l := by
  obtain ⟨h1, h2⟩ := promoted_freeze_bounds G π a b hu hpre hlo l j.edge
  simp only [speed_apply]
  constructor
  · exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos l).le
  · have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos l).le
    rw [add_mul] at h3
    exact h3

end Percolation.Influence.BondExponent

end
