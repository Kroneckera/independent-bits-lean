/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Clock.Swap
public import Percolation.Tools.Probability.MarkedPoisson.Superpose
public import Percolation.Influence.Clock.Step.Potential
public import Percolation.Influence.HyperedgeClock.Clock.Freshness
public import Percolation.Influence.HyperedgeClock.Arms.InitialNode
public import Percolation.Influence.Clock.Step.Shift
public import Percolation.Influence.Clock.Step.MissMeasure
public import Percolation.Influence.Clock.Step.ScreenAverage

/-!
# Censored miss cost at a fixed offset

Round the component threshold up to an integer number of arrivals. Cauchy–Schwarz for the
two arm posteriors expresses the resulting bound in terms of their mean surprise.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.HyperedgeClock

variable {V E J : Type*} [Fintype E] [DecidableEq E]

private theorem mono_pinned (r : E → ℝ) {A B : List (E × ℝ) → ℝ≥0∞}
    (h : ∀ w, (∀ e, r e = 0 → wordOccupied w e = false) → A w ≤ B w) :
    poissonLIntegral r A ≤ poissonLIntegral r B := by
  refine le_trans (b := poissonLIntegral r (fun w => min (A w) (B w))) ?_
    (poissonLIntegral_mono fun _ => min_le_right _ _)
  refine le_of_eq (poissonLIntegral_congr_ae_pos r fun m π hπ => ae_of_all _ fun x => ?_)
  refine (min_eq_left (h _ ?_)).symm
  intro e he
  rw [wordOccupied_ofFn, occupied, decide_eq_false_iff_not]
  rintro ⟨i, rfl⟩
  exact hπ i he

private theorem prob_congr_bias {r t : E → ℝ} {P : (E → Bool) → Prop} {S : Set E}
    (hP : ∀ x y, (∀ e ∈ S, x e = y e) → (P x ↔ P y)) (hrt : ∀ e ∈ S, r e = t e) :
    bernProb (rateBias r) {ω | P ω} = bernProb (rateBias t) {ω | P ω} := by
  classical
  refine bernExp_congr_bias (s := S) ?_ fun e he => by rw [rateBias_apply, hrt e he, rateBias_apply]
  intro x y h
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, hP x y h, Pi.one_apply]

private theorem split_miss {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (R : Finset E)
    (P Q : (E → Bool) → Prop) (H : List (E × ℝ) → Prop)
    (hP : ∀ x y, (∀ e ∈ R, x e = y e) → (P x ↔ P y))
    (hQ : ∀ x y, (∀ e ∉ R, x e = y e) → (Q x ↔ Q y))
    (ha : ∀ w z, H (w ++ z) → H z) (hp : ∀ w z, w.Perm z → (H w ↔ H z))
    (hm : ∀ (m : ℕ) (π : Fin m → E),
      MeasurableSet {x : Fin m → ℝ | H (List.ofFn fun i => (π i, x i))}) :
    open scoped Classical in
    (markedPoissonExp r fun _ π _ x => if P (occupied π) ∧ Q (occupied π) ∧
      H (List.ofFn fun i => (π i, x i)) then 1 else 0) ≤
    bernProb (rateBias r) {ω | P ω} *
      markedPoissonExp (fun e => if e ∈ R then 0 else r e) fun _ π _ x =>
        if Q (occupied π) ∧ H (List.ofFn fun i => (π i, x i)) then 1 else 0 := by
  classical
  let t (e : E) := if e ∈ R then r e else 0
  let s (e : E) := if e ∈ R then 0 else r e
  have ht (e) : 0 ≤ t e := by unfold t; split <;> [exact hr _; exact le_rfl]
  have hs (e) : 0 ≤ s e := by unfold s; split <;> [exact le_rfl; exact hr _]
  have hrts : (fun e => t e + s e) = r := by funext e; by_cases h : e ∈ R <;> simp [t, s, h]
  let A (w : List (E × ℝ)) := if P (wordOccupied w) ∧ Q (wordOccupied w) ∧ H w then (1 : ℝ) else 0
  let B (w : List (E × ℝ)) := if Q (wordOccupied w) ∧ H w then (1 : ℝ) else 0
  let I (x : E → Bool) := if P x then (1 : ℝ) else 0
  have hA (m) (π : Fin m → E) : Measurable fun x : Fin m → ℝ =>
      A (List.ofFn fun i => (π i, x i)) := by
    simp only [A, wordOccupied_ofFn]
    exact Measurable.ite ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter (hm m π))) measurable_const measurable_const
  have hB (m) (π : Fin m → E) : Measurable fun x : Fin m → ℝ =>
      B (List.ofFn fun i => (π i, x i)) := by
    simp only [B, wordOccupied_ofFn]
    exact Measurable.ite ((MeasurableSet.const _).inter (hm m π)) measurable_const measurable_const
  have hAB := poissonLIntegral_superpose ht hs (F := fun w => ENNReal.ofReal (A w))
    (fun w z h => by simp only [A, wordOccupied_perm h, hp w z h])
    (fun m π => (hA m π).ennreal_ofReal)
  rw [hrts] at hAB
  let C := poissonLIntegral s fun z => ENNReal.ofReal (B z)
  have hC : C = ENNReal.ofReal (markedPoissonExp s fun _ π _ x =>
      B (List.ofFn fun i => (π i, x i))) :=
    poissonLIntegral_eq_ofReal_markedPoissonExp hs (C := 1) (by intro w; unfold B; split <;> simp)
      (by intro w; unfold B; split <;> simp) hB
  have hle : poissonLIntegral r (fun w => ENNReal.ofReal (A w)) ≤
      poissonLIntegral t fun w => C * ENNReal.ofReal (I (wordOccupied w)) := by
    rw [hAB]
    refine mono_pinned t fun w hw => ?_
    unfold C
    rw [mul_comm, ← poissonLIntegral_const_mul s ENNReal.ofReal_ne_top]
    refine mono_pinned s fun z hz => ?_
    have hI := hP (wordOccupied (w ++ z)) (wordOccupied w) fun e he => by
      simp only [wordOccupied_append, hz e (by simp [s, he]), Bool.or_false]
    have hE := hQ (wordOccupied (w ++ z)) (wordOccupied z) fun e he => by
      simp only [wordOccupied_append, hw e (by simp [t, he]), Bool.false_or]
    unfold A
    split
    · rename_i h
      simp [I, B, hI.mp h.1, hE.mp h.2.1, ha w z h.2.2]
    · simp
  have hprob : bernExp (rateBias t) I = bernProb (rateBias r) {ω | P ω} := by
    unfold I
    rw [bernExp_ite_one]
    exact prob_congr_bias (S := R) hP fun e he => ite_eq_left he
  rw [poissonLIntegral_const_mul t (show C ≠ ⊤ by rw [hC]; finiteness),
    poissonLIntegral_occupied_eq_bernExp ht (Ψ := I) (by intro x; unfold I; split <;> simp),
    hprob, mul_comm, hC, ← ENNReal.ofReal_mul (bernProb_nonneg (isBias_rateBias hr) _),
    poissonLIntegral_eq_ofReal_markedPoissonExp hr (C := 1)
      (by intro w; unfold A; split <;> simp) (by intro w; unfold A; split <;> simp) hA] at hle
  simp only [A, B, wordOccupied_ofFn] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (bernProb_nonneg (isBias_rateBias hr) _)
    (markedPoissonExp_nonneg hs fun _ _ _ _ => by split <;> simp))).mp hle

variable [Finite V] (G : Network V E) (a b : V) (s : ClockState V E)

open scoped Classical in
/-- The full word may contain interior atoms. Their contribution to a miss is bounded
by the ordinary interior probability times the exterior scan estimate. -/
theorem armMissMass_le (hs : ∀ e, 0 ≤ s.rate e) (γ : ArmState J V E) (tgt : V)
    (htgt : tgt = a ∨ tgt = b) (hc : γ.closed ⊆ γ.revealed) (ho : γ.mustOpen ⊆ γ.revealed)
    {u d : ℝ} {k : ℕ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 4) (hk : 1 ≤ k) (hd : d ≤ k) :
    let p := γ.successProb G s tgt
    (markedPoissonExp s.rate fun _ π _ x => if γ.Interior (occupied π) ∧
      γ.Success G s.eqv tgt (occupied π) ∧ ¬compPasses G s.eqv a b π x u d γ.seed then 1 else 0) ≤
      γ.interiorProb s * p * (u * Real.sqrt k * Real.sqrt (2 * -Real.log p) +
        (1 / 2 + u) * (u * Real.sqrt k) ^ 2) := by
  intro p
  let H (w : List (E × ℝ)) := ¬visiblePass G s.eqv a b (wordAbove (fun _ => u) w) d γ.seed
  have hI (x y : E → Bool) (h : ∀ e ∈ γ.revealed, x e = y e) : γ.Interior x ↔ γ.Interior y :=
    and_congr (forall_congr' fun e => forall_congr' fun he => by rw [h e (ho he)])
      (forall_congr' fun e => forall_congr' fun he => by rw [h e (hc he)])
  have hE (x y : E → Bool) (h : ∀ e ∉ γ.revealed, x e = y e) :
      γ.Success G s.eqv tgt x ↔ γ.Success G s.eqv tgt y := by
    have he : (fun e => if e ∈ γ.revealed then false else x e) =
        fun e => if e ∈ γ.revealed then false else y e := by
      funext e; split <;> [rfl; exact h _ (by assumption)]
    rw [γ.success_iff, γ.success_iff, he]
  have ha (w z : List (E × ℝ)) : H (w ++ z) → H z := mt (visiblePass_mono G s.eqv a b
    ((List.sublist_append_right w z).filter (fun p : E × ℝ => decide (u < p.2))))
  have hm (m) (π : Fin m → E) : MeasurableSet {x : Fin m → ℝ |
      H (List.ofFn fun i => (π i, x i))} := by
    simp only [H, visiblePass_ofFn]
    exact (measurableSet_compPasses G a b s.eqv π measurable_id measurable_const
      measurable_const γ.seed).compl
  have h := split_miss hs γ.revealed γ.Interior (γ.Success G s.eqv tgt) H hI hE ha
    (fun w z h => not_congr (visiblePass_perm G s.eqv a b (wordAbove_perm _ h) _ _)) hm
  simp only [H, visiblePass_ofFn] at h
  let r (e : E) := if e ∈ γ.revealed then 0 else s.rate e
  have hr (e) : 0 ≤ r e := by unfold r; split <;> [exact le_rfl; exact hs _]
  have he : bernProb (rateBias r) {ω | γ.Success G s.eqv tgt ω} = p :=
    prob_congr_bias (S := (γ.revealed : Set E)ᶜ) hE fun _ he => ite_eq_right he
  have hext := scan_ext_miss G s.eqv a b γ tgt htgt hr hu hu' hk hd
  dsimp only at hext
  rw [he] at hext
  rw [mul_assoc (γ.interiorProb s)]
  exact h.trans (mul_le_mul_of_nonneg_left hext (bernProb_nonneg (isBias_rateBias hs) _))

end Percolation.Influence.HyperedgeClock

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock

namespace ProbabilityTheory

/-- Domination by finitely many bounded measurable tests, needed only on placements
supported by the rates. Only the upper tests require measurability. -/
theorem markedPoissonExp_le_sum_of_pinned {E ι : Type*} [Fintype E] [DecidableEq E]
    {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (I : Finset ι)
    {f : ∀ m : ℕ, (Fin m → E) → (Fin m → ℝ) → ℝ}
    (g : ι → ∀ m : ℕ, (Fin m → E) → (Fin m → ℝ) → ℝ) {C : ι → ℝ}
    (hf : ∀ m π x, 0 ≤ f m π x) (hg : ∀ i ∈ I, ∀ m π x, g i m π x ∈ Set.Icc 0 (C i))
    (hm : ∀ i ∈ I, ∀ m (π : Fin m → E), Measurable (g i m π))
    (hle : ∀ m (π : Fin m → E), (∀ e, r e = 0 → occupied π e = false) →
      ∀ x, f m π x ≤ ∑ i ∈ I, g i m π x) :
    (markedPoissonExp r fun m π _ x => f m π x) ≤
      ∑ i ∈ I, markedPoissonExp r fun m π _ x => g i m π x := by
  let G (m) (π : Fin m → E) (x) := ∑ i ∈ I, g i m π x
  have hC (i) (hi : i ∈ I) : 0 ≤ C i :=
    (hg i hi 0 Fin.elim0 0).1.trans (hg i hi 0 Fin.elim0 0).2
  have hb (i) (hi : i ∈ I) (m π x) : |g i m π x| ≤ ∑ j ∈ I, C j := by
    rw [abs_of_nonneg (hg i hi m π x).1]
    exact (hg i hi m π x).2.trans (single_le_sum hC hi)
  have hG (m π x) : |G m π x| ≤ ∑ i ∈ I, C i := by
    rw [abs_of_nonneg (sum_nonneg fun i hi => (hg i hi m π x).1)]
    exact sum_le_sum fun i hi => (hg i hi m π x).2
  have hs := markedPoissonExp_sum_s hr I hb hm
  simp_rw [markedPoissonExp_swap_su] at hs
  rw [← hs, ← markedPoissonExp_swap_su r f, ← markedPoissonExp_swap_su r G]
  have hterm (m) : poissonTerm r (fun n π x _ => f n π x) m ≤
      poissonTerm r (fun n π x _ => G n π x) m := by
    rw [poissonTerm_eq_s_integral, poissonTerm_eq_s_integral]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun π _ => ?_) (by positivity)
    by_cases h : ∀ i, r (π i) ≠ 0
    · have hπ (e) (he : r e = 0) : occupied π e = false := by
        rw [occupied, decide_eq_false_iff_not]
        rintro ⟨i, rfl⟩; exact h i he
      have hgi : Integrable (G m π) (unitCubeMeas m) :=
        (integrable_const (∑ i ∈ I, C i)).mono'
          (Finset.measurable_sum I fun i hi => hm i hi m π).aestronglyMeasurable
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hG m π x)
      exact mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ (hf m π))
        hgi (ae_of_all _ (hle m π hπ))) (prod_nonneg fun i _ => hr _)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [prod_eq_zero (mem_univ i) hi, zero_mul, zero_mul]
  have hnn (m) : 0 ≤ poissonTerm r (fun n π x _ => f n π x) m := by
    rw [poissonTerm_eq_s_integral]
    exact mul_nonneg (by positivity) (sum_nonneg fun π _ => mul_nonneg
      (prod_nonneg fun _ _ => hr _) (integral_nonneg (hf m π)))
  have hgs := summable_poissonTerm_s r hr hG
  exact (Summable.of_nonneg_of_le hnn hterm hgs).tsum_le_tsum hterm hgs

end ProbabilityTheory

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [LinearOrder V] [Fintype E] [DecidableEq E] {G : Network V E}
  {a b : V} {n : ℝ} {m : ℕ}

private theorem measurable_labelProb_nextState (s : ClockState V E) (j : PortLabel V E)
    (L : ℝ) (π : Fin m → E) : Measurable fun x =>
      (hyperedgeModel G a b n).labelProb G (nextState G a b s n L true π x) j := by
  let F (ω : E → Bool) (ρ : E → ℝ) := bernProb ρ
    {y | (hyperedgeModel G a b n).event j (s.eqv ⊔ G.conn ω ⊔ G.conn y)}
  have h : Measurable fun p : (E → ℝ) × (E → Bool) => F p.2 p.1 :=
    measurable_from_prod_countable_left fun ω =>
      (continuous_bernProb {y | (hyperedgeModel G a b n).event j
        (s.eqv ⊔ G.conn ω ⊔ G.conn y)}).measurable
  have hL : Measurable fun x : Fin m → ℝ => (L, x) := measurable_const.prodMk measurable_id
  have hX := (measurable_stepExposure_opened G a b s.eqv n true π).comp hL
  have hr : Measurable fun x => rateBias (nextState G a b s n L true π x).rate := by
    refine Measurable.of_eval fun e => ?_
    simp only [rateBias_apply, nextState_rate]
    have hc := (measurable_retFrac G a b s.eqv n true π e).comp hL
    exact measurable_const.sub (hc.mul (measurable_const (a := s.rate e))).neg.exp
  have hF := h.comp (hr.prodMk hX)
  exact hF

private theorem labelProb_mem (s : ClockState V E) (hs : ∀ e, 0 ≤ s.rate e)
    (j : PortLabel V E) (L : ℝ) (π : Fin m → E) (x : Fin m → ℝ) :
    (hyperedgeModel G a b n).labelProb G (nextState G a b s n L true π x) j ∈ Set.Icc 0 1 := by
  have hp := isBias_rateBias (r := (nextState G a b s n L true π x).rate) fun e =>
    mul_nonneg (retFrac_nonneg G a b s.eqv n L true π x e) (hs e)
  exact ⟨bernProb_nonneg hp _, bernProb_le_one hp _⟩

open scoped Classical in
private theorem miss_fresh (s : ClockState V E) (hs : ∀ e, 0 ≤ s.rate e)
    (j : PortLabel V E) (v : V) {L : ℝ} (hL : 0 ≤ L) (d : ℝ) :
    (markedPoissonExp s.rate fun _ π _ x =>
      (if compPasses G s.eqv a b π x (Real.exp (-L)) d v then 0 else 1) *
        (hyperedgeModel G a b n).labelProb G (nextState G a b s n L true π x) j) =
    markedPoissonExp s.rate fun _ π _ x =>
      (if compPasses G s.eqv a b π x (Real.exp (-L)) d v then 0 else 1) *
        (if (hyperedgeModel G a b n).labelEvent G s j (occupied π) then 1 else 0) := by
  let g (w : List (E × ℝ)) := if visiblePass G s.eqv a b
    (wordAbove (fun _ => Real.exp (-L)) w) d v then (0 : ℝ) else 1
  let P := (hyperedgeModel G a b n).labelEvent G s j
  have h := markedPoissonExp_hcRetFrac_fresh_or G a b s.eqv hs n hL true (g := g) zero_le_one
    (fun _ => by unfold g; split <;> simp) (fun _ => by unfold g; split <;> simp)
    (fun w z h => by simp only [g, visiblePass_perm G s.eqv a b (wordAbove_perm _ h)])
    (fun w z h => by unfold g; rw [wordAbove_append_le _ w z h])
    (fun m π => by
      simp only [g, visiblePass_ofFn]
      exact Measurable.ite (measurableSet_compPasses G a b s.eqv π measurable_id
        measurable_const measurable_const v) measurable_const measurable_const)
    (Ψ := fun ω => if P ω then 1 else 0) (fun _ => by split <;> simp)
  simp only [g, visiblePass_ofFn, P, bernExp_ite_one] at h
  simp only [ClockModel.labelProb, nextState, ClockModel.labelEvent_child]
  exact h

variable [Fintype V] (nd : ClockNode (hyperedgeModel G a b n) G a b)

open scoped Classical in
private theorem label_miss_le (arm : Bool) (j : PortLabel V E) {L d : ℝ} {k : ℕ}
    (hL : 0 ≤ L) (hu : Real.exp (-L) ≤ 1 / 4) (hk : 1 ≤ k) (hd : d ≤ k) :
    (markedPoissonExp nd.state.rate fun _ π _ x => nd.density j *
      ((if compPasses G nd.state.eqv a b π x (Real.exp (-L)) d (PortLabel.port arm j)
        then 0 else 1) * (hyperedgeModel G a b n).labelProb G
          (nextState G a b nd.state n L true π x) j)) ≤
      ∑ γ : ArmState (PortLabel V E) V E with γ.label = j,
        nd.armWeight arm γ * (Real.exp (-L) * Real.sqrt k * Real.sqrt
          (2 * -Real.log (γ.successProb G nd.state (if arm then b else a))) +
          (1 / 2 + Real.exp (-L)) * (Real.exp (-L) * Real.sqrt k) ^ 2) := by
  let t := if arm then b else a
  let U (γ : ArmState (PortLabel V E) V E) (m : ℕ) (π : Fin m → E) (x : Fin m → ℝ) :=
    nd.armDensity arm γ * (if γ.Interior (occupied π) ∧ γ.Success G nd.state.eqv t (occupied π) ∧
      ¬compPasses G nd.state.eqv a b π x (Real.exp (-L)) d γ.seed then 1 else 0)
  rw [markedPoissonExp_const_mul, miss_fresh nd.state nd.rate_nonneg j _ hL,
    ← markedPoissonExp_const_mul]
  apply le_trans (markedPoissonExp_le_sum_of_pinned nd.rate_nonneg
    (univ.filter fun γ => γ.label = j) U (C := nd.armDensity arm) ?_ ?_ ?_ ?_)
  · refine sum_le_sum fun γ _ => ?_
    unfold U
    rw [markedPoissonExp_const_mul, ClockNode.armWeight]
    rcases (nd.armDensity_nonneg arm γ).eq_or_lt with hz | hp
    · rw [← hz, zero_mul, zero_mul, zero_mul]
    have hc := nd.compatible arm γ hp
    rw [mul_assoc (nd.armDensity arm γ)]
    exact mul_le_mul_of_nonneg_left (armMissMass_le G a b nd.state nd.rate_nonneg γ t
      (by cases arm <;> simp [t]) hc.closed hc.positive (Real.exp_pos _).le hu hk hd) hp.le
  · intro m π x
    exact mul_nonneg (nd.density_nonneg j) (by split_ifs <;> simp)
  · intro γ _ m π x
    have h := nd.armDensity_nonneg arm γ
    unfold U
    split <;> simp [h]
  · intro γ _ m π
    have h : MeasurableSet {x : Fin m → ℝ | compPasses G nd.state.eqv a b π x
        (Real.exp (-L)) d γ.seed} := measurableSet_compPasses G a b nd.state.eqv π
      measurable_id measurable_const measurable_const γ.seed
    exact measurable_const.mul (Measurable.ite ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter h.compl)) measurable_const measurable_const)
  · intro m π hπ x
    rw [mul_left_comm, mul_ite, mul_one, mul_zero, nd.armWeight_coupling arm j _ hπ, mul_sum]
    refine sum_le_sum fun γ hγ => ?_
    rcases (nd.armDensity_nonneg arm γ).eq_or_lt with hz | hp
    · simp [U, ← hz]
    have he : γ.seed = PortLabel.port arm j :=
      (nd.compatible arm γ hp).seed.trans (congrArg (PortLabel.port arm) (mem_filter.mp hγ).2)
    by_cases hf : compPasses G nd.state.eqv a b π x (Real.exp (-L)) d (PortLabel.port arm j)
    · simp [U, he, hf]
    · simp [U, he, hf, t, mul_ite]

open scoped Classical in
private theorem label_cost_le_ports (b₀ : ℝ) {L : ℝ} (hL : 0 ≤ L) (π : Fin m → E)
    (x : Fin m → ℝ) (j : PortLabel V E) :
    let p := (hyperedgeModel G a b n).labelProb G (nextState G a b nd.state n L true π x) j
    let d := stepThresh n L true
    let u := Real.exp (-L)
    nd.density j * clockSurv G a b nd.state.eqv j π x b₀ L * p *
        (if isQualified G nd.state.eqv a b π x u d j.edge then 0 else L) ≤
      ∑ arm : Bool, L * (nd.density j *
        ((if compPasses G nd.state.eqv a b π x u d (PortLabel.port arm j) then 0 else 1) * p)) := by
  intro p d u
  have hp : 0 ≤ p := (labelProb_mem nd.state nd.rate_nonneg j L π x).1
  have hj := nd.density_nonneg j
  have hnn (arm : Bool) : 0 ≤ L * (nd.density j *
      ((if compPasses G nd.state.eqv a b π x u d (PortLabel.port arm j) then 0 else 1) * p)) := by
    split <;> positivity
  split
  · rw [mul_zero]; exact sum_nonneg fun arm _ => hnn arm
  · rename_i hn
    by_cases hz : p = 0
    · rw [hz, mul_zero, zero_mul]; exact sum_nonneg fun arm _ => hz ▸ hnn arm
    have hex : ∃ ω, (hyperedgeModel G a b n).labelEvent G
        (nextState G a b nd.state n L true π x) j ω := by
      by_contra h
      apply hz
      unfold p ClockModel.labelProb
      have hA : {ω | (hyperedgeModel G a b n).labelEvent G
          (nextState G a b nd.state n L true π x) j ω} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω => h ⟨ω, hω⟩
      rw [hA, bernProb_empty]
    obtain ⟨ω, hω⟩ := hex
    have hle : discPart G nd.state.eqv π x u ≤ (nextState G a b nd.state n L true π x).eqv := by
      refine sup_le_sup_left (G.conn_mono fun e he => ?_) _
      obtain ⟨i, hi, hu⟩ := (discOpen_eq_true _ _ _ _).mp he
      exact (stepExposure_opened G a b nd.state.eqv n L true π x e).mpr
        ⟨i, hi, (retFrac_le_exp_neg G a b nd.state.eqv n hL true π x e).trans_lt hu⟩
    have hsep := not_rel_of_hyperedgeModel_event G a b _ hω (hle.trans le_sup_left)
    have hmiss : ∃ arm : Bool, ¬compPasses G nd.state.eqv a b π x u d (PortLabel.port arm j) := by
      by_contra! h
      exact hn ⟨_, hω.2.1.1, _, hω.2.2.1, hsep, h false, h true⟩
    obtain ⟨arm, hm⟩ := hmiss
    refine le_trans ?_ (single_le_sum (fun i _ => hnn i) (mem_univ arm))
    rw [ite_eq_right hm, one_mul, mul_comm L]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hj (clockSurv_bounds G a b nd.state.eqv j π x b₀ L).2) hp) hL

open scoped Classical in
/-- At any fixed nonnegative censoring age the extra cost is bounded by the sum of the
one-sided scan estimates, weighted by their actual posterior masses. -/
theorem censAtom_le_arm_sum (b₀ : ℝ) {L : ℝ} {k : ℕ} (hL : 0 ≤ L)
    (hu : Real.exp (-L) ≤ 1 / 4) (hk : 1 ≤ k) (hd : stepThresh n L true ≤ k) :
    (markedPoissonExp nd.state.rate fun _ π _ x => ∑ j,
      nd.density j * clockSurv G a b nd.state.eqv j π x b₀ L *
        (hyperedgeModel G a b n).labelProb G (nextState G a b nd.state n L true π x) j *
        (if isQualified G nd.state.eqv a b π x (Real.exp (-L)) (stepThresh n L true) j.edge
          then 0 else L)) ≤
      L * ∑ arm : Bool, ∑ γ : ArmState (PortLabel V E) V E, nd.armWeight arm γ *
        (Real.exp (-L) * Real.sqrt k * Real.sqrt
          (2 * -Real.log (γ.successProb G nd.state (if arm then b else a))) +
            (1 / 2 + Real.exp (-L)) * (Real.exp (-L) * Real.sqrt k) ^ 2) := by
  let g (i : Bool × PortLabel V E) (m : ℕ) (π : Fin m → E) (x : Fin m → ℝ) :=
    L * (nd.density i.2 * ((if compPasses G nd.state.eqv a b π x (Real.exp (-L))
      (stepThresh n L true) (PortLabel.port i.1 i.2) then 0 else 1) *
      (hyperedgeModel G a b n).labelProb G (nextState G a b nd.state n L true π x) i.2))
  apply le_trans (markedPoissonExp_le_sum_of_pinned nd.rate_nonneg univ g
    (C := fun i => L * nd.density i.2) ?_ ?_ ?_ ?_)
  · rw [Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun arm _ => ?_
    rw [← sum_fiberwise univ ArmState.label, mul_sum]
    refine sum_le_sum fun j _ => ?_
    dsimp only [g]
    rw [markedPoissonExp_const_mul]
    exact mul_le_mul_of_nonneg_left (label_miss_le nd arm j hL hu hk hd) hL
  · intro m π x
    exact sum_nonneg fun j _ => mul_nonneg (mul_nonneg
      (mul_nonneg (nd.density_nonneg j) (clockSurv_bounds G a b nd.state.eqv j π x b₀ L).1)
      (labelProb_mem nd.state nd.rate_nonneg j L π x).1) (by split <;> [exact le_rfl; exact hL])
  · intro i _ m π x
    have hj := nd.density_nonneg i.2
    have hp := labelProb_mem (G := G) (a := a) (b := b) (n := n) nd.state nd.rate_nonneg i.2 L π x
    unfold g
    split
    · simp [mul_nonneg hL hj]
    · rw [one_mul]
      exact ⟨mul_nonneg hL (mul_nonneg hj hp.1),
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hj hp.2) hL⟩
  · intro i _ m π
    exact measurable_const.mul (measurable_const.mul ((Measurable.ite
      (measurableSet_compPasses G a b nd.state.eqv π measurable_id measurable_const
        measurable_const (PortLabel.port i.1 i.2)) measurable_const measurable_const).mul
          (measurable_labelProb_nextState nd.state i.2 L π)))
  · intro m π _ x
    rw [Fintype.sum_prod_type, sum_comm]
    exact sum_le_sum fun j _ => label_cost_le_ports nd b₀ hL π x j

end Percolation.Influence.HyperedgeClock

open BernoulliCube Finset ProbabilityTheory Percolation.Influence.Clock
open Real (exp log sqrt)

namespace Percolation.Influence.HyperedgeClock

private theorem rounded_prefix_bounds {L d : ℝ} (hd : 0 < d) (ht : exp (-L) ≤ d)
    (hu : exp (-L) ≤ 1 / 4) :
    let k := ⌈d ^ 2 * exp (2 * L)⌉₊
    1 ≤ k ∧ exp (-L) * sqrt k ≤ 2 * d ∧
      (1 / 2 + exp (-L)) * (exp (-L) * sqrt k) ^ 2 ≤ 2 * d ^ 2 := by
  intro k
  have hs : 0 < d ^ 2 * exp (2 * L) := by positivity
  have he : exp (-L) ^ 2 * exp (2 * L) = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, show -L + -L + 2 * L = 0 by ring, Real.exp_zero]
  have hc : (exp (-L) * sqrt k) ^ 2 ≤ 2 * d ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      _ ≤ exp (-L) ^ 2 * (d ^ 2 * exp (2 * L) + 1) :=
        mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hs.le).le (sq_nonneg _)
      _ = d ^ 2 + exp (-L) ^ 2 := by rw [mul_add, mul_left_comm, he, mul_one, mul_one]
      _ ≤ _ := by rw [two_mul]; gcongr
  refine ⟨Nat.ceil_pos.mpr hs, ?_, ?_⟩
  · exact le_of_sq_le_sq (hc.trans (by rw [mul_pow]; gcongr; norm_num)) (by positivity)
  · exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith only [hu])).trans hc

private theorem arm_average {ι : Type*} [Fintype ι] (w h : Bool → ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hh : ∀ i j, 0 ≤ h i j) (hs : ∀ i, ∑ j, w i j = 1)
    {c c' d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ 2 * d) (hc' : c' ≤ 2 * d ^ 2) :
    (∑ i, ∑ j, w i j * (c * sqrt (2 * h i j) + c')) ≤
      4 * d * sqrt (2 * ((∑ i, ∑ j, w i j * h i j) / 2)) + 4 * d ^ 2 := by
  let H := (∑ i, ∑ j, w i j * h i j) / 2
  have hcs : (∑ i, ∑ j, w i j * sqrt (2 * h i j)) ≤ 2 * sqrt (2 * H) := by
    have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (Bool × ι))
      (r := fun p => w p.1 p.2 * sqrt (2 * h p.1 p.2))
      (f := fun p => w p.1 p.2) (g := fun p => 2 * (w p.1 p.2 * h p.1 p.2))
      (fun p _ => hw _ _) (fun p _ => mul_nonneg zero_le_two (mul_nonneg (hw _ _) (hh _ _)))
      (fun p _ => by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two (hh _ _))]
        exact le_of_eq (by ring))
    simp only [Fintype.sum_prod_type, hs, ← mul_sum] at h
    have he : (∑ _i : Bool, (1 : ℝ)) = 2 := by simp
    rw [he] at h
    refine le_trans (b := sqrt (2 ^ 2 * (2 * H))) (Real.le_sqrt_of_sq_le (h.trans_eq ?_)) ?_
    · unfold H; ring
    · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq zero_le_two]
  have he (i : Bool) : (∑ j, w i j * (c * sqrt (2 * h i j) + c')) =
      c * (∑ j, w i j * sqrt (2 * h i j)) + c' := by
    simp only [mul_add, mul_left_comm (w i _) c, sum_add_distrib, ← mul_sum, ← sum_mul, hs, one_mul]
  simp only [he, sum_add_distrib, ← mul_sum]
  have htwo : (∑ _i : Bool, c') = 2 * c' := by simp
  rw [htwo]
  refine (add_le_add ((mul_le_mul_of_nonneg_left hcs hc).trans
    (mul_le_mul_of_nonneg_right hcd (by positivity)))
      (mul_le_mul_of_nonneg_left hc' zero_le_two)).trans_eq ?_
  unfold H; ring

variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
  {G : Network V E} {a b : V} {n : ℝ} (nd : ClockNode (hyperedgeModel G a b n) G a b)

open scoped Classical in
/-- At each offset in the clock window the expected extra age of a censored miss is at
most `(stepCutoff n + 32)` times the two-arm probability bound. No lower bound on the total
rate or on any individual arm probability is needed. -/
theorem censAtom_le (hn : 10 ^ 5 ≤ n) {b₀ : ℝ} (hb : b₀ ∈ Set.Ioo (12 : ℝ) 32) :
    let L := b₀ + stepCutoff n
    (markedPoissonExp nd.state.rate fun _ π _ x => ∑ j,
      nd.density j * clockSurv G a b nd.state.eqv j π x b₀ L *
        (hyperedgeModel G a b n).labelProb G (nextState G a b nd.state n L true π x) j *
        (if isQualified G nd.state.eqv a b π x (Real.exp (-L)) (stepThresh n L true) j.edge
          then 0 else L)) ≤
      (stepCutoff n + 32) * (4 * n ^ (-4 : ℤ) * Real.sqrt (2 * nd.hbar) + 4 * n ^ (-8 : ℤ)) := by
  intro L
  have hn1 : 1 ≤ n := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)).trans hn
  clear hn
  have hn0 := zero_lt_one.trans_le hn1
  have hl := Real.log_nonneg hn1
  have hL : 12 ≤ L := hb.1.le.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hl))
  have hL0 : 0 ≤ L := (by norm_num : (0 : ℝ) ≤ 12).trans hL
  have hu : exp (-L) ≤ 1 / 4 := by
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr
      (by linarith only [Real.add_one_le_exp L, hL])
  have ht : exp (-L) ≤ n ^ (-4 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, Real.exp_neg]
    apply (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
    have he : n ^ 4 = exp (4 * log n) := by
      simpa only [Nat.cast_ofNat, Real.exp_log hn0] using (Real.exp_natCast_mul 4 (log n)).symm
    rw [he, Real.exp_le_exp]
    unfold L stepCutoff
    linarith only [hl, hb.1]
  let k := ⌈stepThresh n L true⌉₊
  have hd : 0 < n ^ (-4 : ℤ) := by positivity
  obtain ⟨hk, hc, hc'⟩ := rounded_prefix_bounds hd ht hu
  refine (censAtom_le_arm_sum nd b₀ (k := k) hL0 hu hk (Nat.le_ceil _)).trans ?_
  let h (i : Bool) (γ : ArmState (PortLabel V E) V E) :=
    -log (γ.successProb G nd.state (if i then b else a))
  have hh (i γ) : 0 ≤ h i γ := neg_nonneg.mpr (Real.log_nonpos
    (bernProb_nonneg (isBias_rateBias nd.rate_nonneg) _)
    (bernProb_le_one (isBias_rateBias nd.rate_nonneg) _))
  have H := arm_average nd.armWeight h nd.armWeight_nonneg hh nd.armWeight_sum
    (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) hc hc'
  have he : (n ^ (-4 : ℤ)) ^ 2 = n ^ (-8 : ℤ) := by
    rw [sq, ← zpow_add₀ hn0.ne']; norm_num
  rw [← he]
  refine (mul_le_mul_of_nonneg_left H hL0).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold L
  rw [add_comm b₀]
  exact add_le_add le_rfl hb.2.le

end Percolation.Influence.HyperedgeClock

/-! ### The promoted exterior search passes the first-port test -/

section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
  {G : Network V E} {a b : V} {n : ℝ} (nd : ClockNode (hyperedgeModel G a b n) G a b)

omit [Fintype V] [LinearOrder V] [Fintype E] in
/-- Enlarging the network increases the visible component test. -/
theorem visiblePass_inclusion {G₁ G₂ : Network V E} (hle : ∀ e, G₁.members e ⊆ G₂.members e)
    {π : Setoid V} {w : List (E × ℝ)} {d : ℝ} {v : V} :
    visiblePass G₁ π a b w d v → visiblePass G₂ π a b w d v := by
  have hconn : G₁.conn (wordOccupied w) ≤ G₂.conn (wordOccupied w) :=
    Setoid.eqvGen_mono fun _ _ ⟨e, he, hx, hy⟩ => ⟨e, he, hle e hx, hle e hy⟩
  have hP : π ⊔ G₁.conn (wordOccupied w) ≤ π ⊔ G₂.conn (wordOccupied w) :=
    sup_le_sup_left hconn π
  rintro ((ha | hb) | hm)
  · exact .inl (.inl (hP ha))
  · exact .inl (.inr (hP hb))
  · refine .inr (hm.trans (Nat.cast_le.mpr (List.countP_mono_left ?_)))
    intro p _ hp
    simp only [decide_eq_true_eq] at hp ⊢
    obtain ⟨x, hx, hx'⟩ := hp
    exact ⟨x, hle p.1 hx, hP hx'⟩

/-- A successful completion already reaches a terminal or the atom threshold on the
promoted prefix. -/
theorem portTest_promoted {z : Bool} {γ : ArmState (PortLabel V E) V E}
    (hγ : 0 < nd.armDensity z γ) {l ξ : ℝ} (hu : ξ * Real.exp (-l) < 1)
    (W N : ℕ → ℝ) (hW : ∀ i, 0 ≤ W i) (hN : ∀ i, N i ∈ Set.Ioo (0 : ℝ) 1)
    (lo rem : List (E × ℝ)) :
    let q := (γ.search G nd.state true).run (threshIdx hThresh l) W N
    (∀ r ∈ rem, 0 < q.2.1 r.1) →
    γ.Success G nd.state.eqv (if z then b else a) (wordOccupied (q.1 ++ rem)) →
    portTest G a b nd.state.eqv z γ.label l ξ (promoted (ξ * Real.exp (-l)) q.1 lo rem) := by
  intro q hrem hsucc
  have hseed : γ.seed = PortLabel.port z γ.label := (nd.compatible z γ hγ).seed
  have htgt : (if z then b else a) = a ∨ (if z then b else a) = b := by
    split_ifs <;> simp
  have hd : hThresh ^ 2 * Real.exp (2 * l) ≤ (threshIdx hThresh l : ℝ) := Nat.le_ceil _
  have hc := (γ.success_iff_exterior G nd.state.eqv _ _).mp hsucc
  have hv := scanPrefix_visiblePass (γ.exterior G) nd.state.eqv a b γ.seed (if z then b else a)
    htgt (frontier (γ.exterior G) true) (fun _ _ _ h => (frontier_some h).1)
    (fun _ _ h _ e he hx hy => frontier_none h e he hx (Or.inr hy))
    (fun _ _ _ h => (frontier_some h).2.1) nd.rate_nonneg hu hd W N hW hN
  have hle : ∀ e, (γ.exterior G).members e ⊆ G.members e := fun e x hx =>
    ((γ.mem_exterior_members G).mp hx).2
  dsimp only [portTest]
  rw [← hseed]
  refine visiblePass_inclusion hle ?_
  have h := hv rem hrem hc (lo.map (fun p => (p.1, ξ * Real.exp (-l) * p.2)) ++ rem)
  unfold promoted
  rw [List.append_assoc]
  exact h

end Percolation.Influence.HyperedgeClock

end
