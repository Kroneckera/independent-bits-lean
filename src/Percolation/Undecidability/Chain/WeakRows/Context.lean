/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.CountRuleBounds

/-!
# Reference masses and the neutral regime

See `GUIDE.md` §10. Every nonsingleton weak terminal uses a stage incidence. Stage
independence identifies the mass of a specified record. The calibration and comparison
bounds then control the scales appearing after division by the reference masses.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

/-- Every weak probe belongs to the weak incidence set. -/
lemma weakProbe_mem_weakProbeSet (i : Fin 4) : weakProbe i ∈ weakProbeSet :=
  mem_image_of_mem weakProbe (mem_univ i)

/-- Support of a stage outcome restricted to weak probes. -/
def stageWeakSupp : StageOutcome (Fin 6) → Finset (Fin 6)
  | .intact hits => hits ∩ weakProbeSet
  | .broken L R none => (L ∪ R) ∩ weakProbeSet
  | .broken L R (some e) => (L ∪ R ∪ e.toFinset) ∩ weakProbeSet

/-- The size of the weak support counts weak incidences. -/
lemma card_stageWeakSupp (o : StageOutcome (Fin 6)) :
    (stageWeakSupp o).card = o.incidenceCount weakProbeSet := by
  cases o with
  | intact hits => rfl
  | broken L R fp => cases fp <;> rfl

/-- A nonsingleton probe has at least one recorded incidence, possibly in a free pair. -/
theorem exists_incidence_of_not_singleton {m : ℕ} {r : Fin m → StageOutcome (Fin 6)}
    {p : Fin 6} {x : Bool ⊕ Fin 6} (hne : x ≠ .inr p)
    (hrel : StageOutcome.projectChain r (.inr p) x) :
    ∃ z : Fin m, StageOutcome.incidenceCount {p} (r z) = 1 := by
  by_contra hno
  push Not at hno
  have hle : (⨆ z : Fin m, StageOutcome.stagePart z (r z)) ≤ Setoid.block ({.inr p}ᶜ) := by
    refine iSup_le fun z => ?_
    have hz0 : StageOutcome.incidenceCount {p} (r z) = 0 := by
      have hle1 : StageOutcome.incidenceCount {p} (r z) ≤ 1 := by
        cases r z with
        | intact H =>
          exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_singleton p)
        | broken L R fp =>
          cases fp with
          | none =>
            exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_singleton p)
          | some e =>
            exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_singleton p)
      have hne1 := hno z
      omega
    cases hrz : r z with
    | intact H =>
      have hpH : p ∉ H := by
        intro hp
        rw [hrz, StageOutcome.incidenceCount] at hz0
        have : p ∈ H ∩ {p} := Finset.mem_inter.2 ⟨hp, Finset.mem_singleton_self p⟩
        exact absurd (Finset.card_pos.2 ⟨p, this⟩) (by omega)
      refine Setoid.block_mono fun u hu => ?_
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      rcases Set.mem_insert_iff.1 hu with rfl | hu
      · simp
      · rcases Set.mem_insert_iff.1 hu with rfl | hu
        · simp
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
          intro heq; exact hpH (Sum.inr.inj heq ▸ hq)
    | broken L R fp =>
      have hpL : p ∉ L := by
        intro hp
        rw [hrz] at hz0
        cases fp with
        | none =>
          rw [StageOutcome.incidenceCount] at hz0
          have : p ∈ (L ∪ R) ∩ {p} :=
            Finset.mem_inter.2 ⟨Finset.mem_union_left _ hp, Finset.mem_singleton_self p⟩
          exact absurd (Finset.card_pos.2 ⟨p, this⟩) (by omega)
        | some e =>
          rw [StageOutcome.incidenceCount] at hz0
          have : p ∈ (L ∪ R ∪ e.toFinset) ∩ {p} :=
            Finset.mem_inter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hp),
              Finset.mem_singleton_self p⟩
          exact absurd (Finset.card_pos.2 ⟨p, this⟩) (by omega)
      have hpR : p ∉ R := by
        intro hp
        rw [hrz] at hz0
        cases fp with
        | none =>
          rw [StageOutcome.incidenceCount] at hz0
          have : p ∈ (L ∪ R) ∩ {p} :=
            Finset.mem_inter.2 ⟨Finset.mem_union_right _ hp, Finset.mem_singleton_self p⟩
          exact absurd (Finset.card_pos.2 ⟨p, this⟩) (by omega)
        | some e =>
          rw [StageOutcome.incidenceCount] at hz0
          have : p ∈ (L ∪ R ∪ e.toFinset) ∩ {p} :=
            Finset.mem_inter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hp),
              Finset.mem_singleton_self p⟩
          exact absurd (Finset.card_pos.2 ⟨p, this⟩) (by omega)
      simp only [StageOutcome.stagePart]
      refine sup_le (sup_le (Setoid.block_mono fun u hu => ?_)
        (Setoid.block_mono fun u hu => ?_)) ?_
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        rcases Set.mem_insert_iff.1 hu with rfl | hu
        · simp
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
          intro heq; exact hpL (Sum.inr.inj heq ▸ hq)
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        rcases Set.mem_insert_iff.1 hu with rfl | hu
        · simp
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
          intro heq; exact hpR (Sum.inr.inj heq ▸ hq)
      · cases fp with
        | none => exact bot_le
        | some e =>
          have hpe : p ∉ e.toFinset := by
            intro hp
            rw [hrz, StageOutcome.incidenceCount] at hz0
            have : p ∈ (L ∪ R ∪ e.toFinset) ∩ {p} :=
              Finset.mem_inter.2 ⟨Finset.mem_union_right _ hp, Finset.mem_singleton_self p⟩
            exact absurd (Finset.card_pos.2 ⟨p, this⟩) (by omega)
          refine Setoid.block_mono fun u hu => ?_
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          intro heq; exact hpe (Sum.inr.inj heq ▸ hq)
  have hrel' : Setoid.block ({.inr p}ᶜ : Set (Fin (m + 1) ⊕ Fin 6)) (.inr p)
      (Sum.map (fun b => if b then Fin.last m else 0) id x) := hle hrel
  rcases Setoid.block_rel.1 hrel' with heq | ⟨hpnot, _⟩
  · cases x with
    | inl b => cases heq
    | inr q => exact hne (congrArg Sum.inr (Sum.inr.inj heq).symm)
  · exact hpnot rfl

/-- If a weak probe `i` is not a singleton in `projectChain r`, it appears in some stage outcome. -/
private lemma exists_stageWeakSupp_of_not_isSingleton {m : ℕ}
    {r : Fin m → StageOutcome (Fin 6)} {i : Fin 4}
    (hns : ¬IsSingleton (StageOutcome.projectChain r) (.inr (weakProbe i))) :
    ∃ z : Fin m, weakProbe i ∈ stageWeakSupp (r z) := by
  unfold IsSingleton at hns
  push Not at hns
  obtain ⟨x, hx, hne⟩ := hns
  obtain ⟨z, hz⟩ := exists_incidence_of_not_singleton hne hx
  refine ⟨z, ?_⟩
  have mem_of_count (A : Finset (Fin 6)) (ha : (A ∩ {weakProbe i}).card = 1) :
      weakProbe i ∈ A ∩ weakProbeSet := by
    refine mem_inter.mpr ⟨?_, weakProbe_mem_weakProbeSet i⟩
    by_contra hn
    rw [inter_singleton_of_notMem hn, card_empty] at ha
    exact Nat.zero_ne_one ha
  cases ho : r z with
  | intact H =>
    rw [ho] at hz
    exact mem_of_count H hz
  | broken L R fp =>
    rw [ho] at hz
    cases fp with
    | none => exact mem_of_count (L ∪ R) hz
    | some e => exact mem_of_count (L ∪ R ∪ e.toFinset) hz

/-- Every set `B` of non-singleton weak probes in `projectChain r` has `|B| ≤ recordWeakCount C r`.
-/
theorem recordWeakCount_ge_card_nonsingleton (C : SerialChain (Fin 6))
    (r : Fin C.len → StageOutcome (Fin 6)) (B : Finset (Fin 4))
    (hB : ∀ i ∈ B, ¬IsSingleton (StageOutcome.projectChain r) (.inr (weakProbe i))) :
    B.card ≤ recordWeakCount C r := by
  have hsub : B.image weakProbe ⊆ univ.biUnion fun z => stageWeakSupp (r z) := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
    obtain ⟨z, hz⟩ := exists_stageWeakSupp_of_not_isSingleton (hB i hi)
    exact mem_biUnion.2 ⟨z, mem_univ z, hz⟩
  calc B.card = (B.image weakProbe).card :=
      (card_image_of_injective B weakProbe_injective).symm
    _ ≤ (univ.biUnion fun z => stageWeakSupp (r z)).card := card_le_card hsub
    _ ≤ ∑ z : Fin C.len, (stageWeakSupp (r z)).card := card_biUnion_le
    _ = recordWeakCount C r := by
        simp only [recordWeakCount, card_stageWeakSupp]

/-- A zero-break chain record connects both anchors. -/
lemma projectChain_zero_breaks_rel_anchors {m : ℕ} {r : Fin m → StageOutcome (Fin 6)}
    (h0 : (univ.filter fun z : Fin m => (r z).isBroken = true).card = 0) :
    StageOutcome.projectChain r (.inl false) (.inl true) := by
  have hint (z : Fin m) : (r z).isBroken = false := by
    apply Bool.eq_false_iff.mpr
    intro hz
    exact (notMem_empty z) ((card_eq_zero.mp h0) ▸ mem_filter.mpr ⟨mem_univ z, hz⟩)
  exact iSup_stagePart_intact_range (r := r) (a := 0) (b := m) (k₁ := 0) (k₂ := Fin.last m)
    le_rfl (fun z _ _ => hint z) ⟨le_rfl, Nat.zero_le m⟩ ⟨Nat.zero_le m, le_rfl⟩

/-- Probability of observing exact stage record `r` equals `C.trueLayer k r` when `r` has `k`
breaks. -/
lemma bernProb_record_eq_trueLayer (C : SerialChain (Fin 6))
    (r : Fin C.len → StageOutcome (Fin 6)) (k : ℕ)
    (hk : (univ.filter fun z : Fin C.len => (r z).isBroken = true).card = k) :
    bernProb C.toBias {ω | (fun z => (C.stages z).outcome fun e => ω ⟨z, e⟩) = r} =
      C.trueLayer k r := by
  have he := C.bernProb_forall_stage (fun z ω => (C.stages z).outcome ω = r z)
  simp only [funext_iff] at he ⊢
  rw [he, SerialChain.trueLayer, ite_eq_left hk]
  refine prod_congr rfl fun z _ => ?_
  cases hb : (r z).isBroken <;> simp [SerialStage.trueBreakWeight, SerialStage.trueIntactWeight, hb]

/-- If `breakNoHitsProb = 0`, then every break event at stage `s` has probability `0`. -/
private lemma breakProb_eq_zero_of_breakNoHits_eq_zero (C : SerialChain (Fin 6)) (s : Fin C.len)
    (h0 : (C.stages s).breakNoHitsProb = 0) : (C.stages s).breakProb = 0 := by
  by_contra hne
  have hpos : 0 < (C.stages s).breakProb :=
    lt_of_le_of_ne (bernProb_nonneg (C.stages s).isBias _) (Ne.symm hne)
  exact h0.not_gt (C.breakNoHits_pos s hpos)

/-- If the reference break has zero mass, so does every broken outcome. -/
lemma compBreakWeight_eq_zero_of_breakNoHits_eq_zero (C : SerialChain (Fin 6))
    (s : Fin C.len) (h0 : (C.stages s).breakNoHitsProb = 0) (o : StageOutcome (Fin 6)) :
    (C.stages s).compBreakWeight o = 0 := by
  classical
  have hd0 : (C.stages s).breakProb = 0 := breakProb_eq_zero_of_breakNoHits_eq_zero C s h0
  cases o with
  | intact _ => rfl
  | broken L R fp =>
    cases fp with
    | some _ => rfl
    | none =>
      refine le_antisymm ?_ (bernProb_nonneg (C.stages s).isBias _)
      have hsub : {ω | ω ∈ (C.stages s).breakEvent ∧
          (univ.filter fun i => ω ∈ (C.stages s).hitEvent false i) = L ∧
          (univ.filter fun i => ω ∈ (C.stages s).hitEvent true i) = R} ⊆
          {ω | ω ∈ (C.stages s).breakEvent} := fun _ hω => hω.1
      exact (bernProb_mono (C.stages s).isBias hsub).trans_eq hd0

/-- With empty permission and no weak hit the reference mass is the all-miss mass. -/
lemma empty_permission_noWeak (C : SerialChain (Fin 6)) (s : Fin C.len) :
    bernProb (C.stages s).bias {x | stagePerm (C.stages s) false ∅ x ∧
      ∀ k : Fin 4, ¬(C.stages s).hitsEnd (weakProbe k) x} = (C.stages s).breakNoHitsProb := by
    dsimp only [SerialStage.breakNoHitsProb]; congr 1; ext ω
    simp only [Set.mem_ofPred_eq, stagePerm_empty_iff]
    constructor
    · rintro ⟨⟨hbrk, hsc⟩, hwk⟩
      refine ⟨hbrk, fun p => ?_⟩
      rcases probe_eq_weak_or_screen p with ⟨i, rfl⟩ | ⟨sc, rfl⟩
      · exact hwk i
      · exact hsc sc
    · rintro ⟨hbrk, hall⟩
      exact ⟨⟨hbrk, fun sc => hall _⟩, fun i => hall _⟩

open scoped Classical in
/-- For `T = ∅` and `side = false`, the empty-weak denominator `denW` equals `A_* α_s`. -/
lemma denW_empty_eq_aStar_alpha (C : SerialChain (Fin 6)) (s : Fin C.len) (h : ℝ)
    (hh : 0 < h) :
    (∑ r : Fin C.len → StageOutcome (Fin 6),
      if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
         (∀ i : Fin 4, weakProbe i ∉ leftSegHits r s ∧ weakProbe i ∉ rightSegHits r s) ∧
         (∀ sc : Fin 2, screenProbe sc ∉ rightSegHits r s ∧ screenProbe sc ∉ leftSegHits r s) then
        C.compLayer 1 r
      else 0) = C.aStar * (C.stages s).alpha := by
  have h0 := comp_one_break_den_eq C h hh s false ∅
  simp only [notMem_empty, not_false_eq_true, forall_true_left, Bool.false_eq_true,
    ↓reduceIte] at h0
  rw [h0]
  have hQ_all : ((∏ sc : Fin 2,
        (∏ z ∈ univ.filter (s < ·), (C.stages z).missProb (screenProbe sc)) *
        (∏ z ∈ univ.filter (· < s), (C.stages z).missProb (screenProbe sc))) *
      (∏ i : Fin 4,
        (∏ z ∈ univ.filter (· < s), (C.stages z).missProb (weakProbe i)) *
        (∏ z ∈ univ.filter (s < ·), (C.stages z).missProb (weakProbe i)))) =
      C.aStar / (C.stages s).allMissProd := by
    have hsplit_z : ∀ p : Fin 6,
        (∏ z ∈ univ.filter (· < s), (C.stages z).missProb p) *
        (∏ z ∈ univ.filter (s < ·), (C.stages z).missProb p) =
        ∏ z ∈ univ.erase s, (C.stages z).missProb p := fun p => by
      have hU : univ.erase s =
          univ.filter (· < s) ∪ univ.filter (s < ·) := by
        ext z; simp only [mem_erase, mem_univ, and_true, mem_union,
          mem_filter, true_and]; exact ne_iff_lt_or_gt
      have hd : Disjoint (univ.filter (· < s)) (univ.filter (s < ·)) :=
        disjoint_left.2 fun z h1 h2 =>
          lt_asymm (mem_filter.1 h1).2 (mem_filter.1 h2).2
      rw [hU, prod_union hd]
    have hsc_rew : ∏ sc : Fin 2,
        (∏ z ∈ univ.filter (s < ·), (C.stages z).missProb (screenProbe sc)) *
        (∏ z ∈ univ.filter (· < s), (C.stages z).missProb (screenProbe sc)) =
        ∏ sc : Fin 2, ∏ z ∈ univ.erase s, (C.stages z).missProb (screenProbe sc) :=
      prod_congr rfl fun sc _ => by rw [mul_comm, hsplit_z]
    have hwk_rew : ∏ i : Fin 4,
        (∏ z ∈ univ.filter (· < s), (C.stages z).missProb (weakProbe i)) *
        (∏ z ∈ univ.filter (s < ·), (C.stages z).missProb (weakProbe i)) =
        ∏ i : Fin 4, ∏ z ∈ univ.erase s, (C.stages z).missProb (weakProbe i) :=
      prod_congr rfl fun i _ => hsplit_z _
    rw [hsc_rew, hwk_rew]
    refine (prod_probes_eq fun p => ∏ z ∈ univ.erase s, (C.stages z).missProb p).symm.trans ?_
    rw [prod_comm]
    have hmul : (C.stages s).allMissProd * ∏ z ∈ univ.erase s, (C.stages z).allMissProd =
        C.aStar := mul_prod_erase univ (fun z =>
          (C.stages z).allMissProd) (mem_univ s)
    have hne : (C.stages s).allMissProd ≠ 0 := (C.allMissProd_pos s).ne'
    change (∏ z ∈ univ.erase s, (C.stages z).allMissProd) = _
    field_simp [hne]
    linarith only [hmul]
  rw [hQ_all, empty_permission_noWeak, SerialStage.alpha]
  ring

/-- Uniform estimates used in the neutral rows. Keeping the layer and count bounds as
individual fields separates the hypotheses needed by the one- and two-break estimates. -/
structure NeutralProps (C : SerialChain (Fin 6)) (μ : Setoid (Fin 8) → ℝ)
    (y C₁ C₃ Ccnt : ℝ) : Prop where
  /-- Positive stage-cost constant. -/
  hC₁ : 0 < C₁
  /-- Positive layer-comparison constant. -/
  hC₃ : 0 < C₃
  /-- Positive one-break constant. -/
  hCcnt : 0 < Ccnt
  /-- Small calibration scale. -/
  hy16 : y ≤ 1 / 16
  /-- Total rates stay away from zero. -/
  hlam_gap : (1 + C₁) * y ≤ 1 / 2
  /-- The relative errors of the layer normalizations are at most one half. -/
  hC3_half : C₃ * ratioRho μ ^ (2 / 3 : ℝ) ≤ 1 / 2
  /-- The normalized stage cost is at most one. -/
  hC1_rho : C₁ * ratioRho μ ^ (7 / 4 : ℝ) ≤ 1
  /-- Total cost of free pairs and hit covariances. -/
  hcost_sum : (∑ z, ∑ i : Fin 6, ∑ j : Fin 6,
      if i < j then ((C.stages z).freePairProb i j + (C.stages z).hitCov i j) /
        scaleH μ ^ (weakWeight i + weakWeight j) else 0) ≤ C₁ * ratioRho μ ^ (7 / 4 : ℝ)
  /-- Approximation of total rates by the observed activities. -/
  hlam_approx (i : Fin 4) :
    |chainLambda C (scaleH μ) i - probeHitProb μ (weakProbe i) / scaleH μ| ≤
      C₁ * ratioRho μ ^ (7 / 4 : ℝ)
  /-- The observed loss detects locally active but globally hidden probes. -/
  hloss_lower (i : Fin 4) :
    probeHitProb μ (weakProbe i) - hitAndSepOtherProb μ i / sepOtherProb μ i ≥
      bernProb C.toBias {ω | chainLocalActivity C (weakProbe i) ω ∧
        ¬chainGlobalHit C (weakProbe i) ω ∧ chainSepOther C (weakProbe i) ω} /
        sepOtherProb μ i - C₁ * scaleH μ * ratioRho μ ^ 2
  /-- Weighted error of the one-break comparison. -/
  hdiff1 : chainHNorm C (scaleH μ) (C.trueLayer 1 - C.compLayer 1) ≤
    C₃ * ratioRho μ ^ (7 / 4 : ℝ)
  /-- Weighted error of the two-break comparison. -/
  hdiff2 : chainHNorm C (scaleH μ) (C.trueLayer 2 - C.compLayer 2) ≤
    C₃ * ratioRho μ ^ (11 / 4 : ℝ)
  /-- Weighted tails of the two layer expansions. -/
  htail (k : ℕ) (hk : k ≤ 3) :
    ∑ l ∈ Ico k (C.len + 1),
      (chainHNorm C (scaleH μ) (C.trueLayer l) + chainHNorm C (scaleH μ) (C.compLayer l)) ≤
        C₃ * ratioRho μ ^ k
  /-- Total break weight is positive. -/
  hsigma_pos : 0 < C.sigma
  /-- Relative one-break normalization. -/
  hnorm1 : |C.aStar * C.sigma / massO μ - 1| ≤ C₃ * ratioRho μ ^ (2 / 3 : ℝ)
  /-- Relative two-break normalization. -/
  hnorm2 : |C.aStar * C.sigma ^ 2 / (massO μ * ratioRho μ) - 1| ≤
    C₃ * ratioRho μ ^ (2 / 3 : ℝ)
  /-- Uniform permission and pair-correction estimates. -/
  hcnt_rule : OneBreakRuleBound C μ Ccnt

/-- A calibrated chain in the regime of the neutral estimates. -/
structure NeutralCtx where
  /-- Underlying serial chain. -/
  C : SerialChain (Fin 6)
  /-- Eight-terminal law of the chain. -/
  μ : Setoid (Fin 8) → ℝ
  /-- Calibration error. -/
  y : ℝ
  /-- Cost constant. -/
  C₁ : ℝ
  /-- Layer constant. -/
  C₃ : ℝ
  /-- Counting constant. -/
  Ccnt : ℝ
  /-- Realization of the observed law. -/
  hC : chainLawEight C = μ
  /-- Weak calibration hypotheses. -/
  hW : WeakHyp μ y
  /-- Uniform estimates at the three constants. -/
  bounds : NeutralProps C μ y C₁ C₃ Ccnt

namespace NeutralCtx

/-- The reference mass ratio is positive. -/
lemma ρ_pos (ctx : NeutralCtx) : 0 < ratioRho ctx.μ :=
  ratioRho_pos ctx.hW.massA_pos ctx.hW.massO_pos

/-- The weak scale is positive. -/
lemma h_pos (ctx : NeutralCtx) : 0 < scaleH ctx.μ :=
  scaleH_pos ctx.hW.massA_pos ctx.hW.massO_pos

/-- The isolated anchor mass is bounded by one. -/
lemma massA_le_one (ctx : NeutralCtx) : massA ctx.μ ≤ 1 :=
  massA_le_one_of_chain ctx.hC

/-- The ratio is at most the squared calibration error. -/
lemma ρ_le_y2 (ctx : NeutralCtx) : ratioRho ctx.μ ≤ ctx.y ^ 2 :=
  (ctx.hW.toStageHyp ctx.massA_le_one).rho_le

/-- The ratio is at most one. -/
lemma ρ_le_one (ctx : NeutralCtx) : ratioRho ctx.μ ≤ 1 :=
  ctx.ρ_le_y2.trans (pow_le_one₀ ctx.hW.y_pos.le ctx.hW.y_lt_one.le)

/-- The weak scale is at most one. -/
lemma h_le_one (ctx : NeutralCtx) : scaleH ctx.μ ≤ 1 :=
  pow_le_one₀ ctx.ρ_pos.le ctx.ρ_le_one

/-- The weak scale is below the layer error scale. -/
lemma h_le_rpow23 (ctx : NeutralCtx) : scaleH ctx.μ ≤ (ratioRho ctx.μ) ^ (2 / 3 : ℝ) := by
  have h1 : (ratioRho ctx.μ) ^ (4 : ℝ) ≤ (ratioRho ctx.μ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ctx.ρ_pos ctx.ρ_le_one (by norm_num)
  simpa [scaleH] using h1

/-- The layer error scale is below the saturation scale. -/
lemma rpow23_le_sqrt_ρ (ctx : NeutralCtx) :
    (ratioRho ctx.μ) ^ (2 / 3 : ℝ) ≤ Real.sqrt (ratioRho ctx.μ) := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_ge ctx.ρ_pos ctx.ρ_le_one (by norm_num)

/-- The saturation scale is bounded by the calibration error. -/
lemma sqrt_ρ_le_y (ctx : NeutralCtx) : Real.sqrt (ratioRho ctx.μ) ≤ ctx.y := by
  calc Real.sqrt (ratioRho ctx.μ) ≤ Real.sqrt (ctx.y ^ 2) := Real.sqrt_le_sqrt ctx.ρ_le_y2
    _ = ctx.y := Real.sqrt_sq ctx.hW.y_pos.le

private lemma rpow34_div_massA_le (ctx : NeutralCtx) :
    (ratioRho ctx.μ) ^ (3 / 4 : ℝ) / massA ctx.μ ≤ (ratioRho ctx.μ) ^ (2 / 3 : ℝ) := by
  have hρ_le_A100 : ratioRho ctx.μ ≤ (massA ctx.μ) ^ (100 : ℕ) :=
    (ctx.hW.toStageHyp ctx.massA_le_one).rho_le_pow
  have hA_ge : (ratioRho ctx.μ) ^ (1 / 100 : ℝ) ≤ massA ctx.μ := by
    have h1 := Real.rpow_le_rpow ctx.ρ_pos.le hρ_le_A100 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rw [← Real.rpow_natCast, ← Real.rpow_mul ctx.hW.massA_pos.le] at h1
    simpa using h1
  have hpos : 0 < (ratioRho ctx.μ) ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos ctx.ρ_pos _
  calc (ratioRho ctx.μ) ^ (3 / 4 : ℝ) / massA ctx.μ
      ≤ (ratioRho ctx.μ) ^ (3 / 4 : ℝ) / (ratioRho ctx.μ) ^ (1 / 100 : ℝ) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg ctx.ρ_pos.le _) hpos hA_ge
    _ = (ratioRho ctx.μ) ^ ((3 / 4 : ℝ) - 1 / 100) := (Real.rpow_sub ctx.ρ_pos _ _).symm
    _ ≤ (ratioRho ctx.μ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge ctx.ρ_pos ctx.ρ_le_one (by norm_num)

/-- One-break errors retain a small factor after division by the reference mass. -/
lemma rpow74_div_massO_le (ctx : NeutralCtx) :
    (ratioRho ctx.μ) ^ (7 / 4 : ℝ) / massO ctx.μ ≤ (ratioRho ctx.μ) ^ (2 / 3 : ℝ) := by
  have hO : massO ctx.μ = massA ctx.μ * ratioRho ctx.μ := by
    rw [ratioRho, mul_div_cancel₀ _ ctx.hW.massA_pos.ne']
  have hpow : (ratioRho ctx.μ) ^ (7 / 4 : ℝ) = (ratioRho ctx.μ) ^ (3 / 4 : ℝ) * ratioRho ctx.μ := by
    conv_rhs => rhs; rw [← Real.rpow_one (ratioRho ctx.μ)]
    rw [← Real.rpow_add ctx.ρ_pos]; norm_num
  rw [hO, hpow, mul_div_mul_right _ _ ctx.ρ_pos.ne']
  exact ctx.rpow34_div_massA_le

/-- Two-break errors retain the same factor after their normalization. -/
lemma rpow114_div_massO_rho_le (ctx : NeutralCtx) :
    (ratioRho ctx.μ) ^ (11 / 4 : ℝ) / (massO ctx.μ * ratioRho ctx.μ) ≤
      (ratioRho ctx.μ) ^ (2 / 3 : ℝ) := by
  have hpow : (ratioRho ctx.μ) ^ (11 / 4 : ℝ) =
      (ratioRho ctx.μ) ^ (7 / 4 : ℝ) * ratioRho ctx.μ := by
    conv_rhs => rhs; rw [← Real.rpow_one (ratioRho ctx.μ)]
    rw [← Real.rpow_add ctx.ρ_pos]; norm_num
  rw [hpow, mul_div_mul_right _ _ ctx.ρ_pos.ne']
  exact ctx.rpow74_div_massO_le

/-- Total weak rates are close to one. -/
lemma lambda_approx_one (ctx : NeutralCtx) (i : Fin 4) :
    |chainLambda ctx.C (scaleH ctx.μ) i - 1| ≤ (1 + ctx.C₁) * ctx.y := by
  have h1 := ctx.bounds.hlam_approx i
  have h2 := ctx.hW.weak_activity i
  have hrpow : (ratioRho ctx.μ) ^ (7 / 4 : ℝ) ≤ ctx.y := by
    have ha : (ratioRho ctx.μ) ^ (7 / 4 : ℝ) ≤ (ratioRho ctx.μ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ctx.ρ_pos ctx.ρ_le_one (by norm_num)
    exact ha.trans (ctx.rpow23_le_sqrt_ρ.trans ctx.sqrt_ρ_le_y)
  calc |chainLambda ctx.C (scaleH ctx.μ) i - 1|
      ≤ |chainLambda ctx.C (scaleH ctx.μ) i - probeHitProb ctx.μ (weakProbe i) / scaleH ctx.μ| +
        |probeHitProb ctx.μ (weakProbe i) / scaleH ctx.μ - 1| := abs_sub_le _ _ _
    _ ≤ ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) + ctx.y := add_le_add h1 h2
    _ ≤ ctx.C₁ * ctx.y + ctx.y :=
      add_le_add (mul_le_mul_of_nonneg_left hrpow ctx.bounds.hC₁.le) le_rfl
    _ = (1 + ctx.C₁) * ctx.y := by ring

/-- Total weak rates lie between one half and three halves. -/
lemma lambda_bounds (ctx : NeutralCtx) (i : Fin 4) :
    1 / 2 ≤ chainLambda ctx.C (scaleH ctx.μ) i ∧ chainLambda ctx.C (scaleH ctx.μ) i ≤ 3 / 2 := by
  have h := abs_le.1 (ctx.lambda_approx_one i)
  exact ⟨by linarith only [h.1, ctx.bounds.hlam_gap], by linarith only [h.2, ctx.bounds.hlam_gap]⟩

/-- A single-stage hit costs one power of the weak scale. -/
lemma hitProb_le_three_h (ctx : NeutralCtx) (s : Fin ctx.C.len) (i : Fin 4) :
    (ctx.C.stages s).hitProb (weakProbe i) ≤ 3 * scaleH ctx.μ := by
  have hm : stageRateM ctx.C (scaleH ctx.μ) s i ≤ chainLambda ctx.C (scaleH ctx.μ) i := by
    unfold chainLambda stageRateM
    exact single_le_sum (f := fun z => (ctx.C.stages z).hitProb (weakProbe i) / scaleH ctx.μ)
      (fun z _ => div_nonneg (bernProb_nonneg (ctx.C.stages z).isBias _) ctx.h_pos.le)
      (mem_univ s)
  have hle3 : (ctx.C.stages s).hitProb (weakProbe i) / scaleH ctx.μ ≤ 3 :=
    hm.trans ((ctx.lambda_bounds i).2.trans (by norm_num))
  exact (div_le_iff₀ ctx.h_pos).1 hle3

/-- The total scaled covariance of a fixed weak pair is small. -/
lemma sum_hitCov_le (ctx : NeutralCtx) {i j : Fin 4} (hij : i ≠ j) :
    (∑ s : Fin ctx.C.len, (ctx.C.stages s).hitCov (weakProbe i) (weakProbe j) / scaleH ctx.μ ^ 2) ≤
      ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) := by
  exact (sum_weak_hitCov_le_cost ctx.C ctx.h_pos hij).trans ctx.bounds.hcost_sum

/-- The covariance of a fixed pair at one stage costs two powers of the weak scale. -/
lemma hitCov_le_hsq (ctx : NeutralCtx) (s : Fin ctx.C.len) {i j : Fin 4} (hij : i ≠ j) :
    (ctx.C.stages s).hitCov (weakProbe i) (weakProbe j) ≤ 1 * scaleH ctx.μ ^ 2 := by
  exact weak_hitCov_le_of_sum ctx.C ctx.h_pos s ((ctx.sum_hitCov_le hij).trans ctx.bounds.hC1_rho)

/-- The positive weights are exactly the stages of positive reference mass. -/
lemma breakNoHits_pos_iff_pi_pos (ctx : NeutralCtx) (s : Fin ctx.C.len) :
    0 < stageWeightPi ctx.C s ↔ 0 < (ctx.C.stages s).breakNoHitsProb := by
  rw [stageWeightPi, SerialStage.alpha, div_pos_iff_of_pos_right ctx.bounds.hsigma_pos,
    div_pos_iff_of_pos_right (ctx.C.allMissProd_pos s)]

end NeutralCtx

end Percolation.BondChain
