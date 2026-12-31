/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Defs
public import Percolation.Network.Serial.Allowance
public import Percolation.Network.ZeroFace.Main
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Eight-terminal laws of serial chains

Relabelling the two ends and six probes gives a chain representation on the zero face.
The observable events can be evaluated on configurations or on the layers of the chain.

See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

/-- The four weak coordinates among the six probes. -/
def weakProbeSet : Finset (Fin 6) := Finset.univ.image weakProbe

/-- The eight-terminal law of a `SerialChain (Fin 6)`, pushed forward along `terminalEquiv`. -/
noncomputable def chainLawEight (C : SerialChain (Fin 6)) : Setoid (Fin 8) → ℝ :=
  lawMap terminalEquiv C.chainLaw

/-- Observable hypotheses for the uniform stage estimates. -/
structure StageHyp (μ : Setoid (Fin 8) → ℝ) (ρ₀ : ℝ) : Prop where
  /-- Discrete partition mass is positive. -/
  massO_pos : 0 < massO μ
  /-- Anchor-pair partition mass is positive. -/
  massA_pos : 0 < massA μ
  /-- Forbidden event mass vanishes. -/
  massZ_eq_zero : massZ μ = 0
  /-- Small scale threshold `ρ ≤ ρ₀`. -/
  rho_le : ratioRho μ ≤ ρ₀
  /-- Anchor mass lower bound `ρ ≤ A ^ 100`. -/
  rho_le_pow : ratioRho μ ≤ (massA μ) ^ 100
  /-- Weak probe activation bound `p_i ≤ 2 h`. -/
  weak_hit_le : ∀ i : Fin 4, probeHitProb μ (weakProbe i) ≤ 2 * scaleH μ
  /-- Exact probe-pair bound `U_{ij} ≤ 4 ρ² h^(w_i + w_j)`. -/
  exactPair_le : ∀ i j : Fin 6, i ≠ j →
    exactPairProb μ i j ≤
      4 * (ratioRho μ) ^ 2 * (scaleH μ) ^ (weakWeight i + weakWeight j)

/-- Increasing the scale cutoff preserves all hypotheses. -/
theorem StageHyp.mono {μ : Setoid (Fin 8) → ℝ} {a b : ℝ} (H : StageHyp μ a) (hab : a ≤ b) :
    StageHyp μ b := { H with rho_le := H.rho_le.trans hab }

/-- Positive reference masses give a positive break scale. -/
theorem StageHyp.rho_pos {μ : Setoid (Fin 8) → ℝ} {a : ℝ} (H : StageHyp μ a) :
    0 < ratioRho μ := ratioRho_pos H.massA_pos H.massO_pos

/-- The weak scale is positive under the stage hypotheses. -/
theorem StageHyp.scale_pos {μ : Setoid (Fin 8) → ℝ} {a : ℝ} (H : StageHyp μ a) :
    0 < scaleH μ := scaleH_pos H.massA_pos H.massO_pos

section
variable (C : SerialChain (Fin 6)) (h : ℝ)

/-- Normalized weak stage hit rate `m_{zi} = θ_{zi} / h` for weak probe `i : Fin 4`. -/
noncomputable def stageRateM (z : Fin C.len) (i : Fin 4) : ℝ :=
  (C.stages z).hitProb (weakProbe i) / h

/-- Total weak stage hit rate `λ_i = ∑_z m_{zi}`. -/
noncomputable def chainLambda (i : Fin 4) : ℝ :=
  ∑ z : Fin C.len, stageRateM C h z i

/-- Event `J_i^+` on the serial chain: some local copy of probe `i` hits an end of its stage or
belongs to a local free pair. -/
def chainLocalActivity (i : Fin 6) (ω : C.Edge → Bool) : Prop :=
  ∃ z : Fin C.len,
    (C.stages z).hitsEnd i (fun e => ω ⟨z, e⟩) ∨
    ∃ j : Fin 6, (C.stages z).isFreePair i j (fun e => ω ⟨z, e⟩)

/-- Global nonsingleton event `G_i` on the serial chain. -/
def chainGlobalHit (i : Fin 6) (ω : C.Edge → Bool) : Prop :=
  ∃ x : Bool ⊕ Fin 6, x ≠ .inr i ∧ C.toNetwork.termPartition C.termMap ω (.inr i) x

/-- Global separation event `E_i` on the serial chain: all observed terminals other than `i` are
mutually separate. -/
def chainSepOther (i : Fin 6) (ω : C.Edge → Bool) : Prop :=
  ∀ x y : Bool ⊕ Fin 6, x ≠ .inr i → y ≠ .inr i →
    C.toNetwork.termPartition C.termMap ω x y → x = y

end

/-- Transport of a relation to the numbered terminals. -/
theorem map_terminalEquiv_rel (σ : Setoid (Bool ⊕ Fin 6)) (x y : Fin 8) :
    (σ.map terminalEquiv) x y ↔ σ (terminalEquiv.symm x) (terminalEquiv.symm y) := by
  simpa only [Setoid.comap_rel, Equiv.apply_symm_apply] using
    (Setoid.ext_iff.mp (Setoid.comap_map_eq _ σ terminalEquiv.injective)
      (terminalEquiv.symm x) (terminalEquiv.symm y))

/-- Relabelling both arguments preserves relatedness. -/
theorem map_terminalEquiv_apply (σ : Setoid (Bool ⊕ Fin 6)) (x y : Bool ⊕ Fin 6) :
    (σ.map terminalEquiv) (terminalEquiv x) (terminalEquiv y) ↔ σ x y := by
  exact Setoid.ext_iff.mp (Setoid.comap_map_eq _ _ terminalEquiv.injective) x y

private def terminalPartEquiv : Setoid (Bool ⊕ Fin 6) ≃ Setoid (Fin 8) where
  toFun σ := σ.map terminalEquiv
  invFun π := π.comap terminalEquiv
  left_inv σ := Setoid.comap_map_eq _ _ terminalEquiv.injective
  right_inv π := by
    ext x y
    rw [map_terminalEquiv_rel, Setoid.comap_rel, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem anchor_comap : anchorPairPart.comap terminalEquiv = serialAnchorBlock (Fin 6) := by
  ext x y
  change (terminalEquiv x = terminalEquiv y ∨
    terminalEquiv x ∈ ({terminalEquiv (.inl false), terminalEquiv (.inl true)} : Set (Fin 8)) ∧
    terminalEquiv y ∈ ({terminalEquiv (.inl false), terminalEquiv (.inl true)} : Set (Fin 8))) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, terminalEquiv.injective.eq_iff]
  rfl

private theorem bot_comap : (⊥ : Setoid (Fin 8)).comap terminalEquiv = ⊥ := by
  ext x y; exact terminalEquiv.injective.eq_iff

/-- Every finite bond law on the positive part of the anchor zero face has a serial model. -/
theorem exists_serialChain_fin8 {μ : Setoid (Fin 8) → ℝ} (hμ : μ ∈ bondLaws (Fin 8))
    (hO : 0 < massO μ) (hA : 0 < massA μ) (hZ : massZ μ = 0) :
    ∃ C : SerialChain (Fin 6), chainLawEight C = μ := by
  have hμ' := lawComap_mem_bondLaws terminalEquiv hμ
  have he : lawComap terminalEquiv μ = μ ∘ terminalPartEquiv :=
    (congrFun (lawComap_eq_pushMass terminalEquiv) μ).trans
      (pushMass_equiv terminalPartEquiv.symm μ)
  have hr (π : Setoid (Fin 8)) : lawComap terminalEquiv μ (π.comap terminalEquiv) = μ π := by
    rw [he]; exact congrArg μ (terminalPartEquiv.apply_symm_apply π)
  have hz : lawProb (lawComap terminalEquiv μ) (anchorForbiddenEvent (.inl false) (.inl true)) =
      0 := by
    rw [lawProb_lawComap, ← hZ, massZ]
    congr 1; ext π
    change (π.comap terminalEquiv ∈ anchorForbiddenEvent (.inl false) (.inl true)) ↔
      π ∈ anchorForbiddenEvent (terminalEquiv (.inl false)) (terminalEquiv (.inl true))
    simp only [mem_anchorForbiddenEvent, Setoid.comap_rel, Set.mem_insert_iff,
      Set.mem_singleton_iff, ← terminalEquiv.forall_congr_right, ← terminalEquiv.exists_congr_right,
      terminalEquiv.injective.eq_iff, ne_eq]
  obtain ⟨C, hC⟩ := exists_serialChain_of_zeroFace hμ'
    (by rw [← bot_comap, hr]; exact hO) (by rw [← anchor_comap, hr]; exact hA) hz
  refine ⟨C, ?_⟩
  rw [chainLawEight, hC, lawMap_eq_pushMass]
  exact (pushMass_equiv terminalPartEquiv (lawComap terminalEquiv μ)).trans (funext hr)

/-- A numbered atom has the mass of its pullback. -/
theorem chainLawEight_apply (C : SerialChain (Fin 6)) (π : Setoid (Fin 8)) :
    chainLawEight C π = C.chainLaw (π.comap terminalEquiv) := by
  rw [chainLawEight, lawMap_eq_pushMass]
  exact congrFun (pushMass_equiv terminalPartEquiv C.chainLaw) π

/-- All atom masses of the chain are nonnegative. -/
theorem chainLawEight_nonneg (C : SerialChain (Fin 6)) (π : Setoid (Fin 8)) :
    0 ≤ chainLawEight C π := by
  rw [chainLawEight_apply]; exact Network.termLaw_nonneg _ _ C.isBias_toBias _

/-- The relabelled chain law is a probability law. -/
theorem sum_chainLawEight (C : SerialChain (Fin 6)) :
    ∑ π : Setoid (Fin 8), chainLawEight C π = 1 := by
  rw [chainLawEight, sum_lawMap]; exact Network.sum_termLaw_eq_one _ _ _

open scoped Classical in
/-- Evaluate any event by grouping the true records by their number of breaks. -/
lemma lawProb_chainLawEight_eq_sum_trueLayer {C : SerialChain (Fin 6)}
    {μ : Setoid (Fin 8) → ℝ} (hC : chainLawEight C = μ) (E : Set (Setoid (Fin 8))) :
    lawProb μ E = ∑ k ∈ Finset.range (C.len + 1),
      ∑ r : Fin C.len → StageOutcome (Fin 6),
        if (StageOutcome.projectChain r).map terminalEquiv ∈ E then C.trueLayer k r else 0 := by
  rw [← hC, chainLawEight, lawProb_lawMap, lawProb]
  have hite (p : Prop) [Decidable p] {α : Type} (s : Finset α) (f : α → ℝ) :
      (if p then ∑ i ∈ s, f i else 0) = ∑ i ∈ s, if p then f i else 0 := by
    by_cases hp : p <;> simp [hp]
  simp only [Set.indicator_apply, Set.mem_preimage, C.chainLaw_eq_sum_trueLayer,
    hite]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_eq_single_of_mem (StageOutcome.projectChain r) (mem_univ _)]
  · simp
  · intro π _ hπ; simp [hπ.symm]

variable {C : SerialChain (Fin 6)} {μ : Setoid (Fin 8) → ℝ}

/-- The discrete reading in the original terminal labelling. -/
theorem massO_eq_chainLaw (hC : chainLawEight C = μ) : massO μ = C.chainLaw ⊥ := by
  rw [← hC, massO, chainLawEight_apply, bot_comap]

/-- The isolated anchor pair in the original terminal labelling. -/
theorem massA_eq_chainLaw (hC : chainLawEight C = μ) :
    massA μ = C.chainLaw (serialAnchorBlock (Fin 6)) := by
  rw [← hC, massA, chainLawEight_apply, anchor_comap]

/-- The anchor mass is the probability of seeing the isolated end pair. -/
theorem massA_eq_bernProb (hC : chainLawEight C = μ) :
    massA μ = bernProb C.toBias
      {ω | C.toNetwork.termPartition C.termMap ω = serialAnchorBlock (Fin 6)} := by
  rw [massA_eq_chainLaw hC, SerialChain.chainLaw, Network.termLaw_apply]

/-- The anchor mass is at most one. -/
theorem massA_le_one_of_chain {C : SerialChain (Fin 6)} {μ : Setoid (Fin 8) → ℝ}
    (hC : chainLawEight C = μ) : massA μ ≤ 1 := by
  rw [massA_eq_bernProb hC]; exact bernProb_le_one C.isBias_toBias _

private theorem lawProb_chainLawEight (hC : chainLawEight C = μ) (E : Set (Setoid (Fin 8))) :
    lawProb μ E = bernProb C.toBias
      {ω | (C.toNetwork.termPartition C.termMap ω).map terminalEquiv ∈ E} := by
  rw [← hC, chainLawEight, lawProb_lawMap, SerialChain.chainLaw, lawProb_termLaw]; rfl

private theorem globalHit_iff (C : SerialChain (Fin 6)) (i : Fin 6) (ω : C.Edge → Bool) :
    (C.toNetwork.termPartition C.termMap ω).map terminalEquiv ∈ probeHitEvent i ↔
      chainGlobalHit C i ω := by
  rw [mem_probeHitEvent, isSingleton_iff, ← terminalEquiv.forall_congr_right]
  change (¬∀ x, (C.toNetwork.termPartition C.termMap ω).map terminalEquiv
    (terminalEquiv (.inr i)) (terminalEquiv x) →
    terminalEquiv x = terminalEquiv (.inr i)) ↔ _
  simp only [map_terminalEquiv_apply, terminalEquiv.injective.eq_iff, not_forall,
    chainGlobalHit, exists_prop]
  exact exists_congr fun _ => and_comm

private theorem sepOther_iff (C : SerialChain (Fin 6)) (i : Fin 6) (ω : C.Edge → Bool) :
    (C.toNetwork.termPartition C.termMap ω).map terminalEquiv ∈ sepOtherEvent i ↔
      chainSepOther C i ω := by
  rw [mem_sepOtherEvent]
  change (∀ x y, x ≠ terminalEquiv (.inr i) → y ≠ terminalEquiv (.inr i) →
    (C.toNetwork.termPartition C.termMap ω).map terminalEquiv x y → x = y) ↔ _
  simp only [← terminalEquiv.forall_congr_right, map_terminalEquiv_apply,
    terminalEquiv.injective.eq_iff, ne_eq, chainSepOther]

/-- A hit is a nonsingleton in the assembled network. -/
theorem probeHitProb_eq_bernProb (hC : chainLawEight C = μ) (i : Fin 6) :
    probeHitProb μ i = bernProb C.toBias {ω | chainGlobalHit C i ω} := by
  rw [probeHitProb, lawProb_chainLawEight hC]; exact congrArg _ (Set.ext (globalHit_iff C i))

/-- The exact pair reading is the probability of an isolated probe pair. -/
theorem exactPairProb_eq_bernProb (hC : chainLawEight C = μ) (i j : Fin 6) :
    exactPairProb μ i j = bernProb C.toBias
      {ω | IsExactBlock (C.toNetwork.termPartition C.termMap ω) {.inr i, .inr j}} := by
  rw [exactPairProb, lawProb_chainLawEight hC]
  congr 1; ext ω
  change IsExactBlock ((C.toNetwork.termPartition C.termMap ω).map terminalEquiv)
    {terminalEquiv (.inr i), terminalEquiv (.inr j)} ↔ _
  simp only [Set.mem_ofPred_eq, IsExactBlock, ← terminalEquiv.forall_congr_right,
    mem_insert, mem_singleton, terminalEquiv.injective.eq_iff, map_terminalEquiv_apply]

/-- Separation of all other terminals in configuration coordinates. -/
theorem sepOtherProb_eq_bernProb (hC : chainLawEight C = μ) (i : Fin 4) :
    sepOtherProb μ i = bernProb C.toBias {ω | chainSepOther C (weakProbe i) ω} := by
  rw [sepOtherProb, lawProb_chainLawEight hC]
  exact congrArg _ (Set.ext (sepOther_iff C (weakProbe i)))

/-- Joint reading used to condition on separation. -/
theorem hitAndSepOtherProb_eq_bernProb (hC : chainLawEight C = μ) (i : Fin 4) :
    hitAndSepOtherProb μ i = bernProb C.toBias
      {ω | chainGlobalHit C (weakProbe i) ω ∧ chainSepOther C (weakProbe i) ω} := by
  rw [hitAndSepOtherProb, lawProb_chainLawEight hC]
  exact congrArg _ (Set.ext fun ω => and_congr (globalHit_iff C _ ω) (sepOther_iff C _ ω))

end Percolation.BondChain
