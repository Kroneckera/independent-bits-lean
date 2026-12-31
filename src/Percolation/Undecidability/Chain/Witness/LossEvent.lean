/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.BreakCases

/-!
# Removing the distinguished probe

Split the spokes of one probe from the others. On configurations with at most one
open spoke at that probe, removing it preserves separation of all other terminals.
See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

/-- With all spokes closed two breaks separate every terminal. -/
theorem spokePath_bot_of_all_false_twoBreaks {k : ℕ} {z₁ z₂ : Fin k}
    (s : Fin 6 → Fin (k + 1) → Bool) (hall : ∀ p w, s p w = false) :
    spokePathPart k (spineTwoBreaks z₁ z₂) s = ⊥ := by
  ext x y; change spokePathPart k _ _ x y ↔ x = y
  refine ⟨fun hxy => ?_, fun h => h ▸ (spokePathPart k _ _).refl _⟩
  rcases fin8_cases_term x with rfl | rfl | ⟨q', rfl⟩ | ⟨sc, rfl⟩
  · rcases fin8_cases_term y with rfl | rfl | ⟨q', rfl⟩ | ⟨sc, rfl⟩
    · rfl
    · exfalso
      have hcut := spokePath_cut_invariant (spineTwoBreaks z₁ z₂) s
        {w : Fin (k + 1) | w.val ≤ z₁.val}
        (fun z' hz' => by
          have hne : z' ≠ z₁ ∧ z' ≠ z₂ := by simpa [spineTwoBreaks] using hz'
          have hval : z'.val ≠ z₁.val := fun h => hne.1 (Fin.ext h)
          simp only [Set.mem_ofPred_eq, Fin.val_castSucc, Fin.val_succ]; omega)
        (fun p' w₁ _ hw₁ => by simp [hall p' w₁] at hw₁) hxy
      have hk' : (Fin.last k).val ≤ z₁.val := hcut.1 (Nat.zero_le _)
      simp only [Fin.val_last] at hk'; omega
    · exact spokePath_probe_singleton_of_all_false _ _ (weakProbe q') (hall _) anchorA
        ((spokePathPart k _ _).symm hxy)
    · exact spokePath_probe_singleton_of_all_false _ _ (screenProbe sc) (hall _) anchorA
        ((spokePathPart k _ _).symm hxy)
  · rcases fin8_cases_term y with rfl | rfl | ⟨q', rfl⟩ | ⟨sc, rfl⟩
    · exfalso
      have hcut := spokePath_cut_invariant (spineTwoBreaks z₁ z₂) s
        {w : Fin (k + 1) | w.val ≤ z₁.val}
        (fun z' hz' => by
          have hne : z' ≠ z₁ ∧ z' ≠ z₂ := by simpa [spineTwoBreaks] using hz'
          have hval : z'.val ≠ z₁.val := fun h => hne.1 (Fin.ext h)
          simp only [Set.mem_ofPred_eq, Fin.val_castSucc, Fin.val_succ]; omega)
        (fun p' w₁ _ hw₁ => by simp [hall p' w₁] at hw₁) ((spokePathPart k _ _).symm hxy)
      have hk' : (Fin.last k).val ≤ z₁.val := hcut.1 (Nat.zero_le _)
      simp only [Fin.val_last] at hk'; omega
    · rfl
    · exact spokePath_probe_singleton_of_all_false _ _ (weakProbe q') (hall _) anchorB
        ((spokePathPart k _ _).symm hxy)
    · exact spokePath_probe_singleton_of_all_false _ _ (screenProbe sc) (hall _) anchorB
        ((spokePathPart k _ _).symm hxy)
  · exact (spokePath_probe_singleton_of_all_false _ _ (weakProbe q') (hall _) y hxy).symm
  · exact (spokePath_probe_singleton_of_all_false _ _ (screenProbe sc) (hall _) y hxy).symm

/-- A missed probe with all other terminals separated characterizes the discrete partition. -/
theorem probeHitEvent_compl_inter_sepOtherEvent (i : Fin 4) :
    (probeHitEvent (weakProbe i))ᶜ ∩ sepOtherEvent (weakProbe i) = {(⊥ : Setoid (Fin 8))} := by
  ext π
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, probeHitEvent, sepOtherEvent,
    Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hsing, hsep⟩
    ext x y
    change π x y ↔ x = y
    refine ⟨fun hxy => ?_, fun h => h ▸ π.refl _⟩
    by_cases hx : x = weakIdx i
    · subst hx; exact (hsing y hxy).symm
    · by_cases hy : y = weakIdx i
      · subst hy; exact hsing x (π.symm hxy)
      · exact hsep x y hx hy hxy
  · rintro rfl
    exact ⟨fun y hy => hy.symm, fun x y _ _ hxy => hxy⟩

/-- Rewrite the neutral loss using the discrete mass and the miss probability. -/
theorem weakLoss_eq_sub_probeMiss {μ : Setoid (Fin 8) → ℝ} {i : Fin 4}
    (hE : 0 < sepOtherProb μ i) :
    weakLoss μ i =
      (massO μ - probeMissProb μ (weakProbe i) * sepOtherProb μ i) /
        (sepOtherProb μ i * ratioRho μ * scaleH μ) := by
  have hinter : hitAndSepOtherProb μ i = sepOtherProb μ i - massO μ := by
    have hdisj : Disjoint (probeHitEvent (weakProbe i) ∩ sepOtherEvent (weakProbe i))
        ((probeHitEvent (weakProbe i))ᶜ ∩ sepOtherEvent (weakProbe i)) :=
      Set.disjoint_left.2 fun π h1 h2 => h2.1 h1.1
    have hunion : (probeHitEvent (weakProbe i) ∩ sepOtherEvent (weakProbe i)) ∪
        ((probeHitEvent (weakProbe i))ᶜ ∩ sepOtherEvent (weakProbe i)) =
        sepOtherEvent (weakProbe i) := by
      ext π; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    have hu := lawProb_union μ hdisj
    rw [hunion, probeHitEvent_compl_inter_sepOtherEvent] at hu
    have hbot : lawProb μ {(⊥ : Setoid (Fin 8))} = massO μ := by
      rw [massO, lawProb_singleton]
    rw [hbot] at hu
    unfold hitAndSepOtherProb sepOtherProb
    linarith only [hu]
  unfold weakLoss probeMissProb
  rw [hinter]
  field_simp [hE.ne']
  ring

private def spokeSplitEquiv (k : ℕ) (p₀ : Fin 6) :
    ({p : Fin 6 // p ≠ p₀} × Fin (k + 1)) ⊕ Fin (k + 1) ≃ Fin 6 × Fin (k + 1) where
  toFun
    | .inl (p, w) => (p.val, w)
    | .inr w => (p₀, w)
  invFun pw := if h : pw.1 = p₀ then .inr pw.2 else .inl (⟨pw.1, h⟩, pw.2)
  left_inv
    | .inl (p, w) => by simp [p.property]
    | .inr w => by simp
  right_inv pw := by
    rcases pw with ⟨p, w⟩
    by_cases h : p = p₀ <;> simp [h]

/-- Insert a distinguished row of spoke bits into the remaining rows. -/
def combineSpoke {k : ℕ} (p₀ : Fin 6)
    (si : Fin (k + 1) → Bool) (sr : ({p : Fin 6 // p ≠ p₀} × Fin (k + 1)) → Bool) :
    Fin 6 → Fin (k + 1) → Bool :=
  fun p w => if h : p = p₀ then si w else sr (⟨p, h⟩, w)

/-- Condition on the remaining rows before sampling a distinguished probe. -/
theorem bernProb_spoke_split_one {k : ℕ} (p₀ : Fin 6) (q : Fin 6 × Fin (k + 1) → ℝ)
    (E : (Fin 6 → Fin (k + 1) → Bool) → Prop) :
    bernProb q {s : Fin 6 × Fin (k + 1) → Bool | E (fun p w => s (p, w))} =
      ∑ sr : ({p : Fin 6 // p ≠ p₀} × Fin (k + 1)) → Bool,
        bernWeight (fun pw => q (pw.1.val, pw.2)) sr *
          bernProb (fun w => q (p₀, w)) {si | E (combineSpoke p₀ si sr)} := by
  let e := spokeSplitEquiv k p₀
  have h1 := bernExp_comp_equiv e q
    (fun s : ({p : Fin 6 // p ≠ p₀} × Fin (k + 1)) ⊕ Fin (k + 1) → Bool =>
      Set.indicator {s' : Fin 6 × Fin (k + 1) → Bool | E (fun p w => s' (p, w))}
        (1 : (Fin 6 × Fin (k + 1) → Bool) → ℝ) (s ∘ e.symm))
  have hcomp : (fun x : Fin 6 × Fin (k + 1) → Bool =>
      Set.indicator {s' : Fin 6 × Fin (k + 1) → Bool | E (fun p w => s' (p, w))}
        (1 : (Fin 6 × Fin (k + 1) → Bool) → ℝ) ((fun a => x (e a)) ∘ e.symm)) =
      Set.indicator {s' : Fin 6 × Fin (k + 1) → Bool | E (fun p w => s' (p, w))}
        (1 : (Fin 6 × Fin (k + 1) → Bool) → ℝ) := by
    funext x; congr 1; funext pw; simp
  rw [hcomp] at h1
  have hbias : (fun a => q (e a)) = Sum.elim (fun pw : {p : Fin 6 // p ≠ p₀} × Fin (k + 1) =>
      q (pw.1.val, pw.2)) (fun w : Fin (k + 1) => q (p₀, w)) := by
    funext a; rcases a with ⟨p, w⟩ | w <;> rfl
  rw [bernProb, h1, hbias, bernExp_sumElim, bernExp]
  refine Finset.sum_congr rfl fun sr _ => ?_
  congr 1
  rw [bernProb]
  refine bernExp_congr (fun w => q (p₀, w)) fun si => ?_
  have heq : (fun p w => Sum.elim sr si (e.symm (p, w))) = combineSpoke p₀ si sr := by
    funext p w
    simp only [combineSpoke, e, spokeSplitEquiv, Equiv.coe_fn_symm_mk]
    split_ifs <;> rfl
  by_cases hE : E (combineSpoke p₀ si sr)
  · have h1 : (fun x => Sum.elim sr si (e.symm x)) ∈ {s' | E (fun p w => s' (p, w))} := by
      simpa only [Set.mem_ofPred_eq, heq] using hE
    have h2 : si ∈ {si | E (combineSpoke p₀ si sr)} := hE
    simp only [Function.comp_def, Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply]
  · have h1 : (fun x => Sum.elim sr si (e.symm x)) ∉ {s' | E (fun p w => s' (p, w))} := by
      simpa only [Set.mem_ofPred_eq, heq] using hE
    have h2 : si ∉ {si | E (combineSpoke p₀ si sr)} := hE
    simp only [Function.comp_def, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

/-- Closing the distinguished row preserves separation of all other terminals. -/
theorem spokePath_sepOther_mono_false {k : ℕ} (b : Fin k → Bool) (i : Fin 4)
    (si : Fin (k + 1) → Bool) (sr : ({p : Fin 6 // p ≠ weakProbe i} × Fin (k + 1)) → Bool)
    (hE : spokePathPart k b (combineSpoke (weakProbe i) si sr) ∈ sepOtherEvent (weakProbe i)) :
    spokePathPart k b (combineSpoke (weakProbe i) (fun _ => false) sr) ∈
      sepOtherEvent (weakProbe i) := by
  have hsub : ∀ {u v}, (spokePathNetwork k).conn
      (Sum.elim b fun pw => combineSpoke (weakProbe i) (fun _ => false) sr pw.1 pw.2) u v →
      (spokePathNetwork k).conn
      (Sum.elim b fun pw => combineSpoke (weakProbe i) si sr pw.1 pw.2) u v := by
    intro u v huv
    induction huv with
    | rel u v hstep =>
      rcases hstep with ⟨e, he, hu, hv⟩
      refine Relation.EqvGen.rel _ _ ⟨e, ?_, hu, hv⟩
      rcases e with z | ⟨p, w⟩
      · exact he
      · simp only [Sum.elim_inr, combineSpoke] at he ⊢
        split_ifs at he ⊢
        exact he
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  intro x y hx hy hxy
  exact hE x y hx hy (hsub hxy)

/-- A single open spoke cannot bridge two other terminals. -/
theorem spokePath_sepOther_of_atMostOne {k : ℕ} (b : Fin k → Bool) (i : Fin 4)
    (si : Fin (k + 1) → Bool) (sr : ({p : Fin 6 // p ≠ weakProbe i} × Fin (k + 1)) → Bool)
    (hE : spokePathPart k b (combineSpoke (weakProbe i) (fun _ => false) sr) ∈
      sepOtherEvent (weakProbe i))
    (hle1 : ∀ w₁ w₂ : Fin (k + 1), si w₁ = true → si w₂ = true → w₁ = w₂) :
    spokePathPart k b (combineSpoke (weakProbe i) si sr) ∈ sepOtherEvent (weakProbe i) := by
  by_cases hex : ∃ w₀ : Fin (k + 1), si w₀ = true
  · rcases hex with ⟨w₀, hw₀⟩
    let φ : Fin (k + 1) ⊕ Fin 6 → Fin (k + 1) ⊕ Fin 6 := fun u =>
      if u = .inr (weakProbe i) then .inl w₀ else u
    have hmap : ∀ {u v}, (spokePathNetwork k).conn
        (Sum.elim b fun pw => combineSpoke (weakProbe i) si sr pw.1 pw.2) u v →
        (spokePathNetwork k).conn
        (Sum.elim b fun pw =>
            combineSpoke (weakProbe i) (fun _ => false) sr pw.1 pw.2) (φ u) (φ v) := by
      intro u v huv
      induction huv with
      | rel u v hstep =>
        rcases hstep with ⟨e, he, hu, hv⟩
        rcases e with z | ⟨p, w⟩
        · simp only [spokePathNetwork, Finset.mem_insert, Finset.mem_singleton] at hu hv
          have hφu : φ u = u := by rcases hu with rfl | rfl <;> simp [φ]
          have hφv : φ v = v := by rcases hv with rfl | rfl <;> simp [φ]
          rw [hφu, hφv]
          exact Relation.EqvGen.rel _ _ ⟨.inl z, he, by simpa [spokePathNetwork] using hu,
            by simpa [spokePathNetwork] using hv⟩
        · simp only [spokePathNetwork, Finset.mem_insert, Finset.mem_singleton] at hu hv
          by_cases hpi : p = weakProbe i
          · subst hpi
            simp only [Sum.elim_inr, combineSpoke, ↓reduceDIte] at he
            have hww : w = w₀ := hle1 w w₀ he hw₀
            subst hww
            have hφu : φ u = .inl w := by rcases hu with rfl | rfl <;> simp [φ]
            have hφv : φ v = .inl w := by rcases hv with rfl | rfl <;> simp [φ]
            rw [hφu, hφv]
          · have hφu : φ u = u := by rcases hu with rfl | rfl <;> simp [φ, hpi]
            have hφv : φ v = v := by rcases hv with rfl | rfl <;> simp [φ, hpi]
            rw [hφu, hφv]
            refine Relation.EqvGen.rel _ _ ⟨.inr (p, w), ?_, by simpa [spokePathNetwork] using hu,
              by simpa [spokePathNetwork] using hv⟩
            simp only [Sum.elim_inr, combineSpoke, hpi, ↓reduceDIte] at he ⊢
            exact he
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    intro x y hx hy hxy
    have hφx : φ (spokePathTerm k x) = spokePathTerm k x := by
      rcases fin8_cases_term x with rfl | rfl | ⟨q, rfl⟩ | ⟨sc, rfl⟩
      · simp [φ, spokePathTerm_anchorA]
      · simp [φ, spokePathTerm_anchorB]
      · have hne : weakProbe q ≠ weakProbe i := fun h => hx (congrArg probeIdx h)
        change φ (spokePathTerm k (probeIdx (weakProbe q))) =
          spokePathTerm k (probeIdx (weakProbe q))
        rw [spokePathTerm_probeIdx]; simp [φ, hne]
      · have hne : screenProbe sc ≠ weakProbe i := fun h => by
          have := congrArg Fin.val h; simp [screenProbe, weakProbe] at this; omega
        change φ (spokePathTerm k (probeIdx (screenProbe sc))) =
          spokePathTerm k (probeIdx (screenProbe sc))
        rw [spokePathTerm_probeIdx]; simp [φ, hne]
    have hφy : φ (spokePathTerm k y) = spokePathTerm k y := by
      rcases fin8_cases_term y with rfl | rfl | ⟨q, rfl⟩ | ⟨sc, rfl⟩
      · simp [φ, spokePathTerm_anchorA]
      · simp [φ, spokePathTerm_anchorB]
      · have hne : weakProbe q ≠ weakProbe i := fun h => hy (congrArg probeIdx h)
        change φ (spokePathTerm k (probeIdx (weakProbe q))) =
          spokePathTerm k (probeIdx (weakProbe q))
        rw [spokePathTerm_probeIdx]; simp [φ, hne]
      · have hne : screenProbe sc ≠ weakProbe i := fun h => by
          have := congrArg Fin.val h; simp [screenProbe, weakProbe] at this; omega
        change φ (spokePathTerm k (probeIdx (screenProbe sc))) =
          spokePathTerm k (probeIdx (screenProbe sc))
        rw [spokePathTerm_probeIdx]; simp [φ, hne]
    have hrel := hmap hxy
    rw [hφx, hφy] at hrel
    exact hE x y hx hy hrel
  · push Not at hex
    have hsi : si = fun _ => false := funext fun w => Bool.eq_false_iff.2 (hex w)
    rwa [hsi]

/-- Two distinct open coordinates cost at most the square of the total rate. -/
theorem bernProb_two_true_le_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℝ} (hq : IsBias q) :
    bernProb q {sp : ι → Bool | ∃ w₁ w₂ : ι, w₁ ≠ w₂ ∧ sp w₁ = true ∧ sp w₂ = true} ≤
      (∑ w : ι, q w) ^ 2 := by
  let A (i j : ι) := {sp : ι → Bool | i ≠ j ∧ sp i = true ∧ sp j = true}
  have h (i j) : bernProb q (A i j) ≤ q i * q j := by
    by_cases hij : i = j
    · subst j
      simp only [A, ne_eq, not_true_eq_false, false_and, Set.ofPred_false, bernProb_empty]
      exact mul_nonneg (hq i).1 (hq i).1
    · have e : A i j = {sp | ∀ w ∈ ({i, j} : Finset ι), sp w = true} := by
        ext sp; simp [A, hij]
      rw [e, bernProb_forall_mem, prod_pair hij]
  have e : {sp : ι → Bool | ∃ i j, i ≠ j ∧ sp i = true ∧ sp j = true} = ⋃ i, ⋃ j, A i j := by
    ext sp; simp [A]
  rw [e, sq, sum_mul]
  refine (bernProb_iUnion_le hq _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_sum]
  exact (bernProb_iUnion_le hq _).trans (sum_le_sum fun j _ => h i j)

end Percolation.BondChain.Spokes
