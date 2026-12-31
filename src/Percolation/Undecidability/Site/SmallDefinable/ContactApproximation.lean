/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.SmallDefinable.TriggerExperimentLaw
public import Percolation.Undecidability.Site.SmallDefinable.StrictInterior
public import Percolation.Law.L1

/-!
# Approximating site laws on the pair-support face

See `GUIDE.md` §10. Assume independent guards with 0 < t i ≤ 1 / 2. Their covariances vanish, so
the cost of deleting shared triggers is continuous and zero at the target law. Approximate on
the face and correct the rates without losing association.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SmallDefinable

variable {m : ℕ} {μ : Setoid (Fin m × Bool) → ℝ} {t : Fin m → ℝ}

private lemma bot_pos_of_guard_patterns (hsupp : μ ∈ zeroFace (pairSupportForbidden m))
    (ht : ∀ i, t i < 1) (hguards : ∀ S, lawProb μ (exactGuardEvent S) = patternProb t S) :
    0 < μ ⊥ := by
  classical
  have hbot_eq : μ ⊥ = patternProb t ∅ := by
    have h1 := hguards ∅
    have heq : exactGuardEvent (m := m) ∅ ∩ (pairSupportForbidden m)ᶜ = {⊥} := by
      ext π
      simp only [Set.mem_inter_iff, exactGuardEvent, Set.mem_compl_iff, Set.mem_singleton_iff,
        notMem_empty, iff_false]
      constructor
      · rintro ⟨hno, hok⟩
        ext u v
        simp only [Setoid.bot_def]
        constructor
        · intro huv
          by_contra hne
          exact hok ⟨u.1, hno u.1, u.2, v, Ne.symm hne, huv⟩
        · rintro rfl; exact π.refl' _
      · rintro rfl
        refine ⟨fun i h => ?_, ?_⟩
        · simp at h
        · rintro ⟨i, _, b, v, hne, h⟩; exact hne h.symm
    have h2 : lawProb μ (exactGuardEvent ∅) = μ ⊥ := by
      rw [lawProb_def, sum_eq_single (⊥ : Setoid (Fin m × Bool))]
      · have hmem : (⊥ : Setoid (Fin m × Bool)) ∈ exactGuardEvent ∅ := fun i => by simp
        simp [Set.indicator_of_mem hmem]
      · intro π _ hne
        by_cases hmem : π ∈ exactGuardEvent ∅
        · have hforb : π ∈ pairSupportForbidden m := by
            by_contra hok
            have : π ∈ ({⊥} : Set _) := heq ▸ ⟨hmem, hok⟩
            exact hne this
          simp [Set.indicator_of_mem hmem, hsupp π hforb]
        · simp [Set.indicator_of_notMem hmem]
      · intro h; exact absurd (mem_univ _) h
    exact h2.symm.trans h1
  rw [hbot_eq]
  exact patternProb_pos (fun _ h => (notMem_empty _ h).elim) fun i _ => ht i

private lemma guards_product (hguards : ∀ S, lawProb μ (exactGuardEvent S) = patternProb t S)
    (A : Finset (Fin m)) :
    lawProb μ {π | ∀ i ∈ A, π (i, false) (i, true)} = ∏ i ∈ A, t i := by
  classical
  have hlawProb_of_filter : ∀ (P : Finset (Fin m) → Prop) [DecidablePred P],
      lawProb μ {π | P (univ.filter fun k => π (k, false) (k, true))} =
        ∑ S ∈ univ.filter P, patternProb t S := fun P _ => by
    have hsum_eq : ∀ π : Setoid (Fin m × Bool),
        ({π | P (univ.filter fun k => π (k, false) (k, true))} : Set _).indicator μ π =
          ∑ S ∈ univ.filter P, (exactGuardEvent S).indicator μ π := fun π => by
      let S₀ := univ.filter fun k => π (k, false) (k, true)
      have hπS₀ : π ∈ exactGuardEvent S₀ := fun k => by simp [S₀]
      by_cases hP : P S₀
      · rw [Set.indicator_of_mem (show π ∈ {π | P {k | π (k, false) (k, true)}} from hP),
          sum_eq_single S₀]
        · exact (Set.indicator_of_mem hπS₀ μ).symm
        · intro S _ hne
          refine Set.indicator_of_notMem (fun h => hne ?_) μ
          ext k; simp only [S₀, mem_filter, mem_univ, true_and]; exact (h k).symm
        · intro hn; exact absurd (mem_filter.2 ⟨mem_univ _, hP⟩) hn
      · rw [Set.indicator_of_notMem (show π ∉ {π | P {k | π (k, false) (k, true)}} from hP)]
        refine (sum_eq_zero fun S hS => Set.indicator_of_notMem (fun h => ?_) μ).symm
        have hEq : S = S₀ := by
          ext k; simp only [S₀, mem_filter, mem_univ, true_and]; exact (h k).symm
        exact hP (hEq ▸ (mem_filter.1 hS).2)
    rw [lawProb_def]
    simp_rw [hsum_eq]
    rw [sum_comm]
    exact sum_congr rfl fun S _ => by rw [← lawProb_def, hguards S]
  have hwt_pat : ∀ S : Finset (Fin m),
      bernWeight t ((openSetEquiv (Fin m)).symm S) = patternProb t S := fun S => by
    rw [bernWeight, patternProb, ← prod_mul_prod_compl S]
    congr 1
    · refine prod_congr rfl fun k hk => by simp [openSetEquiv, hk]
    · refine prod_congr rfl fun k hk => by simp [openSetEquiv, mem_compl.1 hk]
  have hset : {π : Setoid (Fin m × Bool) | ∀ i ∈ A, π (i, false) (i, true)} =
      {π | A ⊆ univ.filter fun k => π (k, false) (k, true)} := by
    ext π; simp [Finset.subset_iff]
  rw [hset, hlawProb_of_filter (fun S => A ⊆ S), ← bernProb_forall_mem, bernProb_setOf_eq_sum,
    sum_filter, sum_filter, ← Equiv.sum_comp (openSetEquiv (Fin m)).symm]
  refine sum_congr rfl fun S _ => ?_
  rw [hwt_pat]
  simp [openSetEquiv, Finset.subset_iff]

private lemma guard_means (hguards : ∀ S, lawProb μ (exactGuardEvent S) = patternProb t S)
    (i : Fin m) : connProb μ (i, false) (i, true) = t i := by
  simpa [connProb_def] using guards_product hguards {i}

/-- Upper bound for the mass moved when all shared triggers are deleted. -/
private noncomputable def deletionCost (ν : Setoid (Fin m × Bool) → ℝ) : ℝ :=
  2 * ∑ i : Fin m, ∑ j : Fin m with i < j,
    (lawProb ν {π | π (i, false) (i, true) ∧ π (j, false) (j, true)} -
      connProb ν (i, false) (i, true) * connProb ν (j, false) (j, true)) /
    ((1 - connProb ν (i, false) (i, true)) * (1 - connProb ν (j, false) (j, true)))

private lemma deletionCost_eq_zero
    (hguards : ∀ S, lawProb μ (exactGuardEvent S) = patternProb t S) : deletionCost μ = 0 := by
  unfold deletionCost
  rw [sum_eq_zero, mul_zero]
  intro i _
  refine sum_eq_zero fun j hj => ?_
  have hij := (mem_filter.1 hj).2.ne
  have hp : lawProb μ {π | π (i, false) (i, true) ∧ π (j, false) (j, true)} = t i * t j := by
    simpa [hij] using guards_product hguards {i, j}
  rw [hp, guard_means hguards i, guard_means hguards j, sub_self, zero_div]

private lemma continuousAt_deletionCost (ht : ∀ i, t i < 1)
    (hguards : ∀ S, lawProb μ (exactGuardEvent S) = patternProb t S) :
    ContinuousAt deletionCost μ := by
  have hc (i : Fin m) := (continuous_connProb (i, false) (i, true)).continuousAt (x := μ)
  have hn (i : Fin m) : 1 - connProb μ (i, false) (i, true) ≠ 0 := by
    rw [guard_means hguards i]
    exact (sub_pos.2 (ht i)).ne'
  unfold deletionCost
  refine continuousAt_const.mul ?_
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact ((continuous_lawProb _).continuousAt.sub ((hc i).mul (hc j))).div
    ((continuousAt_const.sub (hc i)).mul (continuousAt_const.sub (hc j)))
    (mul_ne_zero (hn i) (hn j))

private lemma exists_siteLaw_small_deletion (hμ : μ ∈ closure (siteLaws (Fin m × Bool)))
    (hsupp : μ ∈ zeroFace (pairSupportForbidden m)) (ht : ∀ i, t i < 1)
    (hguards : ∀ S, lawProb μ (exactGuardEvent S) = patternProb t S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ν ∈ siteLaws (Fin m × Bool) ∩ zeroFace (pairSupportForbidden m), 0 < ν ⊥ ∧
      deletionCost ν + l1Norm (ν - μ) < δ := by
  have hcl : μ ∈ closure (siteLaws (Fin m × Bool) ∩ zeroFace (pairSupportForbidden m)) := by
    rw [← closure_siteLaws_inter_zeroFace]
    exact ⟨hμ, hsupp⟩
  have hc : ContinuousAt (fun ν => deletionCost ν + l1Norm (ν - μ)) μ := by
    refine (continuousAt_deletionCost ht hguards).add ?_
    simp only [l1Norm, Pi.sub_apply]
    exact (continuous_finsetSum _ fun x _ =>
      ((continuous_apply x).sub continuous_const).abs).continuousAt
  have hz : deletionCost μ + l1Norm (μ - μ) < δ := by
    simpa [deletionCost_eq_zero hguards, l1Norm] using hδ
  have hb := bot_pos_of_guard_patterns hsupp ht hguards
  exact ((mem_closure_iff_frequently.1 hcl).and_eventually
    (((continuous_apply (⊥ : Setoid (Fin m × Bool))).continuousAt.eventually (lt_mem_nhds hb)).and
      (hc.eventually (gt_mem_nhds hz)))).exists

private lemma l1Norm_adjustRates_le {t₀ : Fin m → ℝ} (ce₀ : ContactExperiment m Empty t₀)
    (ht₀ : ∀ i, t₀ i ∈ Set.Icc (0 : ℝ) (2 / 3)) (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) (2 / 3)) :
    l1Norm (pairLaw (ce₀.adjustRates ht₀ ht) - pairLaw ce₀) ≤ 6 * ∑ i, |t₀ i - t i| := by
  classical
  let ce := ce₀.adjustRates ht₀ ht
  let f := fun π => if pairLaw ce₀ π ≤ pairLaw ce π then (1 : ℝ) else -1
  have hf (y : PortObs m Empty) : |(f ∘ partOfPortObs) y| ≤ 1 := by
    simp only [Function.comp_apply, f]; split_ifs <;> norm_num
  have heq : l1Norm (pairLaw ce - pairLaw ce₀) =
      lawExp (pairLaw ce) f - lawExp (pairLaw ce₀) f := by
    rw [l1Norm, lawExp_apply, lawExp_apply, ← sum_sub_distrib]
    refine sum_congr rfl fun π _ => ?_
    rw [Pi.sub_apply, ← sub_mul]
    by_cases h : pairLaw ce₀ π ≤ pairLaw ce π
    · simp [f, h, abs_of_nonneg (sub_nonneg.2 h)]
    · simp [f, h, abs_of_neg (sub_neg.2 (not_le.1 h))]
  rw [heq, lawExp_pairLaw, lawExp_pairLaw]
  let g := f ∘ partOfPortObs
  change ce₀.envExp (ce.condExp g) - ce₀.envExp (ce₀.condExp g) ≤ _
  refine (ce₀.envExp_sub (ce.condExp g) (ce₀.condExp g)).symm.trans_le ?_
  refine (ce₀.envExp_mono (G := fun _ => 6 * ∑ i, |t₀ i - t i|) fun z => ?_).trans_eq
    (ce₀.envExp_const _)
  exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le
    (ce₀.abs_condExp_adjustRates_sub_le ht₀ ht hf z))

private lemma adjust_nearby_experiment (ht0 : ∀ i, 0 < t i) (ht_half : ∀ i, t i ≤ 1 / 2)
    (hguards : ∀ S, lawProb μ (exactGuardEvent S) = patternProb t S) {ε : ℝ}
    {t₀ : Fin m → ℝ} (ce₀ : ContactExperiment m Empty t₀)
    (hmean : ∀ i, connProb (pairLaw ce₀) (i, false) (i, true) = t₀ i)
    (hnn : ∀ i, 0 ≤ t₀ i)
    (hcov : ∀ (r : Fin m → ℝ) (ht' : ∀ i, t₀ i ∈ Set.Icc (0 : ℝ) (2 / 3))
      (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (2 / 3)), HasPosPatternCov (ce₀.adjustRates ht' hr))
    (hnear : l1Norm (pairLaw ce₀ - μ) < min (1 / 6) (ε / (1 + 6 * (m : ℝ)))) :
    ∃ ce : ContactExperiment m Empty t, l1Norm (pairLaw ce - μ) < ε ∧ HasPosPatternCov ce := by
  have hdiff (i : Fin m) : |t₀ i - t i| ≤ l1Norm (pairLaw ce₀ - μ) := by
    rw [← hmean i, ← guard_means hguards i]
    exact abs_lawProb_sub_le_l1Norm _ _ _
  have ht₀ : ∀ i, t₀ i ∈ Set.Icc (0 : ℝ) (2 / 3) := fun i =>
    ⟨hnn i, by linarith only [(abs_le.1 (hdiff i)).2, ht_half i, (lt_min_iff.1 hnear).1]⟩
  have ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) (2 / 3) := fun i =>
    ⟨(ht0 i).le, (ht_half i).trans (by norm_num)⟩
  refine ⟨ce₀.adjustRates ht₀ ht, ?_, hcov t ht₀ ht⟩
  have hsum : ∑ i, |t₀ i - t i| ≤ (m : ℝ) * l1Norm (pairLaw ce₀ - μ) := by
    simpa using sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => hdiff i)
  refine (l1Norm_sub_le _ (pairLaw ce₀) _).trans_lt ?_
  have hshift := (l1Norm_adjustRates_le ce₀ ht₀ ht).trans
    (mul_le_mul_of_nonneg_left hsum (by norm_num))
  have hbudget := (lt_div_iff₀ (by positivity : 0 < 1 + 6 * (m : ℝ))).1 (lt_min_iff.1 hnear).2
  linarith only [hbudget, hshift]

/-- On the pair-support face with independent guards of means `0 < t i ≤ 1 / 2`, a law in the
site closure can be approximated in total absolute mass by contact experiments with these exact
rates and nonnegative environment covariance of antitone pattern responses. -/
theorem exists_contactExperiment_of_closure_siteLaws_pairSupport {m : ℕ}
    {μ : Setoid (Fin m × Bool) → ℝ} (hμ : μ ∈ closure (siteLaws (Fin m × Bool)))
    (hsupp : μ ∈ zeroFace (pairSupportForbidden m))
    {t : Fin m → ℝ} (ht0 : ∀ i, 0 < t i) (ht_half : ∀ i, t i ≤ 1 / 2)
    (hguards : ∀ S : Finset (Fin m), lawProb μ (exactGuardEvent S) = patternProb t S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ce : ContactExperiment m Empty t,
      (∑ π, |pairLaw ce π - μ π| < ε) ∧ HasPosPatternCov ce := by
  have ht (i : Fin m) : t i < 1 := (ht_half i).trans_lt (by norm_num)
  obtain ⟨ν, ⟨hsite, hs⟩, hb, hcost⟩ := exists_siteLaw_small_deletion hμ hsupp ht hguards
    (δ := min (1 / 6) (ε / (1 + 6 * (m : ℝ)))) (by positivity)
  rw [siteLaws_eq_hyperLaws] at hsite
  obtain ⟨h, r, G, p, hp, rfl⟩ := hsite
  obtain ⟨V', E', _, _, _, _, G', t', p', ht', hp', heq⟩ :=
    exists_strict_interior_of_pos_bot G Sum.inl hp hb
  rw [← heq] at hs hcost
  obtain ⟨E'', _, _, G'', p'', hp'', hnc, hs'', hdel⟩ := delete_common_triggers G' t' ht' hp' hs
  obtain ⟨ce, hrate, hce, _, hadj⟩ :=
    contactExperiment_of_no_common_triggers G'' t' ht' hp'' hs'' hnc
  apply adjust_nearby_experiment ht0 ht_half hguards ce (fun i => by rw [hce])
    (fun i => (hrate i).1) hadj
  rw [hce]
  exact (l1Norm_sub_le _ (G'.termLaw t' p') _).trans_lt ((add_le_add_left hdel _).trans_lt hcost)

end Percolation.SmallDefinable
