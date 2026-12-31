/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Algebra.ProductEstimates
public import Percolation.Undecidability.Pair.Bond.Stars.Operator

/-!
# Calibrating a star from its terminal trace

`starPsi` predicts the sum of centre-to-terminal connection probabilities by first
undoing the star on the observed trace. `starPsi_eq_div_det` gives the polynomial
numerator used when clearing denominators. `abs_starPsi_sub_le` controls errors in
the rates. `starPsi_calibration_sound` shows that the excess of the actual sum over
the prediction detects a centre already connected before the arms were added.

See `GUIDE.md` §3.5 for the star law and §10 for reductions with terminal laws.
-/

@[expose] public section

open BernoulliCube Finset Matrix
open scoped Percolation.Partitions

namespace Percolation.BondPair

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- Probability that no fresh arm meets the block of `z` in the old partition `τ`. -/
noncomputable def starMiss (t : V → ℝ) (z : V) (τ : Setoid V) : ℝ :=
  ∏ i : V with τ i z, (1 - t i)

open scoped Classical in
/-- The miss probability is the product of the closing probabilities in the block. -/
theorem starMiss_apply (t : V → ℝ) (z : V) (τ : Setoid V) :
    starMiss t z τ = ∏ i : V with τ i z, (1 - t i) := rfl

/-- A zero-rate star always misses. -/
@[simp] theorem starMiss_zero (z : V) (τ : Setoid V) : starMiss 0 z τ = 1 := by
  simp [starMiss_apply]

/-- The miss probability lies in the unit interval. -/
theorem starMiss_mem_Icc {t : V → ℝ} (ht : IsBias t) (z : V) (τ : Setoid V) :
    starMiss t z τ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [starMiss_apply]
  exact ⟨prod_nonneg fun i _ => sub_nonneg.mpr (ht i).2,
    prod_le_one₀ (fun i _ => sub_nonneg.mpr (ht i).2) fun i _ => sub_le_self _ (ht i).1⟩

/-- A block is hit with probability at most the total rate of all arms. -/
theorem one_sub_starMiss_le_sum {t : V → ℝ} (ht : IsBias t) (z : V) (τ : Setoid V) :
    1 - starMiss t z τ ≤ ∑ i, t i := by
  rw [sub_le_comm, starMiss_apply]
  refine le_trans (sub_le_sub_left ?_ 1)
    (prod_one_sub_ge_one_sub_sum _ t (fun i _ => (ht i).1) fun i _ => (ht i).2)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (ht i).1

/-- Changing the rates changes a block's miss probability by at most their total variation. -/
theorem abs_starMiss_sub_le {t t' : V → ℝ} (ht : IsBias t) (ht' : IsBias t')
    (z : V) (τ : Setoid V) :
    |starMiss t z τ - starMiss t' z τ| ≤ ∑ i, |t i - t' i| := by
  rw [starMiss_apply, starMiss_apply]
  refine (Finset.abs_prod_sub_prod_le_of_mem_Icc _
    (fun i _ => ⟨sub_nonneg.mpr (ht i).2, sub_le_self _ (ht i).1⟩)
    (fun i _ => ⟨sub_nonneg.mpr (ht' i).2, sub_le_self _ (ht' i).1⟩)).trans ?_
  simp only [sub_sub_sub_cancel_left, abs_sub_comm (t' _) (t _)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _

variable [DecidableEq V]

/-- Predicted number of terminals in `S` joined to a fresh centre, computed from the
post-addition terminal law `lam` by inverting the star operator. -/
noncomputable def starPsi (S : Finset V) (t : V → ℝ) (lam : Setoid V → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ τ, ((starMat t)⁻¹ *ᵥ lam) τ * (1 - starMiss t i τ)

/-- Expansion of the calibration reading as a sum of block hit probabilities. -/
theorem starPsi_def (S : Finset V) (t : V → ℝ) (lam : Setoid V → ℝ) :
    starPsi S t lam = ∑ i ∈ S, ∑ τ, ((starMat t)⁻¹ *ᵥ lam) τ * (1 - starMiss t i τ) := rfl

/-- The calibration numerator, using the adjugate instead of the inverse. -/
noncomputable def starPsiNum (S : Finset V) (t : V → ℝ) (lam : Setoid V → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ τ, ((starMat t).adjugate *ᵥ lam) τ * (1 - starMiss t i τ)

/-- Expansion of the numerator in coordinates of the adjugate and the observed law. -/
theorem starPsiNum_def (S : Finset V) (t : V → ℝ) (lam : Setoid V → ℝ) :
    starPsiNum S t lam =
      ∑ i ∈ S, ∑ τ, ((starMat t).adjugate *ᵥ lam) τ * (1 - starMiss t i τ) := rfl

/-- The empty set contributes no hits. -/
@[simp] theorem starPsi_empty (t : V → ℝ) (lam : Setoid V → ℝ) : starPsi ∅ t lam = 0 := by
  rw [starPsi_def, sum_empty]

/-- The numerator also vanishes on the empty set. -/
@[simp] theorem starPsiNum_empty (t : V → ℝ) (lam : Setoid V → ℝ) : starPsiNum ∅ t lam = 0 := by
  rw [starPsiNum_def, sum_empty]

/-- A zero-rate star has zero predicted hits for every terminal law. -/
@[simp] theorem starPsi_zero (S : Finset V) (lam : Setoid V → ℝ) : starPsi S 0 lam = 0 := by
  simp only [starPsi_def, starMiss_zero, sub_self, mul_zero, sum_const_zero]

/-- Clearing the determinant gives the calibration numerator in the small-rate regime. -/
theorem starPsi_eq_div_det (S : Finset V) {t : V → ℝ} (ht : IsBias t) (hT : ∑ i, t i ≤ 1 / 4)
    (lam : Setoid V → ℝ) : starPsi S t lam = starPsiNum S t lam / (starMat t).det := by
  have hd := starMat_det_ne_zero_of_sum_le ht hT
  have h := (starMat t).det_smul_inv_mulVec_eq_cramer lam (isUnit_iff_ne_zero.mpr hd)
  rw [Matrix.cramer_eq_adjugate_mulVec] at h
  rw [eq_div_iff hd, mul_comm, starPsi_def, starPsiNum_def, ← h]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-! ## Analytic estimates for the reading -/

omit [DecidableEq V] in
private theorem abs_hit_le_one {t : V → ℝ} (ht : IsBias t) (i : V) (τ : Setoid V) :
    |1 - starMiss t i τ| ≤ 1 := by
  obtain ⟨h0, h1⟩ := starMiss_mem_Icc ht i τ
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  exact sub_le_self _ h0

omit [DecidableEq V] in
private theorem abs_hit_average_sub_le {t : V → ℝ} (ht : IsBias t) (i : V)
    (μ ν : Setoid V → ℝ) :
    |(∑ τ, μ τ * (1 - starMiss t i τ)) - (∑ τ, ν τ * (1 - starMiss t i τ))| ≤
      l1Norm (μ - ν) := by
  rw [← sum_sub_distrib]
  simp only [← sub_mul]
  exact (abs_sum_mul_le_l1Norm_mul (μ - ν) (abs_hit_le_one ht i)).trans_eq (mul_one _)

omit [DecidableEq V] in
private theorem abs_hit_average_change_le {t t' : V → ℝ} (ht : IsBias t) (ht' : IsBias t')
    (i : V) (μ : Setoid V → ℝ) :
    |(∑ τ, μ τ * (1 - starMiss t i τ)) - (∑ τ, μ τ * (1 - starMiss t' i τ))| ≤
      l1Norm μ * ∑ j, |t j - t' j| := by
  rw [← sum_sub_distrib]
  simp only [← mul_sub, sub_sub_sub_cancel_left]
  refine abs_sum_mul_le_l1Norm_mul μ fun τ => ?_
  rw [abs_sub_comm]
  exact abs_starMiss_sub_le ht ht' i τ

/-- Stability of the whole reading under rate errors, for observed mass of norm at most one. -/
theorem abs_starPsi_sub_le (S : Finset V) {t t' : V → ℝ} (ht : IsBias t) (ht' : IsBias t')
    (hT : ∑ i, t i ≤ 1 / 4) (hT' : ∑ i, t' i ≤ 1 / 4)
    {lam : Setoid V → ℝ} (hlam : l1Norm lam ≤ 1) :
    |starPsi S t lam - starPsi S t' lam| ≤ 10 * (S.card : ℝ) * ∑ i, |t i - t' i| := by
  let η := (starMat t)⁻¹ *ᵥ lam
  let η' := (starMat t')⁻¹ *ᵥ lam
  let d := ∑ j, |t j - t' j|
  have hd : 0 ≤ d := sum_nonneg fun _ _ => abs_nonneg _
  have hdiff : l1Norm (η - η') ≤ 8 * d :=
    (l1Norm_starMat_inv_sub_le ht ht' hT hT' lam).trans
      (mul_le_of_le_one_right (by positivity) hlam)
  have hη' : l1Norm η' ≤ 2 := (l1Norm_starMat_inv_mulVec_le ht' hT' lam).trans
    (mul_le_of_le_one_right zero_le_two hlam)
  rw [starPsi_def, starPsi_def, ← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _i ∈ S, 10 * d) ?_ ?_)
  · refine sum_le_sum fun i _ => ?_
    refine (abs_sub_le _ (∑ τ, η' τ * (1 - starMiss t i τ)) _).trans ?_
    exact (add_le_add ((abs_hit_average_sub_le ht i η η').trans hdiff)
      ((abs_hit_average_change_le ht ht' i η').trans
        (mul_le_mul_of_nonneg_right hη' hd))).trans_eq (by ring)
  · rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (S.card : ℝ)]

/-- The predicted total number of hits is at most twice the number of terminals times
 the total arm rate, for any observed vector of absolute mass at most one. -/
theorem starPsi_le_two_card_mul_sum (t : V → ℝ) (ht : IsBias t) (hT4 : ∑ i, t i ≤ 1 / 4)
    (lam : Setoid V → ℝ) (hlam : l1Norm lam ≤ 1) :
    starPsi univ t lam ≤ 2 * (Fintype.card V : ℝ) * ∑ i, t i := by
  have hinv : l1Norm ((starMat t)⁻¹ *ᵥ lam) ≤ 2 :=
    (l1Norm_starMat_inv_mulVec_le ht hT4 lam).trans (mul_le_of_le_one_right zero_le_two hlam)
  rw [starPsi_def]
  refine le_trans (b := ∑ _i : V, 2 * ∑ j, t j) (sum_le_sum fun i _ => ?_) ?_
  · refine (le_abs_self _).trans ((abs_sum_mul_le_l1Norm_mul _ (b := ∑ j, t j) ?_).trans ?_)
    · intro τ
      rw [abs_of_nonneg (sub_nonneg.mpr (starMiss_mem_Icc ht i τ).2)]
      exact one_sub_starMiss_le_sum ht i τ
    · exact mul_le_mul_of_nonneg_right hinv (sum_nonneg fun i _ => (ht i).1)
  · rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_comm (Fintype.card V : ℝ)]

/-! ## Effect of prior contacts on the terminal trace -/

omit [Fintype V] [DecidableEq V] in
private theorem le_block_range_some_of_no_contact {σ : Setoid (Option V)}
    (h : ¬∃ i : V, σ none (some i)) : σ ≤ Setoid.block (Set.range some) := by
  intro x y hxy
  rw [Setoid.block_rel]
  cases x with
  | none =>
    cases y with
    | none => exact .inl rfl
    | some i => exact (h ⟨i, hxy⟩).elim
  | some i =>
    cases y with
    | none => exact (h ⟨i, σ.symm' hxy⟩).elim
    | some j => exact .inr ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩

/-- Prior contacts affect the terminal trace only when a new arm opens. This bound does
not require that the total rate be small. -/
theorem l1Norm_star_trace_sub_le {ρ : Setoid (Option V) → ℝ} (hnn : ∀ σ, 0 ≤ ρ σ)
    {t : V → ℝ} (ht : IsBias t) :
    l1Norm (lawComap some (lawJoin ρ (starCenterLaw t)) - starOp t (lawComap some ρ)) ≤
      2 * (∑ i, t i) * lawProb ρ {σ | ∃ v : V, σ none (some v)} := by
  have h := l1Norm_lawComap_lawJoin_sub_le some hnn (starCenterLaw_nonneg ht)
    (sum_starCenterLaw t) (E := {σ | ∃ v : V, σ none (some v)})
    (fun _ hσ => le_block_range_some_of_no_contact hσ)
  rw [lawComap_some_starCenterLaw] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (lawProb_nonneg hnn _))
  exact mul_le_mul_of_nonneg_left (sub_le_comm.mp (one_sub_sum_le_starCenterLaw_bot ht))
    zero_le_two

/-- For total arm rate `T` at most a quarter and pre-contact mass `xi`, the recovery
error is at most `4 T xi`. No normalization of the initial nonnegative measure is needed. -/
theorem l1Norm_star_precontact_le {ρ_pre : Setoid (Option V) → ℝ}
    (hnn : ∀ σ, 0 ≤ ρ_pre σ) {t : V → ℝ} (ht : IsBias t) (hT : ∑ i, t i ≤ 1 / 4) :
    let ρ_post := lawJoin ρ_pre (starCenterLaw t)
    let lam := lawComap Option.some ρ_post
    let eta := lawComap Option.some ρ_pre
    let xi := lawProb ρ_pre {σ | ∃ v : V, σ none (some v)}
    l1Norm ((starMat t)⁻¹ *ᵥ lam - eta) ≤ 4 * (∑ i, t i) * xi := by
  intro ρ_post lam eta xi
  refine (l1Norm_inv_mulVec_sub_le ht hT lam eta).trans ?_
  exact (mul_le_mul_of_nonneg_left (l1Norm_star_trace_sub_le hnn ht) zero_le_two).trans_eq
    (by ring)

/-! ## Conditional centre readings -/

open scoped Classical in
private theorem no_hit_iff (σ : Setoid (Option V)) (z : V) (ω : V → Bool)
    (hz : ¬σ none (some z)) :
    ¬(σ ⊔ Setoid.block (insert none ((univ.filter fun i => ω i = true).image some :
      Set (Option V)))) none (some z) ↔
      ∀ i ∈ univ.filter (fun i => σ (some i) (some z)), ω i = false := by
  rw [Setoid.sup_block_iff]
  constructor
  · intro h i hi
    by_contra! hw
    have ho : ω i = true := Bool.eq_true_of_not_eq_false hw
    exact h (.inr ⟨⟨none, Set.mem_insert _ _, σ.refl' _⟩,
      ⟨some i, Set.mem_insert_of_mem _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, ho⟩)),
        (mem_filter.mp hi).2⟩⟩)
  · intro h hh
    obtain ⟨_, j, hj, hjz⟩ := hh.resolve_left hz
    rcases Set.mem_insert_iff.mp hj with rfl | hj
    · exact hz hjz
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact Bool.false_ne_true ((h i (mem_filter.mpr ⟨mem_univ _, hjz⟩)).symm.trans
        (mem_filter.mp hi).2)

open scoped Classical in
private theorem conditional_hit (t : V → ℝ) (σ : Setoid (Option V)) (z : V) :
    ∑ τ, starCenterLaw t τ * {π : Setoid (Option V) | π none (some z)}.indicator 1 (σ ⊔ τ) =
      if σ none (some z) then 1 else 1 - starMiss t z (σ.comap some) := by
  by_cases hz : σ none (some z)
  · have h (τ : Setoid (Option V)) : (σ ⊔ τ) none (some z) :=
      (show σ ≤ σ ⊔ τ from le_sup_left) hz
    simp only [ite_eq_left hz, Set.indicator_apply, Set.mem_ofPred_eq, h, ite_true, Pi.one_apply,
      mul_one, sum_starCenterLaw]
  rw [ite_eq_right hz, starCenterLaw_eq_pushMass, sum_pushMass_mul, starMiss_apply,
    ← bernProb_forall_mem_false, ← bernProb_compl, bernProb_def, bernExp]
  refine sum_congr rfl fun ω _ => congrArg (bernWeight t ω * ·) ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_compl_iff, Pi.one_apply,
    Setoid.comap_rel, ← no_hit_iff σ z ω hz, not_not]

/-- A fresh star misses the block of `z` with the probability in the first sum. The actual
centre misses `z` only if it also had no previous contact with that block. -/
theorem one_sub_connProb_lawJoin_starCenterLaw (ρ : Setoid (Option V) → ℝ)
    (hsum : ∑ σ, ρ σ = 1) (t : V → ℝ) (z : V) :
    1 - connProb (lawJoin ρ (starCenterLaw t)) none (some z) =
      (∑ τ, lawComap some ρ τ * starMiss t z τ) -
      ∑ σ, {π : Setoid (Option V) | π none (some z)}.indicator ρ σ *
        starMiss t z (σ.comap some) := by
  classical
  rw [connProb_def, lawProb_eq_sum_mul, sum_lawJoin_mul, sum_lawComap_mul]
  conv_lhs => lhs; rw [← hsum]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun σ _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [conditional_hit]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs
  · rw [mul_one, sub_self, sub_self]
  · rw [mul_sub, mul_one, sub_sub_cancel, zero_mul, sub_zero]

/-! ## Soundness of calibration -/

private theorem precontact_gain {ρ : Setoid (Option V) → ℝ} (hnn : ∀ σ, 0 ≤ ρ σ)
    (hsum : ∑ σ, ρ σ = 1) {t : V → ℝ} (ht : IsBias t) (z : V) :
    (1 - ∑ i, t i) * connProb ρ none (some z) ≤
      connProb (lawJoin ρ (starCenterLaw t)) none (some z) -
        ∑ τ, lawComap some ρ τ * (1 - starMiss t z τ) := by
  have h := one_sub_connProb_lawJoin_starCenterLaw ρ hsum t z
  have hgain : (1 - ∑ i, t i) * connProb ρ none (some z) ≤
      ∑ σ, {π : Setoid (Option V) | π none (some z)}.indicator ρ σ *
        starMiss t z (σ.comap some) := by
    rw [connProb_def, lawProb_def, mul_comm, Finset.sum_mul]
    exact sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
      (sub_le_comm.mp (one_sub_starMiss_le_sum ht z (σ.comap some)))
      (Set.indicator_nonneg (fun i _ => hnn i) σ)
  simp only [mul_sub, mul_one, sum_sub_distrib, sum_lawComap, hsum]
  linarith only [h, hgain]

private theorem calibration_gap {ρ : Setoid (Option V) → ℝ} (hnn : ∀ σ, 0 ≤ ρ σ)
    (hsum : ∑ σ, ρ σ = 1) {t : V → ℝ} (ht : IsBias t) (hT : ∑ i, t i ≤ 1 / 4) (z : V) :
    let post := lawJoin ρ (starCenterLaw t)
    let lam := lawComap some post
    let ell := lawProb ρ {σ | ∃ i : V, σ none (some i)}
    (1 - ∑ i, t i) * connProb ρ none (some z) - 4 * (∑ i, t i) * ell ≤
      connProb post none (some z) - ∑ τ, ((starMat t)⁻¹ *ᵥ lam) τ * (1 - starMiss t z τ) := by
  intro post lam ell
  have herr := (abs_hit_average_sub_le ht z ((starMat t)⁻¹ *ᵥ lam) (lawComap some ρ)).trans
    (l1Norm_star_precontact_le hnn ht hT)
  have h := sub_le_sub (precontact_gain hnn hsum ht z) ((le_abs_self _).trans herr)
  rwa [sub_sub_sub_cancel_right] at h

private theorem half_le_gap {T m ell : ℝ} (hm : 1 ≤ m) (hT : T ≤ 1 / (16 * m))
    (hT4 : T ≤ 1 / 4) (he : 0 ≤ ell) :
    ell / 2 ≤ (1 - T) * ell - m * (4 * T * ell) := by
  rw [← mul_assoc, ← sub_mul, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right ?_ he
  have hmpos : 0 < m := zero_lt_one.trans_le hm
  have hprod := (le_div_iff₀ (show 0 < 16 * m by positivity)).mp hT
  linarith only [hT4, hprod]

/-- **Calibration soundness.** At total rate at most `1 / (16 |V|)`, the excess of the
observed number of contacts over the prediction is at least half the probability that
the centre was connected to any terminal before the star was added. -/
theorem starPsi_calibration_sound [Nonempty V] {ρ_pre : Setoid (Option V) → ℝ}
    (hnn : ∀ σ, 0 ≤ ρ_pre σ) (hsum : ∑ σ, ρ_pre σ = 1)
    {t : V → ℝ} (ht : IsBias t) (hT : ∑ i, t i ≤ 1 / (16 * (Fintype.card V : ℝ))) :
    let ρ_post := lawJoin ρ_pre (starCenterLaw t)
    let lam := lawComap Option.some ρ_post
    let ell := lawProb ρ_pre {σ | ∃ i : V, σ none (some i)}
    ell / 2 ≤ (∑ i : V, connProb ρ_post none (some i)) - starPsi univ t lam := by
  intro ρ_post lam ell
  have hm : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.mpr Fintype.card_pos
  have hT4 : ∑ i, t i ≤ 1 / 4 :=
    hT.trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [hm]))
  have hu : ell ≤ ∑ i, connProb ρ_pre none (some i) := by
    have h := lawProb_iUnion_le hnn (fun i : V => {σ | σ none (some i)})
    simpa only [ell, connProb_def, Set.iUnion_ofPred] using h
  have hgap := sum_le_sum (s := univ) fun z _ => calibration_gap hnn hsum ht hT4 z
  rw [sum_sub_distrib, ← Finset.mul_sum, sum_const, card_univ, nsmul_eq_mul,
    sum_sub_distrib] at hgap
  refine (half_le_gap hm hT hT4 (show 0 ≤ ell from lawProb_nonneg hnn _)).trans ?_
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hu
    (sub_nonneg.mpr (hT4.trans (by norm_num)))) le_rfl) hgap

end Percolation.BondPair
