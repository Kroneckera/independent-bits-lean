/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteStars.TagAgreement

/-!
# The common all-off background

The partition of the old terminals with all arms off gives one background law. Its variation
distance to the original partition law is controlled uniformly in the tag choices. See
`GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteStars

variable {h lL lR N : ℕ} {T V E : Type*}

open Classical in
/-- Total-variation distance between the `sd.V` pushforward of `ce.obsLaw` and its all-off
background law `bg` is bounded by `N² r`. -/
private lemma tv_ce_bg_le [DecidableEq T]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate) :
    let projV (y : PortObs (2 * h) sd.probeL) : Setoid sd.V :=
      y.snd.comap fun v : sd.V => .inl ⟨v.val, mem_union_left _ (mem_union_left _ v.property)⟩
    let μce (π : Setoid sd.V) : ℝ :=
      ∑ y ∈ univ.filter (fun y => projV y = π), ce.obsLaw y
    let bg (π : Setoid sd.V) : ℝ :=
      ce.envExp fun z => if projV (ce.obs z (fun _ => false)) = π then 1 else 0
    (1 / 2 : ℝ) * ∑ π : Setoid sd.V, |μce π - bg π| ≤ (N : ℝ) ^ 2 * r := by
  dsimp only
  set projV : PortObs (2 * h) sd.probeL → Setoid sd.V :=
    fun y => y.snd.comap fun v : sd.V =>
      .inl ⟨v.val, mem_union_left _ (mem_union_left _ v.property)⟩
  set μce : Setoid sd.V → ℝ :=
    fun π => ∑ y ∈ univ.filter (fun y => projV y = π), ce.obsLaw y
  set bg : Setoid sd.V → ℝ :=
    fun π => ce.envExp fun z => if projV (ce.obs z (fun _ => false)) = π then 1 else 0
  have hμce_eq : ∀ π : Setoid sd.V,
      μce π = ce.exp (fun y => if projV y = π then 1 else 0) := fun π => by
    rw [← ce.sum_obsLaw_mul]
    simp only [μce, mul_ite, mul_one, mul_zero, sum_filter]
  have hper : ∀ π : Setoid sd.V,
      |μce π - bg π| ≤ ce.envExp (fun z => bernExp (ce.siteBias z) fun σ =>
        |(if projV (ce.obs z σ) = π then (1 : ℝ) else 0) -
         (if projV (ce.obs z (fun _ => false)) = π then 1 else 0)|) := fun π => by
    have hsub : μce π - bg π = ce.envExp (fun z => bernExp (ce.siteBias z) fun σ =>
        (if projV (ce.obs z σ) = π then (1 : ℝ) else 0) -
        (if projV (ce.obs z (fun _ => false)) = π then 1 else 0)) := by
      rw [hμce_eq π]
      simp only [ContactExperiment.exp, ContactExperiment.condExp, bg, ← ce.envExp_sub]
      refine congrArg ce.envExp (funext fun z => ?_)
      rw [bernExp_sub, bernExp_const]
    rw [hsub]
    refine (ce.abs_envExp_le _).trans (ce.envExp_mono fun z => ?_)
    rw [bernExp, bernExp]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
    rw [abs_mul, abs_of_nonneg (bernWeight_nonneg (ce.isBias_siteBias z) σ)]
  have hsum_swap : ∑ π : Setoid sd.V, ce.envExp (fun z => bernExp (ce.siteBias z) fun σ =>
        |(if projV (ce.obs z σ) = π then (1 : ℝ) else 0) -
         (if projV (ce.obs z (fun _ => false)) = π then 1 else 0)|) =
      ce.envExp (fun z => bernExp (ce.siteBias z) fun σ =>
        ∑ π : Setoid sd.V,
          |(if projV (ce.obs z σ) = π then (1 : ℝ) else 0) -
           (if projV (ce.obs z (fun _ => false)) = π then 1 else 0)|) := by
    simp only [ContactExperiment.envExp_apply, bernExp, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_comm]
  have hpw : ∀ (z : ce.Env) (σ : ce.SiteIdx z → Bool),
      (∑ π : Setoid sd.V,
        |(if projV (ce.obs z σ) = π then (1 : ℝ) else 0) -
         (if projV (ce.obs z (fun _ => false)) = π then 1 else 0)|) ≤
      2 * (if ∃ i : Fin (2 * h), (ce.obs z σ).fst i = true then (1 : ℝ) else 0) := fun z σ => by
    by_cases hex : ∃ i : Fin (2 * h), (ce.obs z σ).fst i = true
    · rw [ite_eq_left hex, mul_one]
      calc ∑ π : Setoid sd.V,
            |(if projV (ce.obs z σ) = π then (1 : ℝ) else 0) -
             (if projV (ce.obs z (fun _ => false)) = π then 1 else 0)|
          ≤ ∑ π : Setoid sd.V,
            ((if projV (ce.obs z σ) = π then (1 : ℝ) else 0) +
             (if projV (ce.obs z (fun _ => false)) = π then 1 else 0)) :=
            sum_le_sum fun π _ => by split_ifs <;> norm_num
        _ = 2 := by rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]; simp; norm_num
    · rw [ite_eq_right hex, mul_zero]
      have hσ0 : σ = fun _ => false := funext fun ⟨i, s⟩ => by
        by_contra ht
        have htr : σ ⟨i, s⟩ = true := Bool.eq_true_of_not_eq_false ht
        exact hex ⟨i, by simpa [ContactExperiment.obs] using
          (show ∃ s, σ ⟨i, s⟩ = true from ⟨s, htr⟩)⟩
      rw [hσ0]; simp
  have hfire : ce.exp (fun y => if ∃ i : Fin (2 * h), y.fst i = true then (1 : ℝ) else 0) ≤
      (N : ℝ) ^ 2 * r := by
    have h1 := ce_exp_guards ce
      (fun g => if ∃ i : Fin (2 * h), g i = true then (1 : ℝ) else 0)
    have h2 : bernExp sd.halfRate
          (fun g => if ∃ i : Fin (2 * h), g i = true then (1 : ℝ) else 0) =
        1 - ∏ i : Fin (2 * h), (1 - sd.halfRate i) := by
      rw [← bernExp_exists_true sd.halfRate univ]
      refine bernExp_congr _ fun g => ?_
      by_cases hg : ∃ i : Fin (2 * h), g i = true <;> simp [hg]
    rw [h1, h2]
    have hprod := prod_one_sub_ge_one_sub_sum univ sd.halfRate
      (fun i _ => (hp.isBias_halfRate i).1) (fun i _ => (hp.isBias_halfRate i).2)
    have hsum : ∑ i : Fin (2 * h), sd.halfRate i ≤ (N : ℝ) ^ 2 * r := by
      calc ∑ i : Fin (2 * h), sd.halfRate i
          ≤ ∑ _i : Fin (2 * h), ((N : ℝ) * r) :=
            sum_le_sum fun i _ => (hp.halfRate_mem i).2
        _ = ((2 * h : ℕ) : ℝ) * ((N : ℝ) * r) := by simp
        _ ≤ (N : ℝ) * ((N : ℝ) * r) := by
            have h2h : ((2 * h : ℕ) : ℝ) ≤ N := by
              push_cast; linarith only [hp.nine_h_le_N]
            exact mul_le_mul_of_nonneg_right h2h (mul_nonneg (Nat.cast_nonneg N) hp.r_pos.le)
        _ = (N : ℝ) ^ 2 * r := by ring
    linarith only [hprod, hsum]
  have htot := (sum_le_sum fun π _ => hper π).trans_eq hsum_swap
  have hstep := htot.trans (ce.envExp_mono fun z =>
    bernExp_mono (ce.isBias_siteBias z) fun σ => hpw z σ)
  have h2eq : ce.envExp (fun z => bernExp (ce.siteBias z) fun σ =>
      2 * (if ∃ i : Fin (2 * h), (ce.obs z σ).fst i = true then (1 : ℝ) else 0)) =
      2 * ce.exp (fun y => if ∃ i : Fin (2 * h), y.fst i = true then (1 : ℝ) else 0) := by
    simp only [ContactExperiment.exp, ContactExperiment.condExp, ← bernExp_const_mul,
      ← ce.envExp_const_mul]
  rw [h2eq] at hstep
  linarith only [hstep, hfire]

open Classical in
/-- Total-variation coupling between the original connectivity on `sd.V` and the all-off
background law `bg` of `ce` (`≤ 4 N² r`). -/
lemma star_tv_bg_bound [Finite T] [DecidableEq T] [Fintype E] [DecidableEq E]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G : Network V E) (f : T → V) {p : E → ℝ} (_hp_bias : IsBias p)
    (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate)
    (hTV : (1 / 2 : ℝ) * ∑ y : PortObs (2 * h) sd.probeL,
      |sd.toPortMonitorData.toPortTriple.obsLaw G f p y - ce.obsLaw y| ≤ 2 * ε ^ 6) :
    let projV (y : PortObs (2 * h) sd.probeL) : Setoid sd.V :=
      y.snd.comap fun v : sd.V => .inl ⟨v.val, mem_union_left _ (mem_union_left _ v.property)⟩
    let bg (π : Setoid sd.V) : ℝ :=
      ce.envExp fun z => if projV (ce.obs z (fun _ => false)) = π then 1 else 0
    (1 / 2 : ℝ) * ∑ π : Setoid sd.V,
      |bernProb p {ω | (G.conn ω).comap (fun v : sd.V => f v.val) = π} - bg π| ≤
        4 * (N : ℝ) ^ 2 * r := by
  dsimp only
  set pm := sd.toPortMonitorData
  set projV : PortObs (2 * h) sd.probeL → Setoid sd.V :=
    fun y => y.snd.comap fun v : sd.V =>
      .inl ⟨v.val, mem_union_left _ (mem_union_left _ v.property)⟩
  set bg : Setoid sd.V → ℝ :=
    fun π => ce.envExp fun z => if projV (ce.obs z (fun _ => false)) = π then 1 else 0
  let μG (π : Setoid sd.V) : ℝ :=
    bernProb p {ω | (G.conn ω).comap (fun v : sd.V => f v.val) = π}
  let μce (π : Setoid sd.V) : ℝ :=
    ∑ y ∈ univ.filter (fun y => projV y = π), ce.obsLaw y
  have hμG_eq : ∀ π : Setoid sd.V,
      μG π = ∑ y ∈ univ.filter (fun y => projV y = π), pm.toPortTriple.obsLaw G f p y := fun π => by
    dsimp [μG]
    rw [bernProb_def]
    simp only [PortTriple.obsLaw, bernProb_def, bernExp]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [← mul_sum]
    congr 1
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    let y₀ : PortObs (2 * h) sd.probeL := pm.toPortTriple.obs G f ω
    have hproj : projV y₀ = (G.conn ω).comap (fun v : sd.V => f v.val) := rfl
    have hsum_congr : ∑ x ∈ univ.filter (fun y => projV y = π),
          (if pm.toPortTriple.obs G f ω = x then (1 : ℝ) else 0) =
        ∑ y ∈ univ.filter (fun y => projV y = π), (if y₀ = y then (1 : ℝ) else 0) :=
      sum_congr rfl fun y _ => by
        by_cases h : y₀ = y
        · have h' : pm.toPortTriple.obs G f ω = y := h
          rw [ite_eq_left h', ite_eq_left h]
        · have h' : pm.toPortTriple.obs G f ω ≠ y := h
          rw [ite_eq_right h', ite_eq_right h]
    rw [hsum_congr]
    by_cases hπ : (G.conn ω).comap (fun v : sd.V => f v.val) = π
    · rw [ite_eq_left hπ, sum_eq_single y₀]
      · simp
      · intro y _ hne; simp [Ne.symm hne]
      · intro hnm; exact absurd (mem_filter.2 ⟨mem_univ y₀, hproj.trans hπ⟩) hnm
    · rw [ite_eq_right hπ]
      symm; refine sum_eq_zero fun y hy => ?_
      have hne : y₀ ≠ y := fun hEq =>
        hπ (hproj.symm.trans (hEq ▸ (mem_filter.1 hy).2))
      simp [hne]
  have hTV1 : (1 / 2 : ℝ) * ∑ π : Setoid sd.V, |μG π - μce π| ≤ 2 * ε ^ 6 := by
    have hrew : ∑ π : Setoid sd.V, |μG π - μce π| =
        ∑ π : Setoid sd.V, |(∑ y ∈ univ.filter (fun y => projV y = π),
          pm.toPortTriple.obsLaw G f p y) -
          (∑ y ∈ univ.filter (fun y => projV y = π), ce.obsLaw y)| :=
      sum_congr rfl fun π _ => by rw [hμG_eq π]
    rw [hrew]
    exact (tv_pushforward_le projV _ _).trans hTV
  have hTV2 : (1 / 2 : ℝ) * ∑ π : Setoid sd.V, |μce π - bg π| ≤ (N : ℝ) ^ 2 * r :=
    tv_ce_bg_le sd hp ce
  -- 3. Combine by triangle inequality
  have htri : ∑ π : Setoid sd.V, |μG π - bg π| ≤
      (∑ π : Setoid sd.V, |μG π - μce π|) + (∑ π : Setoid sd.V, |μce π - bg π|) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun π _ => abs_sub_le _ _ _
  have he6_le : 2 * ε ^ 6 ≤ (N : ℝ) ^ 2 * r := by
    have he1 : ε ^ 6 ≤ ε := by
      simpa only [pow_one] using hp.eps_pow_le (show 1 ≤ 6 by norm_num)
    have hN2 : (2 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hp.N_ge_100]
    nlinarith only [he1, hp.eps_le_r, hN2, hp.r_pos]
  have hN2r_nn : 0 ≤ (N : ℝ) ^ 2 * r := mul_nonneg (sq_nonneg _) hp.r_pos.le
  change (1 / 2 : ℝ) * ∑ π : Setoid sd.V, |μG π - bg π| ≤ 4 * (N : ℝ) ^ 2 * r
  linarith only [htri, hTV1, hTV2, he6_le, hN2r_nn]

end Percolation.SiteStars
