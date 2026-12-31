/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.HitCovariance
public import Percolation.Tools.Analysis.LogConvex

/-!
# Uniform costs of probe incidences

The pair bounds absorb the entropy loss and the inverse anchor mass into a fractional
power of the scale. The discrepancy between local activity and a terminal hit controls
the miss products, weak rates and conditional loss.

See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

variable {C : SerialChain (Fin 6)} {μ : Setoid (Fin 8) → ℝ}

/-- The anchor lower bound absorbs the cost of three inverse anchor factors. -/
private theorem anchor_cube (hC : chainLawEight C = μ) (H : StageHyp μ (1 / 16)) :
    ratioRho μ ^ (1 / 8 : ℝ) ≤ massA μ ^ 3 := by
  have h := H.rho_le_pow.trans (pow_le_pow_of_le_one H.massA_pos.le
    (massA_le_one_of_chain hC) (show 24 ≤ 100 by omega))
  refine (Real.rpow_le_rpow H.rho_pos.le h (by norm_num : (0 : ℝ) ≤ 1 / 8)).trans_eq ?_
  rw [← Real.rpow_natCast (massA μ) 24, ← Real.rpow_mul H.massA_pos.le,
    ← Real.rpow_natCast (massA μ) 3]
  congr 1; norm_num

private theorem entropy_at_scale {ρ δ M : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1)
    (hδ : 0 ≤ δ) (hd : δ ≤ M) (hm : ρ ^ 10 ≤ M) :
    Real.negMulLog δ ≤ 81 * ρ ^ (-1 / 8 : ℝ) * M := by
  have hM := hδ.trans hd
  have hr : 1 ≤ ρ ^ (-1 / 8 : ℝ) := by
    rw [← Real.rpow_zero ρ]; exact Real.rpow_le_rpow_of_exponent_ge hρ h1 (by norm_num)
  rcases hδ.eq_or_lt with rfl | hpos
  · rw [Real.negMulLog_zero]; positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos (pow_pos hρ 10) hpos)
  have ht := mul_le_mul_of_nonneg_left hlog hpos.le
  rw [Real.log_div (pow_pos hρ 10).ne' hpos.ne', Real.log_pow, mul_sub δ (_ / δ),
    mul_div_cancel₀ _ hpos.ne'] at ht
  have hlogρ := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hρ (-1 / 8 : ℝ))
  rw [Real.log_rpow hρ] at hlogρ
  have hb : -10 * Real.log ρ ≤ 80 * ρ ^ (-1 / 8 : ℝ) := by linarith only [hlogρ]
  have hmul := (mul_le_mul_of_nonneg_right hb hpos.le).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))
  rw [Real.negMulLog]
  push_cast at ht
  linarith only [ht, hmul, hpos, hm, le_mul_of_one_le_left hM hr]

/-- A single ordered pair, normalized by the number of weak endpoints. -/
private theorem pair_bound (hC : chainLawEight C = μ) (H : StageHyp μ (1 / 16))
    {i j : Fin 6} (hij : i ≠ j) :
    (∑ z, (C.stages z).freePairProb i j) + (∑ z, (C.stages z).hitCov i j) ≤
      1308 * ratioRho μ ^ (7 / 4 : ℝ) * scaleH μ ^ (weakWeight i + weakWeight j) := by
  let A := massA μ
  let ρ := ratioRho μ
  let h := scaleH μ
  let w := weakWeight i + weakWeight j
  let M := 4 * ρ ^ 2 * h ^ w / A
  let L := ∑ z, (C.stages z).freePairProb i j
  let V := ∑ z, (C.stages z).hitCov i j
  have ha : 0 < A := H.massA_pos
  have ha1 : A ≤ 1 := massA_le_one_of_chain hC
  have hr : 0 < ρ := H.rho_pos
  have hr1 : ρ ≤ 1 := H.rho_le.trans (by norm_num)
  have hh : 0 < h := H.scale_pos
  have hL : 0 ≤ L := sum_nonneg fun z _ => bernProb_nonneg (C.stages z).isBias _
  have hLM : L ≤ M := (sum_freePairProb_le hC ha i j).trans
    (div_le_div_of_nonneg_right (H.exactPair_le i j hij) ha.le)
  have hm : ρ ^ 10 ≤ M := by
    have hw : w ≤ 2 := by unfold w weakWeight; split_ifs <;> omega
    calc ρ ^ 10 = ρ ^ 2 * h ^ 2 := by change ρ ^ 10 = ρ ^ 2 * (ρ ^ 4) ^ 2; ring
      _ ≤ ρ ^ 2 * h ^ w := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hh.le (pow_le_one₀ hr.le hr1) hw) (sq_nonneg ρ)
      _ ≤ M := by
        unfold M
        rw [le_div_iff₀ ha]
        exact (mul_le_of_le_one_right (by positivity) ha1).trans (by
          rw [mul_assoc 4]; exact le_mul_of_one_le_left (by positivity) (by norm_num))
  obtain ⟨δ, hd0, hd, hv⟩ := sum_hitCov_le_wired_entropy hC ha hij
  have he := entropy_at_scale hr hr1 hd0 (hd.trans hLM) hm
  have hr8 : 1 ≤ ρ ^ (-1 / 8 : ℝ) := by
    rw [← Real.rpow_zero ρ]; exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)
  have hstep : A ^ 2 * (L + V) ≤ 327 * ρ ^ (-1 / 8 : ℝ) * M := by
    have hl := hLM.trans (le_mul_of_one_le_left (hL.trans hLM) hr8)
    have hla := mul_le_of_le_one_left hL (pow_le_one₀ ha.le ha1 (n := 2))
    change A ^ 2 * V ≤ 4 * Real.negMulLog δ + 2 * L at hv
    linarith only [he, hl, hla, hv]
  have hex : ρ ^ (-1 / 8 : ℝ) * ρ ^ 2 = ρ ^ (7 / 4 : ℝ) * ρ ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; norm_num
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  refine hstep.trans ?_
  calc 327 * ρ ^ (-1 / 8 : ℝ) * M =
        1308 * (ρ ^ (-1 / 8 : ℝ) * ρ ^ 2) * h ^ w / A := by unfold M; ring
    _ ≤ 1308 * (ρ ^ (7 / 4 : ℝ) * A ^ 3) * h ^ w / A := by
      rw [hex]; gcongr; exact anchor_cube hC H
    _ = A ^ 2 * (1308 * ρ ^ (7 / 4 : ℝ) * h ^ w) := by field_simp

private theorem activity_bounds (hC : chainLawEight C = μ) (H : StageHyp μ (1 / 16)) (i : Fin 6) :
    let J := bernProb C.toBias {ω | chainLocalActivity C i ω}
    J ≤ 4 * scaleH μ ^ weakWeight i ∧
      J - probeHitProb μ i ≤ 4 * scaleH μ ^ weakWeight i * ratioRho μ ^ 2 := by
  intro J
  have hj : 0 ≤ J := bernProb_nonneg C.isBias_toBias _
  have hp : probeHitProb μ i ≤ 2 * scaleH μ ^ weakWeight i := by
    rcases probe_eq_weak_or_screen i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [weakWeight_weakProbe, pow_one]; exact H.weak_hit_le k
    · rw [weakWeight_screenProbe, pow_zero, mul_one, probeHitProb_eq_bernProb hC]
      exact (bernProb_le_one C.isBias_toBias _).trans (by norm_num)
  have hgap := localActivity_gap hC H.massA_pos i
  have hs : ratioRho μ ^ 2 ≤ 1 / 2 := (pow_le_pow_left₀ H.rho_pos.le H.rho_le 2).trans
    (by norm_num)
  have h : J ≤ 4 * scaleH μ ^ weakWeight i := by
    linarith only [hgap, hp, mul_le_mul_of_nonneg_left hs hj]
  exact ⟨h, hgap.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩

private theorem hit_union_prob (C : SerialChain (Fin 6)) (i : Fin 6) :
    bernProb C.toBias {ω | ∃ z : Fin C.len, (C.stages z).hitsEnd i (fun e => ω ⟨z, e⟩)} =
      1 - C.qHat i := by
  rw [SerialChain.qHat, ← prob_no_hits, ← bernProb_compl]; congr 1; ext; simp

private theorem hit_union_le_activity (C : SerialChain (Fin 6)) (i : Fin 6) :
    1 - C.qHat i ≤ bernProb C.toBias {ω | chainLocalActivity C i ω} := by
  rw [← hit_union_prob]; exact bernProb_mono C.isBias_toBias fun _ ⟨z, hz⟩ => ⟨z, .inl hz⟩

private theorem miss_error (hC : chainLawEight C = μ) (H : StageHyp μ (1 / 16)) (i : Fin 6) :
    |probeMissProb μ i - C.qHat i| ≤ 8000 * scaleH μ ^ weakWeight i * ratioRho μ ^ (7 / 4 : ℝ) := by
  let J := {ω | chainLocalActivity C i ω}
  let Y := {ω : C.Edge → Bool | ∃ z : Fin C.len, (C.stages z).hitsEnd i (fun e => ω ⟨z, e⟩)}
  let F (j : Fin 6) := {ω : C.Edge → Bool |
    ∃ z : Fin C.len, (C.stages z).isFreePair i j (fun e => ω ⟨z, e⟩)}
  let t := scaleH μ ^ weakWeight i * ratioRho μ ^ (7 / 4 : ℝ)
  have hr := H.rho_pos
  have hr1 : ratioRho μ ≤ 1 := H.rho_le.trans (by norm_num)
  have hh := H.scale_pos
  have ht : 0 ≤ t := by unfold t; positivity
  have hJF : J ⊆ Y ∪ ⋃ j, F j := by
    rintro ω ⟨z, h | ⟨j, h⟩⟩
    · exact .inl ⟨z, h⟩
    · exact .inr (Set.mem_iUnion.mpr ⟨j, z, h⟩)
  have hf (j : Fin 6) : bernProb C.toBias (F j) ≤ 1308 * t := by
    by_cases he : i = j
    · subst j
      rw [show F i = ∅ from Set.eq_empty_of_forall_notMem fun _ ⟨_, h⟩ => h.1 rfl, bernProb_empty]
      positivity
    have hnn := sum_nonneg (s := univ) fun z _ => hitCov_nonneg C z i j
    refine (prob_some_freePair_le C i j).trans ((le_add_of_nonneg_right hnn).trans
      ((pair_bound hC H he).trans ?_))
    rw [pow_add, ← mul_assoc, show 1308 * t =
      1308 * ratioRho μ ^ (7 / 4 : ℝ) * scaleH μ ^ weakWeight i by unfold t; ring]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hh.le (pow_le_one₀ hr.le hr1))
  have hJ := (bernProb_mono C.isBias_toBias hJF).trans
    ((bernProb_union_le C.isBias_toBias _ _).trans (add_le_add le_rfl
      ((bernProb_iUnion_le C.isBias_toBias F).trans (sum_le_sum fun j _ => hf j))))
  have hy : bernProb C.toBias Y = 1 - C.qHat i := hit_union_prob C i
  rw [hy, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hJ
  have hg : probeHitProb μ i ≤ bernProb C.toBias J := by
    rw [probeHitProb_eq_bernProb hC]; exact bernProb_mono C.isBias_toBias
      (chainGlobalHit_subset_localActivity C i)
  have hρ : ratioRho μ ^ 2 ≤ ratioRho μ ^ (7 / 4 : ℝ) := by
    rw [← Real.rpow_natCast _ 2]; exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)
  have hj := (activity_bounds hC H i).2.trans
    (mul_le_mul_of_nonneg_left hρ (by positivity))
  rw [probeMissProb, abs_le]
  constructor
  · linarith only [hg, hJ, ht]
  · linarith only [hit_union_le_activity C i, hj, ht]

private theorem rate_error (hC : chainLawEight C = μ) (H : StageHyp μ (1 / 16)) (i : Fin 4) :
    |chainLambda C (scaleH μ) i - probeHitProb μ (weakProbe i) / scaleH μ| ≤
      8032 * ratioRho μ ^ (7 / 4 : ℝ) := by
  let k := weakProbe i
  let p (z : Fin C.len) := (C.stages z).hitProb k
  let T := ∑ z, p z
  have hp (z) : p z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨bernProb_nonneg (C.stages z).isBias _, bernProb_le_one (C.stages z).isBias _⟩
  have ht : 0 ≤ T := sum_nonneg fun z _ => (hp z).1
  have hqT : C.qHat k * (1 + T) ≤ 1 := prod_miss_mul_one_add_sum_le p hp
  have hTq : 1 - T ≤ C.qHat k :=
    prod_one_sub_ge_one_sub_sum univ p (fun z _ => (hp z).1) (fun z _ => (hp z).2)
  have hq := (hit_union_le_activity C k).trans (activity_bounds hC H k).1
  rw [weakWeight_weakProbe, pow_one] at hq
  have hh := H.scale_pos
  have hh1 : scaleH μ ≤ 1 / 8 := (pow_le_pow_left₀ H.rho_pos.le H.rho_le 4).trans (by norm_num)
  have hhalf : 1 / 2 ≤ C.qHat k := by linarith only [hq, hh1]
  have hT : T ≤ 8 * scaleH μ := by
    linarith only [hq, hqT, mul_le_mul_of_nonneg_right hhalf ht]
  have he : T - (1 - C.qHat k) ≤ 32 * scaleH μ ^ 2 := by
    linarith only [hqT, mul_le_mul hq hT ht (by positivity)]
  have hmiss := miss_error hC H k
  rw [weakWeight_weakProbe, pow_one, probeMissProb, abs_le] at hmiss
  have hr : scaleH μ ≤ ratioRho μ ^ (7 / 4 : ℝ) := by
    rw [scaleH, ← Real.rpow_natCast _ 4]
    exact Real.rpow_le_rpow_of_exponent_ge H.rho_pos (H.rho_le.trans (by norm_num)) (by norm_num)
  rw [show chainLambda C (scaleH μ) i = T / scaleH μ from (sum_div _ _ _).symm,
    ← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh, abs_le]
  constructor
  · linarith only [hTq, hmiss.1, mul_le_mul_of_nonneg_left hr hh.le, sq_nonneg (scaleH μ)]
  · linarith only [he, hmiss.2, mul_le_mul_of_nonneg_left hr hh.le]

private theorem loss_bound (hC : chainLawEight C = μ) (H : StageHyp μ (1 / 16)) (i : Fin 4) :
    probeHitProb μ (weakProbe i) - hitAndSepOtherProb μ i / sepOtherProb μ i ≥
      bernProb C.toBias {ω | chainLocalActivity C (weakProbe i) ω ∧
        ¬chainGlobalHit C (weakProbe i) ω ∧ chainSepOther C (weakProbe i) ω} / sepOtherProb μ i -
        4 * scaleH μ * ratioRho μ ^ 2 := by
  let k := weakProbe i
  let G := {ω | chainGlobalHit C k ω}
  let J := {ω | chainLocalActivity C k ω}
  let E := {ω | chainSepOther C k ω}
  have hl : IsLowerSet E := fun _ _ h he x y hx hy hr => he x y hx hy (C.toNetwork.conn_mono h hr)
  have hc := bernCov_nonpos C.isBias_toBias
    (isUpperSet_chainLocalActivity C k).monotone_indicator_one hl.antitone_indicator_one
  rw [bernCov_indicator_one, sub_nonpos] at hc
  have hsplit : J ∩ E = (G ∩ E) ∪ {ω | chainLocalActivity C k ω ∧ ¬chainGlobalHit C k ω ∧
      chainSepOther C k ω} := by
    ext ω
    have hs : chainGlobalHit C k ω → chainLocalActivity C k ω :=
      fun hg => chainGlobalHit_subset_localActivity C k hg
    simp only [J, G, E, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  have hp := H.massO_pos.trans_le (massO_le_sepOtherProb (fun π => hC ▸ chainLawEight_nonneg C π) i)
  have hdiv : bernProb C.toBias (J ∩ E) / sepOtherProb μ i ≤ bernProb C.toBias J := by
    rw [div_le_iff₀ hp, sepOtherProb_eq_bernProb hC]; exact hc
  have he : bernProb C.toBias (G ∩ E) = hitAndSepOtherProb μ i :=
    (hitAndSepOtherProb_eq_bernProb hC i).symm
  have hd : Disjoint (G ∩ E) {ω | chainLocalActivity C k ω ∧ ¬chainGlobalHit C k ω ∧
      chainSepOther C k ω} := Set.disjoint_left.mpr fun _ hg hj => hj.2.1 hg.1
  rw [hsplit, bernProb_union_disjoint _ hd, he, add_div] at hdiv
  have hj := (activity_bounds hC H k).2
  rw [weakWeight_weakProbe, pow_one] at hj
  linarith only [hj, hdiv]

/-- Uniform pair costs, miss-product and rate estimates, and the conditional loss bound. -/
theorem stage_costs :
    ∃ (ρ₀ C₁ : ℝ), 0 < ρ₀ ∧ 0 < C₁ ∧
      ∀ {C : SerialChain (Fin 6)} {μ : Setoid (Fin 8) → ℝ},
        chainLawEight C = μ → StageHyp μ ρ₀ →
        (∑ z : Fin C.len, ∑ i : Fin 6, ∑ j : Fin 6,
          if i < j then
            ((C.stages z).freePairProb i j + (C.stages z).hitCov i j) /
              (scaleH μ) ^ (weakWeight i + weakWeight j)
          else 0) ≤ C₁ * (ratioRho μ) ^ (7 / 4 : ℝ) ∧
        (∀ i : Fin 6, |probeMissProb μ i - C.qHat i| ≤
          C₁ * (scaleH μ) ^ (weakWeight i) * (ratioRho μ) ^ (7 / 4 : ℝ)) ∧
        (∀ i : Fin 4,
          |chainLambda C (scaleH μ) i - probeHitProb μ (weakProbe i) / scaleH μ| ≤
            C₁ * (ratioRho μ) ^ (7 / 4 : ℝ)) ∧
        (∀ i : Fin 4,
          probeHitProb μ (weakProbe i) - hitAndSepOtherProb μ i / sepOtherProb μ i ≥
            bernProb C.toBias
              {ω | chainLocalActivity C (weakProbe i) ω ∧ ¬chainGlobalHit C (weakProbe i) ω ∧
                chainSepOther C (weakProbe i) ω} / sepOtherProb μ i -
            C₁ * scaleH μ * (ratioRho μ) ^ 2) := by
  refine ⟨1 / 16, 36 * 1308, by norm_num, by positivity, ?_⟩
  intro C μ hC H
  have hh := H.scale_pos
  have hr := H.rho_pos
  have hn := Real.rpow_nonneg hr.le (7 / 4 : ℝ)
  refine ⟨?_, fun i => (miss_error hC H i).trans ?_, fun i => (rate_error hC H i).trans ?_,
    fun i => le_trans ?_ (loss_bound hC H i)⟩
  · rw [sum_comm]
    refine le_trans (b := ∑ _ : Fin 6, ∑ _ : Fin 6, 1308 * ratioRho μ ^ (7 / 4 : ℝ))
      (sum_le_sum fun i _ => ?_) ?_
    · rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte, ← sum_div, sum_add_distrib]
        exact (div_le_iff₀ (pow_pos hh _)).mpr (pair_bound hC H hij.ne)
      · simp only [hij, ↓reduceIte, sum_const_zero]; positivity
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      exact le_of_eq (by ring)
  · gcongr; norm_num
  · gcongr; norm_num
  · gcongr; norm_num

end Percolation.BondChain
