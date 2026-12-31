/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.OneBreakRecords

/-!
# Exact one-break factorization

See `GUIDE.md` §10. The screen factors are miss products on forbidden segments. Each
required weak hit contributes either an intact odds term or a local oriented indicator.
Unrequested weak hits and hits on the opposite side have to be excluded.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

/-- Factor a product over all probes into the two screen and four weak factors. -/
theorem prod_probes_eq (g : Fin 6 → ℝ) :
    ∏ p, g p = (∏ sc, g (screenProbe sc)) * ∏ i, g (weakProbe i) := by
  rw [Fin.prod_univ_six, Fin.prod_univ_four, Fin.prod_univ_two]
  change g 0 * g 1 * g 2 * g 3 * g 4 * g 5 = (g 4 * g 5) * (g 0 * g 1 * g 2 * g 3)
  rw [mul_assoc _ (g 4), mul_comm _ (g 4 * g 5)]

open scoped Classical in
private theorem comp_one_break_sc_factor (C : SerialChain (Fin 6))
    (s : Fin C.len) (side : Bool) (T : Finset (Fin 2)) (L R : Finset (Fin 4))
    (Ls Rs : Finset (Fin 6)) (sc : Fin 2) :
    let Q_L (p : Fin 6) : ℝ := ∏ z ∈ univ.filter (· < s), (C.stages z).missProb p
    let Q_R (p : Fin 6) : ℝ := ∏ z ∈ univ.filter (s < ·), (C.stages z).missProb p
    (∑ f : {z : Fin C.len // z ∈ univ.erase s} → Bool,
      if oneBreakProbePred C s side T L R Ls Rs (screenProbe sc) f then
        ∏ z : {z : Fin C.len // z ∈ univ.erase s},
          if f z then (C.stages z.val).hitProb (screenProbe sc)
          else (C.stages z.val).missProb (screenProbe sc)
      else 0) =
    if (if side then screenProbe sc ∉ Ls ∧ (sc ∉ T → screenProbe sc ∉ Rs)
        else screenProbe sc ∉ Rs ∧ (sc ∉ T → screenProbe sc ∉ Ls)) then
      (if side then Q_L (screenProbe sc) * (if sc ∉ T then Q_R (screenProbe sc) else 1)
       else Q_R (screenProbe sc) * (if sc ∉ T then Q_L (screenProbe sc) else 1))
    else 0 := by
  intro Q_L Q_R
  set U_L : Finset (Fin C.len) := univ.filter (· < s)
  set U_R : Finset (Fin C.len) := univ.filter (s < ·)
  have hU_eq : univ.erase s = U_L ∪ U_R := by
    ext z; simp only [U_L, U_R, mem_erase, mem_univ, and_true,
      mem_union, mem_filter, true_and]; exact ne_iff_lt_or_gt
  have hU_disj : Disjoint U_L U_R := disjoint_left.2 fun z h1 h2 =>
    lt_asymm (mem_filter.1 h1).2 (mem_filter.1 h2).2
  have hprod_QL : (∏ x : {z : Fin C.len // z ∈ U_L},
    (1 - (C.stages x.val).hitProb (screenProbe sc))) =
      Q_L (screenProbe sc) :=
    prod_coe_sort U_L fun z => 1 - (C.stages z).hitProb (screenProbe sc)
  have hprod_QR : (∏ y : {z : Fin C.len // z ∈ U_R},
    (1 - (C.stages y.val).hitProb (screenProbe sc))) =
      Q_R (screenProbe sc) :=
    prod_coe_sort U_R fun z => 1 - (C.stages z).hitProb (screenProbe sc)
  have hlt : ¬(screenProbe sc).val < 4 := by simp [screenProbe]
  have hidx : (⟨(screenProbe sc).val - 4, by omega⟩ : Fin 2) = sc := by
    ext; simp [screenProbe]
  have hΦ_eq : ∀ f : {z : Fin C.len // z ∈ univ.erase s} → Bool,
      oneBreakProbePred C s side T L R Ls Rs (screenProbe sc) f ↔
        ((if side then (∀ x : {z // z ∈ U_L},
              f ⟨x.val, hU_eq ▸ mem_union_left U_R x.property⟩ = false) ∧
              screenProbe sc ∉ Ls
          else sc ∉ T → (∀ x : {z // z ∈ U_L},
              f ⟨x.val, hU_eq ▸ mem_union_left U_R x.property⟩ = false) ∧
              screenProbe sc ∉ Ls) ∧
         (if side then sc ∉ T → (∀ y : {z // z ∈ U_R},
              f ⟨y.val, hU_eq ▸ mem_union_right U_L y.property⟩ = false) ∧
              screenProbe sc ∉ Rs
          else (∀ y : {z // z ∈ U_R},
              f ⟨y.val, hU_eq ▸ mem_union_right U_L y.property⟩ = false) ∧
              screenProbe sc ∉ Rs)) := by
    intro f
    have hfaL : (∀ z : {z // z ∈ univ.erase s}, z.val < s → f z = false) ↔
        (∀ x : {z // z ∈ U_L}, f ⟨x.val, hU_eq ▸ mem_union_left U_R x.property⟩ = false) :=
      ⟨fun h x => h _ (mem_filter.1 x.property).2,
       fun h z hzs => h ⟨z.val, mem_filter.2 ⟨mem_univ _, hzs⟩⟩⟩
    have hfaR : (∀ z : {z // z ∈ univ.erase s}, s < z.val → f z = false) ↔
        (∀ y : {z // z ∈ U_R}, f ⟨y.val, hU_eq ▸ mem_union_right U_L y.property⟩ = false) :=
      ⟨fun h y => h _ (mem_filter.1 y.property).2,
       fun h z hsz => h ⟨z.val, mem_filter.2 ⟨mem_univ _, hsz⟩⟩⟩
    simp only [oneBreakProbePred, hlt, ↓reduceDIte, hidx, hfaL, hfaR]
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact and_comm
    · simp only [↓reduceIte]
  simp only [hΦ_eq, SerialStage.missProb]
  refine (sum_bool_split_disj hU_eq hU_disj (fun z => (C.stages z).hitProb (screenProbe sc))
    (fun bL => if side then (∀ x, bL x = false) ∧ screenProbe sc ∉ Ls
      else sc ∉ T → (∀ x, bL x = false) ∧ screenProbe sc ∉ Ls)
    (fun bR => if side then sc ∉ T → (∀ y, bR y = false) ∧ screenProbe sc ∉ Rs
      else (∀ y, bR y = false) ∧ screenProbe sc ∉ Rs)).trans ?_
  have hL_all : (∑ bL : {z : Fin C.len // z ∈ U_L} → Bool,
      ∏ x : {z : Fin C.len // z ∈ U_L},
        if bL x then (C.stages x.val).hitProb (screenProbe sc)
        else 1 - (C.stages x.val).hitProb (screenProbe sc)) = 1 :=
    sum_bernWeight (fun x : {z // z ∈ U_L} => (C.stages x.val).hitProb (screenProbe sc))
  have hR_all : (∑ bR : {z : Fin C.len // z ∈ U_R} → Bool,
      ∏ y : {z : Fin C.len // z ∈ U_R},
        if bR y then (C.stages y.val).hitProb (screenProbe sc)
        else 1 - (C.stages y.val).hitProb (screenProbe sc)) = 1 :=
    sum_bernWeight (fun y : {z // z ∈ U_R} => (C.stages y.val).hitProb (screenProbe sc))
  have hL_none : (∑ bL : {z : Fin C.len // z ∈ U_L} → Bool,
      if ∀ x, bL x = false then ∏ x : {z : Fin C.len // z ∈ U_L},
        if bL x then (C.stages x.val).hitProb (screenProbe sc)
        else 1 - (C.stages x.val).hitProb (screenProbe sc) else 0) = Q_L (screenProbe sc) :=
    (sum_bool_prod_none (fun x : {z // z ∈ U_L} => (C.stages x.val).hitProb (screenProbe sc))).trans
      hprod_QL
  have hR_none : (∑ bR : {z : Fin C.len // z ∈ U_R} → Bool,
      if ∀ y, bR y = false then ∏ y : {z : Fin C.len // z ∈ U_R},
        if bR y then (C.stages y.val).hitProb (screenProbe sc)
        else 1 - (C.stages y.val).hitProb (screenProbe sc) else 0) = Q_R (screenProbe sc) :=
    (sum_bool_prod_none (fun y : {z // z ∈ U_R} => (C.stages y.val).hitProb (screenProbe sc))).trans
      hprod_QR
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hT : sc ∈ T <;> by_cases hLs : screenProbe sc ∈ Ls <;>
      by_cases hRs : screenProbe sc ∈ Rs <;>
      simp only [hT, hLs, hRs, not_true_eq_false, not_false_eq_true, true_imp_iff, false_imp_iff,
        and_true, and_false, ↓reduceIte, hL_all, hL_none, hR_none, sum_const_zero,
        mul_zero, zero_mul, mul_one, one_mul, mul_comm]
  · simp only [↓reduceIte]
    by_cases hT : sc ∈ T <;> by_cases hLs : screenProbe sc ∈ Ls <;>
      by_cases hRs : screenProbe sc ∈ Rs <;>
      simp only [hT, hLs, hRs, not_true_eq_false, not_false_eq_true, true_imp_iff, false_imp_iff,
        and_true, and_false, ↓reduceIte, hR_all, hL_none, hR_none, sum_const_zero,
        mul_zero, zero_mul, mul_one]

open scoped Classical in
private theorem comp_one_break_intact_sum (C : SerialChain (Fin 6)) (h : ℝ) (hh : 0 < h)
    (s : Fin C.len) (side : Bool) (T : Finset (Fin 2)) {L R : Finset (Fin 4)} (hLR : Disjoint L R)
    (Ls Rs : Finset (Fin 6)) :
    let Q_L (p : Fin 6) : ℝ := ∏ z ∈ univ.filter (· < s), (C.stages z).missProb p
    let Q_R (p : Fin 6) : ℝ := ∏ z ∈ univ.filter (s < ·), (C.stages z).missProb p
    let S_intact : ℝ := ∏ sc : Fin 2,
      if side then Q_L (screenProbe sc) * (if sc ∉ T then Q_R (screenProbe sc) else 1)
      else Q_R (screenProbe sc) * (if sc ∉ T then Q_L (screenProbe sc) else 1)
    let Q_all : ℝ := S_intact * ∏ i : Fin 4, (Q_L (weakProbe i) * Q_R (weakProbe i))
    let a (i : Fin 4) : ℝ := (1 - Q_L (weakProbe i)) / (Q_L (weakProbe i) * h)
    let b (j : Fin 4) : ℝ := (1 - Q_R (weakProbe j)) / (Q_R (weakProbe j) * h)
    let mkRec (H : {z : Fin C.len // z ∈ univ.erase s} → Finset (Fin 6))
        (z : Fin C.len) : StageOutcome (Fin 6) :=
      if hz : z = s then .broken Ls Rs none
      else .intact (H ⟨z, mem_erase.2 ⟨hz, mem_univ z⟩⟩)
    (∑ H : {z : Fin C.len // z ∈ univ.erase s} → Finset (Fin 6),
      if (∀ i : Fin 4, weakProbe i ∈ leftSegHits (mkRec H) s ↔ i ∈ L) ∧
         (∀ i : Fin 4, weakProbe i ∈ rightSegHits (mkRec H) s ↔ i ∈ R) ∧
         (∀ sc : Fin 2,
           if side then screenProbe sc ∉ leftSegHits (mkRec H) s ∧
               (sc ∉ T → screenProbe sc ∉ rightSegHits (mkRec H) s)
           else screenProbe sc ∉ rightSegHits (mkRec H) s ∧
               (sc ∉ T → screenProbe sc ∉ leftSegHits (mkRec H) s)) then
        ∏ z : {z : Fin C.len // z ∈ univ.erase s},
          (C.stages z.val).compIntactWeight (.intact (H z))
      else 0) =
    Q_all * h ^ (L.card + R.card) *
      (if (∀ sc : Fin 2, if side then screenProbe sc ∉ Ls ∧ (sc ∉ T → screenProbe sc ∉ Rs)
            else screenProbe sc ∉ Rs ∧ (sc ∉ T → screenProbe sc ∉ Ls)) ∧
          (∀ i ∈ L, weakProbe i ∉ Rs) ∧ (∀ j ∈ R, weakProbe j ∉ Ls) ∧
          (∀ k : Fin 4, k ∉ L → k ∉ R → weakProbe k ∉ Ls ∧ weakProbe k ∉ Rs) then
        (∏ i ∈ L, (a i + (if weakProbe i ∈ Ls then 1 else 0) / h)) *
        (∏ j ∈ R, (b j + (if weakProbe j ∈ Rs then 1 else 0) / h))
      else 0) := by
  intro Q_L Q_R S_intact Q_all a b mkRec
  have hstep0 : (∑ H : {z : Fin C.len // z ∈ univ.erase s} → Finset (Fin 6),
      if (∀ i : Fin 4, weakProbe i ∈ leftSegHits (mkRec H) s ↔ i ∈ L) ∧
         (∀ i : Fin 4, weakProbe i ∈ rightSegHits (mkRec H) s ↔ i ∈ R) ∧
         (∀ sc : Fin 2,
           if side then screenProbe sc ∉ leftSegHits (mkRec H) s ∧
               (sc ∉ T → screenProbe sc ∉ rightSegHits (mkRec H) s)
           else screenProbe sc ∉ rightSegHits (mkRec H) s ∧
               (sc ∉ T → screenProbe sc ∉ leftSegHits (mkRec H) s)) then
        ∏ z : {z : Fin C.len // z ∈ univ.erase s},
          (C.stages z.val).compIntactWeight (.intact (H z))
      else 0) =
    ∑ H : {z : Fin C.len // z ∈ univ.erase s} → Finset (Fin 6),
      @ite ℝ (∀ p : Fin 6, oneBreakProbePred C s side T L R Ls Rs p fun z => decide (p ∈ H z))
        (Classical.propDecidable _)
        (∏ z : {z : Fin C.len // z ∈ univ.erase s},
          (C.stages z.val).compIntactWeight (.intact (H z))) 0 :=
    sum_congr rfl fun H _ => by
      have hiff := comp_one_break_Phi_iff C s side T L R Ls Rs H
      exact record_ite_congr hiff _ _
  refine hstep0.trans ((@sum_intact_stages_prod_probes C (univ.erase s)
    (oneBreakProbePred C s side T L R Ls Rs)
    (fun _ => Classical.propDecidable _) (fun _ _ => Classical.propDecidable _)).trans ?_)
  rw [prod_probes_eq]
  refine (congrArg₂ (· * ·)
    (prod_congr rfl fun sc _ =>
      (sum_congr rfl fun f _ => record_ite_congr Iff.rfl _ _).trans
        (comp_one_break_sc_factor C s side T L R Ls Rs sc))
    (prod_congr rfl fun i _ =>
      (sum_congr rfl fun f _ => record_ite_congr Iff.rfl _ _).trans
        (comp_one_break_wk_factor C h hh s side T hLR Ls Rs i))).trans ?_
  by_cases hcond :
      (∀ sc : Fin 2, if side then screenProbe sc ∉ Ls ∧ (sc ∉ T → screenProbe sc ∉ Rs)
        else screenProbe sc ∉ Rs ∧ (sc ∉ T → screenProbe sc ∉ Ls)) ∧
      (∀ i ∈ L, weakProbe i ∉ Rs) ∧ (∀ j ∈ R, weakProbe j ∉ Ls) ∧
      (∀ k : Fin 4, k ∉ L → k ∉ R → weakProbe k ∉ Ls ∧ weakProbe k ∉ Rs)
  · rw [ite_eq_left_iff.2 fun h => absurd hcond h]
    obtain ⟨hS_ok, hL_ok, hR_ok, hO_ok⟩ := hcond
    have hsc_eq : (∏ sc : Fin 2,
        if (if side then screenProbe sc ∉ Ls ∧ (sc ∉ T → screenProbe sc ∉ Rs)
            else screenProbe sc ∉ Rs ∧ (sc ∉ T → screenProbe sc ∉ Ls)) then
          (if side then Q_L (screenProbe sc) * (if sc ∉ T then Q_R (screenProbe sc) else 1)
           else Q_R (screenProbe sc) * (if sc ∉ T then Q_L (screenProbe sc) else 1))
        else 0) = S_intact :=
      prod_congr rfl fun sc _ => by simp [hS_ok sc]
    rw [hsc_eq, ← prod_mul_prod_compl (L ∪ R), prod_union hLR]
    let wF (i : Fin 4) : ℝ :=
      if i ∈ L then
        if weakProbe i ∉ Rs then
          Q_L (weakProbe i) * Q_R (weakProbe i) * h *
            (a i + (if weakProbe i ∈ Ls then 1 else 0) / h)
        else 0
      else if i ∈ R then
        if weakProbe i ∉ Ls then
          Q_L (weakProbe i) * Q_R (weakProbe i) * h *
            (b i + (if weakProbe i ∈ Rs then 1 else 0) / h)
        else 0
      else if weakProbe i ∉ Ls ∧ weakProbe i ∉ Rs then Q_L (weakProbe i) * Q_R (weakProbe i)
      else 0
    change S_intact * ((∏ i ∈ L, wF i) * (∏ j ∈ R, wF j) * (∏ k ∈ (L ∪ R)ᶜ, wF k)) = _
    have h1 : ∏ i ∈ L, wF i =
        (∏ i ∈ L, Q_L (weakProbe i) * Q_R (weakProbe i)) * h ^ L.card *
          ∏ i ∈ L, (a i + (if weakProbe i ∈ Ls then 1 else 0) / h) := by
      rw [← prod_const (b := h), ← prod_mul_distrib, ← prod_mul_distrib]
      exact prod_congr rfl fun i hi => by simp [wF, hi, hL_ok i hi]
    have h2 : ∏ j ∈ R, wF j =
        (∏ j ∈ R, Q_L (weakProbe j) * Q_R (weakProbe j)) * h ^ R.card *
          ∏ j ∈ R, (b j + (if weakProbe j ∈ Rs then 1 else 0) / h) := by
      rw [← prod_const (b := h), ← prod_mul_distrib, ← prod_mul_distrib]
      exact prod_congr rfl fun j hj => by
        simp [wF, disjoint_right.1 hLR hj, hj, hR_ok j hj]
    have h3 : ∏ k ∈ (L ∪ R)ᶜ, wF k = ∏ k ∈ (L ∪ R)ᶜ, Q_L (weakProbe k) * Q_R (weakProbe k) := by
      refine prod_congr rfl fun k hk => ?_
      simp only [mem_compl, mem_union, not_or] at hk
      simp [wF, hk.1, hk.2, hO_ok k hk.1 hk.2]
    rw [h1, h2, h3]
    have hQsplit : (∏ i ∈ L, Q_L (weakProbe i) * Q_R (weakProbe i)) *
        (∏ j ∈ R, Q_L (weakProbe j) * Q_R (weakProbe j)) *
        (∏ k ∈ (L ∪ R)ᶜ, Q_L (weakProbe k) * Q_R (weakProbe k)) =
        ∏ i : Fin 4, Q_L (weakProbe i) * Q_R (weakProbe i) := by
      rw [← prod_union hLR, prod_mul_prod_compl]
    dsimp only [Q_all]; rw [pow_add, ← hQsplit]; ring
  · simp only [hcond, ↓reduceIte, mul_zero]
    by_cases hS_ok : ∀ sc : Fin 2, if side then screenProbe sc ∉ Ls ∧ (sc ∉ T → screenProbe sc ∉ Rs)
        else screenProbe sc ∉ Rs ∧ (sc ∉ T → screenProbe sc ∉ Ls)
    · have hnotW : ¬((∀ i ∈ L, weakProbe i ∉ Rs) ∧ (∀ j ∈ R, weakProbe j ∉ Ls) ∧
          (∀ k : Fin 4, k ∉ L → k ∉ R → weakProbe k ∉ Ls ∧ weakProbe k ∉ Rs)) :=
        fun hW => hcond ⟨hS_ok, hW⟩
      suffices h0 : (∏ i : Fin 4,
          if i ∈ L then if weakProbe i ∉ Rs then
            Q_L (weakProbe i) * Q_R (weakProbe i) * h *
              (a i + (if weakProbe i ∈ Ls then 1 else 0) / h) else 0
          else if i ∈ R then if weakProbe i ∉ Ls then
            Q_L (weakProbe i) * Q_R (weakProbe i) * h *
              (b i + (if weakProbe i ∈ Rs then 1 else 0) / h) else 0
          else if weakProbe i ∉ Ls ∧ weakProbe i ∉ Rs then
            Q_L (weakProbe i) * Q_R (weakProbe i) else 0) = 0 by rw [h0, mul_zero]
      by_cases hL_ok : ∀ i ∈ L, weakProbe i ∉ Rs
      · by_cases hR_ok : ∀ j ∈ R, weakProbe j ∉ Ls
        · push Not at hnotW
          obtain ⟨k, hkL, hkR, hbad⟩ := hnotW hL_ok hR_ok
          refine prod_eq_zero (mem_univ k) ?_
          simp only [hkL, hkR, ↓reduceIte, ite_eq_right_iff, and_imp]
          intro h1 h2; exact absurd (hbad h1) h2
        · push Not at hR_ok
          obtain ⟨j, hjR, hbad⟩ := hR_ok
          refine prod_eq_zero (mem_univ j) ?_
          simp [disjoint_right.1 hLR hjR, hjR, hbad]
      · push Not at hL_ok
        obtain ⟨i, hiL, hbad⟩ := hL_ok
        refine prod_eq_zero (mem_univ i) ?_
        simp [hiL, hbad]
    · push Not at hS_ok
      obtain ⟨sc, hsc_bad⟩ := hS_ok
      have h0 : (∏ sc' : Fin 2,
          if (if side then screenProbe sc' ∉ Ls ∧ (sc' ∉ T → screenProbe sc' ∉ Rs)
              else screenProbe sc' ∉ Rs ∧ (sc' ∉ T → screenProbe sc' ∉ Ls)) then
            (if side then Q_L (screenProbe sc') * (if sc' ∉ T then Q_R (screenProbe sc') else 1)
             else Q_R (screenProbe sc') * (if sc' ∉ T then Q_L (screenProbe sc') else 1))
          else 0) = 0 := prod_eq_zero (mem_univ sc) (by simp [hsc_bad])
      rw [h0, zero_mul]

open scoped Classical in
/-- Exact factorization of the one-break comparison weight `numW` into intact miss products and a
single-stage break expectation. -/
theorem comp_one_break_exact_formula (C : SerialChain (Fin 6)) (h : ℝ) (hh : 0 < h)
    (s : Fin C.len) (side : Bool) (T : Finset (Fin 2)) {L R : Finset (Fin 4)} (hLR : Disjoint L R) :
    let S := C.stages s
    let Q_L (p : Fin 6) : ℝ := ∏ z ∈ univ.filter (· < s), (C.stages z).missProb p
    let Q_R (p : Fin 6) : ℝ := ∏ z ∈ univ.filter (s < ·), (C.stages z).missProb p
    let S_intact : ℝ := ∏ sc : Fin 2,
      if side then Q_L (screenProbe sc) * (if sc ∉ T then Q_R (screenProbe sc) else 1)
      else Q_R (screenProbe sc) * (if sc ∉ T then Q_L (screenProbe sc) else 1)
    let Q_all : ℝ := S_intact * ∏ i : Fin 4, (Q_L (weakProbe i) * Q_R (weakProbe i))
    let a (i : Fin 4) : ℝ := (1 - Q_L (weakProbe i)) / (Q_L (weakProbe i) * h)
    let b (j : Fin 4) : ℝ := (1 - Q_R (weakProbe j)) / (Q_R (weakProbe j) * h)
    let ξ (i : Fin 4) (ω : Fin S.numEdges → Bool) : ℝ :=
      (if ω ∈ S.hitEvent false (weakProbe i) then 1 else 0) / h
    let η (j : Fin 4) (ω : Fin S.numEdges → Bool) : ℝ :=
      (if ω ∈ S.hitEvent true (weakProbe j) then 1 else 0) / h
    let A_LR' (ω : Fin S.numEdges → Bool) : Prop :=
      (∀ i ∈ L, ω ∉ S.hitEvent true (weakProbe i)) ∧
      (∀ j ∈ R, ω ∉ S.hitEvent false (weakProbe j)) ∧
      (∀ k : Fin 4, k ∉ L → k ∉ R → ¬S.hitsEnd (weakProbe k) ω)
    (∑ r : Fin C.len → StageOutcome (Fin 6),
      if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
         (∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ L) ∧
         (∀ i : Fin 4, weakProbe i ∈ rightSegHits r s ↔ i ∈ R) ∧
         (∀ sc : Fin 2,
           if side then screenProbe sc ∉ leftSegHits r s ∧
               (sc ∉ T → screenProbe sc ∉ rightSegHits r s)
           else screenProbe sc ∉ rightSegHits r s ∧
               (sc ∉ T → screenProbe sc ∉ leftSegHits r s)) then
        C.compLayer 1 r
      else 0) =
    Q_all * h ^ (L.card + R.card) *
      bernExp S.bias (fun ω =>
        if stagePerm S side T ω ∧ A_LR' ω then
          (∏ i ∈ L, (a i + ξ i ω)) * (∏ j ∈ R, (b j + η j ω))
        else 0) := by
  intro S Q_L Q_R S_intact Q_all a b ξ η A_LR'
  refine (sum_one_break_records C s _).trans ?_
  have hsum_eq : (∑ Ls : Finset (Fin 6), ∑ Rs : Finset (Fin 6),
        (C.stages s).compBreakWeight (.broken Ls Rs none) *
          ∑ H : {z : Fin C.len // z ∈ univ.erase s} → Finset (Fin 6),
            if (∀ i : Fin 4, weakProbe i ∈ leftSegHits (fun z =>
                  if hz : z = s then .broken Ls Rs none
                  else .intact (H ⟨z, mem_erase.2 ⟨hz, mem_univ z⟩⟩)) s ↔ i ∈ L) ∧
               (∀ i : Fin 4, weakProbe i ∈ rightSegHits (fun z =>
                  if hz : z = s then .broken Ls Rs none
                  else .intact (H ⟨z, mem_erase.2 ⟨hz, mem_univ z⟩⟩)) s ↔ i ∈ R) ∧
               (∀ sc : Fin 2,
                 if side then screenProbe sc ∉ leftSegHits (fun z =>
                    if hz : z = s then .broken Ls Rs none
                    else .intact (H ⟨z, mem_erase.2 ⟨hz, mem_univ z⟩⟩)) s ∧
                     (sc ∉ T → screenProbe sc ∉ rightSegHits (fun z =>
                        if hz : z = s then .broken Ls Rs none
                        else .intact (H ⟨z, mem_erase.2 ⟨hz, mem_univ z⟩⟩)) s)
                 else screenProbe sc ∉ rightSegHits (fun z =>
                    if hz : z = s then .broken Ls Rs none
                    else .intact (H ⟨z, mem_erase.2 ⟨hz, mem_univ z⟩⟩)) s ∧
                     (sc ∉ T → screenProbe sc ∉ leftSegHits (fun z =>
                        if hz : z = s then .broken Ls Rs none
                        else .intact (H ⟨z, mem_erase.2 ⟨hz, mem_univ z⟩⟩)) s)) then
              ∏ z : {z : Fin C.len // z ∈ univ.erase s},
                (C.stages z.val).compIntactWeight (.intact (H z))
            else 0) =
      ∑ Ls : Finset (Fin 6), ∑ Rs : Finset (Fin 6),
        (C.stages s).compBreakWeight (.broken Ls Rs none) *
          (Q_all * h ^ (L.card + R.card) *
            (if (∀ sc : Fin 2, if side then screenProbe sc ∉ Ls ∧ (sc ∉ T → screenProbe sc ∉ Rs)
                  else screenProbe sc ∉ Rs ∧ (sc ∉ T → screenProbe sc ∉ Ls)) ∧
                (∀ i ∈ L, weakProbe i ∉ Rs) ∧ (∀ j ∈ R, weakProbe j ∉ Ls) ∧
                (∀ k : Fin 4, k ∉ L → k ∉ R → weakProbe k ∉ Ls ∧ weakProbe k ∉ Rs) then
              (∏ i ∈ L, (a i + (if weakProbe i ∈ Ls then 1 else 0) / h)) *
              (∏ j ∈ R, (b j + (if weakProbe j ∈ Rs then 1 else 0) / h))
            else 0)) :=
    sum_congr rfl fun Ls _ => sum_congr rfl fun Rs _ =>
      congrArg _ (comp_one_break_intact_sum C h hh s side T hLR Ls Rs)
  refine hsum_eq.trans ?_
  rw [sum_compBreakWeight_mul, ← bernExp_const_mul]
  refine bernExp_congr S.bias fun ω => ?_
  have hmemL : ∀ p : Fin 6,
      p ∈ (univ.filter fun p => ω ∈ (C.stages s).hitEvent false p) ↔ ω ∈ S.hitEvent false p :=
    fun p => by simp [S]
  have hmemR : ∀ p : Fin 6,
      p ∈ (univ.filter fun p => ω ∈ (C.stages s).hitEvent true p) ↔ ω ∈ S.hitEvent true p :=
    fun p => by simp [S]
  simp only [hmemL, hmemR]
  have hcond_iff : (ω ∈ S.breakEvent ∧
      (∀ sc : Fin 2, if side then ω ∉ S.hitEvent false (screenProbe sc) ∧
          (sc ∉ T → ω ∉ S.hitEvent true (screenProbe sc))
        else ω ∉ S.hitEvent true (screenProbe sc) ∧
          (sc ∉ T → ω ∉ S.hitEvent false (screenProbe sc))) ∧
      (∀ i ∈ L, ω ∉ S.hitEvent true (weakProbe i)) ∧ (∀ j ∈ R, ω ∉ S.hitEvent false (weakProbe j)) ∧
      (∀ k : Fin 4, k ∉ L → k ∉ R →
        ω ∉ S.hitEvent false (weakProbe k) ∧ ω ∉ S.hitEvent true (weakProbe k))) ↔
      (stagePerm S side T ω ∧ A_LR' ω) := by
    simp only [stagePerm, A_LR', SerialStage.hitsEnd, not_or]; tauto
  by_cases h1 : ω ∈ (C.stages s).breakEvent
  · by_cases h2 :
      (∀ sc : Fin 2, if side then ω ∉ S.hitEvent false (screenProbe sc) ∧
          (sc ∉ T → ω ∉ S.hitEvent true (screenProbe sc))
        else ω ∉ S.hitEvent true (screenProbe sc) ∧
          (sc ∉ T → ω ∉ S.hitEvent false (screenProbe sc))) ∧
      (∀ i ∈ L, ω ∉ S.hitEvent true (weakProbe i)) ∧ (∀ j ∈ R, ω ∉ S.hitEvent false (weakProbe j)) ∧
      (∀ k : Fin 4, k ∉ L → k ∉ R →
        ω ∉ S.hitEvent false (weakProbe k) ∧ ω ∉ S.hitEvent true (weakProbe k))
    · have hPA : stagePerm S side T ω ∧ A_LR' ω := hcond_iff.1 ⟨h1, h2⟩
      rw [ite_eq_left_iff.2 fun h => absurd h1 h, ite_eq_left_iff.2 fun h => absurd h2 h,
        ite_eq_left_iff.2 fun h => absurd hPA h]
    · have hnPA : ¬(stagePerm S side T ω ∧ A_LR' ω) := fun h => h2 (hcond_iff.2 h).2
      rw [ite_eq_left_iff.2 fun h => absurd h1 h, ite_eq_right_iff.2 fun h => absurd h h2,
        ite_eq_right_iff.2 fun h => absurd h hnPA, mul_zero]
  · have hnPA : ¬(stagePerm S side T ω ∧ A_LR' ω) := fun h => h1 h.1.1
    rw [ite_eq_right_iff.2 fun h => absurd h h1, ite_eq_right_iff.2 fun h => absurd h hnPA,
      mul_zero]

end Percolation.BondChain
