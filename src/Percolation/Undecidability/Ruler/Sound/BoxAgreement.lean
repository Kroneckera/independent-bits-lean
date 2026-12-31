/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Sound.TieVariance

/-!
# Factorization of the agreement event

See `GUIDE.md` §10. On matching opponents, agreement is close in probability to a product of
selected tie events across the remaining group. The tie variance controls the difference of the
product means.
-/

@[expose] public section

open Finset Real

namespace Percolation.SiteRuler

/-- Full agreement deterministically implies `oppMatchEvent X` and `selectSign G x R = 0` for
every `x ∈ groupPorts X` and either opponent `R` of `X`. -/
private lemma fullAgreeEvent_imp_oppMatch_selectSign {G : SimpleGraph Port18}
    (hC : fullAgreeEvent G) (X : Fin 3) {R : Fin 3} (hRX : R ≠ X) :
    oppMatchEvent G X ∧ ∀ x ∈ groupPorts X, selectSign G x R = 0 := by
  classical
  refine ⟨⟨⟨hC.1 (opponents X).1, hC.1 (opponents X).2⟩,
    hC.2 (opponents X).1 (opponents X).2 (opponents_spec X).1⟩, fun x hx => ?_⟩
  have hxX : x.1 = X := mem_groupPorts.1 hx
  have hadj_iff : ∀ u : ZMod 3, G.Adj x (matePort x R u) ↔ u = 0 := fun u => by
    rcases lt_or_gt_of_ne hRX.symm with hlt | hgt
    · rw [hC.2 X R hlt x hx (matePort x R u) (by simp)]
      exact ⟨fun h => matePort_injective x R h, fun h => h ▸ rfl⟩
    · rw [G.adj_comm, hC.2 R X hgt (matePort x R u) (by simp) x hx]
      constructor
      · intro h
        have hpos := congrArg (fun p : Port18 => p.2.2) h
        simp only [matePort_pos, add_zero] at hpos
        linear_combination -hpos
      · rintro rfl
        have hmp := matePort_matePort x R 0
        simpa [hxX] using hmp.symm
  have hu : uniqueReport G x R := ⟨0, (hadj_iff 0).2 rfl, fun u h => (hadj_iff u).1 h⟩
  have hdef : selectSign G x R = hu.choose := dite_eq_left hu
  rw [hdef]
  exact (hadj_iff hu.choose).1 hu.choose_spec.1

/-- Telescoping product bound on `[0, 1]`. -/
lemma prod_sub_pow_le {ι : Type*} (A : Finset ι) {f : ι → ℝ} {s : ℝ}
    (hf : ∀ i ∈ A, f i ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |∏ i ∈ A, f i - s ^ A.card| ≤ ∑ i ∈ A, |f i - s| := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ', sum_insert ha]
    have hfa := hf a (mem_insert_self a B)
    have hfB : ∀ i ∈ B, f i ∈ Set.Icc (0 : ℝ) 1 := fun i hi => hf i (mem_insert_of_mem hi)
    have hprod_Icc : (∏ i ∈ B, f i) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨prod_nonneg fun i hi => (hfB i hi).1,
       Finset.prod_le_one₀ (fun i hi => (hfB i hi).1) (fun i hi => (hfB i hi).2)⟩
    have hs_pow : s ^ B.card ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨pow_nonneg hs.1 _, pow_le_one₀ hs.1 hs.2⟩
    have hsp : f a * (∏ i ∈ B, f i) - s * s ^ B.card =
        (f a - s) * (∏ i ∈ B, f i) + s * ((∏ i ∈ B, f i) - s ^ B.card) := by ring
    rw [hsp]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hprod_Icc.1]
      calc |f a - s| * (∏ i ∈ B, f i) ≤ |f a - s| * 1 :=
            mul_le_mul_of_nonneg_left hprod_Icc.2 (abs_nonneg _)
        _ = |f a - s| := mul_one _
    · rw [abs_mul, abs_of_nonneg hs.1]
      calc s * |∏ i ∈ B, f i - s ^ B.card|
          ≤ 1 * |∏ i ∈ B, f i - s ^ B.card| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
        _ = |∏ i ∈ B, f i - s ^ B.card| := one_mul _
        _ ≤ ∑ i ∈ B, |f i - s| := ih hfB

/-- AM-GM `|y| ≤ y^2 / (2 * t) + t / 2` for `t > 0`. -/
lemma abs_le_sq_div_two_mul_add {y t : ℝ} (ht : 0 < t) :
    |y| ≤ y ^ 2 / (2 * t) + t / 2 := by
  have hsq : 0 ≤ (|y| - t) ^ 2 := sq_nonneg _
  have h2t : 0 < 2 * t := by positivity
  rw [← mul_le_mul_iff_right₀ h2t]
  have hr : 2 * t * (y ^ 2 / (2 * t) + t / 2) = y ^ 2 + t ^ 2 := by
    have h2t_ne : (2 * t) ≠ 0 := h2t.ne'
    field_simp [ht.ne', h2t_ne]
  rw [hr, ← sq_abs y]
  nlinarith only [hsq]

open scoped Classical in
/-- Conditional independence of the six `selectSign x R = 0` events over `x ∈ groupPorts X`. -/
private lemma box_event_exp_eq_prod {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (ht : ∀ i, 0 < t i) (X R : Fin 3) (hRX : R ≠ X) :
    rulerExp ce (fun z W =>
      if oppMatchEvent (wordGraph ce z W) X ∧
         ∀ x ∈ groupPorts X, selectSign (wordGraph ce z W) x R = 0
      then 1 else 0) =
    rulerExp ce (fun z W =>
      if oppMatchEvent (wordGraph ce z W) X then
        ∏ x ∈ groupPorts X, tieProbAt ce z W x R
      else 0) := by
  unfold rulerExp
  simp only [fibreMean, LinearMap.coe_mk, AddHom.coe_mk, lawExp_apply]
  refine congrArg ce.envExp (funext fun z => ?_)
  let inX : Fin 18 → Prop := fun i => (port18Equiv.symm i).1 = X
  let e : ActiveTuple ce z ≃
      ((i : {i : Fin 18 // inX i}) → Finset (Fin (ce.numSites z i.val))) ×
      ((i : {i : Fin 18 // ¬inX i}) → Finset (Fin (ce.numSites z i.val))) :=
    Equiv.piEquivPiSubtypeProd inX _
  let padOpp (Wo : (i : {i : Fin 18 // ¬inX i}) → Finset (Fin (ce.numSites z i.val))) :
      ActiveTuple ce z :=
    fun i => if hi : inX i then ∅ else Wo ⟨i, hi⟩
  have hprob : ∀ Wx Wo, tupleProb ce z (e.symm (Wx, Wo)) =
      (∏ i : {i : Fin 18 // inX i}, ce.activeWordProb z i.val (Wx i)) *
        (∏ i : {i : Fin 18 // ¬inX i}, ce.activeWordProb z i.val (Wo i)) := fun Wx Wo => by
    unfold tupleProb
    have hsplit := (Fintype.prod_subtype_mul_prod_subtype inX
      (fun i => ce.activeWordProb z i (e.symm (Wx, Wo) i))).symm
    rw [hsplit]
    congr 1
    · refine Fintype.prod_equiv (Equiv.refl _) _ _ fun i => ?_
      simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
    · refine Fintype.prod_equiv (Equiv.refl _) _ _ fun i => ?_
      simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
  have hopp_eq : ∀ Wx Wo, oppMatchEvent (wordGraph ce z (e.symm (Wx, Wo))) X ↔
      oppMatchEvent (wordGraph ce z (padOpp Wo)) X := fun Wx Wo =>
    oppMatchEvent_iff_of_eq ce z fun p hp => by
      have hni : ¬inX (port18Equiv p) := by simpa [inX] using hp
      simp [e, padOpp, Equiv.piEquivPiSubtypeProd_symm_apply, hni]
  have hsel_eq : ∀ Wx Wo (i : {i : Fin 18 // inX i}),
      selectSign (wordGraph ce z (e.symm (Wx, Wo))) (port18Equiv.symm i.val) R =
      selectSign (wordGraph ce z (Function.update (padOpp Wo) i.val (Wx i)))
        (port18Equiv.symm i.val) R := fun Wx Wo i => by
    refine selectSign_eq_of_eq ce z ?_ fun p hp => ?_
    · rw [port18Equiv.apply_symm_apply, Function.update_self]
      simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
    · have hni : ¬inX (port18Equiv p) := by
        simp only [inX, Equiv.symm_apply_apply, mem_groupPorts.1 hp]; exact hRX
      have hne : port18Equiv p ≠ i.val := fun he => hni (he ▸ i.property)
      simp [e, padOpp, Function.update, Equiv.piEquivPiSubtypeProd_symm_apply, hni, hne]
  have hsumX : ∑ Wx : (i : {i : Fin 18 // inX i}) → Finset (Fin (ce.numSites z i.val)),
      ∏ i : {i : Fin 18 // inX i}, ce.activeWordProb z i.val (Wx i) = 1 := by
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun i _ => ce.sum_activeWordProb z i.val (ht i.val)
  rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun Wo _ => ?_
  by_cases hc : oppMatchEvent (wordGraph ce z (padOpp Wo)) X
  · have hlhs : (∑ Wx, tupleProb ce z (e.symm (Wx, Wo)) *
        (if oppMatchEvent (wordGraph ce z (e.symm (Wx, Wo))) X ∧
            ∀ x ∈ groupPorts X, selectSign (wordGraph ce z (e.symm (Wx, Wo))) x R = 0
         then 1 else 0)) =
        (∏ i : {i : Fin 18 // ¬inX i}, ce.activeWordProb z i.val (Wo i)) *
          ∏ i : {i : Fin 18 // inX i},
            tieProbAt ce z (padOpp Wo) (port18Equiv.symm i.val) R := by
      have hterm : ∀ Wx, tupleProb ce z (e.symm (Wx, Wo)) *
          (if oppMatchEvent (wordGraph ce z (e.symm (Wx, Wo))) X ∧
              ∀ x ∈ groupPorts X, selectSign (wordGraph ce z (e.symm (Wx, Wo))) x R = 0
           then (1 : ℝ) else 0) =
          (∏ i : {i : Fin 18 // ¬inX i}, ce.activeWordProb z i.val (Wo i)) *
            ∏ i : {i : Fin 18 // inX i},
              ce.activeWordProb z i.val (Wx i) *
                (if selectSign (wordGraph ce z (Function.update (padOpp Wo) i.val (Wx i)))
                    (port18Equiv.symm i.val) R = 0 then (1 : ℝ) else 0) := fun Wx => by
        rw [hprob, prod_mul_distrib]
        have hind : (if oppMatchEvent (wordGraph ce z (e.symm (Wx, Wo))) X ∧
            ∀ x ∈ groupPorts X, selectSign (wordGraph ce z (e.symm (Wx, Wo))) x R = 0
            then (1 : ℝ) else 0) =
            ∏ i : {i : Fin 18 // inX i},
              if selectSign (wordGraph ce z (Function.update (padOpp Wo) i.val (Wx i)))
                  (port18Equiv.symm i.val) R = 0 then (1 : ℝ) else 0 := by
          have hall : (∀ x ∈ groupPorts X, selectSign (wordGraph ce z (e.symm (Wx, Wo))) x R = 0) ↔
              ∀ i : {i : Fin 18 // inX i},
                selectSign (wordGraph ce z (Function.update (padOpp Wo) i.val (Wx i)))
                  (port18Equiv.symm i.val) R = 0 := by
            constructor
            · intro h i; rw [← hsel_eq Wx Wo i]; exact h _ (mem_groupPorts.2 i.property)
            · intro h x hx
              have hi : inX (port18Equiv x) := by simpa [inX] using mem_groupPorts.1 hx
              have := h ⟨port18Equiv x, hi⟩
              rw [← hsel_eq Wx Wo ⟨port18Equiv x, hi⟩] at this
              simpa using this
          by_cases h1 : ∀ i : {i : Fin 18 // inX i},
              selectSign (wordGraph ce z (Function.update (padOpp Wo) i.val (Wx i)))
                (port18Equiv.symm i.val) R = 0
          · rw [ite_eq_left ⟨(hopp_eq Wx Wo).2 hc, hall.2 h1⟩]
            exact (prod_eq_one fun i _ => ite_eq_left (h1 i)).symm
          · rw [ite_eq_right (fun h0 => h1 (hall.1 h0.2))]
            push Not at h1; obtain ⟨i₀, hi₀⟩ := h1
            exact (prod_eq_zero (mem_univ i₀) (ite_eq_right hi₀)).symm
        rw [hind]; ring
      simp_rw [hterm, ← mul_sum]
      congr 1
      have hps := (Fintype.prod_sum
        (fun (i : {i : Fin 18 // inX i}) (w : Finset (Fin (ce.numSites z i.val))) =>
          ce.activeWordProb z i.val w *
            (if selectSign (wordGraph ce z (Function.update (padOpp Wo) i.val w))
                (port18Equiv.symm i.val) R = 0 then (1 : ℝ) else 0))).symm
      rw [hps]
      refine prod_congr rfl fun i _ => ?_
      have htie_aux : ∀ (j : Fin 18) (x : Port18), port18Equiv x = j →
          (∑ w : Finset (Fin (ce.numSites z j)), ce.activeWordProb z j w *
            (if selectSign (wordGraph ce z (Function.update (padOpp Wo) j w)) x R = 0
             then (1 : ℝ) else 0)) = tieProbAt ce z (padOpp Wo) x R := by
        intro j x hxj; subst hxj; rfl
      exact htie_aux i.val (port18Equiv.symm i.val) (port18Equiv.apply_symm_apply i.val)
    have hrhs : (∑ Wx, tupleProb ce z (e.symm (Wx, Wo)) *
        (if oppMatchEvent (wordGraph ce z (e.symm (Wx, Wo))) X then
          ∏ x ∈ groupPorts X, tieProbAt ce z (e.symm (Wx, Wo)) x R else 0)) =
        (∏ i : {i : Fin 18 // ¬inX i}, ce.activeWordProb z i.val (Wo i)) *
          ∏ i : {i : Fin 18 // inX i},
            tieProbAt ce z (padOpp Wo) (port18Equiv.symm i.val) R := by
      have hprod_eq : ∀ Wx, ∏ x ∈ groupPorts X, tieProbAt ce z (e.symm (Wx, Wo)) x R =
          ∏ i : {i : Fin 18 // inX i}, tieProbAt ce z (padOpp Wo) (port18Equiv.symm i.val) R :=
        fun Wx => by
          have h1 : ∏ x ∈ groupPorts X, tieProbAt ce z (e.symm (Wx, Wo)) x R =
              ∏ x ∈ groupPorts X, tieProbAt ce z (padOpp Wo) x R :=
            prod_congr rfl fun x hx => by
              have hxR : R ≠ x.1 := by rw [mem_groupPorts.1 hx]; exact hRX
              exact signProbAt_eq_of_eq ce z hxR 0 fun p hp => by
                have hni : ¬inX (port18Equiv p) := by
                  simp only [inX, Equiv.symm_apply_apply, mem_groupPorts.1 hp]; exact hRX
                simp [e, padOpp, Equiv.piEquivPiSubtypeProd_symm_apply, hni]
          rw [h1]
          refine prod_bij (fun x hx => ⟨port18Equiv x, by simpa [inX] using mem_groupPorts.1 hx⟩)
            (fun _ _ => mem_univ _)
            (fun _ _ _ _ h => port18Equiv.injective (congrArg Subtype.val h))
            (fun i _ => ⟨port18Equiv.symm i.val, mem_groupPorts.2 i.property,
              Subtype.ext (port18Equiv.apply_symm_apply i.val)⟩)
            (fun x _ => by simp)
      have hterm : ∀ Wx, tupleProb ce z (e.symm (Wx, Wo)) *
          (if oppMatchEvent (wordGraph ce z (e.symm (Wx, Wo))) X then
            ∏ x ∈ groupPorts X, tieProbAt ce z (e.symm (Wx, Wo)) x R else 0) =
          (∏ i : {i : Fin 18 // inX i}, ce.activeWordProb z i.val (Wx i)) *
            ((∏ i : {i : Fin 18 // ¬inX i}, ce.activeWordProb z i.val (Wo i)) *
              ∏ i : {i : Fin 18 // inX i},
                tieProbAt ce z (padOpp Wo) (port18Equiv.symm i.val) R) := fun Wx => by
        rw [hprob, hopp_eq Wx Wo, ite_eq_left hc, hprod_eq Wx]; ring
      simp_rw [hterm, ← sum_mul, hsumX, one_mul]
    rw [hlhs, hrhs]
  · have hlhs : (∑ Wx, tupleProb ce z (e.symm (Wx, Wo)) *
        (if oppMatchEvent (wordGraph ce z (e.symm (Wx, Wo))) X ∧
            ∀ x ∈ groupPorts X, selectSign (wordGraph ce z (e.symm (Wx, Wo))) x R = 0
         then 1 else 0)) = 0 :=
      sum_eq_zero fun Wx _ => by
        rw [ite_eq_right (fun h0 => hc ((hopp_eq Wx Wo).1 h0.1)), mul_zero]
    have hrhs : (∑ Wx, tupleProb ce z (e.symm (Wx, Wo)) *
        (if oppMatchEvent (wordGraph ce z (e.symm (Wx, Wo))) X then
          ∏ x ∈ groupPorts X, tieProbAt ce z (e.symm (Wx, Wo)) x R else 0)) = 0 :=
      sum_eq_zero fun Wx _ => by
        rw [ite_eq_right (mt (hopp_eq Wx Wo).1 hc), mul_zero]
    rw [hlhs, hrhs]

open scoped Classical in
/-- Factor the agreement event using the chosen opponent of a group. -/
private lemma ruler_box_agreement_side {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    (X : Fin 3) (R : Fin 3) (hR : R = (opponents X).1 ∨ R = (opponents X).2) :
    rulerExp ce (fun z W =>
      if (fullAgreeEvent (wordGraph ce z W) ↔
          (oppMatchEvent (wordGraph ce z W) X ∧
            ∀ x ∈ groupPorts X, selectSign (wordGraph ce z W) x R = 0))
      then 0 else 1) ≤ (2 : ℝ) ^ 32 * √a := by
  have hRX : R ≠ X := by
    obtain ⟨_, hX1, hX2⟩ := opponents_spec X
    rcases hR with rfl | rfl <;> [exact hX1.symm; exact hX2.symm]
  have htp : ∀ _ : Fin 18, 0 < a ^ 2 := fun _ => h.params.t_pos
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  have hδa : (2 : ℝ) ^ 24 * a ^ 3 ≤ a := rulerParams_delta_le_a h.params
  -- Since `C → B_R` deterministically, `1_{¬(C ↔ B_R)} = 1_{B_R} - 1_C`.
  have heq_sub : rulerExp ce (fun z W =>
      if (fullAgreeEvent (wordGraph ce z W) ↔
          (oppMatchEvent (wordGraph ce z W) X ∧
            ∀ x ∈ groupPorts X, selectSign (wordGraph ce z W) x R = 0))
      then 0 else 1) =
      rulerExp ce (fun z W =>
        if oppMatchEvent (wordGraph ce z W) X ∧
           ∀ x ∈ groupPorts X, selectSign (wordGraph ce z W) x R = 0 then 1 else 0) -
      rulerExp ce (fun z W => if fullAgreeEvent (wordGraph ce z W) then 1 else 0) := by
    rw [← rulerExp_sub]; congr 1; funext z W
    by_cases hC : fullAgreeEvent (wordGraph ce z W)
    · have hB := fullAgreeEvent_imp_oppMatch_selectSign hC X hRX
      rw [ite_eq_left (iff_of_true hC hB), ite_eq_left hB, ite_eq_left hC, sub_self]
    · by_cases hB : oppMatchEvent (wordGraph ce z W) X ∧
          ∀ x ∈ groupPorts X, selectSign (wordGraph ce z W) x R = 0
      · rw [ite_eq_right (fun h0 => hC (h0.2 hB)), ite_eq_left hB, ite_eq_right hC, sub_zero]
      · rw [ite_eq_left (iff_of_false hC hB), ite_eq_right hB, ite_eq_right hC, sub_self]
  rw [heq_sub, box_event_exp_eq_prod ce htp X R hRX]
  -- Telescoping bound: `|E[W_X * ∏ e_x] - s^6 * E[W_X]| ≤ 6 * 2^20 * √a`
  have htel : |rulerExp ce (fun z W =>
        if oppMatchEvent (wordGraph ce z W) X then
          ∏ x ∈ groupPorts X, tieProbAt ce z W x R else 0) -
      s ^ 6 * rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) X then 1 else 0)| ≤
      6 * (2 : ℝ) ^ 20 * √a := by
    rw [← rulerExp_const_mul, ← rulerExp_sub]
    refine (abs_rulerExp_le ce ht _).trans ?_
    have hpt : ∀ z W,
        |(if oppMatchEvent (wordGraph ce z W) X then
            ∏ x ∈ groupPorts X, tieProbAt ce z W x R else 0) -
          s ^ 6 * (if oppMatchEvent (wordGraph ce z W) X then 1 else 0)| ≤
        ∑ x ∈ groupPorts X, if oppMatchEvent (wordGraph ce z W) X then
          |tieProbAt ce z W x R - s| else 0 := fun z W => by
      by_cases hc : oppMatchEvent (wordGraph ce z W) X
      · rw [ite_eq_left hc, ite_eq_left hc, mul_one]
        have hsum_ite : (∑ x ∈ groupPorts X, if oppMatchEvent (wordGraph ce z W) X then
            |tieProbAt ce z W x R - s| else 0) =
            ∑ x ∈ groupPorts X, |tieProbAt ce z W x R - s| :=
          sum_congr rfl fun x _ => ite_eq_left hc
        rw [hsum_ite, ← card_groupPorts X]
        exact prod_sub_pow_le (groupPorts X)
          (fun x _ => signProbAt_mem_Icc ce htp z W x R 0) ⟨h.params.s_pos.le, h.params.s_le_one⟩
      · rw [ite_eq_right hc, ite_eq_right hc, mul_zero, sub_self, abs_zero]
        exact sum_nonneg fun x _ => by rw [ite_eq_right hc]
    refine (rulerExp_mono ce ht hpt).trans ?_
    rw [rulerExp_finset_sum]
    have hx_bound : ∀ x ∈ groupPorts X,
        rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) X then
          |tieProbAt ce z W x R - s| else 0) ≤ (2 : ℝ) ^ 20 * √a := by
      intro x hx
      have hxX : x.1 = X := mem_groupPorts.1 hx
      set t0 : ℝ := (2 : ℝ) ^ 20 * √a
      have ht0 : 0 < t0 := by positivity [h.params.a_pos]
      have hv := ruler_tie_variance_le h x
      have hv_one : rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) X then
          (tieProbAt ce z W x R - s) ^ 2 else 0) ≤ (2 : ℝ) ^ 40 * a := by
        refine (rulerExp_mono ce ht fun z W => ?_).trans hv
        rw [hxX]
        by_cases hc : oppMatchEvent (wordGraph ce z W) X
        · rw [ite_eq_left hc, ite_eq_left hc]
          rcases hR with rfl | rfl
          · linarith [sq_nonneg (tieProbAt ce z W x (opponents X).2 - s)]
          · linarith [sq_nonneg (tieProbAt ce z W x (opponents X).1 - s)]
        · rw [ite_eq_right hc, ite_eq_right hc]
      have ham : rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) X then
          |tieProbAt ce z W x R - s| else 0) ≤
          rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) X then
            (tieProbAt ce z W x R - s) ^ 2 else 0) / (2 * t0) + t0 / 2 := by
        have hrew : rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) X then
            (tieProbAt ce z W x R - s) ^ 2 else 0) / (2 * t0) + t0 / 2 =
            rulerExp ce (fun z W => (1 / (2 * t0)) * (if oppMatchEvent (wordGraph ce z W) X then
              (tieProbAt ce z W x R - s) ^ 2 else 0) + t0 / 2) := by
          rw [rulerExp_add, rulerExp_const ce htp, rulerExp_const_mul]; ring
        rw [hrew]
        refine rulerExp_mono ce ht fun z W => ?_
        by_cases hc : oppMatchEvent (wordGraph ce z W) X
        · rw [ite_eq_left hc, ite_eq_left hc]
          have := abs_le_sq_div_two_mul_add (y := tieProbAt ce z W x R - s) ht0
          linarith [show (1 / (2 * t0)) * (tieProbAt ce z W x R - s) ^ 2 =
            (tieProbAt ce z W x R - s) ^ 2 / (2 * t0) by ring]
        · rw [ite_eq_right hc, ite_eq_right hc, mul_zero, zero_add]; linarith
      have ht0_sq : (2 : ℝ) ^ 40 * a / (2 * t0) = t0 / 2 := by
        have hsq : t0 ^ 2 = (2 : ℝ) ^ 40 * a := by
          dsimp [t0]; rw [mul_pow, Real.sq_sqrt h.params.a_pos.le, ← pow_mul]
        rw [div_eq_div_iff (mul_pos zero_lt_two ht0).ne' two_ne_zero]
        linear_combination -2 * hsq
      have h2t0_nn : 0 ≤ 2 * t0 := (mul_pos zero_lt_two ht0).le
      calc _ ≤ (2 : ℝ) ^ 40 * a / (2 * t0) + t0 / 2 :=
            ham.trans (add_le_add (div_le_div_of_nonneg_right hv_one h2t0_nn) le_rfl)
        _ = t0 := by rw [ht0_sq]; ring
    calc ∑ x ∈ groupPorts X, rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) X then
            |tieProbAt ce z W x R - s| else 0)
        ≤ ∑ _ ∈ groupPorts X, ((2 : ℝ) ^ 20 * √a) := sum_le_sum hx_bound
      _ = 6 * (2 : ℝ) ^ 20 * √a := by
          simp only [sum_const, card_groupPorts, nsmul_eq_mul]; ring
  -- Compare `s ^ 6 * E[W_X]` and `E[C]` with `s ^ 17`
  have hWx : |rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) X then 1 else 0) -
      s ^ 11| ≤ 2 * a := by
    have h1 := (ruler_graph_forcing h).2.1 (opponents X).1 (opponents X).2 (opponents_spec X).1 0
    have h2 := h.cuts.mr (opponents X).1 (opponents X).2 (opponents_spec X).1 0
    have hpi0 : pairWeightZ s 0 = s := ite_eq_left rfl
    rw [hpi0] at h2
    have hs11 : s ^ 10 * s = s ^ 11 := by ring
    rw [hs11] at h2
    have heq0 : rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) X then (1 : ℝ) else 0) =
        rulerExp ce (fun z W => if twoDisplay (wordGraph ce z W) (opponents X).1 (opponents X).2 ∧
          hasShiftMatching (wordGraph ce z W) (opponents X).1 (opponents X).2 0
          then 1 else 0) := by
      congr 1; funext z W
      by_cases hc : oppMatchEvent (wordGraph ce z W) X
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2⟩]
      · rw [ite_eq_right hc, ite_eq_right (fun h0 => hc ⟨h0.1, h0.2⟩)]
    rw [heq0]
    have hab1 := abs_le.1 h1; have hab2 := abs_le.1 h2
    exact abs_le.2 ⟨by linarith only [hab1.2, hab2.1, hδa],
      by linarith only [hab1.1, hab2.2, hδa]⟩
  have hC : |rulerExp ce (fun z W => if fullAgreeEvent (wordGraph ce z W) then 1 else 0) -
      s ^ 17| ≤ 2 * a := by
    have h1 := (ruler_graph_forcing h).2.2.1
    have h2 := h.cuts.fullAgree
    have hab1 := abs_le.1 h1; have hab2 := abs_le.1 h2
    exact abs_le.2 ⟨by linarith only [hab1.2, hab2.1, hδa],
      by linarith only [hab1.1, hab2.2, hδa]⟩
  have hs6_Icc : s ^ 6 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg h.params.s_pos.le 6, pow_le_one₀ h.params.s_pos.le h.params.s_le_one⟩
  have h6Wx : s ^ 6 * rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) X then 1 else 0) -
      s ^ 17 ≤ 2 * a := by
    have h1 : s ^ 6 * (rulerExp ce (fun z W =>
        if oppMatchEvent (wordGraph ce z W) X then 1 else 0) - s ^ 11) ≤ 2 * a := by
      calc _ ≤ s ^ 6 * (2 * a) := mul_le_mul_of_nonneg_left (abs_le.1 hWx).2 hs6_Icc.1
        _ ≤ 1 * (2 * a) := mul_le_mul_of_nonneg_right hs6_Icc.2 (by linarith only [h.params.a_pos])
        _ = 2 * a := one_mul _
    linarith only [h1, show s ^ 6 * s ^ 11 = s ^ 17 by ring]
  have ha_le_sqrt : a ≤ √a := by
    have h1 : √a ≤ 1 := Real.sqrt_le_one.2 h.params.a_lt_one.le
    calc a = √a * √a := (Real.mul_self_sqrt h.params.a_pos.le).symm
      _ ≤ √a * 1 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg a)
      _ = √a := mul_one _
  have hab_tel := (abs_le.1 htel).2
  have hab_C := (abs_le.1 hC).1
  have hcoef : (6 * (2 : ℝ) ^ 20 + 4 : ℝ) ≤ (2 : ℝ) ^ 32 := by
    have h1 : (4 : ℝ) ≤ (2 : ℝ) ^ 20 :=
      (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).le.trans (pow_le_pow_right₀ (by norm_num) (by decide))
    have h2 : (7 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
    calc 6 * (2 : ℝ) ^ 20 + 4 ≤ 6 * (2 : ℝ) ^ 20 + (2 : ℝ) ^ 20 := add_le_add le_rfl h1
      _ = 7 * (2 : ℝ) ^ 20 := by ring
      _ ≤ (2 : ℝ) ^ 3 * (2 : ℝ) ^ 20 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (2 : ℝ) ^ 23 := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ 32 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hsqnn : 0 ≤ √a := Real.sqrt_nonneg a
  have hstep : rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) X then
        ∏ x ∈ groupPorts X, tieProbAt ce z W x R else 0) -
      rulerExp ce (fun z W => if fullAgreeEvent (wordGraph ce z W) then 1 else 0) ≤
      (6 * (2 : ℝ) ^ 20 + 4) * √a := by
    linarith only [hab_tel, h6Wx, hab_C, ha_le_sqrt]
  exact hstep.trans (mul_le_mul_of_nonneg_right hcoef hsqnn)

open scoped Classical in
/-- **Box factorization `(6)`.**
for every group `X : Fin 3` with opponents `(P, Q) = opponents X`, the full agreement event `C`
differs from `W_X ∧ ∀ x ∈ groupPorts X, selectSign G x P = 0` (and identically for `Q`) on mass
at most `2 ^ 32 * √a`. -/
theorem ruler_box_agreement_le {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce) (X : Fin 3) :
    rulerExp ce (fun z W =>
      if (fullAgreeEvent (wordGraph ce z W) ↔
          (oppMatchEvent (wordGraph ce z W) X ∧
            ∀ x ∈ groupPorts X, selectSign (wordGraph ce z W) x (opponents X).1 = 0))
      then 0 else 1) ≤ (2 : ℝ) ^ 32 * √a ∧
    rulerExp ce (fun z W =>
      if (fullAgreeEvent (wordGraph ce z W) ↔
          (oppMatchEvent (wordGraph ce z W) X ∧
            ∀ x ∈ groupPorts X, selectSign (wordGraph ce z W) x (opponents X).2 = 0))
      then 0 else 1) ≤ (2 : ℝ) ^ 32 * √a :=
  ⟨ruler_box_agreement_side h X (opponents X).1 (.inl rfl),
   ruler_box_agreement_side h X (opponents X).2 (.inr rfl)⟩

end Percolation.SiteRuler
