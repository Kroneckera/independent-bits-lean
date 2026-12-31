/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteStars.Background

/-!
# Simultaneous reading estimates

We replace the actual tag readings by the ideal arm-selection law, accounting separately for the
coupling, tag disagreement and the deletion error. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteStars

variable {h lL lR N : ℕ} {T V E : Type*}

open Classical in
/-- Exact evaluation of the idealized `ce` reading expectation via `ce_condExp_guards` and
`bernExp_armSel_eq`. -/
private lemma star_reading_ideal_eval [DecidableEq T]
    (sd : StarData h lL lR T) (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate)
    (a : Fin lL) (b : Fin lR) :
    let projV (y : PortObs (2 * h) sd.probeL) : Setoid sd.V :=
      y.snd.comap fun v : sd.V => .inl ⟨v.val, mem_union_left _ (mem_union_left _ v.property)⟩
    let bg (π : Setoid sd.V) : ℝ :=
      ce.envExp fun z => if projV (ce.obs z (fun _ => false)) = π then 1 else 0
    ce.envExp (fun z => bernExp (ce.siteBias z) fun σ =>
      if (∀ j ∈ sd.setL a ∪ sd.setR b, (ce.obs z σ).fst (sd.idxM j) = false) ∧
          ¬sd.starNoConnEvent (projV (ce.obs z (fun _ => false))) a b
            (fun j => (ce.obs z σ).fst (sd.idxM j) && (ce.obs z σ).fst (sd.idxH j))
      then (1 : ℝ) else 0) =
      ((∏ j ∈ sd.setL a, (1 - (sd.arm j).rateX)) *
        ∏ j ∈ sd.setR b, (1 - (sd.arm j).rateX)) *
      (1 - ∑ π : Setoid sd.V, bg π * sd.starNoConnProb π a b) := by
  dsimp only
  set projV : PortObs (2 * h) sd.probeL → Setoid sd.V :=
    fun y => y.snd.comap fun v : sd.V =>
      .inl ⟨v.val, mem_union_left _ (mem_union_left _ v.property)⟩
  set bg : Setoid sd.V → ℝ :=
    fun π => ce.envExp fun z => if projV (ce.obs z (fun _ => false)) = π then 1 else 0
  set D := (∏ j ∈ sd.setL a, (1 - (sd.arm j).rateX)) *
    ∏ j ∈ sd.setR b, (1 - (sd.arm j).rateX)
  have hdisj : Disjoint (sd.setL a) (sd.setR b) := Finset.disjoint_left.2 fun j hL hR => by
    have h1 := sd.setL_side a j hL; have h2 := sd.setR_side b j hR
    rw [h1] at h2; exact Bool.false_ne_true h2
  have hD_eq : D = ∏ j ∈ sd.setL a ∪ sd.setR b, (1 - (sd.arm j).rateX) :=
    (prod_union hdisj).symm
  -- Equivalence `Fin h ⊕ Fin h ≃ Fin (2 * h)`
  let e : Fin h ⊕ Fin h ≃ Fin (2 * h) :=
    { toFun := Sum.elim sd.idxM sd.idxH
      invFun := fun i =>
        if hi : i.val < h then .inl ⟨i.val, hi⟩ else .inr ⟨i.val - h, by omega⟩
      left_inv := fun u => by
        cases u with
        | inl j => simp [StarData.idxM, j.isLt]
        | inr j =>
          have hn : ¬(h + j.val < h) := by omega
          simp [StarData.idxH, hn]
      right_inv := fun i => by
        by_cases hi : i.val < h
        · simp [hi, StarData.idxM]
        · simp only [hi, ↓reduceDIte, Sum.elim_inr]
          exact Fin.ext (by dsimp [StarData.idxH]; omega) }
  have hper_z : ∀ z : ce.Env,
      bernExp (ce.siteBias z) (fun σ =>
        if (∀ j ∈ sd.setL a ∪ sd.setR b, (ce.obs z σ).fst (sd.idxM j) = false) ∧
            ¬sd.starNoConnEvent (projV (ce.obs z (fun _ => false))) a b
              (fun j => (ce.obs z σ).fst (sd.idxM j) && (ce.obs z σ).fst (sd.idxH j))
        then (1 : ℝ) else 0) =
      D * (1 - sd.starNoConnProb (projV (ce.obs z (fun _ => false))) a b) := fun z => by
    set π := projV (ce.obs z (fun _ => false))
    let F : (Fin h → Bool) → ℝ := fun sel => if ¬sd.starNoConnEvent π a b sel then 1 else 0
    have hF_indep : ∀ sel₁ sel₂ : Fin h → Bool,
        (∀ j ∉ sd.setL a ∪ sd.setR b, sel₁ j = sel₂ j) → F sel₁ = F sel₂ := fun s₁ s₂ hEq => by
      dsimp [F]
      have hiff : sd.starNoConnEvent π a b s₁ ↔ sd.starNoConnEvent π a b s₂ := by
        refine forall₂_congr fun j₁ j₂ => imp_congr_right fun hs₁ => imp_congr_right fun hs₂ =>
          imp_congr_right fun hj₁L => imp_congr_right fun hj₂R => ?_
        have hj₁R : j₁ ∉ sd.setR b := fun hm =>
          Bool.false_ne_true (hs₁.symm.trans (sd.setR_side b j₁ hm))
        have hj₂L : j₂ ∉ sd.setL a := fun hm =>
          Bool.false_ne_true ((sd.setL_side a j₂ hm).symm.trans hs₂)
        have h1 : s₁ j₁ = s₂ j₁ := hEq j₁ (by simp [hj₁L, hj₁R])
        have h2 : s₁ j₂ = s₂ j₂ := hEq j₂ (by simp [hj₂L, hj₂R])
        rw [h1, h2]
      simp only [hiff]
    let H : (Fin (2 * h) → Bool) → ℝ := fun g =>
      if ∀ j ∈ sd.setL a ∪ sd.setR b, g (sd.idxM j) = false then
        F (fun j => g (sd.idxM j) && g (sd.idxH j))
      else 0
    have hguard_step : bernExp (ce.siteBias z) (fun σ =>
        if (∀ j ∈ sd.setL a ∪ sd.setR b, (ce.obs z σ).fst (sd.idxM j) = false) ∧
            ¬sd.starNoConnEvent π a b
              (fun j => (ce.obs z σ).fst (sd.idxM j) && (ce.obs z σ).fst (sd.idxH j))
        then (1 : ℝ) else 0) = bernExp sd.halfRate H := by
      rw [← ce_condExp_guards ce z H]
      refine bernExp_congr _ fun σ => ?_
      dsimp [H, F]
      by_cases h1 : ∀ j ∈ sd.setL a ∪ sd.setR b, (ce.obs z σ).fst (sd.idxM j) = false
      · rw [ite_eq_left h1]
        by_cases h2 : ¬sd.starNoConnEvent π a b
            (fun j => (ce.obs z σ).fst (sd.idxM j) && (ce.obs z σ).fst (sd.idxH j))
        · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2]
        · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
    rw [hguard_step]
    let eqv : (Fin (2 * h) → Bool) ≃ (Fin h ⊕ Fin h → Bool) :=
      Equiv.arrowCongr e.symm (Equiv.refl Bool)
    have hreindex : bernExp sd.halfRate H =
        bernExp (Sum.elim (fun j => (sd.arm j).rateX) (fun j => (sd.arm j).rateY)) (fun ω =>
          if ∀ j ∈ sd.setL a ∪ sd.setR b, ω (.inl j) = false then
            F (fun j => ω (.inl j) && ω (.inr j))
          else 0) := by
      rw [bernExp, bernExp, ← Equiv.sum_comp eqv]
      refine sum_congr rfl fun g _ => ?_
      have hwt : bernWeight sd.halfRate g =
          bernWeight (Sum.elim (fun j => (sd.arm j).rateX) (fun j => (sd.arm j).rateY))
            (eqv g) := by
        rw [bernWeight, bernWeight]
        symm
        refine Fintype.prod_equiv e _ _ fun u => ?_
        cases u with
        | inl j => simp [e, eqv]
        | inr j => simp [e, eqv]
      have hH : H g = (if ∀ j ∈ sd.setL a ∪ sd.setR b, eqv g (.inl j) = false then
          F (fun j => eqv g (.inl j) && eqv g (.inr j)) else 0) := rfl
      rw [hwt, hH]
    rw [hreindex, bernExp_armSel_eq _ _ (sd.setL a ∪ sd.setR b) F hF_indep, ← hD_eq]
    congr 1
    rw [StarData.starNoConnProb, bernProb_def,
      ← bernExp_const (fun j : Fin h => (sd.arm j).rateX * (sd.arm j).rateY) 1, ← bernExp_sub]
    refine bernExp_congr _ fun sel => ?_
    simp only [F, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    by_cases hE : sd.starNoConnEvent π a b sel
    · simp only [hE, not_true_eq_false, ↓reduceIte, sub_self]
    · simp only [hE, not_false_eq_true, ↓reduceIte, sub_zero]
  rw [show ce.envExp (fun z => bernExp (ce.siteBias z) fun σ =>
        if (∀ j ∈ sd.setL a ∪ sd.setR b, (ce.obs z σ).fst (sd.idxM j) = false) ∧
            ¬sd.starNoConnEvent (projV (ce.obs z (fun _ => false))) a b
              (fun j => (ce.obs z σ).fst (sd.idxM j) && (ce.obs z σ).fst (sd.idxH j))
        then (1 : ℝ) else 0) =
      ce.envExp (fun z => D * (1 - sd.starNoConnProb (projV (ce.obs z (fun _ => false))) a b)) from
    congrArg ce.envExp (funext hper_z)]
  rw [ce.envExp_const_mul, ce.envExp_sub, ce.envExp_const]
  congr 2
  -- Rewrite `ce.envExp (fun z => starNoConnProb (projV (ce.obs z 0)) a b)` as `∑ π, bg π * ...`
  symm
  calc ∑ π : Setoid sd.V, bg π * sd.starNoConnProb π a b
      = ∑ π : Setoid sd.V, ∑ z : ce.Env,
          ce.envW z * (if projV (ce.obs z (fun _ => false)) = π then (1 : ℝ) else 0) *
            sd.starNoConnProb π a b := by
        refine sum_congr rfl fun π _ => ?_
        dsimp only [bg]; rw [ContactExperiment.envExp_apply, sum_mul]
    _ = ∑ z : ce.Env, ∑ π : Setoid sd.V,
          ce.envW z * ((if projV (ce.obs z (fun _ => false)) = π then (1 : ℝ) else 0) *
            sd.starNoConnProb π a b) := by
        rw [sum_comm]
        exact sum_congr rfl fun z _ => sum_congr rfl fun π _ => mul_assoc _ _ _
    _ = ∑ z : ce.Env, ce.envW z *
          sd.starNoConnProb (projV (ce.obs z (fun _ => false))) a b := by
        refine sum_congr rfl fun z _ => ?_
        rw [← mul_sum]; congr 1
        rw [sum_eq_single (projV (ce.obs z (fun _ => false)))]
        · rw [ite_eq_left (Eq.refl (projV (ce.obs z (fun _ => false)))), one_mul]
        · intro π _ hne; rw [ite_eq_right (Ne.symm hne), zero_mul]
        · intro h; exact absurd (mem_univ _) h
    _ = ce.envExp (fun z => sd.starNoConnProb (projV (ce.obs z (fun _ => false))) a b) := rfl

private lemma abs_five_unit_le {a b c d e : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (he : e ∈ Set.Icc (0 : ℝ) 1) :
    |a - b - c + d - e| ≤ 3 :=
  abs_le.2 ⟨by linarith only [ha.1, hb.2, hc.2, hd.1, he.2],
    by linarith only [ha.2, hb.1, hc.1, hd.2, he.1]⟩

/-- Step A of `star_reading_pair_bound`: replace the alternating sum of pair probabilities
`Num` by `Pr_G(c ∼ d ∧ ¬(tagL a ∼ c) ∧ ¬(tagR b ∼ d))` up to `48 ε ^ 60`. -/
private lemma star_reading_stepA [Finite T] [DecidableEq T] [Fintype E] [DecidableEq E]
    (sd : StarData h lL lR T) {ε : ℝ}
    (G : Network V E) (f : T → V) {p : E → ℝ} (hp_bias : IsBias p)
    (hleak_tagL : ∀ a : Fin lL, ∀ v ∈ sd.nonMonSet, v ≠ sd.c → v ≠ sd.tagL a →
      bernProb p {ω | G.conn ω (f (sd.tagL a)) (f v) ∧
        ¬G.conn ω (f (sd.tagL a)) (f sd.c)} ≤ 4 * ε ^ 60)
    (hleak_tagR : ∀ b : Fin lR, ∀ v ∈ sd.nonMonSet, v ≠ sd.d → v ≠ sd.tagR b →
      bernProb p {ω | G.conn ω (f (sd.tagR b)) (f v) ∧
        ¬G.conn ω (f (sd.tagR b)) (f sd.d)} ≤ 4 * ε ^ 60)
    (a : Fin lL) (b : Fin lR) :
    let μ := G.termLaw f p
    |(connProb μ sd.c sd.d - connProb μ (sd.tagL a) sd.d -
        connProb μ sd.c (sd.tagR b) + connProb μ (sd.tagL a) (sd.tagR b)) -
      bernProb p {ω | G.conn ω (f sd.c) (f sd.d) ∧
        ¬G.conn ω (f (sd.tagL a)) (f sd.c) ∧ ¬G.conn ω (f (sd.tagR b)) (f sd.d)}| ≤
      48 * ε ^ 60 := by
  classical
  dsimp only
  set μ := G.termLaw f p
  have hsub : (connProb μ sd.c sd.d - connProb μ (sd.tagL a) sd.d -
        connProb μ sd.c (sd.tagR b) + connProb μ (sd.tagL a) (sd.tagR b)) -
      bernProb p {ω | G.conn ω (f sd.c) (f sd.d) ∧
        ¬G.conn ω (f (sd.tagL a)) (f sd.c) ∧ ¬G.conn ω (f (sd.tagR b)) (f sd.d)} =
      bernExp p (fun ω =>
        (if G.conn ω (f sd.c) (f sd.d) then (1 : ℝ) else 0) -
        (if G.conn ω (f (sd.tagL a)) (f sd.d) then 1 else 0) -
        (if G.conn ω (f sd.c) (f (sd.tagR b)) then 1 else 0) +
        (if G.conn ω (f (sd.tagL a)) (f (sd.tagR b)) then 1 else 0) -
        (if G.conn ω (f sd.c) (f sd.d) ∧ ¬G.conn ω (f (sd.tagL a)) (f sd.c) ∧
            ¬G.conn ω (f (sd.tagR b)) (f sd.d) then 1 else 0)) := by
    dsimp only [μ]
    rw [connProb_termLaw, connProb_termLaw, connProb_termLaw, connProb_termLaw,
      bernProb_def, bernProb_def, bernProb_def, bernProb_def, bernProb_def,
      ← bernExp_sub, ← bernExp_sub, ← bernExp_add, ← bernExp_sub]
    refine bernExp_congr p fun ω => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have h01 : ∀ P : Prop, [Decidable P] → (if P then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 :=
    fun P _ => by by_cases h : P <;> simp [h]
  have hpw : ∀ ω : E → Bool,
      |(if G.conn ω (f sd.c) (f sd.d) then (1 : ℝ) else 0) -
       (if G.conn ω (f (sd.tagL a)) (f sd.d) then 1 else 0) -
       (if G.conn ω (f sd.c) (f (sd.tagR b)) then 1 else 0) +
       (if G.conn ω (f (sd.tagL a)) (f (sd.tagR b)) then 1 else 0) -
       (if G.conn ω (f sd.c) (f sd.d) ∧ ¬G.conn ω (f (sd.tagL a)) (f sd.c) ∧
           ¬G.conn ω (f (sd.tagR b)) (f sd.d) then 1 else 0)| ≤
      3 * ((if G.conn ω (f (sd.tagL a)) (f sd.d) ∧ ¬G.conn ω (f (sd.tagL a)) (f sd.c)
            then (1 : ℝ) else 0) +
           (if G.conn ω (f (sd.tagR b)) (f sd.c) ∧ ¬G.conn ω (f (sd.tagR b)) (f sd.d)
            then 1 else 0) +
           (if G.conn ω (f (sd.tagL a)) (f (sd.tagR b)) ∧ ¬G.conn ω (f (sd.tagL a)) (f sd.c)
            then 1 else 0) +
           (if G.conn ω (f (sd.tagR b)) (f (sd.tagL a)) ∧ ¬G.conn ω (f (sd.tagR b)) (f sd.d)
            then 1 else 0)) := fun ω => by
    have hbd3 : |(if G.conn ω (f sd.c) (f sd.d) then (1 : ℝ) else 0) -
         (if G.conn ω (f (sd.tagL a)) (f sd.d) then 1 else 0) -
         (if G.conn ω (f sd.c) (f (sd.tagR b)) then 1 else 0) +
         (if G.conn ω (f (sd.tagL a)) (f (sd.tagR b)) then 1 else 0) -
         (if G.conn ω (f sd.c) (f sd.d) ∧ ¬G.conn ω (f (sd.tagL a)) (f sd.c) ∧
             ¬G.conn ω (f (sd.tagR b)) (f sd.d) then 1 else 0)| ≤ 3 :=
      abs_five_unit_le (h01 _) (h01 _) (h01 _) (h01 _) (h01 _)
    have hn1 := (h01 (G.conn ω (f (sd.tagL a)) (f sd.d) ∧ ¬G.conn ω (f (sd.tagL a)) (f sd.c))).1
    have hn2 := (h01 (G.conn ω (f (sd.tagR b)) (f sd.c) ∧ ¬G.conn ω (f (sd.tagR b)) (f sd.d))).1
    have hn3 := (h01 (G.conn ω (f (sd.tagL a)) (f (sd.tagR b)) ∧
      ¬G.conn ω (f (sd.tagL a)) (f sd.c))).1
    have hn4 := (h01 (G.conn ω (f (sd.tagR b)) (f (sd.tagL a)) ∧
      ¬G.conn ω (f (sd.tagR b)) (f sd.d))).1
    by_cases h1 : G.conn ω (f (sd.tagL a)) (f sd.d) ∧ ¬G.conn ω (f (sd.tagL a)) (f sd.c)
    · rw [ite_eq_left h1]; linarith only [hbd3, hn2, hn3, hn4]
    · by_cases h2 : G.conn ω (f (sd.tagR b)) (f sd.c) ∧ ¬G.conn ω (f (sd.tagR b)) (f sd.d)
      · rw [ite_eq_left h2]; linarith only [hbd3, hn1, hn3, hn4]
      · by_cases h3 : G.conn ω (f (sd.tagL a)) (f (sd.tagR b)) ∧
            ¬G.conn ω (f (sd.tagL a)) (f sd.c)
        · rw [ite_eq_left h3]; linarith only [hbd3, hn1, hn2, hn4]
        · by_cases h4 : G.conn ω (f (sd.tagR b)) (f (sd.tagL a)) ∧
              ¬G.conn ω (f (sd.tagR b)) (f sd.d)
          · rw [ite_eq_left h4]; linarith only [hbd3, hn1, hn2, hn3]
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
            have hLd : G.conn ω (f (sd.tagL a)) (f sd.d) ↔
                G.conn ω (f (sd.tagL a)) (f sd.c) ∧ G.conn ω (f sd.c) (f sd.d) :=
              ⟨fun h => by
                have hL : G.conn ω (f (sd.tagL a)) (f sd.c) := by_contra fun hn => h1 ⟨h, hn⟩
                exact ⟨hL, (G.conn ω).trans' ((G.conn ω).symm' hL) h⟩,
               fun ⟨hL, hcd⟩ => (G.conn ω).trans' hL hcd⟩
            have hRc : G.conn ω (f sd.c) (f (sd.tagR b)) ↔
                G.conn ω (f (sd.tagR b)) (f sd.d) ∧ G.conn ω (f sd.c) (f sd.d) :=
              ⟨fun h => by
                have hR : G.conn ω (f (sd.tagR b)) (f sd.d) :=
                  by_contra fun hn => h2 ⟨(G.conn ω).symm' h, hn⟩
                exact ⟨hR, (G.conn ω).trans' h hR⟩,
               fun ⟨hR, hcd⟩ => (G.conn ω).trans' hcd ((G.conn ω).symm' hR)⟩
            have hLR : G.conn ω (f (sd.tagL a)) (f (sd.tagR b)) ↔
                G.conn ω (f (sd.tagL a)) (f sd.c) ∧ G.conn ω (f (sd.tagR b)) (f sd.d) ∧
                  G.conn ω (f sd.c) (f sd.d) :=
              ⟨fun h => by
                have hL : G.conn ω (f (sd.tagL a)) (f sd.c) := by_contra fun hn => h3 ⟨h, hn⟩
                have hR : G.conn ω (f (sd.tagR b)) (f sd.d) :=
                  by_contra fun hn => h4 ⟨(G.conn ω).symm' h, hn⟩
                exact ⟨hL, hR,
                  (G.conn ω).trans' ((G.conn ω).symm' hL) ((G.conn ω).trans' h hR)⟩,
               fun ⟨hL, hR, hcd⟩ =>
                (G.conn ω).trans' hL ((G.conn ω).trans' hcd ((G.conn ω).symm' hR))⟩
            simp only [hLd, hRc, hLR]
            by_cases hA : G.conn ω (f sd.c) (f sd.d)
            · by_cases hL : G.conn ω (f (sd.tagL a)) (f sd.c) <;>
                by_cases hR : G.conn ω (f (sd.tagR b)) (f sd.d) <;> simp [hA, hL, hR]
            · simp [hA]
  have hL1 := hleak_tagL a sd.d
    (probeL_subset_nonMonSet sd (by unfold StarData.probeL StarData.extSet; simp))
    (fun h => by cases sd.loc_injective h) (fun h => by cases sd.loc_injective h)
  have hL2 := hleak_tagR b sd.c
    (probeL_subset_nonMonSet sd (by unfold StarData.probeL StarData.extSet; simp))
    (fun h => by cases sd.loc_injective h) (fun h => by cases sd.loc_injective h)
  have hL3 := hleak_tagL a (sd.tagR b) (tagR_mem_nonMonSet sd b)
    (fun h => by cases sd.loc_injective h) (fun h => by cases sd.loc_injective h)
  have hL4 := hleak_tagR b (sd.tagL a) (tagL_mem_nonMonSet sd a)
    (fun h => by cases sd.loc_injective h) (fun h => by cases sd.loc_injective h)
  rw [hsub]
  have habs : |bernExp p (fun ω =>
      (if G.conn ω (f sd.c) (f sd.d) then (1 : ℝ) else 0) -
       (if G.conn ω (f (sd.tagL a)) (f sd.d) then 1 else 0) -
       (if G.conn ω (f sd.c) (f (sd.tagR b)) then 1 else 0) +
       (if G.conn ω (f (sd.tagL a)) (f (sd.tagR b)) then 1 else 0) -
       (if G.conn ω (f sd.c) (f sd.d) ∧ ¬G.conn ω (f (sd.tagL a)) (f sd.c) ∧
           ¬G.conn ω (f (sd.tagR b)) (f sd.d) then 1 else 0))| ≤
      bernExp p (fun ω =>
      |(if G.conn ω (f sd.c) (f sd.d) then (1 : ℝ) else 0) -
       (if G.conn ω (f (sd.tagL a)) (f sd.d) then 1 else 0) -
       (if G.conn ω (f sd.c) (f (sd.tagR b)) then 1 else 0) +
       (if G.conn ω (f (sd.tagL a)) (f (sd.tagR b)) then 1 else 0) -
       (if G.conn ω (f sd.c) (f sd.d) ∧ ¬G.conn ω (f (sd.tagL a)) (f sd.c) ∧
           ¬G.conn ω (f (sd.tagR b)) (f sd.d) then 1 else 0)|) := by
    rw [bernExp, bernExp]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
    rw [abs_mul, abs_of_nonneg (bernWeight_nonneg hp_bias ω)]
  have hle := habs.trans (bernExp_mono hp_bias hpw)
  simp only [bernExp_const_mul, bernExp_add] at hle
  have hconv : ∀ (P : (E → Bool) → Prop) (d : ∀ ω, Decidable (P ω)),
      bernExp p (fun ω => @ite ℝ (P ω) (d ω) 1 0) = bernProb p {ω | P ω} := fun P _ => by
    rw [bernProb_def]; refine bernExp_congr p fun ω => by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [hconv, hconv, hconv, hconv] at hle
  linarith only [hle, hL1, hL2, hL3, hL4]

open Classical in
/-- Step B of `star_reading_pair_bound`: replace tag hits by root-half guard unions and pass to
`ce` via `hTV` (`≤ (4 N + 2) ε ^ 6`). -/
private lemma star_reading_stepB [Finite T] [DecidableEq T] [Fintype E] [DecidableEq E]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G : Network V E) (f : T → V) {p : E → ℝ} (hp_bias : IsBias p)
    (htests : sd.StarPairTests hp.h_pos (G.termLaw f p) ε)
    (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate)
    (hTV : (1 / 2 : ℝ) * ∑ y : PortObs (2 * h) sd.probeL,
      |sd.toPortMonitorData.toPortTriple.obsLaw G f p y - ce.obsLaw y| ≤ 2 * ε ^ 6)
    (hleak_half : ∀ i : Fin (2 * h), ∀ v ∈ sd.nonMonSet, v ≠ sd.halfA i → v ≠ sd.halfB i →
      bernProb p {ω | G.conn ω (f (sd.halfB i)) (f v) ∧
        ¬G.conn ω (f (sd.halfB i)) (f (sd.halfA i))} ≤ 4 * ε ^ 60)
    (a : Fin lL) (b : Fin lR) :
    let extOf (y : PortObs (2 * h) sd.probeL) : Setoid sd.extSet :=
      y.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
    let ec : sd.extSet := ⟨sd.c, by unfold StarData.extSet; simp⟩
    let ed : sd.extSet := ⟨sd.d, by unfold StarData.extSet; simp⟩
    |bernProb p {ω | G.conn ω (f sd.c) (f sd.d) ∧
        ¬G.conn ω (f (sd.tagL a)) (f sd.c) ∧ ¬G.conn ω (f (sd.tagR b)) (f sd.d)} -
      ce.exp (fun y =>
        if extOf y ec ed ∧ ∀ j ∈ sd.setL a ∪ sd.setR b, y.fst (sd.idxM j) = false
        then 1 else 0)| ≤ (4 * (N : ℝ) + 2) * ε ^ 6 := by
  dsimp only
  set pm := sd.toPortMonitorData
  set extOf : PortObs (2 * h) sd.probeL → Setoid sd.extSet :=
    fun y => y.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
  set ec : sd.extSet := ⟨sd.c, by unfold StarData.extSet; simp⟩
  set ed : sd.extSet := ⟨sd.d, by unfold StarData.extSet; simp⟩
  let φ : PortObs (2 * h) sd.probeL → ℝ := fun y =>
    if extOf y ec ed ∧ ∀ j ∈ sd.setL a ∪ sd.setR b, y.fst (sd.idxM j) = false then 1 else 0
  have hta := tag_agreement_general sd hp G f hp_bias htests ce hTV hleak_half
    (sd.tagL a) sd.c (sd.setL a) (tagL_mem_nonMonSet sd a)
    (probeL_subset_nonMonSet sd (mem_union_left _ ec.property))
    (fun j hj => by simp [StarData.armRoot, sd.setL_side a j hj])
    (fun j _ => ⟨(fun h => by cases sd.loc_injective h),
      (fun h => by cases sd.loc_injective h)⟩)
    (fun j _ => ⟨(fun h => by cases sd.loc_injective h),
      (fun h => by cases sd.loc_injective h)⟩)
    (htests.tagL_tests a).1 (htests.tagL_tests a).2
  have htb := tag_agreement_general sd hp G f hp_bias htests ce hTV hleak_half
    (sd.tagR b) sd.d (sd.setR b) (tagR_mem_nonMonSet sd b)
    (probeL_subset_nonMonSet sd (mem_union_left _ ed.property))
    (fun j hj => by simp [StarData.armRoot, sd.setR_side b j hj])
    (fun j _ => ⟨(fun h => by cases sd.loc_injective h),
      (fun h => by cases sd.loc_injective h)⟩)
    (fun j _ => ⟨(fun h => by cases sd.loc_injective h),
      (fun h => by cases sd.loc_injective h)⟩)
    (htests.tagR_tests b).1 (htests.tagR_tests b).2
  have hG_diff : |bernProb p {ω | G.conn ω (f sd.c) (f sd.d) ∧
        ¬G.conn ω (f (sd.tagL a)) (f sd.c) ∧ ¬G.conn ω (f (sd.tagR b)) (f sd.d)} -
      bernExp p (fun ω => φ (pm.toPortTriple.obs G f ω))| ≤ 4 * (N : ℝ) * ε ^ 6 := by
    rw [bernProb_def, ← bernExp_sub]
    refine (?_ : |bernExp p _| ≤ bernExp p (fun ω =>
        |({ω | G.conn ω (f sd.c) (f sd.d) ∧ ¬G.conn ω (f (sd.tagL a)) (f sd.c) ∧
            ¬G.conn ω (f (sd.tagR b)) (f sd.d)}.indicator (1 : (E → Bool) → ℝ)) ω -
          φ (pm.toPortTriple.obs G f ω)|)).trans ?_
    · rw [bernExp, bernExp]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
      rw [abs_mul, abs_of_nonneg (bernWeight_nonneg hp_bias ω)]
    have hpw : ∀ ω : E → Bool,
        |({ω | G.conn ω (f sd.c) (f sd.d) ∧ ¬G.conn ω (f (sd.tagL a)) (f sd.c) ∧
            ¬G.conn ω (f (sd.tagR b)) (f sd.d)}.indicator (1 : (E → Bool) → ℝ)) ω -
          φ (pm.toPortTriple.obs G f ω)| ≤
        ({ω | ¬(G.conn ω (f (sd.tagL a)) (f sd.c) ↔
          ∃ j ∈ sd.setL a, G.conn ω (f (sd.BM j)) (f (sd.AM j)))}.indicator
          (1 : (E → Bool) → ℝ)) ω +
        ({ω | ¬(G.conn ω (f (sd.tagR b)) (f sd.d) ↔
          ∃ j ∈ sd.setR b, G.conn ω (f (sd.BM j)) (f (sd.AM j)))}.indicator
          (1 : (E → Bool) → ℝ)) ω := fun ω => by
      simp only [φ, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      have hφ_iff : (extOf (pm.toPortTriple.obs G f ω) ec ed ∧
          ∀ j ∈ sd.setL a ∪ sd.setR b, (pm.toPortTriple.obs G f ω).fst (sd.idxM j) = false) ↔
          (G.conn ω (f sd.c) (f sd.d) ∧
            (¬∃ j ∈ sd.setL a, G.conn ω (f (sd.BM j)) (f (sd.AM j))) ∧
            (¬∃ j ∈ sd.setR b, G.conn ω (f (sd.BM j)) (f (sd.AM j)))) := by
        have h1 : extOf (pm.toPortTriple.obs G f ω) ec ed ↔ G.conn ω (f sd.c) (f sd.d) :=
          Iff.rfl
        have h2 : (∀ j ∈ sd.setL a ∪ sd.setR b,
            (pm.toPortTriple.obs G f ω).fst (sd.idxM j) = false) ↔
            (¬∃ j ∈ sd.setL a, G.conn ω (f (sd.BM j)) (f (sd.AM j))) ∧
            (¬∃ j ∈ sd.setR b, G.conn ω (f (sd.BM j)) (f (sd.AM j))) := by
          simp only [mem_union, or_imp, forall_and, not_exists, not_and,
            PortTriple.obs, pm, StarData.toPortMonitorData, StarData.halfB_idxM,
            StarData.halfA_idxM, decide_eq_false_iff_not]
        exact and_congr h1 h2
      simp only [hφ_iff]
      by_cases hL : G.conn ω (f (sd.tagL a)) (f sd.c) ↔
          ∃ j ∈ sd.setL a, G.conn ω (f (sd.BM j)) (f (sd.AM j))
      · by_cases hR : G.conn ω (f (sd.tagR b)) (f sd.d) ↔
            ∃ j ∈ sd.setR b, G.conn ω (f (sd.BM j)) (f (sd.AM j))
        · simp [hL, hR]
        · simp only [hR, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
      · simp only [hL, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
    have hle := bernExp_mono hp_bias hpw
    rw [bernExp_add, ← bernProb_def, ← bernProb_def] at hle
    linarith only [hle, hta, htb]
  have hce_diff : |bernExp p (fun ω => φ (pm.toPortTriple.obs G f ω)) - ce.exp φ| ≤ 2 * ε ^ 6 :=
    (SiteTrigger.abs_exp_obs_sub_ce_exp_le pm.toPortTriple G f p ce (φ := φ)
      (fun y => by dsimp [φ]; split_ifs <;> constructor <;> norm_num)).trans hTV
  have htri := abs_sub_le
    (bernProb p {ω | G.conn ω (f sd.c) (f sd.d) ∧
      ¬G.conn ω (f (sd.tagL a)) (f sd.c) ∧ ¬G.conn ω (f (sd.tagR b)) (f sd.d)})
    (bernExp p fun ω => φ (pm.toPortTriple.obs G f ω)) (ce.exp φ)
  linarith only [htri, hG_diff, hce_diff]

open Classical in
/-- Step C of `star_reading_pair_bound`: compare the `ce` reading expectation with the idealized
expression using sequential deletion `hseq` and all-off root isolation `hiso`. -/
private lemma star_reading_stepC [DecidableEq T]
    (sd : StarData h lL lR T) {ε : ℝ}
    (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate)
    (hseq : ce.envExp (fun z => bernExp (ce.siteBias z) fun σ =>
      let extOf (y : PortObs (2 * h) sd.probeL) : Setoid sd.extSet :=
        y.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
      if extOf (ce.obs z σ) ≠
          mergedExtConn sd (extOf (ce.obs z (fun _ => false)))
            (fun j => (ce.obs z σ).fst (sd.idxM j) && (ce.obs z σ).fst (sd.idxH j))
      then (1 : ℝ) else 0) ≤ 20 * (N : ℝ) ^ 2 * ε ^ 4)
    (hiso : ce.envExp (fun z =>
      let extOf (y : PortObs (2 * h) sd.probeL) : Setoid sd.extSet :=
        y.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
      let ec : sd.extSet := ⟨sd.c, by unfold StarData.extSet; simp⟩
      let ed : sd.extSet := ⟨sd.d, by unfold StarData.extSet; simp⟩
      if (∀ v : sd.extSet, v.val ≠ sd.c → ¬extOf (ce.obs z (fun _ => false)) ec v) ∧
         (∀ v : sd.extSet, v.val ≠ sd.d → ¬extOf (ce.obs z (fun _ => false)) ed v)
      then (0 : ℝ) else 1) ≤ 12 * (N : ℝ) ^ 2 * ε ^ 6)
    (a : Fin lL) (b : Fin lR) :
    let extOf (y : PortObs (2 * h) sd.probeL) : Setoid sd.extSet :=
      y.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
    let projV (y : PortObs (2 * h) sd.probeL) : Setoid sd.V :=
      y.snd.comap fun v : sd.V => .inl ⟨v.val, mem_union_left _ (mem_union_left _ v.property)⟩
    let bg (π : Setoid sd.V) : ℝ :=
      ce.envExp fun z => if projV (ce.obs z (fun _ => false)) = π then 1 else 0
    let ec : sd.extSet := ⟨sd.c, by unfold StarData.extSet; simp⟩
    let ed : sd.extSet := ⟨sd.d, by unfold StarData.extSet; simp⟩
    |ce.exp (fun y =>
        if extOf y ec ed ∧ ∀ j ∈ sd.setL a ∪ sd.setR b, y.fst (sd.idxM j) = false
        then 1 else 0) -
      ((∏ j ∈ sd.setL a, (1 - (sd.arm j).rateX)) *
        ∏ j ∈ sd.setR b, (1 - (sd.arm j).rateX)) *
      (1 - ∑ π : Setoid sd.V, bg π * sd.starNoConnProb π a b)| ≤
      20 * (N : ℝ) ^ 2 * ε ^ 4 + 12 * (N : ℝ) ^ 2 * ε ^ 6 := by
  dsimp only
  set extOf : PortObs (2 * h) sd.probeL → Setoid sd.extSet :=
    fun y => y.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
  set projV : PortObs (2 * h) sd.probeL → Setoid sd.V :=
    fun y => y.snd.comap fun v : sd.V =>
      .inl ⟨v.val, mem_union_left _ (mem_union_left _ v.property)⟩
  set ec : sd.extSet := ⟨sd.c, by unfold StarData.extSet; simp⟩
  set ed : sd.extSet := ⟨sd.d, by unfold StarData.extSet; simp⟩
  let φ : PortObs (2 * h) sd.probeL → ℝ := fun y =>
    if extOf y ec ed ∧ ∀ j ∈ sd.setL a ∪ sd.setR b, y.fst (sd.idxM j) = false then 1 else 0
  rw [← star_reading_ideal_eval sd ce a b]
  simp only [ContactExperiment.exp, ContactExperiment.condExp, ← ce.envExp_sub]
  refine (ce.abs_envExp_le _).trans ?_
  have hper_z : ∀ z : ce.Env,
      |bernExp (ce.siteBias z) (fun σ => φ (ce.obs z σ)) -
       bernExp (ce.siteBias z) (fun σ =>
        if (∀ j ∈ sd.setL a ∪ sd.setR b, (ce.obs z σ).fst (sd.idxM j) = false) ∧
            ¬sd.starNoConnEvent (projV (ce.obs z (fun _ => false))) a b
              (fun j => (ce.obs z σ).fst (sd.idxM j) && (ce.obs z σ).fst (sd.idxH j))
        then (1 : ℝ) else 0)| ≤
      bernExp (ce.siteBias z) (fun σ =>
        if extOf (ce.obs z σ) ≠
            mergedExtConn sd (extOf (ce.obs z (fun _ => false)))
              (fun j => (ce.obs z σ).fst (sd.idxM j) && (ce.obs z σ).fst (sd.idxH j))
        then (1 : ℝ) else 0) +
      (if (∀ v : sd.extSet, v.val ≠ sd.c → ¬extOf (ce.obs z (fun _ => false)) ec v) ∧
          (∀ v : sd.extSet, v.val ≠ sd.d → ¬extOf (ce.obs z (fun _ => false)) ed v)
       then (0 : ℝ) else 1) := fun z => by
    set bIso : ℝ :=
      if (∀ v : sd.extSet, v.val ≠ sd.c → ¬extOf (ce.obs z (fun _ => false)) ec v) ∧
         (∀ v : sd.extSet, v.val ≠ sd.d → ¬extOf (ce.obs z (fun _ => false)) ed v)
      then (0 : ℝ) else 1
    rw [← bernExp_sub, ← bernExp_const (ce.siteBias z) bIso, ← bernExp_add]
    refine (?_ : |bernExp (ce.siteBias z) _| ≤ bernExp (ce.siteBias z) (fun σ =>
        |φ (ce.obs z σ) -
          (if (∀ j ∈ sd.setL a ∪ sd.setR b, (ce.obs z σ).fst (sd.idxM j) = false) ∧
              ¬sd.starNoConnEvent (projV (ce.obs z (fun _ => false))) a b
                (fun j => (ce.obs z σ).fst (sd.idxM j) && (ce.obs z σ).fst (sd.idxH j))
          then (1 : ℝ) else 0)|)).trans (bernExp_mono (ce.isBias_siteBias z) fun σ => ?_)
    · rw [bernExp, bernExp]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
      rw [abs_mul, abs_of_nonneg (bernWeight_nonneg (ce.isBias_siteBias z) σ)]
    dsimp only [bIso]
    by_cases hiso_z : (∀ v : sd.extSet, v.val ≠ sd.c → ¬extOf (ce.obs z (fun _ => false)) ec v) ∧
        (∀ v : sd.extSet, v.val ≠ sd.d → ¬extOf (ce.obs z (fun _ => false)) ed v)
    · rw [ite_eq_left hiso_z, add_zero]
      by_cases hseq_z : extOf (ce.obs z σ) =
          mergedExtConn sd (extOf (ce.obs z (fun _ => false)))
            (fun j => (ce.obs z σ).fst (sd.idxM j) && (ce.obs z σ).fst (sd.idxH j))
      · rw [ite_eq_right (not_not.2 hseq_z)]
        dsimp only [φ]
        by_cases hdis : ∀ j ∈ sd.setL a ∪ sd.setR b, (ce.obs z σ).fst (sd.idxM j) = false
        · have hiff := mergedExtConn_roots_iff_not_starNoConn sd
            (extOf (ce.obs z (fun _ => false))) hiso_z.1 hiso_z.2 a b
            (fun j => (ce.obs z σ).fst (sd.idxM j) && (ce.obs z σ).fst (sd.idxH j))
            (fun j hj => by simp [hdis j (mem_union_left _ hj)])
            (fun j hj => by simp [hdis j (mem_union_right _ hj)])
          have hconn_iff : extOf (ce.obs z σ) ec ed ↔
              ¬sd.starNoConnEvent (projV (ce.obs z (fun _ => false))) a b
                (fun j => (ce.obs z σ).fst (sd.idxM j) && (ce.obs z σ).fst (sd.idxH j)) := by
            rw [hseq_z]; exact hiff
          by_cases hc : extOf (ce.obs z σ) ec ed
          · rw [ite_eq_left ⟨hc, hdis⟩, ite_eq_left ⟨hdis, hconn_iff.1 hc⟩, sub_self, abs_zero]
          · rw [ite_eq_right (fun h => hc h.1),
              ite_eq_right (fun h => hc (hconn_iff.2 h.2)), sub_self, abs_zero]
        · rw [ite_eq_right (fun h => hdis h.2), ite_eq_right (fun h => hdis h.1),
            sub_self, abs_zero]
      · rw [ite_eq_left hseq_z]; dsimp only [φ]; split_ifs <;> norm_num
    · rw [ite_eq_right hiso_z]; dsimp only [φ]; split_ifs <;> norm_num
  refine (ce.envExp_mono hper_z).trans ?_
  rw [ce.envExp_add]
  exact add_le_add hseq hiso

open Classical in
/-- Per-pair reading accuracy: given `ce`, sequential deletion `hseq`, root isolation
`hiso`, and tag leaks, `starReading` agrees with `∑ π, bg π * starNoConnProb π a b` within `ε`. -/
lemma star_reading_pair_bound [Finite T] [DecidableEq T] [Fintype E] [DecidableEq E]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G : Network V E) (f : T → V) {p : E → ℝ} (hp_bias : IsBias p)
    (htests : sd.StarPairTests hp.h_pos (G.termLaw f p) ε)
    (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate)
    (hTV : (1 / 2 : ℝ) * ∑ y : PortObs (2 * h) sd.probeL,
      |sd.toPortMonitorData.toPortTriple.obsLaw G f p y - ce.obsLaw y| ≤ 2 * ε ^ 6)
    (hleak_half : ∀ i : Fin (2 * h), ∀ v ∈ sd.nonMonSet, v ≠ sd.halfA i → v ≠ sd.halfB i →
      bernProb p {ω | G.conn ω (f (sd.halfB i)) (f v) ∧
        ¬G.conn ω (f (sd.halfB i)) (f (sd.halfA i))} ≤ 4 * ε ^ 60)
    (hleak_tagL : ∀ a : Fin lL, ∀ v ∈ sd.nonMonSet, v ≠ sd.c → v ≠ sd.tagL a →
      bernProb p {ω | G.conn ω (f (sd.tagL a)) (f v) ∧
        ¬G.conn ω (f (sd.tagL a)) (f sd.c)} ≤ 4 * ε ^ 60)
    (hleak_tagR : ∀ b : Fin lR, ∀ v ∈ sd.nonMonSet, v ≠ sd.d → v ≠ sd.tagR b →
      bernProb p {ω | G.conn ω (f (sd.tagR b)) (f v) ∧
        ¬G.conn ω (f (sd.tagR b)) (f sd.d)} ≤ 4 * ε ^ 60)
    (hseq : ce.envExp (fun z => bernExp (ce.siteBias z) fun σ =>
      let extOf (y : PortObs (2 * h) sd.probeL) : Setoid sd.extSet :=
        y.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
      if extOf (ce.obs z σ) ≠
          mergedExtConn sd (extOf (ce.obs z (fun _ => false)))
            (fun j => (ce.obs z σ).fst (sd.idxM j) && (ce.obs z σ).fst (sd.idxH j))
      then (1 : ℝ) else 0) ≤ 20 * (N : ℝ) ^ 2 * ε ^ 4)
    (hiso : ce.envExp (fun z =>
      let extOf (y : PortObs (2 * h) sd.probeL) : Setoid sd.extSet :=
        y.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
      let ec : sd.extSet := ⟨sd.c, by unfold StarData.extSet; simp⟩
      let ed : sd.extSet := ⟨sd.d, by unfold StarData.extSet; simp⟩
      if (∀ v : sd.extSet, v.val ≠ sd.c → ¬extOf (ce.obs z (fun _ => false)) ec v) ∧
         (∀ v : sd.extSet, v.val ≠ sd.d → ¬extOf (ce.obs z (fun _ => false)) ed v)
      then (0 : ℝ) else 1) ≤ 12 * (N : ℝ) ^ 2 * ε ^ 6)
    (a : Fin lL) (b : Fin lR) :
    let projV (y : PortObs (2 * h) sd.probeL) : Setoid sd.V :=
      y.snd.comap fun v : sd.V => .inl ⟨v.val, mem_union_left _ (mem_union_left _ v.property)⟩
    let bg (π : Setoid sd.V) : ℝ :=
      ce.envExp fun z => if projV (ce.obs z (fun _ => false)) = π then 1 else 0
    |sd.starReading (G.termLaw f p) a b -
      ∑ π : Setoid sd.V, bg π * sd.starNoConnProb π a b| ≤ ε := by
  dsimp only
  set μ := G.termLaw f p
  set extOf : PortObs (2 * h) sd.probeL → Setoid sd.extSet :=
    fun y => y.snd.comap fun v : sd.extSet => .inl ⟨v.val, mem_union_left _ v.property⟩
  set projV : PortObs (2 * h) sd.probeL → Setoid sd.V :=
    fun y => y.snd.comap fun v : sd.V =>
      .inl ⟨v.val, mem_union_left _ (mem_union_left _ v.property)⟩
  set bg : Setoid sd.V → ℝ :=
    fun π => ce.envExp fun z => if projV (ce.obs z (fun _ => false)) = π then 1 else 0
  set ec : sd.extSet := ⟨sd.c, by unfold StarData.extSet; simp⟩
  set ed : sd.extSet := ⟨sd.d, by unfold StarData.extSet; simp⟩
  set Num := connProb μ sd.c sd.d - connProb μ (sd.tagL a) sd.d -
    connProb μ sd.c (sd.tagR b) + connProb μ (sd.tagL a) (sd.tagR b)
  set D := (∏ j ∈ sd.setL a, (1 - (sd.arm j).rateX)) *
    ∏ j ∈ sd.setR b, (1 - (sd.arm j).rateX)
  have hD : 1 / 2 ≤ D := hp.denom_ge_half a b
  have hD_pos : 0 < D := by linarith only [hD]
  have hStepA := star_reading_stepA sd G f hp_bias hleak_tagL hleak_tagR a b
  let φ : PortObs (2 * h) sd.probeL → ℝ := fun y =>
    if extOf y ec ed ∧ ∀ j ∈ sd.setL a ∪ sd.setR b, y.fst (sd.idxM j) = false then 1 else 0
  have hStepB : |bernProb p {ω | G.conn ω (f sd.c) (f sd.d) ∧
      ¬G.conn ω (f (sd.tagL a)) (f sd.c) ∧ ¬G.conn ω (f (sd.tagR b)) (f sd.d)} -
      ce.exp φ| ≤ (4 * (N : ℝ) + 2) * ε ^ 6 :=
    star_reading_stepB sd hp G f hp_bias htests ce hTV hleak_half a b
  have hStepC : |ce.exp φ - D * (1 - ∑ π : Setoid sd.V, bg π * sd.starNoConnProb π a b)| ≤
      20 * (N : ℝ) ^ 2 * ε ^ 4 + 12 * (N : ℝ) ^ 2 * ε ^ 6 :=
    star_reading_stepC sd ce hseq hiso a b
  -- Step D: combine A, B, C and divide by `D ≥ 1 / 2`
  have hnum_tot : |Num - D * (1 - ∑ π : Setoid sd.V, bg π * sd.starNoConnProb π a b)| ≤
      48 * ε ^ 60 + (4 * (N : ℝ) + 2) * ε ^ 6 + 20 * (N : ℝ) ^ 2 * ε ^ 4 +
        12 * (N : ℝ) ^ 2 * ε ^ 6 := by
    have t1 := abs_sub_le Num
      (bernProb p {ω | G.conn ω (f sd.c) (f sd.d) ∧
        ¬G.conn ω (f (sd.tagL a)) (f sd.c) ∧ ¬G.conn ω (f (sd.tagR b)) (f sd.d)})
      (D * (1 - ∑ π : Setoid sd.V, bg π * sd.starNoConnProb π a b))
    have t2 := abs_sub_le
      (bernProb p {ω | G.conn ω (f sd.c) (f sd.d) ∧
        ¬G.conn ω (f (sd.tagL a)) (f sd.c) ∧ ¬G.conn ω (f (sd.tagR b)) (f sd.d)})
      (ce.exp φ)
      (D * (1 - ∑ π : Setoid sd.V, bg π * sd.starNoConnProb π a b))
    linarith only [t1, t2, hStepA, hStepB, hStepC]
  have hread_eq : sd.starReading μ a b - ∑ π : Setoid sd.V, bg π * sd.starNoConnProb π a b =
      -(Num - D * (1 - ∑ π : Setoid sd.V, bg π * sd.starNoConnProb π a b)) / D := by
    rw [show sd.starReading μ a b = 1 - Num / D from rfl]
    field_simp [hD_pos.ne']
    ring
  rw [hread_eq, abs_div, abs_neg, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
  have hN100 := hp.N_ge_100
  have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN100]
  have h1leN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN100]
  have he64 : ε ^ 6 ≤ ε ^ 4 := hp.eps_pow_le (by norm_num)
  have he60_4 : ε ^ 60 ≤ ε ^ 4 := hp.eps_pow_le (by norm_num)
  have h48 : 48 * ε ^ 60 ≤ (N : ℝ) ^ 2 * ε ^ 4 := by
    have h48N : (48 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN100]
    exact mul_le_mul h48N he60_4 (pow_nonneg hp.eps_pos.le 60) (sq_nonneg _)
  have h4N2 : (4 * (N : ℝ) + 2) * ε ^ 6 ≤ 6 * (N : ℝ) ^ 2 * ε ^ 4 := by
    have hc : 4 * (N : ℝ) + 2 ≤ 6 * (N : ℝ) ^ 2 := by linarith only [hN2, h1leN2]
    exact mul_le_mul hc he64 (pow_nonneg hp.eps_pos.le 6) (by positivity)
  have h12 : 12 * (N : ℝ) ^ 2 * ε ^ 6 ≤ 12 * (N : ℝ) ^ 2 * ε ^ 4 :=
    mul_le_mul_of_nonneg_left he64 (by positivity)
  have h39_le : 39 * (N : ℝ) ^ 2 * ε ^ 4 ≤ ε / 2 := by
    have hN4 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by nlinarith only [h1leN2, sq_nonneg (N : ℝ)]
    have hN2e : 1000000 * (N : ℝ) ^ 2 * ε ≤ 1 := by
      have h1 := hp.mul_N4_eps_le
      have h2 : 1000000 * (N : ℝ) ^ 2 * ε ≤ 1000000 * (N : ℝ) ^ 4 * ε := by
        nlinarith only [hN4, hp.eps_pos]
      linarith only [h1, h2]
    have he4_eq : ε ^ 4 = ε ^ 2 * ε * ε := by ring
    have he2 : ε ^ 2 ≤ 1 := pow_le_one₀ hp.eps_pos.le hp.eps_le_one
    rw [he4_eq]
    have h1 : 39 * (N : ℝ) ^ 2 * (ε ^ 2 * ε) ≤ 1 / 2 := by
      have h2 : 39 * (N : ℝ) ^ 2 * (ε ^ 2 * ε) ≤ 39 * ((N : ℝ) ^ 2 * ε) := by
        have hnn : 0 ≤ 39 * (N : ℝ) ^ 2 * ε := by positivity [hp.eps_pos]
        have := mul_le_mul_of_nonneg_left he2 hnn
        linarith only [this]
      linarith only [h2, hN2e]
    have := mul_le_mul_of_nonneg_right h1 hp.eps_pos.le
    linarith only [this]
  have hDε : ε / 2 ≤ ε * D := by nlinarith only [hD, hp.eps_pos]
  linarith only [hnum_tot, h48, h4N2, h12, h39_le, hDε]

end Percolation.SiteStars
