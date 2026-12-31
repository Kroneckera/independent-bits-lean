/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.TwoBreakMoments

/-!
# Truncating the middle-segment product

See `GUIDE.md` §10. An inadmissible outside hit has one extra incidence. The remaining
error comes from a probe hitting both inward ends: a product telescoping estimate charges
that collision to one marked factor.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.NeutralCtx

private lemma prod_sub_prod_le_sum_mul {α : Type*} [DecidableEq α] (B : Finset α)
    {f g : α → ℝ} (hfg : ∀ i ∈ B, 0 ≤ g i ∧ g i ≤ f i) :
    0 ≤ (∏ i ∈ B, f i) - (∏ i ∈ B, g i) ∧
      (∏ i ∈ B, f i) - (∏ i ∈ B, g i) ≤ ∑ i ∈ B, (f i - g i) * ∏ j ∈ B.erase i, f j := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_fg := hfg a (mem_insert_self a s)
    have hs_fg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ f i := fun i hi => hfg i (mem_insert_of_mem hi)
    obtain ⟨hnn_s, hle_s⟩ := ih hs_fg
    have hfp_nn : 0 ≤ ∏ j ∈ s, f j := prod_nonneg fun j hj => (hs_fg j hj).1.trans
      (hs_fg j hj).2
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
    have hsplit : f a * (∏ x ∈ s, f x) - g a * (∏ x ∈ s, g x) =
        (f a - g a) * (∏ x ∈ s, f x) + g a * ((∏ x ∈ s, f x) - ∏ x ∈ s, g x) := by ring
    refine ⟨by rw [hsplit]; nlinarith only [ha_fg.1, ha_fg.2, hfp_nn, hnn_s], ?_⟩
    rw [hsplit]
    refine add_le_add le_rfl ?_
    calc g a * ((∏ x ∈ s, f x) - ∏ x ∈ s, g x)
        ≤ f a * ∑ i ∈ s, (f i - g i) * ∏ j ∈ s.erase i, f j :=
          mul_le_mul ha_fg.2 hle_s hnn_s (ha_fg.1.trans ha_fg.2)
      _ = ∑ i ∈ s, (f i - g i) * ∏ j ∈ (insert a s).erase i, f j := by
          rw [mul_sum]
          refine sum_congr rfl fun i hi => ?_
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          rw [erase_insert_of_ne hia.symm,
            prod_insert (fun h => ha (mem_of_mem_erase h))]
          ring

private lemma two_break_mid_fac_bounds (h : ℝ) (hh : 0 < h) (β_i : ℝ) (hβ : 0 ≤ β_i)
    (p1 p2 : Prop) [Decidable p1] [Decidable p2] :
    let a : ℝ := (if p1 then 1 else 0) / h
    let b : ℝ := (if p2 then 1 else 0) / h
    0 ≤ β_i + a + b - h * a * b ∧ β_i + a + b - h * a * b ≤ β_i + a + b := by
  intro a b
  have ha : 0 ≤ a := by dsimp only [a]; split_ifs <;> positivity
  have hb : 0 ≤ b := by dsimp only [b]; split_ifs <;> positivity
  have hab : 0 ≤ h * a * b := mul_nonneg (mul_nonneg hh.le ha) hb
  refine ⟨?_, by linarith only [hab]⟩
  dsimp only [a, b]
  have hinv : 0 ≤ h⁻¹ := inv_nonneg.2 hh.le
  by_cases h1 : p1 <;> by_cases h2 : p2 <;> simp only [h1, h2, ↓reduceIte]
  · have : β_i + 1 / h + 1 / h - h * (1 / h) * (1 / h) = β_i + h⁻¹ := by
      field_simp [hh.ne']; ring
    rw [this]; linarith only [hβ, hinv]
  · simp only [zero_div, add_zero, mul_zero, sub_zero, one_div]; linarith only [hβ, hinv]
  · simp only [zero_div, add_zero, mul_zero, zero_mul, sub_zero, one_div]; linarith only [hβ, hinv]
  · simp [hβ]

open scoped Classical in
private lemma two_break_mid_diff_pt (ctx : NeutralCtx) {s t : Fin ctx.C.len} (B : Finset (Fin 4))
    (ω_s : Fin (ctx.C.stages s).numEdges → Bool) (ω_t : Fin (ctx.C.stages t).numEdges → Bool) :
    let S_s := ctx.C.stages s; let S_t := ctx.C.stages t; let h := scaleH ctx.μ
    let U_M : Finset (Fin ctx.C.len) := univ.filter fun z => s < z ∧ z < t
    let β (i : Fin 4) : ℝ :=
      (1 - ∏ z ∈ U_M, (ctx.C.stages z).missProb (weakProbe i)) /
        ((∏ z ∈ U_M, (ctx.C.stages z).missProb (weakProbe i)) * h)
    let E0_s (ω : Fin S_s.numEdges → Bool) : Prop :=
      ω ∈ S_s.breakEvent ∧ ∀ sc : Fin 2, ¬S_s.hitsEnd (screenProbe sc) ω
    let E0_t (ω : Fin S_t.numEdges → Bool) : Prop :=
      ω ∈ S_t.breakEvent ∧ ∀ sc : Fin 2, ¬S_t.hitsEnd (screenProbe sc) ω
    let A_s (ω : Fin S_s.numEdges → Bool) : Prop :=
      (∀ i ∈ B, ω ∉ S_s.hitEvent false (weakProbe i)) ∧
      (∀ k : Fin 4, k ∉ B → ¬S_s.hitsEnd (weakProbe k) ω)
    let A_t (ω : Fin S_t.numEdges → Bool) : Prop :=
      (∀ i ∈ B, ω ∉ S_t.hitEvent true (weakProbe i)) ∧
      (∀ k : Fin 4, k ∉ B → ¬S_t.hitsEnd (weakProbe k) ω)
    let η_s (i : Fin 4) (ω : Fin S_s.numEdges → Bool) : ℝ :=
      (if ω ∈ S_s.hitEvent true (weakProbe i) then (1 : ℝ) else 0) / h
    let ξ_t (i : Fin 4) (ω : Fin S_t.numEdges → Bool) : ℝ :=
      (if ω ∈ S_t.hitEvent false (weakProbe i) then (1 : ℝ) else 0) / h
    ((if E0_s ω_s ∧ E0_t ω_t then ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0) -
     (if E0_s ω_s ∧ A_s ω_s ∧ E0_t ω_t ∧ A_t ω_t then
        ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t - h * η_s i ω_s * ξ_t i ω_t) else 0)) ≤
    (∑ i₀ ∈ B, if E0_s ω_s ∧ ω_s ∈ S_s.hitEvent false (weakProbe i₀) ∧ E0_t ω_t then
        ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0) +
    (∑ k ∈ Bᶜ, if E0_s ω_s ∧ S_s.hitsEnd (weakProbe k) ω_s ∧ E0_t ω_t then
        ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0) +
    (∑ i₀ ∈ B, if E0_s ω_s ∧ E0_t ω_t ∧ ω_t ∈ S_t.hitEvent true (weakProbe i₀) then
        ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0) +
    (∑ k ∈ Bᶜ, if E0_s ω_s ∧ E0_t ω_t ∧ S_t.hitsEnd (weakProbe k) ω_t then
        ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0) +
    (∑ i₀ ∈ B, if E0_s ω_s ∧ E0_t ω_t then
        (h * η_s i₀ ω_s * ξ_t i₀ ω_t) *
          ∏ i ∈ B.erase i₀, (β i + η_s i ω_s + ξ_t i ω_t) else 0) := by
  intro S_s S_t h U_M β E0_s E0_t A_s A_t η_s ξ_t
  have hh_pos : 0 < h := ctx.h_pos
  have hfac : ∀ i : Fin 4, 0 ≤ β i + η_s i ω_s + ξ_t i ω_t - h * η_s i ω_s * ξ_t i ω_t ∧
      β i + η_s i ω_s + ξ_t i ω_t - h * η_s i ω_s * ξ_t i ω_t ≤ β i + η_s i ω_s + ξ_t i ω_t :=
    fun i => two_break_mid_fac_bounds h hh_pos (β i) (ctx.two_break_mid_beta_bd s t i).1 _ _
  have hP_nn : 0 ≤ ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) :=
    prod_nonneg fun i _ => (hfac i).1.trans (hfac i).2
  have hnn1 : 0 ≤ ∑ i₀ ∈ B, if E0_s ω_s ∧ ω_s ∈ S_s.hitEvent false (weakProbe i₀) ∧ E0_t ω_t then
      ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0 :=
    sum_nonneg fun _ _ => by split_ifs <;> [exact hP_nn; exact le_rfl]
  have hnn2 : 0 ≤ ∑ k ∈ Bᶜ, if E0_s ω_s ∧ S_s.hitsEnd (weakProbe k) ω_s ∧ E0_t ω_t then
      ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0 :=
    sum_nonneg fun _ _ => by split_ifs <;> [exact hP_nn; exact le_rfl]
  have hnn3 : 0 ≤ ∑ i₀ ∈ B, if E0_s ω_s ∧ E0_t ω_t ∧ ω_t ∈ S_t.hitEvent true (weakProbe i₀) then
      ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0 :=
    sum_nonneg fun _ _ => by split_ifs <;> [exact hP_nn; exact le_rfl]
  have hnn4 : 0 ≤ ∑ k ∈ Bᶜ, if E0_s ω_s ∧ E0_t ω_t ∧ S_t.hitsEnd (weakProbe k) ω_t then
      ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0 :=
    sum_nonneg fun _ _ => by split_ifs <;> [exact hP_nn; exact le_rfl]
  have hnn5 : 0 ≤ ∑ i₀ ∈ B, if E0_s ω_s ∧ E0_t ω_t then
      (h * η_s i₀ ω_s * ξ_t i₀ ω_t) * ∏ i ∈ B.erase i₀, (β i + η_s i ω_s + ξ_t i ω_t) else 0 :=
    sum_nonneg fun i₀ _ => by
      split_ifs
      · refine mul_nonneg (mul_nonneg (mul_nonneg hh_pos.le ?_) ?_)
          (prod_nonneg fun i _ => (hfac i).1.trans (hfac i).2)
        · dsimp only [η_s]; split_ifs <;> positivity
        · dsimp only [ξ_t]; split_ifs <;> positivity
      · exact le_rfl
  by_cases hE : E0_s ω_s ∧ E0_t ω_t
  · by_cases hA : A_s ω_s ∧ A_t ω_t
    · have hEA : E0_s ω_s ∧ A_s ω_s ∧ E0_t ω_t ∧ A_t ω_t := ⟨hE.1, hA.1, hE.2, hA.2⟩
      rw [ite_eq_left_iff.2 (fun hc => absurd hE hc), ite_eq_left_iff.2 (fun hc => absurd hEA hc)]
      have htel := (prod_sub_prod_le_sum_mul B (fun i _ => hfac i)).2
      have hrew : (∑ i₀ ∈ B, ((β i₀ + η_s i₀ ω_s + ξ_t i₀ ω_t) -
          (β i₀ + η_s i₀ ω_s + ξ_t i₀ ω_t - h * η_s i₀ ω_s * ξ_t i₀ ω_t)) *
          ∏ i ∈ B.erase i₀, (β i + η_s i ω_s + ξ_t i ω_t)) =
        ∑ i₀ ∈ B, if E0_s ω_s ∧ E0_t ω_t then (h * η_s i₀ ω_s * ξ_t i₀ ω_t) *
          ∏ i ∈ B.erase i₀, (β i + η_s i ω_s + ξ_t i ω_t) else 0 :=
        sum_congr rfl fun i₀ _ => by
          rw [ite_eq_left_iff.2 (fun hc => absurd hE hc)]; ring
      linarith only [htel, hrew, hnn1, hnn2, hnn3, hnn4]
    · have hnot : ¬(E0_s ω_s ∧ A_s ω_s ∧ E0_t ω_t ∧ A_t ω_t) := by tauto
      rw [ite_eq_left_iff.2 (fun hc => absurd hE hc), ite_eq_right_iff.2 (fun hc => absurd hc hnot),
        sub_zero]
      by_cases hAs : A_s ω_s
      · have hnAt : ¬A_t ω_t := fun h => hA ⟨hAs, h⟩
        simp only [A_t, not_and_or, not_forall, not_not] at hnAt
        rcases hnAt with ⟨i₀, hi₀, hit⟩ | ⟨k, hk, hit⟩
        · have hle : ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) ≤
              ∑ i₀ ∈ B, if E0_s ω_s ∧ E0_t ω_t ∧ ω_t ∈ S_t.hitEvent true (weakProbe i₀) then
                ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0 :=
            (by simp [hE.1, hE.2, hit] : _ = _).trans_le (single_le_sum (f := fun i₀ =>
              if E0_s ω_s ∧ E0_t ω_t ∧ ω_t ∈ S_t.hitEvent true (weakProbe i₀) then
                ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0)
              (fun _ _ => by split_ifs <;> [exact hP_nn; exact le_rfl]) hi₀)
          linarith only [hle, hnn1, hnn2, hnn4, hnn5]
        · have hle : ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) ≤
              ∑ k ∈ Bᶜ, if E0_s ω_s ∧ E0_t ω_t ∧ S_t.hitsEnd (weakProbe k) ω_t then
                ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0 :=
            (by simp [hE.1, hE.2, hit] : _ = _).trans_le (single_le_sum (f := fun k =>
              if E0_s ω_s ∧ E0_t ω_t ∧ S_t.hitsEnd (weakProbe k) ω_t then
                ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0)
              (fun _ _ => by split_ifs <;> [exact hP_nn; exact le_rfl]) (mem_compl.2 hk))
          linarith only [hle, hnn1, hnn2, hnn3, hnn5]
      · simp only [A_s, not_and_or, not_forall, not_not] at hAs
        rcases hAs with ⟨i₀, hi₀, hit⟩ | ⟨k, hk, hit⟩
        · have hle : ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) ≤
              ∑ i₀ ∈ B, if E0_s ω_s ∧ ω_s ∈ S_s.hitEvent false (weakProbe i₀) ∧ E0_t ω_t then
                ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0 :=
            (by simp [hE.1, hE.2, hit] : _ = _).trans_le (single_le_sum (f := fun i₀ =>
              if E0_s ω_s ∧ ω_s ∈ S_s.hitEvent false (weakProbe i₀) ∧ E0_t ω_t then
                ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0)
              (fun _ _ => by split_ifs <;> [exact hP_nn; exact le_rfl]) hi₀)
          linarith only [hle, hnn2, hnn3, hnn4, hnn5]
        · have hle : ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) ≤
              ∑ k ∈ Bᶜ, if E0_s ω_s ∧ S_s.hitsEnd (weakProbe k) ω_s ∧ E0_t ω_t then
                ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0 :=
            (by simp [hE.1, hE.2, hit] : _ = _).trans_le (single_le_sum (f := fun k =>
              if E0_s ω_s ∧ S_s.hitsEnd (weakProbe k) ω_s ∧ E0_t ω_t then
                ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0)
              (fun _ _ => by split_ifs <;> [exact hP_nn; exact le_rfl]) (mem_compl.2 hk))
          linarith only [hle, hnn1, hnn3, hnn4, hnn5]
  · have hnot : ¬(E0_s ω_s ∧ A_s ω_s ∧ E0_t ω_t ∧ A_t ω_t) := by tauto
    rw [ite_eq_right_iff.2 (fun hc => absurd hc hE), ite_eq_right_iff.2 (fun hc => absurd hc hnot),
      sub_self]
    linarith only [hnn1, hnn2, hnn3, hnn4, hnn5]

open scoped Classical in
private lemma two_break_mid_h5_bd (ctx : NeutralCtx) {s t : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (ht : 0 < (ctx.C.stages t).breakNoHitsProb)
    (B : Finset (Fin 4)) (i₀ : Fin 4) :
    let S_s := ctx.C.stages s; let S_t := ctx.C.stages t; let h := scaleH ctx.μ
    let P0_s := breakNoScreensProb ctx.C s; let P0_t := breakNoScreensProb ctx.C t
    let U_M : Finset (Fin ctx.C.len) := univ.filter fun z => s < z ∧ z < t
    let β (i : Fin 4) : ℝ :=
      (1 - ∏ z ∈ U_M, (ctx.C.stages z).missProb (weakProbe i)) /
        ((∏ z ∈ U_M, (ctx.C.stages z).missProb (weakProbe i)) * h)
    let E0_s (ω : Fin S_s.numEdges → Bool) : Prop :=
      ω ∈ S_s.breakEvent ∧ ∀ sc : Fin 2, ¬S_s.hitsEnd (screenProbe sc) ω
    let E0_t (ω : Fin S_t.numEdges → Bool) : Prop :=
      ω ∈ S_t.breakEvent ∧ ∀ sc : Fin 2, ¬S_t.hitsEnd (screenProbe sc) ω
    let η_s (i : Fin 4) (ω : Fin S_s.numEdges → Bool) : ℝ :=
      (if ω ∈ S_s.hitEvent true (weakProbe i) then (1 : ℝ) else 0) / h
    let ξ_t (i : Fin 4) (ω : Fin S_t.numEdges → Bool) : ℝ :=
      (if ω ∈ S_t.hitEvent false (weakProbe i) then (1 : ℝ) else 0) / h
    (bernExp S_s.bias fun ω_s => bernExp S_t.bias fun ω_t =>
      if E0_s ω_s ∧ E0_t ω_t then
        (h * η_s i₀ ω_s * ξ_t i₀ ω_t) * ∏ i ∈ B.erase i₀, (β i + η_s i ω_s + ξ_t i ω_t) else 0) /
      (P0_s * P0_t) ≤ h * (256 * 16 * 82 * 82) := by
  intro S_s S_t h P0_s P0_t U_M β E0_s E0_t η_s ξ_t
  have hh_pos : 0 < h := ctx.h_pos; have hh_ne : h ≠ 0 := hh_pos.ne'
  have hP0s_pos : 0 < P0_s := hs.trans_le
    (bernProb_mono S_s.isBias fun _ hω => ⟨hω.1, fun sc => hω.2 (screenProbe sc)⟩)
  have hP0t_pos : 0 < P0_t := ht.trans_le
    (bernProb_mono S_t.isBias fun _ hω => ⟨hω.1, fun sc => hω.2 (screenProbe sc)⟩)
  have hpt : ∀ ω_s ω_t, (if E0_s ω_s ∧ E0_t ω_t then
      (h * η_s i₀ ω_s * ξ_t i₀ ω_t) * ∏ i ∈ B.erase i₀, (β i + η_s i ω_s + ξ_t i ω_t) else 0) =
    (h * ((1 / h) * (1 / h))) * (if E0_s ω_s ∧ ω_s ∈ S_s.hitEvent true (weakProbe i₀) ∧
        E0_t ω_t ∧ ω_t ∈ S_t.hitEvent false (weakProbe i₀) then
        ∏ i ∈ B.erase i₀, (β i + η_s i ω_s + ξ_t i ω_t) else 0) := fun ω_s ω_t => by
    dsimp only [η_s, ξ_t]
    by_cases h1 : E0_s ω_s <;> by_cases h2 : E0_t ω_t <;>
      by_cases h3 : ω_s ∈ S_s.hitEvent true (weakProbe i₀) <;>
      by_cases h4 : ω_t ∈ S_t.hitEvent false (weakProbe i₀)
    · simp only [h1, h2, h3, h4, and_self, ↓reduceIte]; ring
    all_goals simp [h1, h2, h3, h4]
  have hfact : (bernExp S_s.bias fun ω_s => bernExp S_t.bias fun ω_t =>
      if E0_s ω_s ∧ E0_t ω_t then
        (h * η_s i₀ ω_s * ξ_t i₀ ω_t) * ∏ i ∈ B.erase i₀, (β i + η_s i ω_s + ξ_t i ω_t) else 0) /
      (P0_s * P0_t) =
    h * ((bernExp S_s.bias fun ω_s => bernExp S_t.bias fun ω_t =>
      if E0_s ω_s ∧ ω_s ∈ S_s.hitEvent true (weakProbe i₀) ∧
         E0_t ω_t ∧ ω_t ∈ S_t.hitEvent false (weakProbe i₀) then
        ∏ i ∈ B.erase i₀, (β i + η_s i ω_s + ξ_t i ω_t) else 0) / (P0_s * P0_t)) / h ^ 2 := by
    have hcon : ∀ ω_s, (bernExp S_t.bias fun ω_t => if E0_s ω_s ∧ E0_t ω_t then
        (h * η_s i₀ ω_s * ξ_t i₀ ω_t) * ∏ i ∈ B.erase i₀, (β i + η_s i ω_s + ξ_t i ω_t) else 0) =
      (h * ((1 / h) * (1 / h))) * bernExp S_t.bias fun ω_t =>
        if E0_s ω_s ∧ ω_s ∈ S_s.hitEvent true (weakProbe i₀) ∧
           E0_t ω_t ∧ ω_t ∈ S_t.hitEvent false (weakProbe i₀) then
          ∏ i ∈ B.erase i₀, (β i + η_s i ω_s + ξ_t i ω_t) else 0 := fun ω_s => by
      rw [bernExp_congr S_t.bias (hpt ω_s), bernExp_const_mul]
    rw [bernExp_congr S_s.bias hcon, bernExp_const_mul]
    field_simp [hh_ne, hP0s_pos.ne', hP0t_pos.ne']
  rw [hfact]
  have hbd := ctx.two_break_mid_term_bd hs ht _
    (fun ω_s => ω_s ∈ S_s.hitEvent true (weakProbe i₀))
      (fun ω_t => ω_t ∈ S_t.hitEvent false (weakProbe i₀))
    (82 * h) (82 * h) (B.erase i₀) (fun _ _ => Iff.rfl) (by positivity) (by positivity)
    (fun S_1 hS1 => by
      have hi0 : i₀ ∉ S_1 := fun hc => (notMem_erase i₀ B) (hS1 hc)
      have hm := ctx.two_break_mid_mom_s s hs ∅ (insert i₀ S_1) ∅ (disjoint_empty_left _)
        (disjoint_empty_left _) (disjoint_empty_right _)
      dsimp only at hm; rw [card_empty, add_zero, pow_zero, mul_one] at hm
      have hcon : (bernExp S_s.bias fun ω_s =>
        if E0_s ω_s ∧ ω_s ∈ S_s.hitEvent true (weakProbe i₀) then
          ∏ i ∈ S_1, η_s i ω_s else 0) =
        h * bernExp S_s.bias fun ω_s =>
          if E0_s ω_s ∧ (∀ i ∈ (∅ : Finset (Fin 4)), ω_s ∈ S_s.hitEvent false (weakProbe i)) ∧
             (∀ k ∈ (∅ : Finset (Fin 4)), S_s.hitsEnd (weakProbe k) ω_s) then
            ∏ i ∈ insert i₀ S_1, η_s i ω_s else 0 := by
        rw [← bernExp_const_mul]; refine bernExp_congr S_s.bias fun ω_s => ?_
        rw [prod_insert hi0]
        by_cases hE : E0_s ω_s <;> by_cases hr : ω_s ∈ S_s.hitEvent true (weakProbe i₀)
        · simp only [hE, hr, and_self, notMem_empty, false_imp_iff, implies_true,
            ↓reduceIte, η_s]; field_simp [hh_ne]
        · simp only [hE, hr, η_s, ↓reduceIte, zero_div, zero_mul, and_false, ite_self, mul_zero]
        · simp [hE]
        · simp [hE]
      have hle : (bernExp S_s.bias fun ω_s =>
        if E0_s ω_s ∧ ω_s ∈ S_s.hitEvent true (weakProbe i₀) then
          ∏ i ∈ S_1, η_s i ω_s else 0) / P0_s ≤ 82 * h := by
        rw [hcon, mul_div_assoc]; nlinarith only [hm, hh_pos]
      exact hle)
    (fun S_2 hS2 => by
      have hi0 : i₀ ∉ S_2 := fun hc => (notMem_erase i₀ B) (hS2 hc)
      have hm := ctx.two_break_mid_mom_t t ht (insert i₀ S_2) ∅ ∅ (disjoint_empty_right _)
        (disjoint_empty_right _) (disjoint_empty_right _)
      dsimp only at hm; rw [card_empty, add_zero, pow_zero, mul_one] at hm
      have hcon : (bernExp S_t.bias fun ω_t =>
        if E0_t ω_t ∧ ω_t ∈ S_t.hitEvent false (weakProbe i₀) then
          ∏ j ∈ S_2, ξ_t j ω_t else 0) =
        h * bernExp S_t.bias fun ω_t =>
          if E0_t ω_t ∧ (∀ j ∈ (∅ : Finset (Fin 4)), ω_t ∈ S_t.hitEvent true (weakProbe j)) ∧
             (∀ k ∈ (∅ : Finset (Fin 4)), S_t.hitsEnd (weakProbe k) ω_t) then
            ∏ j ∈ insert i₀ S_2, ξ_t j ω_t else 0 := by
        rw [← bernExp_const_mul]; refine bernExp_congr S_t.bias fun ω_t => ?_
        rw [prod_insert hi0]
        by_cases hE : E0_t ω_t <;> by_cases hl : ω_t ∈ S_t.hitEvent false (weakProbe i₀)
        · simp only [hE, hl, and_self, notMem_empty, false_imp_iff, implies_true,
            ↓reduceIte, ξ_t]; field_simp [hh_ne]
        · simp only [hE, hl, ξ_t, ↓reduceIte, zero_div, zero_mul, and_false, ite_self, mul_zero]
        · simp [hE]
        · simp [hE]
      have hle : (bernExp S_t.bias fun ω_t =>
        if E0_t ω_t ∧ ω_t ∈ S_t.hitEvent false (weakProbe i₀) then
          ∏ j ∈ S_2, ξ_t j ω_t else 0) / P0_t ≤ 82 * h := by
        rw [hcon, mul_div_assoc]; nlinarith only [hm, hh_pos]
      exact hle)
  calc h * _ / h ^ 2 ≤ h * (256 * 16 * (82 * h) * (82 * h)) / h ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbd hh_pos.le) (sq_nonneg h)
    _ = h * (256 * 16 * 82 * 82) := by field_simp [hh_ne]

open scoped Classical in
private lemma two_break_mid_h1_h4_bd (ctx : NeutralCtx) {s t : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (ht : 0 < (ctx.C.stages t).breakNoHitsProb)
    (B : Finset (Fin 4)) :
    let S_s := ctx.C.stages s; let S_t := ctx.C.stages t; let h := scaleH ctx.μ
    let P0_s := breakNoScreensProb ctx.C s; let P0_t := breakNoScreensProb ctx.C t
    let U_M : Finset (Fin ctx.C.len) := univ.filter fun z => s < z ∧ z < t
    let β (i : Fin 4) : ℝ :=
      (1 - ∏ z ∈ U_M, (ctx.C.stages z).missProb (weakProbe i)) /
        ((∏ z ∈ U_M, (ctx.C.stages z).missProb (weakProbe i)) * h)
    let E0_s (ω : Fin S_s.numEdges → Bool) : Prop :=
      ω ∈ S_s.breakEvent ∧ ∀ sc : Fin 2, ¬S_s.hitsEnd (screenProbe sc) ω
    let E0_t (ω : Fin S_t.numEdges → Bool) : Prop :=
      ω ∈ S_t.breakEvent ∧ ∀ sc : Fin 2, ¬S_t.hitsEnd (screenProbe sc) ω
    let η_s (i : Fin 4) (ω : Fin S_s.numEdges → Bool) : ℝ :=
      (if ω ∈ S_s.hitEvent true (weakProbe i) then (1 : ℝ) else 0) / h
    let ξ_t (i : Fin 4) (ω : Fin S_t.numEdges → Bool) : ℝ :=
      (if ω ∈ S_t.hitEvent false (weakProbe i) then (1 : ℝ) else 0) / h
    (∀ i₀ ∈ B, (bernExp S_s.bias fun ω_s => bernExp S_t.bias fun ω_t =>
      if E0_s ω_s ∧ ω_s ∈ S_s.hitEvent false (weakProbe i₀) ∧ E0_t ω_t then
        ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0) / (P0_s * P0_t) ≤
      256 * 16 * (82 * h) * 82) ∧
    (∀ k ∈ Bᶜ, (bernExp S_s.bias fun ω_s => bernExp S_t.bias fun ω_t =>
      if E0_s ω_s ∧ S_s.hitsEnd (weakProbe k) ω_s ∧ E0_t ω_t then
        ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0) / (P0_s * P0_t) ≤
      256 * 16 * (82 * h) * 82) ∧
    (∀ i₀ ∈ B, (bernExp S_s.bias fun ω_s => bernExp S_t.bias fun ω_t =>
      if E0_s ω_s ∧ E0_t ω_t ∧ ω_t ∈ S_t.hitEvent true (weakProbe i₀) then
        ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0) / (P0_s * P0_t) ≤
      256 * 16 * 82 * (82 * h)) ∧
    (∀ k ∈ Bᶜ, (bernExp S_s.bias fun ω_s => bernExp S_t.bias fun ω_t =>
      if E0_s ω_s ∧ E0_t ω_t ∧ S_t.hitsEnd (weakProbe k) ω_t then
        ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0) / (P0_s * P0_t) ≤
      256 * 16 * 82 * (82 * h)) := by
  intro S_s S_t h P0_s P0_t U_M β E0_s E0_t η_s ξ_t
  have hh_pos : 0 < h := ctx.h_pos
  have hmom_s0 : ∀ S_1 : Finset (Fin 4), (bernExp S_s.bias fun ω_s =>
      if E0_s ω_s then ∏ i ∈ S_1, η_s i ω_s else 0) / P0_s ≤ 82 := fun S_1 => by
    have hm := ctx.two_break_mid_mom_s s hs ∅ S_1 ∅ (disjoint_empty_left _)
      (disjoint_empty_left _) (disjoint_empty_right _)
    dsimp only at hm; rw [card_empty, add_zero, pow_zero, mul_one] at hm
    refine (le_of_eq ?_).trans hm
    congr 1; exact bernExp_congr _ fun _ => record_ite_congr (by simp [E0_s, S_s]) _ _
  have hmom_t0 : ∀ S_2 : Finset (Fin 4), (bernExp S_t.bias fun ω_t =>
      if E0_t ω_t then ∏ j ∈ S_2, ξ_t j ω_t else 0) / P0_t ≤ 82 := fun S_2 => by
    have hm := ctx.two_break_mid_mom_t t ht S_2 ∅ ∅ (disjoint_empty_right _)
      (disjoint_empty_right _) (disjoint_empty_right _)
    dsimp only at hm; rw [card_empty, add_zero, pow_zero, mul_one] at hm
    refine (le_of_eq ?_).trans hm
    congr 1; exact bernExp_congr _ fun _ => record_ite_congr (by simp [E0_t, S_t]) _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i₀ _
    refine ctx.two_break_mid_term_bd hs ht _ (fun ω_s => ω_s ∈ S_s.hitEvent false (weakProbe i₀))
      (fun _ => True) (82 * h) 82 B (fun _ _ => by tauto) (by positivity) (by norm_num)
      (fun S_1 _ => ?_) (fun S_2 _ => by
        refine (le_of_eq ?_).trans (hmom_t0 S_2)
        congr 1; exact bernExp_congr _ fun _ => record_ite_congr (by simp [E0_t, S_t]) _ _)
    by_cases hi0 : i₀ ∈ S_1
    · refine (le_of_eq ?_).trans (by positivity : (0 : ℝ) ≤ 82 * h)
      rw [div_eq_zero_iff]; left
      refine (bernExp_congr S_s.bias (g := fun _ => (0 : ℝ)) fun ω_s => ?_).trans
        (by simp [bernExp])
      by_cases hc : E0_s ω_s ∧ ω_s ∈ S_s.hitEvent false (weakProbe i₀)
      · rw [ite_eq_left_iff.2 fun hc' => absurd hc hc']
        have hnr : ω_s ∉ (ctx.C.stages s).hitEvent true (weakProbe i₀) := fun hr =>
          S_s.not_hit_of_break hc.1.1 (hc.2) (hr)
        exact prod_eq_zero hi0 (by simp [hnr])
      · exact ite_eq_right_iff.2 fun hc' => absurd hc' hc
    · have hm := ctx.two_break_mid_mom_s s hs {i₀} S_1 ∅ (disjoint_singleton_left.2 hi0)
        (disjoint_empty_right _) (disjoint_empty_right _)
      dsimp only at hm; rw [card_singleton, card_empty, add_zero, pow_one] at hm
      refine (le_of_eq ?_).trans hm
      congr 1; exact bernExp_congr _ fun _ => record_ite_congr (by simp [S_s]) _ _
  · intro k hk
    refine ctx.two_break_mid_term_bd hs ht _ (fun ω_s => S_s.hitsEnd (weakProbe k) ω_s)
      (fun _ => True) (82 * h) 82 B (fun _ _ => by tauto) (by positivity) (by norm_num)
      (fun S_1 hS1 => ?_) (fun S_2 _ => by
        refine (le_of_eq ?_).trans (hmom_t0 S_2)
        congr 1; exact bernExp_congr _ fun _ => record_ite_congr (by simp [E0_t, S_t]) _ _)
    have hkn : k ∉ S_1 := fun hc => mem_compl.1 hk (hS1 hc)
    have hm := ctx.two_break_mid_mom_s s hs ∅ S_1 {k} (disjoint_empty_left _)
      (disjoint_empty_left _) (disjoint_singleton_right.2 hkn)
    dsimp only at hm; rw [card_empty, card_singleton, zero_add, pow_one] at hm
    refine (le_of_eq ?_).trans hm
    congr 1; exact bernExp_congr _ fun _ => record_ite_congr (by simp [S_s]) _ _
  · intro i₀ _
    refine ctx.two_break_mid_term_bd hs ht _ (fun _ => True)
      (fun ω_t => ω_t ∈ S_t.hitEvent true (weakProbe i₀)) 82 (82 * h) B (fun _ _ => by tauto)
      (by norm_num) (by positivity)
      (fun S_1 _ => by
        refine (le_of_eq ?_).trans (hmom_s0 S_1)
        congr 1; exact bernExp_congr _ fun _ => record_ite_congr (by simp [E0_s, S_s]) _ _)
      (fun S_2 _ => ?_)
    by_cases hi0 : i₀ ∈ S_2
    · refine (le_of_eq ?_).trans (by positivity : (0 : ℝ) ≤ 82 * h)
      rw [div_eq_zero_iff]; left
      refine (bernExp_congr S_t.bias (g := fun _ => (0 : ℝ)) fun ω_t => ?_).trans
        (by simp [bernExp])
      by_cases hc : E0_t ω_t ∧ ω_t ∈ S_t.hitEvent true (weakProbe i₀)
      · rw [ite_eq_left_iff.2 fun hc' => absurd hc hc']
        have hnl : ω_t ∉ (ctx.C.stages t).hitEvent false (weakProbe i₀) := fun hl =>
          S_t.not_hit_of_break hc.1.1 (hl) (hc.2)
        exact prod_eq_zero hi0 (by simp [hnl])
      · exact ite_eq_right_iff.2 fun hc' => absurd hc' hc
    · have hm := ctx.two_break_mid_mom_t t ht S_2 {i₀} ∅ (disjoint_singleton_right.2 hi0)
        (disjoint_empty_right _) (disjoint_empty_right _)
      dsimp only at hm; rw [card_singleton, card_empty, add_zero, pow_one] at hm
      refine (le_of_eq ?_).trans hm
      congr 1; exact bernExp_congr _ fun _ => record_ite_congr (by simp [S_t]) _ _
  · intro k hk
    refine ctx.two_break_mid_term_bd hs ht _ (fun _ => True)
      (fun ω_t => S_t.hitsEnd (weakProbe k) ω_t) 82 (82 * h) B (fun _ _ => by tauto)
      (by norm_num) (by positivity)
      (fun S_1 _ => by
        refine (le_of_eq ?_).trans (hmom_s0 S_1)
        congr 1; exact bernExp_congr _ fun _ => record_ite_congr (by simp [E0_s, S_s]) _ _)
      (fun S_2 hS2 => ?_)
    have hkn : k ∉ S_2 := fun hc => mem_compl.1 hk (hS2 hc)
    have hm := ctx.two_break_mid_mom_t t ht S_2 ∅ {k} (disjoint_empty_right _)
      (disjoint_singleton_right.2 hkn) (disjoint_empty_left _)
    dsimp only at hm; rw [card_empty, card_singleton, zero_add, pow_one] at hm
    refine (le_of_eq ?_).trans hm
    congr 1; exact bernExp_congr _ fun _ => record_ite_congr (by simp [S_t]) _ _

open scoped Classical in
/-- The excluded configurations and repeated inward hits cost at most a constant times `h`. -/
lemma two_break_mid_trunc_err (ctx : NeutralCtx) {s t : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (ht : 0 < (ctx.C.stages t).breakNoHitsProb)
    (B : Finset (Fin 4)) :
    let S_s := ctx.C.stages s; let S_t := ctx.C.stages t
    let h := scaleH ctx.μ
    let P0_s := breakNoScreensProb ctx.C s; let P0_t := breakNoScreensProb ctx.C t
    let U_M : Finset (Fin ctx.C.len) := univ.filter fun z => s < z ∧ z < t
    let Q_M (p : Fin 6) : ℝ := ∏ z ∈ U_M, (ctx.C.stages z).missProb p
    let β (i : Fin 4) : ℝ := (1 - Q_M (weakProbe i)) / (Q_M (weakProbe i) * h)
    let E0_s (ω : Fin S_s.numEdges → Bool) : Prop :=
      ω ∈ S_s.breakEvent ∧ ∀ sc : Fin 2, ¬S_s.hitsEnd (screenProbe sc) ω
    let E0_t (ω : Fin S_t.numEdges → Bool) : Prop :=
      ω ∈ S_t.breakEvent ∧ ∀ sc : Fin 2, ¬S_t.hitsEnd (screenProbe sc) ω
    let A_s (ω : Fin S_s.numEdges → Bool) : Prop :=
      (∀ i ∈ B, ω ∉ S_s.hitEvent false (weakProbe i)) ∧
      (∀ k : Fin 4, k ∉ B → ¬S_s.hitsEnd (weakProbe k) ω)
    let A_t (ω : Fin S_t.numEdges → Bool) : Prop :=
      (∀ i ∈ B, ω ∉ S_t.hitEvent true (weakProbe i)) ∧
      (∀ k : Fin 4, k ∉ B → ¬S_t.hitsEnd (weakProbe k) ω)
    let η_s (i : Fin 4) (ω : Fin S_s.numEdges → Bool) : ℝ :=
      (if ω ∈ S_s.hitEvent true (weakProbe i) then (1 : ℝ) else 0) / h
    let ξ_t (i : Fin 4) (ω : Fin S_t.numEdges → Bool) : ℝ :=
      (if ω ∈ S_t.hitEvent false (weakProbe i) then (1 : ℝ) else 0) / h
    let I_mid : ℝ := (bernExp S_s.bias fun ω_s => bernExp S_t.bias fun ω_t =>
      if E0_s ω_s ∧ A_s ω_s ∧ E0_t ω_t ∧ A_t ω_t then
        ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t - h * η_s i ω_s * ξ_t i ω_t) else 0) / (P0_s * P0_t)
    let I_full2 : ℝ := (bernExp S_s.bias fun ω_s => bernExp S_t.bias fun ω_t =>
      if E0_s ω_s ∧ E0_t ω_t then ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0) / (P0_s * P0_t)
    (∀ i : Fin 4, 0 ≤ β i ∧ β i ≤ 2 ∧
      |β i - ∑ z ∈ U_M, stageRateM ctx.C h z i| ≤ 9 * h) ∧
    0 ≤ I_mid ∧ I_mid ≤ I_full2 ∧ I_full2 - I_mid ≤ 600000000 * h := by
  intro S_s S_t h P0_s P0_t U_M Q_M β E0_s E0_t A_s A_t η_s ξ_t I_mid I_full2
  have hh_pos : 0 < h := ctx.h_pos
  have hP0s_pos : 0 < P0_s := hs.trans_le
    (bernProb_mono S_s.isBias fun _ hω => ⟨hω.1, fun sc => hω.2 (screenProbe sc)⟩)
  have hP0t_pos : 0 < P0_t := ht.trans_le
    (bernProb_mono S_t.isBias fun _ hω => ⟨hω.1, fun sc => hω.2 (screenProbe sc)⟩)
  have hβ_bd : ∀ i : Fin 4, 0 ≤ β i ∧ β i ≤ 2 ∧
      |β i - ∑ z ∈ U_M, stageRateM ctx.C h z i| ≤ 9 * h := fun i => ctx.two_break_mid_beta_bd s t i
  have hfac : ∀ ω_s ω_t (i : Fin 4),
      0 ≤ β i + η_s i ω_s + ξ_t i ω_t - h * η_s i ω_s * ξ_t i ω_t ∧
      β i + η_s i ω_s + ξ_t i ω_t - h * η_s i ω_s * ξ_t i ω_t ≤ β i + η_s i ω_s + ξ_t i ω_t :=
    fun ω_s ω_t i => two_break_mid_fac_bounds h hh_pos (β i) (hβ_bd i).1 _ _
  have hI_mid_nn : 0 ≤ I_mid := div_nonneg (bernExp_nonneg S_s.isBias fun ω_s =>
    bernExp_nonneg S_t.isBias fun ω_t => by
      split_ifs
      · exact prod_nonneg fun i _ => (hfac ω_s ω_t i).1
      · exact le_rfl) (mul_pos hP0s_pos hP0t_pos).le
  have hI_le : I_mid ≤ I_full2 := div_le_div_of_nonneg_right (bernExp_mono S_s.isBias fun ω_s =>
    bernExp_mono S_t.isBias fun ω_t => by
      by_cases h1 : E0_s ω_s ∧ E0_t ω_t
      · by_cases h2 : A_s ω_s ∧ A_t ω_t
        · simp only [h1.1, h1.2, h2.1, h2.2, and_self, ↓reduceIte]
          exact prod_le_prod₀ (fun i _ => (hfac ω_s ω_t i).1) (fun i _ => (hfac ω_s ω_t i).2)
        · have hnot : ¬(E0_s ω_s ∧ A_s ω_s ∧ E0_t ω_t ∧ A_t ω_t) := by tauto
          rw [ite_eq_right_iff.2 (fun hc => absurd hc hnot),
            ite_eq_left_iff.2 (fun hc => absurd h1 hc)]
          exact prod_nonneg fun i _ => (hfac ω_s ω_t i).1.trans (hfac ω_s ω_t i).2
      · have hnot : ¬(E0_s ω_s ∧ A_s ω_s ∧ E0_t ω_t ∧ A_t ω_t) := by tauto
        rw [ite_eq_right_iff.2 (fun hc => absurd hc hnot),
          ite_eq_right_iff.2 (fun hc => absurd hc h1)]) (mul_pos hP0s_pos hP0t_pos).le
  obtain ⟨h1, h2, h3, h4⟩ := ctx.two_break_mid_h1_h4_bd hs ht B
  have h5 : ∀ i₀ ∈ B, (bernExp S_s.bias fun ω_s => bernExp S_t.bias fun ω_t =>
      if E0_s ω_s ∧ E0_t ω_t then
        (h * η_s i₀ ω_s * ξ_t i₀ ω_t) * ∏ i ∈ B.erase i₀, (β i + η_s i ω_s + ξ_t i ω_t) else 0) /
      (P0_s * P0_t) ≤ h * (256 * 16 * 82 * 82) := fun i₀ _ => ctx.two_break_mid_h5_bd hs ht B i₀
  have hdiff_le : I_full2 - I_mid ≤ 600000000 * h := by
    have hsub_eq : I_full2 - I_mid = (bernExp S_s.bias fun ω_s => bernExp S_t.bias fun ω_t =>
        ((if E0_s ω_s ∧ E0_t ω_t then ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t) else 0) -
         (if E0_s ω_s ∧ A_s ω_s ∧ E0_t ω_t ∧ A_t ω_t then
            ∏ i ∈ B, (β i + η_s i ω_s + ξ_t i ω_t - h * η_s i ω_s * ξ_t i ω_t) else 0))) /
        (P0_s * P0_t) := by
      dsimp only [I_full2, I_mid]; rw [← sub_div, ← bernExp_sub]
      congr 1; exact bernExp_congr S_s.bias fun _ => (bernExp_sub _ _ _).symm
    have hmono := div_le_div_of_nonneg_right (bernExp_mono S_s.isBias fun ω_s =>
      bernExp_mono S_t.isBias fun ω_t =>
        ctx.two_break_mid_diff_pt B ω_s ω_t) (mul_pos hP0s_pos hP0t_pos).le
    simp only [bernExp_add, bernExp_finset_sum, add_div, sum_div] at hmono
    have hB4 : (B.card : ℝ) ≤ 4 := by
      exact_mod_cast (card_le_univ B).trans_eq (Fintype.card_fin 4)
    have hBc4 : ((Bᶜ : Finset (Fin 4)).card : ℝ) ≤ 4 := by
      exact_mod_cast (card_le_univ Bᶜ).trans_eq (Fintype.card_fin 4)
    have hsum_const_le : ∀ {S : Finset (Fin 4)} {f : Fin 4 → ℝ}, (S.card : ℝ) ≤ 4 →
        (∀ x ∈ S, f x ≤ 256 * 16 * 82 * 82 * h) →
        ∑ x ∈ S, f x ≤ 4 * (256 * 16 * 82 * 82 * h) := fun {S f} hS hf =>
      ((sum_le_sum hf).trans_eq (by rw [sum_const, nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right hS (by positivity))
    have hs1 := hsum_const_le hB4 fun i₀ hi₀ => (h1 i₀ hi₀).trans_eq (by ring)
    have hs2 := hsum_const_le hBc4 fun k hk => (h2 k hk).trans_eq (by ring)
    have hs3 := hsum_const_le hB4 fun i₀ hi₀ => (h3 i₀ hi₀).trans_eq (by ring)
    have hs4 := hsum_const_le hBc4 fun k hk => (h4 k hk).trans_eq (by ring)
    have hs5 := hsum_const_le hB4 fun i₀ hi₀ => (h5 i₀ hi₀).trans_eq (by ring)
    have hmono' : I_full2 - I_mid ≤ _ := hsub_eq ▸ hmono
    calc I_full2 - I_mid ≤ _ := hmono'
      _ ≤ 4 * (256 * 16 * 82 * 82 * h) + 4 * (256 * 16 * 82 * 82 * h) +
          4 * (256 * 16 * 82 * 82 * h) + 4 * (256 * 16 * 82 * 82 * h) +
          4 * (256 * 16 * 82 * 82 * h) :=
          add_le_add (add_le_add (add_le_add (add_le_add hs1 hs2) hs3) hs4) hs5
      _ ≤ 600000000 * h := by linarith only [hh_pos]
  exact ⟨hβ_bd, hI_mid_nn, hI_le, hdiff_le⟩

end Percolation.BondChain.NeutralCtx
