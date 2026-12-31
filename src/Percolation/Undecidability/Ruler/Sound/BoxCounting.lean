/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Sound.Boxes
public import Percolation.Undecidability.Ruler.Sound.GoodSampleBound

/-!
# Rounding the ruler and its outputs

See `GUIDE.md` §10. Counting disjoint agreement boxes gives a positive integer close to the
reciprocal. In each box at most one of the two distinguished ports can reach a prescribed
output, giving simultaneous output bounds.
-/

@[expose] public section

open Finset Real

namespace Percolation.SiteRuler

/-- Persistence lemma: in any box `B ∈ boxesOf S`, at most one of two distinct same-group ports
`x₀, y₀` can have an index hitting output terminal `l`. -/
private lemma box_not_both_hit {L : Type*} {t : Fin 18 → ℝ} {ce : ContactExperiment 18 L t}
    {n : ℕ} {s w : ℝ} {z : ce.Env} {S : SampleTuple ce n z} (hGS : GoodSample ce n s w z S)
    {l : L} {x₀ y₀ : Port18} (hsame : x₀.1 = y₀.1) (hne : x₀ ≠ y₀)
    {B : Finset (Port18 → Fin n)} (hB : B ∈ boxesOf S)
    {k₁ k₂ : Fin n} (hk₁ : k₁ ∈ B.image (fun idx => idx x₀))
    (hk₂ : k₂ ∈ B.image (fun idx => idx y₀))
    (hh₁ : singlePortHits ce z l x₀ (S (port18Equiv x₀) k₁))
    (hh₂ : singlePortHits ce z l y₀ (S (port18Equiv y₀) k₂)) : False := by
  classical
  obtain ⟨idx, hidx, rfl⟩ := mem_image.1 hB
  have h1 : k₁ ∈ boxCoord S idx x₀ := Fintype.eval_image_piFinset_subset _ _ hk₁
  have h2 : k₂ ∈ boxCoord S idx y₀ := Fintype.eval_image_piFinset_subset _ _ hk₂
  let idx' : Port18 → Fin n := Function.update (Function.update idx x₀ k₁) y₀ k₂
  have hmem' : idx' ∈ boxOf S idx := by
    rw [boxOf, Fintype.mem_piFinset]; intro p
    by_cases hp2 : p = y₀
    · subst hp2; simpa [idx'] using h2
    · by_cases hp1 : p = x₀
      · subst hp1; simpa [idx', hp2] using h1
      · simpa [idx', hp1, hp2] using Fintype.mem_piFinset.1 (mem_boxOf_self hGS hidx) p
  have hC' : fullAgreeEvent (wordGraph ce z (pickTuple S idx')) :=
    (mem_filter.1 (boxOf_subset_and_eq hGS hidx hmem').1).2
  have hnodj : ¬(wordGraph ce z (pickTuple S idx')).Adj x₀ y₀ :=
    hC'.1 x₀.1 x₀ (by simp) y₀ (mem_groupPorts.2 hsame.symm)
  apply hnodj
  refine ⟨hne, ?_⟩
  set W' := pickTuple S idx'
  have hW1 : W' (port18Equiv x₀) = S (port18Equiv x₀) k₁ := by
    simp [W', pickTuple, idx', hne]
  have hW2 : W' (port18Equiv y₀) = S (port18Equiv y₀) k₂ := by
    simp [W', pickTuple, idx']
  have hobs_eq : ∀ (x : Port18) (u : Finset (Fin (ce.numSites z (port18Equiv x)))),
      W' (port18Equiv x) = u →
      ce.viewObs z {port18Equiv x} W' =
        ce.viewObs z {port18Equiv x} (Function.update (fun _ => ∅) (port18Equiv x) u) := by
    intro x u hWu
    unfold ContactExperiment.viewObs ContactExperiment.viewConfig
    congr 1; funext ⟨i, s'⟩
    by_cases hi : i = port18Equiv x
    · subst hi; simp [hWu]
    · simp [hi]
  have hconn1 : (ce.viewObs z {port18Equiv x₀} W').2 (.inl l) (.inr (port18Equiv x₀)) := by
    rw [hobs_eq x₀ _ hW1]; exact hh₁
  have hconn2 : (ce.viewObs z {port18Equiv y₀} W').2 (.inl l) (.inr (port18Equiv y₀)) := by
    rw [hobs_eq y₀ _ hW2]; exact hh₂
  rw [ce.viewObs_rel_iff] at hconn1 hconn2 ⊢
  have hle1 : Sum.elim (fun _ : L => true)
      (fun i => decide (i ∈ ({port18Equiv x₀} : Finset (Fin 18)))) ≤
      Sum.elim (fun _ : L => true)
        (fun i => decide (i ∈ ({port18Equiv x₀, port18Equiv y₀} : Finset (Fin 18)))) := by
    rintro (l' | i)
    · exact le_rfl
    · simp only [Sum.elim_inr]
      by_cases hi : i = port18Equiv x₀ <;> simp [hi]
  have hle2 : Sum.elim (fun _ : L => true)
      (fun i => decide (i ∈ ({port18Equiv y₀} : Finset (Fin 18)))) ≤
      Sum.elim (fun _ : L => true)
        (fun i => decide (i ∈ ({port18Equiv x₀, port18Equiv y₀} : Finset (Fin 18)))) := by
    rintro (l' | i)
    · exact le_rfl
    · simp only [Sum.elim_inr]
      by_cases hi : i = port18Equiv y₀ <;> simp [hi]
  exact Setoid.trans' _ (Setoid.symm' _ (siteConn_mono _ hle1 hconn1)) (siteConn_mono _ hle2 hconn2)

open scoped Classical in
/-- `L¹` concentration of `K * s` around `1` for any good-sample event `Good` of failure mass
at most `a ^ (1 / 8)`. -/
private lemma ruler_K_L1_bound {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    (Good : (z : ce.Env) → SampleTuple ce ⌈a ^ (-(1 : ℝ) / 64)⌉₊ z → Prop)
    (hGood_imp : ∀ z S, Good z S →
      GoodSample ce ⌈a ^ (-(1 : ℝ) / 64)⌉₊ s (a ^ ((1 : ℝ) / 512)) z S)
    (hGood_bad : sampExp ce ⌈a ^ (-(1 : ℝ) / 64)⌉₊ (fun z S => if Good z S then 0 else 1) ≤
      a ^ ((1 : ℝ) / 8)) :
    let n : ℕ := ⌈a ^ (-(1 : ℝ) / 64)⌉₊
    let w : ℝ := a ^ ((1 : ℝ) / 512)
    sampExp ce n (fun z S =>
      |1 - (if Good z S then ((boxesOf S).card : ℝ) else 0) * s|) ≤
      83 * w / s ^ 18 := by
  intro n w
  have hp := h.params
  have htp : ∀ _ : Fin 18, 0 < a ^ 2 := fun _ => hp.t_pos
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  have ha_neg64_ge1 : (1 : ℝ) ≤ a ^ (-(1 : ℝ) / 64) := by
    rw [show -(1 : ℝ) / 64 = -((1 : ℝ) / 64) by ring, Real.rpow_neg hp.a_pos.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hp.a_pos _)).2
      (Real.rpow_le_one hp.a_pos.le hp.a_lt_one.le (by norm_num))
  have hn_pos : 0 < n := Nat.ceil_pos.2 (by linarith)
  have hw0 : 0 < w := Real.rpow_pos_of_pos hp.a_pos _
  have hws : 4 * w ≤ s := four_mul_w_le_s hp
  let Kr (z : ce.Env) (S : SampleTuple ce n z) : ℝ :=
    if Good z S then ((boxesOf S).card : ℝ) else 0
  -- Empirical mass of `goodC S` has expectation `E[1_C] = s ^ 17 ± 2 * a`
  have hempC_exp : |sampExp ce n (fun z S => ((goodC S).card : ℝ) / (n : ℝ) ^ 18) - s ^ 17| ≤
      2 * a := by
    have heq : sampExp ce n (fun z S => ((goodC S).card : ℝ) / (n : ℝ) ^ 18) =
        rulerExp ce (fun z W => if fullAgreeEvent (wordGraph ce z W) then 1 else 0) := by
      have hcard_fn : ∀ z S, ((goodC S).card : ℝ) / (n : ℝ) ^ 18 =
          (1 / (n : ℝ) ^ 18) * ∑ idx : Port18 → Fin n,
            if fullAgreeEvent (wordGraph ce z (pickTuple S idx)) then (1 : ℝ) else 0 := by
        intro z S
        unfold goodC
        rw [Finset.card_filter, Nat.cast_sum, one_div, inv_mul_eq_div]
        congr 1; refine sum_congr rfl fun idx _ => by split_ifs <;> simp
      simp_rw [hcard_fn]
      rw [sampExp_const_mul, sampExp_finset_sum]
      have hpick : ∀ idx : Port18 → Fin n,
          sampExp ce n (fun z S =>
            if fullAgreeEvent (wordGraph ce z (pickTuple S idx)) then (1 : ℝ) else 0) =
          rulerExp ce (fun z W => if fullAgreeEvent (wordGraph ce z W) then 1 else 0) :=
        fun idx => sampExp_pickTuple ce htp idx
          (fun z W => if fullAgreeEvent (wordGraph ce z W) then (1 : ℝ) else 0)
      simp_rw [hpick, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, card_port18,
        nsmul_eq_mul, Nat.cast_pow]
      have hn18 : ((n : ℝ) ^ 18) ≠ 0 := by positivity
      field_simp [hn18]
    rw [heq]
    have h1 := (ruler_graph_forcing h).2.2.1
    have h2 := h.cuts.fullAgree
    have hδa := rulerParams_delta_le_a hp
    have hab1 := abs_le.1 h1; have hab2 := abs_le.1 h2
    exact abs_le.2 ⟨by linarith only [hab1.2, hab2.1, hδa],
      by linarith only [hab1.1, hab2.2, hδa]⟩
  -- Compare `Kr * s ^ 18` with `empC`
  have hKs18_diff : |sampExp ce n (fun z S => Kr z S * s ^ 18) -
      sampExp ce n (fun z S => ((goodC S).card : ℝ) / (n : ℝ) ^ 18)| ≤
      72 * w / s + a ^ ((1 : ℝ) / 8) := by
    rw [← sampExp_sub]
    refine (abs_sampExp_le ce ht n _).trans ?_
    have hpt : ∀ z S, |Kr z S * s ^ 18 - ((goodC S).card : ℝ) / (n : ℝ) ^ 18| ≤
        72 * w / s + if Good z S then 0 else 1 := fun z S => by
      by_cases hG : Good z S
      · rw [ite_eq_left hG, add_zero]
        dsimp only [Kr]; rw [ite_eq_left hG, abs_sub_comm]
        exact (goodSample_boxes_spec hn_pos hp.s_pos hp.s_le_one hw0.le hws
          (hGood_imp z S hG)).2.2.2.2
      · rw [ite_eq_right hG]
        dsimp only [Kr]; rw [ite_eq_right hG, zero_mul, zero_sub, abs_neg]
        have hle1 : ((goodC S).card : ℝ) / (n : ℝ) ^ 18 ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hcard : (goodC S).card ≤ n ^ 18 := by
            calc (goodC S).card ≤ (univ : Finset (Port18 → Fin n)).card :=
                  card_le_card (subset_univ _)
              _ = n ^ 18 := by rw [card_univ, Fintype.card_fun, Fintype.card_fin, card_port18]
          exact_mod_cast hcard
        rw [abs_of_nonneg (by positivity)]
        have hnn : 0 ≤ 72 * w / s := by positivity [hp.s_pos]
        linarith only [hle1, hnn]
    refine (sampExp_mono ce ht n hpt).trans ?_
    rw [sampExp_add, sampExp_const ce htp]
    linarith only [hGood_bad]
  -- Bound `1 - E[Kr * s]`
  have h1_sub : 1 - sampExp ce n (fun z S => Kr z S * s) ≤
      (2 * a + a ^ ((1 : ℝ) / 8) + 72 * w / s) / s ^ 17 := by
    have hs17 : 0 < s ^ 17 := pow_pos hp.s_pos 17
    rw [le_div_iff₀ hs17]
    have hmul : (1 - sampExp ce n (fun z S => Kr z S * s)) * s ^ 17 =
        s ^ 17 - sampExp ce n (fun z S => Kr z S * s ^ 18) := by
      have h1 : sampExp ce n (fun z S => Kr z S * s) * s ^ 17 =
          sampExp ce n (fun z S => Kr z S * s ^ 18) := by
        rw [mul_comm, ← sampExp_const_mul]; congr 1; funext z S; ring
      linarith only [h1]
    rw [hmul]
    have h1 := (abs_le.1 hempC_exp).1
    have h2 := (abs_le.1 hKs18_diff).1
    linarith only [h1, h2]
  -- Use `|1 - y| = (1 - y) + 2 * max (y - 1) 0` and `Kr * s ≤ 1 + 4 * w / s`
  have hpt_abs : ∀ z S, |1 - Kr z S * s| ≤ (1 - Kr z S * s) + 8 * w / s := fun z S => by
    have hup : Kr z S * s ≤ 1 + 4 * w / s := by
      by_cases hG : Good z S
      · dsimp only [Kr]; rw [ite_eq_left hG]
        exact (goodSample_boxes_spec hn_pos hp.s_pos hp.s_le_one hw0.le hws
          (hGood_imp z S hG)).2.2.2.1
      · dsimp only [Kr]; rw [ite_eq_right hG, zero_mul]
        have : 0 ≤ 4 * w / s := by positivity [hp.s_pos]
        linarith only [this]
    rcases le_total (Kr z S * s) 1 with hle | hge
    · rw [abs_of_nonneg (by linarith only [hle])]
      have : 0 ≤ 8 * w / s := by positivity [hp.s_pos]
      linarith only [this]
    · rw [abs_of_nonpos (by linarith only [hge])]
      simp only [mul_div_assoc] at hup ⊢
      linarith only [hup]
  have hstep := sampExp_mono ce ht n hpt_abs
  rw [sampExp_add, sampExp_sub, sampExp_const ce htp, sampExp_const ce htp] at hstep
  have ha_le_w : a ≤ w := by
    conv_lhs => rw [← Real.rpow_one a]
    exact Real.rpow_le_rpow_of_exponent_ge hp.a_pos hp.a_lt_one.le (by norm_num)
  have ha8_le_w : a ^ ((1 : ℝ) / 8) ≤ w :=
    Real.rpow_le_rpow_of_exponent_ge hp.a_pos hp.a_lt_one.le (by norm_num)
  have hdiv_s : ∀ c : ℝ, 0 ≤ c → c ≤ c / s := fun c hc => by
    rw [le_div_iff₀ hp.s_pos]
    exact (mul_le_mul_of_nonneg_left hp.s_le_one hc).trans_eq (mul_one c)
  have hs17_pos : 0 < s ^ 17 := pow_pos hp.s_pos 17
  have hs17_le1 : s ^ 17 ≤ 1 := pow_le_one₀ hp.s_pos.le hp.s_le_one
  have hcomb1 : (2 * a + a ^ ((1 : ℝ) / 8) + 72 * w / s) / s ^ 17 ≤ 75 * w / s ^ 18 := by
    have hnum : 2 * a + a ^ ((1 : ℝ) / 8) + 72 * w / s ≤ 75 * w / s := by
      have hw_div := hdiv_s w hw0.le
      simp only [mul_div_assoc]
      linarith only [ha_le_w, ha8_le_w, hw_div]
    calc (2 * a + a ^ ((1 : ℝ) / 8) + 72 * w / s) / s ^ 17
        ≤ (75 * w / s) / s ^ 17 := div_le_div_of_nonneg_right hnum hs17_pos.le
      _ = 75 * w / s ^ 18 := by rw [div_div, ← pow_succ']
  have hcomb2 : 8 * w / s ≤ 8 * w / s ^ 18 := by
    rw [show 8 * w / s ^ 18 = (8 * w / s) / s ^ 17 by rw [div_div, ← pow_succ']]
    rw [le_div_iff₀ hs17_pos]
    have hnn : 0 ≤ 8 * w / s := by positivity [hp.s_pos]
    exact (mul_le_mul_of_nonneg_left hs17_le1 hnn).trans_eq (mul_one _)
  simp only [mul_div_assoc] at hstep h1_sub hcomb1 hcomb2 ⊢
  linarith only [hstep, h1_sub, hcomb1, hcomb2]

open scoped Classical in
/-- Pointwise upper bounds on conditional output hit probabilities `u_Z, v_Z` in terms of the box
counts `J_r, K_r - J_r` on a `GoodOutputSample`. -/
private lemma output_hit_box_upper {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (htp : ∀ i, 0 < t i) {n : ℕ} (hn : 0 < n)
    {s w : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hw0 : 0 < w) (hws : 4 * w ≤ s)
    (l : L) {x₀ y₀ : Port18} (hsame : x₀.1 = y₀.1) (hne : x₀ ≠ y₀)
    (z : ce.Env) (S : SampleTuple ce n z) :
    let Good := GoodOutputSample ce n s w l x₀ y₀
    let Kr : ℕ := if Good z S then (boxesOf S).card else 0
    let Jr : ℕ := if Good z S then
      ((boxesOf S).filter fun B =>
        ∃ k ∈ B.image (fun idx => idx x₀), singlePortHits ce z l x₀ (S (port18Equiv x₀) k)).card
      else 0
    let Berr : ℝ := 5 * w / s + |1 - (Kr : ℝ) * s| + (if Good z S then 0 else 1)
    condOutputHit ce l x₀ z ≤ s * (Jr : ℝ) + Berr ∧
    condOutputHit ce l y₀ z ≤ s * ((Kr : ℝ) - (Jr : ℝ)) + Berr := by
  intro Good Kr Jr Berr
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  by_cases hG : Good z S
  · have ⟨hGS, hu_emp, hv_emp⟩ := hG
    obtain ⟨hcoord_bd, hdisj_proj, hK_le, _, _⟩ :=
      goodSample_boxes_spec hn hs0 hs1 hw0.le hws hGS
    set Bx0 := (boxesOf S).filter fun B =>
      ∃ k ∈ B.image (fun idx => idx x₀), singlePortHits ce z l x₀ (S (port18Equiv x₀) k)
    have hKr_eq : Kr = (boxesOf S).card := ite_eq_left hG
    have hJr_eq : Jr = Bx0.card := ite_eq_left hG
    have hJleK : Bx0.card ≤ (boxesOf S).card := card_le_card (filter_subset _ _)
    have hu_ineq : ((hitSet ce z S l x₀).card : ℝ) / (n : ℝ) +
        ((boxesOf S).card - Bx0.card : ℕ) * (s - 2 * w) ≤ 1 := by
      have hdisj_hit : Disjoint (hitSet ce z S l x₀)
          ((boxesOf S \ Bx0).biUnion fun B => B.image (fun idx => idx x₀)) := by
        refine Finset.disjoint_left.2 fun k hk1 hk2 => ?_
        obtain ⟨B, hB, hkB⟩ := mem_biUnion.1 hk2
        have hBm := mem_sdiff.1 hB
        exact hBm.2 (mem_filter.2 ⟨hBm.1, k, hkB, (mem_filter.1 hk1).2⟩)
      have hcard_le : (hitSet ce z S l x₀).card +
          ∑ B ∈ boxesOf S \ Bx0, (B.image (fun idx => idx x₀)).card ≤ n := by
        rw [← card_biUnion (hdisj_proj x₀ |>.subset (by intro B hB; exact (mem_sdiff.1 hB).1)),
          ← card_union_of_disjoint hdisj_hit]
        exact (card_le_card (subset_univ _)).trans_eq (by simp)
      have hsum_real : ((hitSet ce z S l x₀).card : ℝ) / (n : ℝ) +
          ∑ B ∈ boxesOf S \ Bx0, ((B.image (fun idx => idx x₀)).card : ℝ) / (n : ℝ) ≤ 1 := by
        rw [← sum_div, ← add_div, div_le_one hn0]
        exact_mod_cast hcard_le
      have hdiff_card : (boxesOf S \ Bx0).card = (boxesOf S).card - Bx0.card := by
        rw [card_sdiff, inter_eq_left.2 (filter_subset _ _)]
      have hlo : (((boxesOf S).card - Bx0.card : ℕ) : ℝ) * (s - 2 * w) ≤
          ∑ B ∈ boxesOf S \ Bx0, ((B.image (fun idx => idx x₀)).card : ℝ) / (n : ℝ) := by
        calc _ = ∑ _ ∈ boxesOf S \ Bx0, (s - 2 * w) := by rw [sum_const, hdiff_card, nsmul_eq_mul]
          _ ≤ _ := sum_le_sum fun B hB => by
              have := (abs_le.1 (hcoord_bd B (mem_sdiff.1 hB).1 x₀)).1; linarith only [this]
      linarith only [hsum_real, hlo]
    have hv_ineq : ((hitSet ce z S l y₀).card : ℝ) / (n : ℝ) +
        (Bx0.card : ℝ) * (s - 2 * w) ≤ 1 := by
      have hdisj_hit : Disjoint (hitSet ce z S l y₀)
          (Bx0.biUnion fun B => B.image (fun idx => idx y₀)) := by
        refine Finset.disjoint_left.2 fun k₂ hk₂ hmem => ?_
        obtain ⟨B, hB, hkB⟩ := mem_biUnion.1 hmem
        obtain ⟨hB_in, k₁, hk₁, hh₁⟩ := mem_filter.1 hB
        exact box_not_both_hit hGS hsame hne hB_in hk₁ hkB hh₁ (mem_filter.1 hk₂).2
      have hcard_le : (hitSet ce z S l y₀).card +
          ∑ B ∈ Bx0, (B.image (fun idx => idx y₀)).card ≤ n := by
        rw [← card_biUnion (hdisj_proj y₀ |>.subset (by intro B hB; exact (mem_filter.1 hB).1)),
          ← card_union_of_disjoint hdisj_hit]
        exact (card_le_card (subset_univ _)).trans_eq (by simp)
      have hsum_real : ((hitSet ce z S l y₀).card : ℝ) / (n : ℝ) +
          ∑ B ∈ Bx0, ((B.image (fun idx => idx y₀)).card : ℝ) / (n : ℝ) ≤ 1 := by
        rw [← sum_div, ← add_div, div_le_one hn0]
        exact_mod_cast hcard_le
      have hlo : (Bx0.card : ℝ) * (s - 2 * w) ≤
          ∑ B ∈ Bx0, ((B.image (fun idx => idx y₀)).card : ℝ) / (n : ℝ) := by
        calc _ = ∑ _ ∈ Bx0, (s - 2 * w) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ _ := sum_le_sum fun B hB => by
              have := (abs_le.1 (hcoord_bd B (mem_filter.1 hB).1 y₀)).1; linarith only [this]
      linarith only [hsum_real, hlo]
    have hcast_sub : (((boxesOf S).card - Bx0.card : ℕ) : ℝ) =
        ((boxesOf S).card : ℝ) - (Bx0.card : ℝ) := Nat.cast_sub hJleK
    rw [hcast_sub] at hu_ineq
    have hu1 := (abs_le.1 hu_emp).1
    have hv1 := (abs_le.1 hv_emp).1
    have hK2w : ((boxesOf S).card : ℝ) * (2 * w) ≤ 4 * w / s := by
      calc _ ≤ (2 / s) * (2 * w) := mul_le_mul_of_nonneg_right hK_le (by linarith only [hw0])
        _ = 4 * w / s := by ring
    have hJ2w : (Bx0.card : ℝ) * (2 * w) ≤ 4 * w / s := by
      have hJ_le : (Bx0.card : ℝ) ≤ ((boxesOf S).card : ℝ) := by exact_mod_cast hJleK
      exact (mul_le_mul_of_nonneg_right hJ_le (by linarith only [hw0])).trans hK2w
    have hw_le_ws : w ≤ w / s := by
      rw [le_div_iff₀ hs0]; exact (mul_le_mul_of_nonneg_left hs1 hw0.le).trans_eq (mul_one w)
    have h1Ks : 1 - ((boxesOf S).card : ℝ) * s ≤ |1 - ((boxesOf S).card : ℝ) * s| := le_abs_self _
    have hJ0_nn : (0 : ℝ) ≤ (Bx0.card : ℝ) * (2 * w) := by positivity
    have hu_exp : (((boxesOf S).card : ℝ) - (Bx0.card : ℝ)) * (s - 2 * w) =
        ((boxesOf S).card : ℝ) * s - s * (Bx0.card : ℝ) -
          ((boxesOf S).card : ℝ) * (2 * w) + (Bx0.card : ℝ) * (2 * w) := by ring
    have hv_exp : (Bx0.card : ℝ) * (s - 2 * w) =
        s * (Bx0.card : ℝ) - (Bx0.card : ℝ) * (2 * w) := by ring
    have hKs_exp : s * (((boxesOf S).card : ℝ) - (Bx0.card : ℝ)) =
        ((boxesOf S).card : ℝ) * s - s * (Bx0.card : ℝ) := by ring
    rw [hu_exp] at hu_ineq; rw [hv_exp] at hv_ineq
    dsimp only [Berr]; rw [hKr_eq, hJr_eq, ite_eq_left hG, add_zero, hKs_exp]
    simp only [mul_div_assoc] at hK2w hJ2w ⊢
    exact ⟨by linarith only [hu_ineq, hu1, hK2w, hw_le_ws, h1Ks, hJ0_nn],
      by linarith only [hv_ineq, hv1, hJ2w, hw_le_ws, h1Ks]⟩
  · dsimp only [Kr, Jr, Berr]
    rw [ite_eq_right hG, ite_eq_right hG, ite_eq_right hG]
    have hu1 := (condOutputHit_mem_Icc ce htp l x₀ z).2
    have hv1 := (condOutputHit_mem_Icc ce htp l y₀ z).2
    have hnn1 : 0 ≤ 5 * w / s := by positivity
    have hnn2 : 0 ≤ |1 - (0 : ℝ) * s| := abs_nonneg _
    simp only [Nat.cast_zero, sub_self, mul_zero, zero_add]
    exact ⟨by linarith only [hu1, hnn1, hnn2], by linarith only [hv1, hnn1, hnn2]⟩

/-- From `E[|u_Z + v_Z - 1|] ≤ 523 * w / s^18` and `envCov(u_Z, v_Z) ≥ -a`, bound
`E[|u - u_Z|] ≤ 32 * √w / s^9`. -/
private lemma output_hit_dev_le {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (hp : RulerParams a s)
    (l : L) (x₀ y₀ : Port18) (hcov : -a ≤ ce.envCov (condOutputHit ce l x₀) (condOutputHit ce l y₀))
    (huv_L1 : ce.envExp (fun z => |condOutputHit ce l x₀ z + condOutputHit ce l y₀ z - 1|) ≤
      523 * a ^ ((1 : ℝ) / 512) / s ^ 18) :
    ce.envExp (fun z => |outputHit ce l x₀ - condOutputHit ce l x₀ z|) ≤
      32 * √(a ^ ((1 : ℝ) / 512)) / s ^ 9 := by
  have htp : ∀ _ : Fin 18, 0 < a ^ 2 := fun _ => hp.t_pos
  set w : ℝ := a ^ ((1 : ℝ) / 512)
  have hw0 : 0 < w := Real.rpow_pos_of_pos hp.a_pos _
  have hs18_pos : 0 < s ^ 18 := pow_pos hp.s_pos 18
  have ha_le_w : a ≤ w := by
    conv_lhs => rw [← Real.rpow_one a]
    exact Real.rpow_le_rpow_of_exponent_ge hp.a_pos hp.a_lt_one.le (by norm_num)
  have hw_div18 : w ≤ w / s ^ 18 := by
    rw [le_div_iff₀ hs18_pos]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hp.s_pos.le hp.s_le_one) hw0.le).trans_eq
      (mul_one _)
  let uZ : ce.Env → ℝ := condOutputHit ce l x₀
  let vZ : ce.Env → ℝ := condOutputHit ce l y₀
  have hvar : ce.envExp (fun z => (uZ z - outputHit ce l x₀) ^ 2) ≤ 524 * w / s ^ 18 := by
    have hvar_eq : ce.envExp (fun z => (uZ z - outputHit ce l x₀) ^ 2) =
        ce.envCov uZ (fun z => uZ z + vZ z - 1) - ce.envCov uZ vZ := by
      change ce.envExp (fun z => (uZ z - ce.envExp uZ) ^ 2) = _
      unfold ContactExperiment.envCov
      have h1 : (fun z => (uZ z - ce.envExp uZ) ^ 2) =
          fun z => uZ z * uZ z - (2 * ce.envExp uZ) * uZ z + ce.envExp uZ * ce.envExp uZ :=
        funext fun _ => by ring
      have h2 : (fun z => uZ z * (uZ z + vZ z - 1)) =
          fun z => uZ z * uZ z + uZ z * vZ z - uZ z := funext fun _ => by ring
      simp only [h1, h2, ce.envExp_add, ce.envExp_sub, ce.envExp_const_mul, ce.envExp_const]; ring
    have hcov_sum : ce.envCov uZ (fun z => uZ z + vZ z - 1) ≤ 523 * w / s ^ 18 := by
      have heq : ce.envCov uZ (fun z => uZ z + vZ z - 1) =
          ce.envExp (fun z => (uZ z - ce.envExp uZ) * (uZ z + vZ z - 1)) := by
        unfold ContactExperiment.envCov
        have h1 : (fun z => (uZ z - ce.envExp uZ) * (uZ z + vZ z - 1)) =
            fun z => uZ z * (uZ z + vZ z - 1) - ce.envExp uZ * (uZ z + vZ z - 1) :=
          funext fun _ => by ring
        dsimp only; symm; rw [h1, ce.envExp_sub, ce.envExp_const_mul]
      rw [heq]
      have huE : ce.envExp uZ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨ce.envExp_nonneg fun z => (condOutputHit_mem_Icc ce htp l x₀ z).1,
         (ce.envExp_mono fun z => (condOutputHit_mem_Icc ce htp l x₀ z).2).trans_eq
           (ce.envExp_const 1)⟩
      refine (ce.envExp_mono fun z => ?_).trans huv_L1
      have huz := condOutputHit_mem_Icc ce htp l x₀ z
      have habs1 : |uZ z - ce.envExp uZ| ≤ 1 :=
        abs_le.2 ⟨by linarith only [huz.1, huE.2], by linarith only [huz.2, huE.1]⟩
      calc (uZ z - ce.envExp uZ) * (uZ z + vZ z - 1)
          ≤ |(uZ z - ce.envExp uZ) * (uZ z + vZ z - 1)| := le_abs_self _
        _ = |uZ z - ce.envExp uZ| * |uZ z + vZ z - 1| := abs_mul _ _
        _ ≤ 1 * |uZ z + vZ z - 1| := mul_le_mul_of_nonneg_right habs1 (abs_nonneg _)
        _ = |uZ z + vZ z - 1| := one_mul _
    rw [hvar_eq]; change -a ≤ ce.envCov uZ vZ at hcov
    simp only [mul_div_assoc] at hcov_sum ⊢
    linarith only [hcov_sum, hcov, ha_le_w, hw_div18]
  set t0 : ℝ := 32 * √w / s ^ 9
  have ht0 : 0 < t0 := by positivity [hp.s_pos]
  have ham : ce.envExp (fun z => |outputHit ce l x₀ - uZ z|) ≤
      ce.envExp (fun z => (uZ z - outputHit ce l x₀) ^ 2) / (2 * t0) + t0 / 2 := by
    have hrew : ce.envExp (fun z => (uZ z - outputHit ce l x₀) ^ 2) / (2 * t0) + t0 / 2 =
        ce.envExp (fun z => (1 / (2 * t0)) * (uZ z - outputHit ce l x₀) ^ 2 + t0 / 2) := by
      rw [ce.envExp_add, ce.envExp_const_mul, ce.envExp_const]; ring
    rw [hrew]
    refine ce.envExp_mono fun z => ?_
    rw [abs_sub_comm]
    have := abs_le_sq_div_two_mul_add (y := uZ z - outputHit ce l x₀) ht0
    linarith only [this, show (1 / (2 * t0)) * (uZ z - outputHit ce l x₀) ^ 2 =
      (uZ z - outputHit ce l x₀) ^ 2 / (2 * t0) by ring]
  have ht0_sq : 1024 * w / s ^ 18 / (2 * t0) = t0 / 2 := by
    have hsq : t0 ^ 2 = 1024 * w / s ^ 18 := by
      dsimp [t0]; rw [div_pow, mul_pow, Real.sq_sqrt hw0.le, ← pow_mul]; norm_num
    rw [div_eq_div_iff (mul_pos zero_lt_two ht0).ne' two_ne_zero]; linear_combination -2 * hsq
  have hvar2 : ce.envExp (fun z => (uZ z - outputHit ce l x₀) ^ 2) ≤ 1024 * w / s ^ 18 :=
    hvar.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) hw0.le) hs18_pos.le)
  calc _ ≤ 1024 * w / s ^ 18 / (2 * t0) + t0 / 2 :=
        ham.trans (add_le_add (div_le_div_of_nonneg_right hvar2 (mul_pos zero_lt_two ht0).le)
          le_rfl)
    _ = t0 := by rw [ht0_sq]; ring

private lemma ruler_output_rounding_core {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    (l : L) {x₀ y₀ : Port18} (hsame : x₀.1 = y₀.1) (hne : x₀ ≠ y₀)
    (hsum : |outputHit ce l x₀ + outputHit ce l y₀ - 1| ≤ a)
    (hcov : -a ≤ ce.envCov (condOutputHit ce l x₀) (condOutputHit ce l y₀)) :
    ∃ j : ℕ, |outputHit ce l x₀ / s - (j : ℝ)| ≤ a ^ ((1 : ℝ) / 2048) := by
  classical
  have hp := h.params
  have htp : ∀ _ : Fin 18, 0 < a ^ 2 := fun _ => hp.t_pos
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  set n : ℕ := ⌈a ^ (-(1 : ℝ) / 64)⌉₊
  set w : ℝ := a ^ ((1 : ℝ) / 512)
  have ha_neg64_ge1 : (1 : ℝ) ≤ a ^ (-(1 : ℝ) / 64) := by
    rw [show -(1 : ℝ) / 64 = -((1 : ℝ) / 64) by ring, Real.rpow_neg hp.a_pos.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hp.a_pos _)).2
      (Real.rpow_le_one hp.a_pos.le hp.a_lt_one.le (by norm_num))
  have hn_pos : 0 < n := Nat.ceil_pos.2 (by linarith only [ha_neg64_ge1])
  have hw0 : 0 < w := Real.rpow_pos_of_pos hp.a_pos _
  have hws : 4 * w ≤ s := four_mul_w_le_s hp
  have hw_sq := w_le_sqrt_w hp
  have herr_bd := err_div_s19_le hp
  have ha_le_w : a ≤ w := by
    conv_lhs => rw [← Real.rpow_one a]
    exact Real.rpow_le_rpow_of_exponent_ge hp.a_pos hp.a_lt_one.le (by norm_num)
  have ha8_le_w : a ^ ((1 : ℝ) / 8) ≤ w :=
    Real.rpow_le_rpow_of_exponent_ge hp.a_pos hp.a_lt_one.le (by norm_num)
  have hs18_pos : 0 < s ^ 18 := pow_pos hp.s_pos 18
  have hw_div18 : w ≤ w / s ^ 18 := by
    rw [le_div_iff₀ hs18_pos]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hp.s_pos.le hp.s_le_one) hw0.le).trans_eq
      (mul_one _)
  have hw_s_div18 : w / s ≤ w / s ^ 18 := by
    rw [show w / s ^ 18 = (w / s) / s ^ 17 by rw [div_div, ← pow_succ'],
      le_div_iff₀ (pow_pos hp.s_pos 17)]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hp.s_pos.le hp.s_le_one)
      (by positivity [hp.s_pos])).trans_eq (mul_one _)
  let Good := GoodOutputSample ce n s w l x₀ y₀
  have hbad : sampExp ce n (fun z S => if Good z S then 0 else 1) ≤ a ^ ((1 : ℝ) / 8) :=
    badOutputSample_prob_le h l x₀ y₀
  have hKL1 := ruler_K_L1_bound h Good (fun _ _ hg => hg.1) hbad
  let uZ : ce.Env → ℝ := condOutputHit ce l x₀
  let vZ : ce.Env → ℝ := condOutputHit ce l y₀
  let Kr (z : ce.Env) (S : SampleTuple ce n z) : ℕ := if Good z S then (boxesOf S).card else 0
  let Jr (z : ce.Env) (S : SampleTuple ce n z) : ℕ :=
    if Good z S then
      ((boxesOf S).filter fun B =>
        ∃ k ∈ B.image (fun idx => idx x₀), singlePortHits ce z l x₀ (S (port18Equiv x₀) k)).card
    else 0
  let Berr (z : ce.Env) (S : SampleTuple ce n z) : ℝ :=
    5 * w / s + |1 - (Kr z S : ℝ) * s| + (if Good z S then 0 else 1)
  have huv_bd : ∀ z S, uZ z ≤ s * (Jr z S : ℝ) + Berr z S ∧
      vZ z ≤ s * ((Kr z S : ℝ) - (Jr z S : ℝ)) + Berr z S := fun z S =>
    output_hit_box_upper ce htp hn_pos hp.s_pos hp.s_le_one hw0 hws l hsame hne z S
  have hKL1' : sampExp ce n (fun z S => |1 - (Kr z S : ℝ) * s|) ≤ 83 * w / s ^ 18 := by
    have hcast : ∀ z S, (Kr z S : ℝ) = if Good z S then ((boxesOf S).card : ℝ) else 0 :=
      fun z S => by dsimp only [Kr]; split_ifs <;> simp
    simpa only [hcast] using hKL1
  have hEB : sampExp ce n Berr ≤ 89 * w / s ^ 18 := by
    have heqB : sampExp ce n Berr = 5 * w / s +
        sampExp ce n (fun z S => |1 - (Kr z S : ℝ) * s|) +
        sampExp ce n (fun z S => if Good z S then 0 else 1) := by
      dsimp only [Berr]; rw [sampExp_add, sampExp_add, sampExp_const ce htp]
    rw [heqB]; simp only [mul_div_assoc] at hKL1' ⊢
    linarith only [hKL1', hbad, ha8_le_w, hw_div18, hw_s_div18]
  have huv_L1 : ce.envExp (fun z => |uZ z + vZ z - 1|) ≤ 523 * w / s ^ 18 := by
    rw [← sampExp_env_only ce htp n]
    have hpt : ∀ z S, |uZ z + vZ z - 1| ≤
        -(uZ z + vZ z - 1) + 2 * (|1 - (Kr z S : ℝ) * s| + 2 * Berr z S) := fun z S => by
      have h1 := huv_bd z S
      have hup : uZ z + vZ z - 1 ≤ |1 - (Kr z S : ℝ) * s| + 2 * Berr z S := by
        have hKs : (Kr z S : ℝ) * s - 1 ≤ |1 - (Kr z S : ℝ) * s| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith only [h1.1, h1.2, hKs]
      have hBnn : 0 ≤ Berr z S := by
        dsimp only [Berr]
        have : (0 : ℝ) ≤ if Good z S then 0 else 1 := by split_ifs <;> norm_num
        linarith only [this, abs_nonneg (1 - (Kr z S : ℝ) * s),
          show 0 ≤ 5 * w / s by positivity [hp.s_pos]]
      rcases le_total 0 (uZ z + vZ z - 1) with hpos | hneg
      · rw [abs_of_nonneg hpos]; linarith only [hup]
      · rw [abs_of_nonpos hneg]; linarith only [hBnn, abs_nonneg (1 - (Kr z S : ℝ) * s)]
    have hstep := sampExp_mono ce ht n hpt
    have hrhs : sampExp ce n (fun z S => -(uZ z + vZ z - 1) +
          2 * (|1 - (Kr z S : ℝ) * s| + 2 * Berr z S)) =
        -(outputHit ce l x₀ + outputHit ce l y₀ - 1) +
        2 * (sampExp ce n (fun z S => |1 - (Kr z S : ℝ) * s|) + 2 * sampExp ce n Berr) := by
      have hneg : sampExp ce n (fun z _ => -(uZ z + vZ z - 1)) =
          -(outputHit ce l x₀ + outputHit ce l y₀ - 1) := by
        rw [sampExp_env_only ce htp n]
        have h1 : (fun z => -(uZ z + vZ z - 1)) = fun z => (-1 : ℝ) * (uZ z + vZ z - 1) :=
          funext fun _ => by ring
        rw [h1, ce.envExp_const_mul, ce.envExp_sub, ce.envExp_add, ce.envExp_const]
        change (-1 : ℝ) * (outputHit ce l x₀ + outputHit ce l y₀ - 1) = _; ring
      rw [sampExp_add, hneg, sampExp_const_mul, sampExp_add, sampExp_const_mul]
    rw [hrhs] at hstep
    have hsum_lo := (abs_le.1 hsum).1
    simp only [mul_div_assoc] at hKL1' hEB ⊢
    linarith only [hstep, hKL1', hEB, hsum_lo, ha_le_w, hw_div18]
  have huJ_L1 : sampExp ce n (fun z S => |uZ z - s * (Jr z S : ℝ)|) ≤ 695 * w / s ^ 18 := by
    have hpt : ∀ z S, |uZ z - s * (Jr z S : ℝ)| ≤
        |1 - (Kr z S : ℝ) * s| + |uZ z + vZ z - 1| + Berr z S := fun z S => by
      have h1 := huv_bd z S
      have hKs : (Kr z S : ℝ) * s - 1 ≤ |1 - (Kr z S : ℝ) * s| := by
        rw [abs_sub_comm]; exact le_abs_self _
      have huv : -(uZ z + vZ z - 1) ≤ |uZ z + vZ z - 1| := neg_le_abs _
      exact abs_le.2 ⟨by linarith only [h1.2, hKs, huv],
        by linarith only [h1.1, abs_nonneg (1 - (Kr z S : ℝ) * s), abs_nonneg (uZ z + vZ z - 1)]⟩
    have hstep := sampExp_mono ce ht n hpt
    rw [sampExp_add, sampExp_add, sampExp_env_only ce htp n] at hstep
    simp only [mul_div_assoc] at hKL1' huv_L1 hEB ⊢
    linarith only [hstep, hKL1', huv_L1, hEB]
  have hu_dev : ce.envExp (fun z => |outputHit ce l x₀ - uZ z|) ≤ 32 * √w / s ^ 9 :=
    output_hit_dev_le hp l x₀ y₀ hcov huv_L1
  have hcomb : sampExp ce n (fun z S => |outputHit ce l x₀ - s * (Jr z S : ℝ)|) ≤
      (2 : ℝ) ^ 10 * √w / s ^ 18 := by
    have hpt : ∀ z S, |outputHit ce l x₀ - s * (Jr z S : ℝ)| ≤
        |outputHit ce l x₀ - uZ z| + |uZ z - s * (Jr z S : ℝ)| := fun z S => by
      have hsp : outputHit ce l x₀ - s * (Jr z S : ℝ) =
          (outputHit ce l x₀ - uZ z) + (uZ z - s * (Jr z S : ℝ)) := by ring
      rw [hsp]; exact abs_add_le _ _
    have hstep := sampExp_mono ce ht n hpt
    rw [sampExp_add, sampExp_env_only ce htp n] at hstep
    have h1 : 32 * √w / s ^ 9 ≤ 32 * √w / s ^ 18 := by
      rw [show 32 * √w / s ^ 18 = (32 * √w / s ^ 9) / s ^ 9 by rw [div_div, ← pow_add],
        le_div_iff₀ (pow_pos hp.s_pos 9)]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hp.s_pos.le hp.s_le_one)
        (by positivity [hp.s_pos])).trans_eq (mul_one _)
    have h2 : 695 * w / s ^ 18 ≤ 695 * √w / s ^ 18 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw_sq (by norm_num)) hs18_pos.le
    have h3 : 32 * √w / s ^ 18 + 695 * √w / s ^ 18 ≤ (2 : ℝ) ^ 10 * √w / s ^ 18 := by
      have hnn : 0 ≤ √w / s ^ 18 := by positivity [hp.s_pos]
      calc 32 * √w / s ^ 18 + 695 * √w / s ^ 18
          = (32 + 695 : ℝ) * (√w / s ^ 18) := by ring
        _ ≤ (2 : ℝ) ^ 10 * (√w / s ^ 18) := mul_le_mul_of_nonneg_right (by norm_num) hnn
        _ = (2 : ℝ) ^ 10 * √w / s ^ 18 := by ring
    linarith only [hstep, hu_dev, huJ_L1, h1, h2, h3]
  obtain ⟨z₀, S₀, hle⟩ := exists_le_sampExp ce htp n hcomb
  refine ⟨Jr z₀ S₀, ?_⟩
  have hdiv : |outputHit ce l x₀ / s - (Jr z₀ S₀ : ℝ)| =
      |outputHit ce l x₀ - s * (Jr z₀ S₀ : ℝ)| / s := by
    rw [show outputHit ce l x₀ / s - (Jr z₀ S₀ : ℝ) =
        (outputHit ce l x₀ - s * (Jr z₀ S₀ : ℝ)) / s by field_simp [hp.s_pos.ne'],
      abs_div, abs_of_pos hp.s_pos]
  rw [hdiv]
  calc |outputHit ce l x₀ - s * (Jr z₀ S₀ : ℝ)| / s
      ≤ ((2 : ℝ) ^ 10 * √w / s ^ 18) / s := div_le_div_of_nonneg_right hle hp.s_pos.le
    _ = (2 : ℝ) ^ 10 * √w / s ^ 19 := by rw [div_div, ← pow_succ]
    _ ≤ a ^ ((1 : ℝ) / 2048) := herr_bd

/-- **Disjoint box counting and output rounding.**
using the finite discrete Chernoff bound `finite_iid_chernoff_abs`,
`1 / s` is within `a ^ (1 / 2048)` of a positive integer, and any complementary output reading
`u / s` is within `a ^ (1 / 2048)` of a nonnegative integer. -/
theorem ruler_box_counting {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce) :
    (∃ k : ℕ, 0 < k ∧ |1 / s - (k : ℝ)| ≤ a ^ ((1 : ℝ) / 2048)) ∧
    ∀ (l : L) (x₀ y₀ : Port18), x₀.1 = y₀.1 → x₀ ≠ y₀ →
      |outputHit ce l x₀ + outputHit ce l y₀ - 1| ≤ a →
      -a ≤ ce.envCov (condOutputHit ce l x₀) (condOutputHit ce l y₀) →
      ∃ j : ℕ, |outputHit ce l x₀ / s - (j : ℝ)| ≤ a ^ ((1 : ℝ) / 2048) := by
  classical
  refine ⟨?_, fun l _ _ hsame hne hsum hcov =>
    ruler_output_rounding_core h l hsame hne hsum hcov⟩
  have hp := h.params
  have htp : ∀ _ : Fin 18, 0 < a ^ 2 := fun _ => hp.t_pos
  set n : ℕ := ⌈a ^ (-(1 : ℝ) / 64)⌉₊
  set w : ℝ := a ^ ((1 : ℝ) / 512)
  have hbad : sampExp ce n (fun z S => if GoodSample ce n s w z S then 0 else 1) ≤
      a ^ ((1 : ℝ) / 8) :=
    (badSample_prob_le h).trans (by linarith [Real.rpow_nonneg hp.a_pos.le ((1 : ℝ) / 8)])
  have hL1 := ruler_K_L1_bound h (GoodSample ce n s w) (fun _ _ hg => hg) hbad
  obtain ⟨z₀, S₀, hle⟩ := exists_le_sampExp ce htp n hL1
  let k : ℕ := if GoodSample ce n s w z₀ S₀ then (boxesOf S₀).card else 0
  have hks : |1 - (k : ℝ) * s| ≤ 83 * w / s ^ 18 := by
    change |1 - (if GoodSample ce n s w z₀ S₀ then ((boxesOf S₀).card : ℝ) else 0) * s| ≤
      83 * w / s ^ 18 at hle
    by_cases hG : GoodSample ce n s w z₀ S₀ <;> simpa [k, hG] using hle
  have hdist : |1 / s - (k : ℝ)| ≤ a ^ ((1 : ℝ) / 2048) := by
    have hdiv : |1 / s - (k : ℝ)| = |1 - (k : ℝ) * s| / s := by
      rw [show 1 / s - (k : ℝ) = (1 - (k : ℝ) * s) / s by field_simp [hp.s_pos.ne'],
        abs_div, abs_of_pos hp.s_pos]
    rw [hdiv]
    calc |1 - (k : ℝ) * s| / s
        ≤ (83 * w / s ^ 18) / s := div_le_div_of_nonneg_right hks hp.s_pos.le
      _ = 83 * w / s ^ 19 := by rw [div_div, ← pow_succ]
      _ ≤ (2 : ℝ) ^ 10 * √w / s ^ 19 := by
          refine div_le_div_of_nonneg_right ?_ (pow_nonneg hp.s_pos.le 19)
          calc 83 * w ≤ 83 * √w := mul_le_mul_of_nonneg_left (w_le_sqrt_w hp) (by norm_num)
            _ ≤ (2 : ℝ) ^ 10 * √w :=
              mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg w)
      _ ≤ a ^ ((1 : ℝ) / 2048) := err_div_s19_le hp
  have hk_pos : 0 < k := by
    have hlt := a_rpow_2048_lt_half hp
    have h1s : (1 : ℝ) ≤ 1 / s := (one_le_div hp.s_pos).2 hp.s_le_one
    have hlo := (abs_le.1 hdist).2
    have hk_gt : (0 : ℝ) < (k : ℝ) := by linarith only [h1s, hlo, hlt]
    exact Nat.cast_pos.1 hk_gt
  exact ⟨k, hk_pos, hdist⟩

/-- **Integer ruler rounding**:
under `RulerHyp ce`, `1 / s` lies within `a ^ (1 / 2048)` of a positive integer. -/
theorem ruler_dist_inv_le {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce) :
    ∃ k : ℕ, 0 < k ∧ |1 / s - (k : ℝ)| ≤ a ^ ((1 : ℝ) / 2048) :=
  (ruler_box_counting h).1

/-- **Output rounding `(2)`**:
under `RulerHyp ce`, for any output terminal `l : L` and distinct same-group ports `x₀, y₀` with
`|u + v - 1| ≤ a` and `envCov(u_Z, v_Z) ≥ -a`, `u / s` lies within `a ^ (1 / 2048)` of a
nonnegative integer. -/
theorem ruler_output_dist_le {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    (l : L) {x₀ y₀ : Port18} (hsame : x₀.1 = y₀.1) (hne : x₀ ≠ y₀)
    (hsum : |outputHit ce l x₀ + outputHit ce l y₀ - 1| ≤ a)
    (hcov : -a ≤ ce.envCov (condOutputHit ce l x₀) (condOutputHit ce l y₀)) :
    ∃ j : ℕ, |outputHit ce l x₀ / s - (j : ℝ)| ≤ a ^ ((1 : ℝ) / 2048) :=
  (ruler_box_counting h).2 l x₀ y₀ hsame hne hsum hcov

end Percolation.SiteRuler
