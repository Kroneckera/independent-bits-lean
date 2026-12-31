/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.Classes
public import Percolation.Undecidability.Pair.SiteMain.Scalars.AssignEval
public import Percolation.Undecidability.Pair.SiteMain.SignedCut.Indicator
public import Percolation.Undecidability.Pair.SiteTrigger.MonitorEdge

/-!
# Controlling leakage and the error of interpolation

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws PosetLaws.Laws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Core anchor-leak probability bound via `monitor_leak_le_of_twoAnchor` -/

/-- Core monitor and triple hypotheses sufficient to bound `Pr(¬NoAnchorLeak) ≤ a ^ 105`. -/
structure CoreMonitorHyp {n : ℕ} (hn : siteMainOverhead ≤ n) (μ : Setoid (Fin n) → ℝ)
    (a : ℝ) : Prop where
  a_pos : 0 < a
  a_le : a * (2 : ℝ) ^ rulerScaleExp ≤ 1
  mon_B : ∀ x : Port18, |connProb μ ⟨coreZ x, (coreZ_lt x).trans
    (by unfold siteMainOverhead at hn; omega)⟩
      ⟨coreB x, (coreB_lt x).trans (by unfold siteMainOverhead at hn; omega)⟩ - a ^ 640| ≤ a ^ 1200
  mon_A : ∀ x : Port18, |connProb μ ⟨coreZ x, (coreZ_lt x).trans
    (by unfold siteMainOverhead at hn; omega)⟩
      ⟨coreA x, (coreA_lt x).trans (by unfold siteMainOverhead at hn; omega)⟩ - a ^ 640| ≤ a ^ 1200
  mon_fwd : ∀ x y : Port18, y ≠ x →
    |connProb μ ⟨coreZ x, (coreZ_lt x).trans (by unfold siteMainOverhead at hn; omega)⟩
        ⟨coreB y, (coreB_lt y).trans (by unfold siteMainOverhead at hn; omega)⟩ -
      a ^ 640 * connProb μ ⟨coreA x, (coreA_lt x).trans (by unfold siteMainOverhead at hn; omega)⟩
        ⟨coreB y, (coreB_lt y).trans (by unfold siteMainOverhead at hn; omega)⟩| ≤ a ^ 1200 ∧
    |connProb μ ⟨coreZ x, (coreZ_lt x).trans (by unfold siteMainOverhead at hn; omega)⟩
        ⟨coreA y, (coreA_lt y).trans (by unfold siteMainOverhead at hn; omega)⟩ -
      a ^ 640 * connProb μ ⟨coreA x, (coreA_lt x).trans (by unfold siteMainOverhead at hn; omega)⟩
        ⟨coreA y, (coreA_lt y).trans (by unfold siteMainOverhead at hn; omega)⟩| ≤ a ^ 1200
  mon_rev : ∀ x y : Port18, y ≠ x →
    |connProb μ ⟨coreZ x, (coreZ_lt x).trans (by unfold siteMainOverhead at hn; omega)⟩
        ⟨coreB y, (coreB_lt y).trans (by unfold siteMainOverhead at hn; omega)⟩ -
      a ^ 640 * connProb μ ⟨coreB x, (coreB_lt x).trans (by unfold siteMainOverhead at hn; omega)⟩
        ⟨coreB y, (coreB_lt y).trans (by unfold siteMainOverhead at hn; omega)⟩| ≤ a ^ 750 ∧
    |connProb μ ⟨coreZ x, (coreZ_lt x).trans (by unfold siteMainOverhead at hn; omega)⟩
        ⟨coreA y, (coreA_lt y).trans (by unfold siteMainOverhead at hn; omega)⟩ -
      a ^ 640 * connProb μ ⟨coreB x, (coreB_lt x).trans (by unfold siteMainOverhead at hn; omega)⟩
        ⟨coreA y, (coreA_lt y).trans (by unfold siteMainOverhead at hn; omega)⟩| ≤ a ^ 750
  ba_le : ∀ x : Port18,
    connProb μ ⟨coreB x, (coreB_lt x).trans (by unfold siteMainOverhead at hn; omega)⟩
      ⟨coreA x, (coreA_lt x).trans (by unfold siteMainOverhead at hn; omega)⟩ ≤ 1 / 4

/-- **Core anchor-leakage bound**: under
`CoreMonitorHyp`, the probability that any inactive port's mark or socket reaches another port's
mark or socket is at most `a ^ 105`. -/
theorem prob_not_noAnchorLeak_le {n : ℕ} (hn : siteMainOverhead ≤ n) {μ : Setoid (Fin n) → ℝ}
    (hμ : μ ∈ closure (siteLaws (Fin n))) {a : ℝ} (hm : CoreMonitorHyp hn μ a) :
    lawProb μ {π | ¬NoAnchorLeak hn (π.comap Subtype.val)} ≤ a ^ 105 := by
  have hfi : μ ∈ closure (PosetLaws.finiteImageLaws (Setoid (Fin n))) :=
    closure_mono (by rw [siteLaws_eq_hyperLaws]; exact hyperLaws_subset_finiteImageLaws _) hμ
  have hnn : ∀ π, 0 ≤ μ π := PosetLaws.Laws.nonneg_of_mem_closure hfi
  have hsum : ∑ π, μ π = 1 := PosetLaws.Laws.sum_eq_one_of_mem_closure hfi
  have ha_sm : a ≤ (1000000 : ℝ)⁻¹ := a_le_inv_million_of_scale hm.a_pos hm.a_le
  have ha_lt1 : a < 1 := ha_sm.trans_lt (by norm_num)
  have hpow_le : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → a ^ k₂ ≤ a ^ k₁ := fun h =>
    pow_le_pow_of_le_one hm.a_pos.le ha_lt1.le h
  have hsig_pos : 0 < a ^ 640 := pow_pos hm.a_pos 640
  have ha1200_le : a ^ 1200 ≤ a ^ 640 / 8 := by
    have h1 : a ^ 560 ≤ 1 / 8 := (hpow_le (show 1 ≤ 560 by omega)).trans
      (by rw [pow_one]; exact ha_sm.trans (by norm_num))
    calc a ^ 1200 = a ^ 640 * a ^ 560 := by rw [← pow_add]
      _ ≤ a ^ 640 * (1 / 8) := mul_le_mul_of_nonneg_left h1 hsig_pos.le
      _ = a ^ 640 / 8 := by ring
  have hsingle : ∀ (B A z v : Fin n),
      |connProb μ z B - a ^ 640| ≤ a ^ 1200 →
      |connProb μ z A - a ^ 640| ≤ a ^ 1200 →
      |connProb μ z v - a ^ 640 * connProb μ A v| ≤ a ^ 750 →
      connProb μ B A ≤ 1 / 4 →
      lawProb μ {π | π B v ∧ ¬π B A} ≤ 4 * a ^ 110 := by
    intro B A z v hzB hzA hzv hBA
    have hAv_mem : connProb μ A v ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨lawProb_nonneg hnn _, lawProb_le_one hnn hsum _⟩
    have hBA_nn : 0 ≤ connProb μ B A := lawProb_nonneg hnn _
    have h1mBA_le1 : 1 - connProb μ B A ≤ 1 := by linarith
    have h1mBA_nn : 0 ≤ 1 - connProb μ B A := by linarith [lawProb_le_one hnn hsum {π | π B A}]
    have hzB_lo : a ^ 640 - a ^ 1200 ≤ connProb μ z B := by linarith [(abs_sub_le_iff.1 hzB).2]
    have hzA_hi : connProb μ z A ≤ a ^ 640 + a ^ 1200 := by linarith [(abs_sub_le_iff.1 hzA).1]
    have hzA_lo : a ^ 640 - a ^ 1200 ≤ connProb μ z A := by linarith [(abs_sub_le_iff.1 hzA).2]
    have hX_lo : a ^ 640 / 2 ≤ connProb μ z B - connProb μ z A * connProb μ B A := by
      have hm1 : connProb μ z A * connProb μ B A ≤ (a ^ 640 + a ^ 1200) * (1 / 4) :=
        mul_le_mul hzA_hi hBA hBA_nn (by linarith [hsig_pos, pow_pos hm.a_pos 1200])
      linarith [ha1200_le]
    have hX_pos : 0 < connProb μ z B - connProb μ z A * connProb μ B A := by linarith [hsig_pos]
    have hnum_le : connProb μ z v - connProb μ z A * connProb μ A v ≤ 2 * a ^ 750 := by
      have h1 : connProb μ z v ≤ a ^ 640 * connProb μ A v + a ^ 750 := by
        linarith [(abs_sub_le_iff.1 hzv).1]
      have h2 : (a ^ 640 - a ^ 1200) * connProb μ A v ≤ connProb μ z A * connProb μ A v :=
        mul_le_mul_of_nonneg_right hzA_lo hAv_mem.1
      have h3 : a ^ 1200 * connProb μ A v ≤ a ^ 750 :=
        (mul_le_of_le_one_right (pow_nonneg hm.a_pos.le 1200) hAv_mem.2).trans
          (hpow_le (by omega))
      linarith
    have hM : (1 - connProb μ B A) * (connProb μ z v - connProb μ z A * connProb μ A v) ≤
        (4 * a ^ 110) * (connProb μ z B - connProb μ z A * connProb μ B A) := by
      have hleft : (1 - connProb μ B A) * (connProb μ z v - connProb μ z A * connProb μ A v) ≤
          2 * a ^ 750 := by
        by_cases hpos : 0 ≤ connProb μ z v - connProb μ z A * connProb μ A v
        · exact (mul_le_of_le_one_left hpos h1mBA_le1).trans hnum_le
        · push Not at hpos
          exact (mul_nonpos_of_nonneg_of_nonpos h1mBA_nn hpos.le).trans
            (by positivity)
      have hright : 2 * a ^ 750 ≤
          (4 * a ^ 110) * (connProb μ z B - connProb μ z A * connProb μ B A) := by
        calc 2 * a ^ 750 = (4 * a ^ 110) * (a ^ 640 / 2) := by
              rw [show (750 : ℕ) = 110 + 640 by rfl, pow_add]; ring
          _ ≤ (4 * a ^ 110) * (connProb μ z B - connProb μ z A * connProb μ B A) :=
              mul_le_mul_of_nonneg_left hX_lo (by positivity)
      exact hleft.trans hright
    exact monitor_leak_le_of_twoAnchor hμ B A z v hX_pos hM
  -- Union bound over `18 * 17 * 4 = 1224` bad events
  let badPair : Port18 × Port18 → Set (Setoid (Fin n)) := fun p =>
    if p.2 = p.1 then ∅ else
    ({π | π (coreBInV hn p.1).val (coreBInV hn p.2).val ∧ ¬π (coreBInV hn p.1).val (coreAInV
      hn p.1).val} ∪
     {π | π (coreBInV hn p.1).val (coreAInV hn p.2).val ∧ ¬π (coreBInV hn p.1).val (coreAInV
       hn p.1).val}) ∪
    ({π | π (coreAInV hn p.1).val (coreBInV hn p.2).val ∧ ¬π (coreAInV hn p.1).val (coreBInV
      hn p.1).val} ∪
     {π | π (coreAInV hn p.1).val (coreAInV hn p.2).val ∧ ¬π (coreAInV hn p.1).val (coreBInV
       hn p.1).val})
  have hsub : {π : Setoid (Fin n) | ¬NoAnchorLeak hn (π.comap Subtype.val)} ⊆
      ⋃ p ∈ (univ : Finset (Port18 × Port18)), badPair p := by
    intro π hπ
    simp only [Set.mem_ofPred_eq, NoAnchorLeak, portActiveInV, not_forall, not_and_or,
      not_not] at hπ
    obtain ⟨x, hx, y, hy, hbad⟩ := hπ
    refine Set.mem_biUnion (mem_univ (x, y)) ?_
    simp only [badPair, hy, ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq]
    rcases hbad with h1 | h2 | h3 | h4
    · exact .inl (.inl ⟨h1, hx⟩)
    · exact .inl (.inr ⟨h2, hx⟩)
    · exact .inr (.inl ⟨h3, fun hc => hx (π.symm' hc)⟩)
    · exact .inr (.inr ⟨h4, fun hc => hx (π.symm' hc)⟩)
  have hbad_le : ∀ p : Port18 × Port18, lawProb μ (badPair p) ≤ 16 * a ^ 110 := fun ⟨x, y⟩ => by
    dsimp only [badPair]
    split_ifs with hxy
    · rw [lawProb_empty]; positivity
    · have h1 := hsingle (coreBInV hn x).val (coreAInV hn x).val
        ⟨coreZ x, (coreZ_lt x).trans (by unfold siteMainOverhead at hn; omega)⟩ (coreBInV hn y).val
        (hm.mon_B x) (hm.mon_A x) ((hm.mon_fwd x y hxy).1.trans (hpow_le (by omega))) (hm.ba_le x)
      have h2 := hsingle (coreBInV hn x).val (coreAInV hn x).val
        ⟨coreZ x, (coreZ_lt x).trans (by unfold siteMainOverhead at hn; omega)⟩ (coreAInV hn y).val
        (hm.mon_B x) (hm.mon_A x) ((hm.mon_fwd x y hxy).2.trans (hpow_le (by omega))) (hm.ba_le x)
      have hAB : connProb μ (coreAInV hn x).val (coreBInV hn x).val ≤ 1 / 4 := by
        rw [connProb_comm]; exact hm.ba_le x
      have h3 := hsingle (coreAInV hn x).val (coreBInV hn x).val
        ⟨coreZ x, (coreZ_lt x).trans (by unfold siteMainOverhead at hn; omega)⟩ (coreBInV hn y).val
        (hm.mon_A x) (hm.mon_B x) (hm.mon_rev x y hxy).1 hAB
      have h4 := hsingle (coreAInV hn x).val (coreBInV hn x).val
        ⟨coreZ x, (coreZ_lt x).trans (by unfold siteMainOverhead at hn; omega)⟩ (coreAInV hn y).val
        (hm.mon_A x) (hm.mon_B x) (hm.mon_rev x y hxy).2 hAB
      calc lawProb μ _ ≤ lawProb μ _ + lawProb μ _ := lawProb_union_le hnn _ _
        _ ≤ (lawProb μ _ + lawProb μ _) + (lawProb μ _ + lawProb μ _) :=
            add_le_add (lawProb_union_le hnn _ _) (lawProb_union_le hnn _ _)
        _ ≤ (4 * a ^ 110 + 4 * a ^ 110) + (4 * a ^ 110 + 4 * a ^ 110) :=
            add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
        _ = 16 * a ^ 110 := by ring
  have hunion : lawProb μ (⋃ p ∈ (univ : Finset (Port18 × Port18)), badPair p) ≤
      ∑ p : Port18 × Port18, lawProb μ (badPair p) := by
    simpa only [mem_univ, Set.iUnion_true] using lawProb_iUnion_le hnn badPair
  have hcardP : (univ : Finset (Port18 × Port18)).card = 324 := by
    rw [card_univ, Fintype.card_prod, show Fintype.card Port18 = 18 from by
      rw [← Finset.card_univ]; exact card_port18]
  calc lawProb μ {π | ¬NoAnchorLeak hn (π.comap Subtype.val)}
      ≤ lawProb μ (⋃ p ∈ (univ : Finset (Port18 × Port18)), badPair p) :=
        lawProb_mono hnn hsub
    _ ≤ ∑ p : Port18 × Port18, lawProb μ (badPair p) := hunion
    _ ≤ ∑ _p : Port18 × Port18, (16 * a ^ 110) := sum_le_sum fun p _ => hbad_le p
    _ = 5184 * a ^ 110 := by simp [hcardP]; ring
    _ = (5184 * a ^ 5) * a ^ 105 := by rw [show (110 : ℕ) = 5 + 105 by rfl, pow_add]; ring
    _ ≤ 1 * a ^ 105 := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hm.a_pos.le 105)
        have ha5 : a ^ 5 ≤ (1000000 : ℝ)⁻¹ :=
          (hpow_le (show 1 ≤ 5 by omega)).trans (by rw [pow_one]; exact ha_sm)
        linarith
    _ = a ^ 105 := one_mul _

/-! ### Combining `SiteStars` reading accuracy with `signedCutVal` and `NoAnchorLeak` -/

/-- **Main Section 2 approximation bound**:
given a background law `bg : Setoid (coreV n) → ℝ` with reading error `≤ errR` for all layers
and TV distance `≤ errTV` from the restricted law of `μ` on `coreV n`, together with
`Pr(¬NoAnchorLeak) ≤ errLeak`, the 55-node Lagrange star reading `starCutInterp` approximates
`lawProb μ {π | roleMatchesCut (assignRole id) (π.comap Subtype.val)}` within
`110 / r ^ 108 * errR + 2 ^ 19 * errTV + (2 ^ 18 + 1) * errLeak`. -/
theorem abs_starCutInterp_sub_prob_le {n : ℕ} (hn : siteMainOverhead ≤ n)
    {μ : Setoid (Fin n) → ℝ} (hnn : ∀ π, 0 ≤ μ π)
    {r errR errTV errLeak : ℝ} (hr : 0 < r) (hr2 : 55 * r ^ 2 ≤ 1 / 100)
    (herrR : 0 ≤ errR) (_herrTV : 0 ≤ errTV) (_herrLeak : 0 ≤ errLeak)
    (id : AssignId) (bg : Setoid (coreV n) → ℝ)
    (hread : ∀ j : Fin siteMainLayers,
      |(siteMainStarData n hn r).starReading μ (tagIdx id j) (tagIdx id j) -
        ∑ π : Setoid (coreV n), bg π *
          (siteMainStarData n hn r).starNoConnProb π (tagIdx id j) (tagIdx id j)| ≤ errR)
    (htv : (1 / 2 : ℝ) * ∑ π : Setoid (coreV n),
      |lawProb μ {π' | π'.comap Subtype.val = π} - bg π| ≤ errTV)
    (hleaks : lawProb μ {π | ¬NoAnchorLeak hn (π.comap Subtype.val)} ≤ errLeak) :
    |starCutInterp hn r μ id -
      lawProb μ {π | roleMatchesCut hn (assignRole id) (π.comap Subtype.val)}| ≤
      (110 / r ^ 108) * errR + (2 : ℝ) ^ 19 * errTV + ((2 : ℝ) ^ 18 + 1) * errLeak := by
  classical
  set sd := siteMainStarData n hn r
  set role := assignRole id
  set o := assignOptCount role
  set w : Fin siteMainLayers → ℝ := fun j =>
    (lagrangeCoeff 54 j : ℝ) * (∏ i ∈ univ.erase j, (1 - layerV r i)) /
      ((lagrangeFact54 : ℝ) * r ^ 108)
  have hr2_half : 55 * r ^ 2 ≤ 1 / 2 := hr2.trans (by norm_num)
  have ho_le : o ≤ 18 := by dsimp [o]; rw [← card_optPairs_eq role]; exact card_optPairs_le role
  have hb_mem : ∀ j : Fin siteMainLayers, (layerB r j) ^ o ∈ Set.Icc (0 : ℝ) 2 := fun j => by
    have hv_nn : 0 ≤ layerV r j := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg r)
    have hv_le : layerV r j ≤ 1 / 100 := by
      unfold layerV
      calc ((j.val + 1 : ℕ) : ℝ) * r ^ 2 ≤ 55 * r ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt) (sq_nonneg r)
        _ ≤ 1 / 100 := hr2
    have hb_ge1 : 1 ≤ layerB r j := by unfold layerB; nlinarith
    have hb_le101 : layerB r j ≤ 101 / 100 := by unfold layerB; nlinarith
    refine ⟨pow_nonneg (by linarith) o, ?_⟩
    calc (layerB r j) ^ o ≤ (101 / 100 : ℝ) ^ o :=
          pow_le_pow_left₀ (by linarith) hb_le101 o
      _ ≤ (101 / 100 : ℝ) ^ 18 := pow_le_pow_right₀ (by norm_num) ho_le
      _ ≤ 2 := by norm_num
  -- Step 1: reading error `|starCutInterp - ∑ π, bg π * signedCutVal role π| ≤ (110 / r^108) *
  -- errR`
  have hbg_interp : ∑ j : Fin siteMainLayers, w j * (layerB r j) ^ o *
      (∑ π : Setoid (coreV n), bg π * sd.starNoConnProb π (tagIdx id j) (tagIdx id j)) =
      ∑ π : Setoid (coreV n), bg π * signedCutVal hn role π := by
    calc ∑ j : Fin siteMainLayers, w j * (layerB r j) ^ o *
            (∑ π : Setoid (coreV n), bg π * sd.starNoConnProb π (tagIdx id j) (tagIdx id j))
        = ∑ j : Fin siteMainLayers, ∑ π : Setoid (coreV n),
            bg π * (w j * (layerB r j) ^ o * sd.starNoConnProb π (tagIdx id j) (tagIdx id j)) := by
            refine sum_congr rfl fun j _ => ?_
            rw [mul_sum]; refine sum_congr rfl fun π _ => by ring
      _ = ∑ π : Setoid (coreV n), ∑ j : Fin siteMainLayers,
            bg π * (w j * (layerB r j) ^ o * sd.starNoConnProb π (tagIdx id j) (tagIdx id j)) :=
            sum_comm
      _ = ∑ π : Setoid (coreV n), bg π * signedCutVal hn role π := by
            refine sum_congr rfl fun π _ => ?_
            rw [← mul_sum, sum_lagrange_starNoConnProb hn hr hr2_half id π]
  have hstep1 : |starCutInterp hn r μ id - ∑ π : Setoid (coreV n), bg π * signedCutVal hn role π| ≤
      (110 / r ^ 108) * errR := by
    rw [← hbg_interp]
    change |∑ j : Fin siteMainLayers, w j * (layerB r j) ^ o *
          sd.starReading μ (tagIdx id j) (tagIdx id j) -
        ∑ j : Fin siteMainLayers, w j * (layerB r j) ^ o *
          (∑ π : Setoid (coreV n), bg π * sd.starNoConnProb π (tagIdx id j) (tagIdx id j))| ≤ _
    rw [← sum_sub_distrib]
    calc |∑ j : Fin siteMainLayers, (w j * (layerB r j) ^ o *
            sd.starReading μ (tagIdx id j) (tagIdx id j) -
            w j * (layerB r j) ^ o * (∑ π : Setoid (coreV n),
              bg π * sd.starNoConnProb π (tagIdx id j) (tagIdx id j)))|
        ≤ ∑ j : Fin siteMainLayers, |w j * (layerB r j) ^ o *
            (sd.starReading μ (tagIdx id j) (tagIdx id j) -
              ∑ π : Setoid (coreV n), bg π * sd.starNoConnProb π (tagIdx id j) (tagIdx id j))| := by
            refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
            rw [← mul_sub]
      _ ≤ ∑ j : Fin siteMainLayers, |w j| * (2 * errR) := by
            refine sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hb_mem j).1, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hb_mem j).2 (hread j) (abs_nonneg _) (by norm_num)) (abs_nonneg _)
      _ = (∑ j : Fin siteMainLayers, |w j|) * (2 * errR) := (sum_mul _ _ _).symm
      _ ≤ (55 / r ^ 108) * (2 * errR) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hgrid : ((54 + 1 : ℕ) : ℝ) * r ^ 2 ≤ 1 := by
              norm_num
              exact hr2_half.trans (by norm_num)
            have hw := sum_abs_lagrange_le (n := 54) (s := r ^ 2) (sq_pos_of_pos hr) hgrid
            rw [← pow_mul] at hw
            rw [show ((54 + 1 : ℕ) : ℝ) = 55 by norm_num] at hw
            exact hw
      _ = (110 / r ^ 108) * errR := by ring
  -- Step 2: replace `bg` with restricted law `q π = lawProb μ {π' | π'.comap Subtype.val = π}`
  set q : Setoid (coreV n) → ℝ := fun π => lawProb μ {π' | π'.comap Subtype.val = π}
  have hstep2 : |(∑ π : Setoid (coreV n), bg π * signedCutVal hn role π) -
      (∑ π : Setoid (coreV n), q π * signedCutVal hn role π)| ≤ (2 : ℝ) ^ 19 * errTV := by
    rw [← sum_sub_distrib]
    calc |∑ π : Setoid (coreV n), (bg π * signedCutVal hn role π -
            q π * signedCutVal hn role π)|
        ≤ ∑ π : Setoid (coreV n), |q π - bg π| * |signedCutVal hn role π| := by
            refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun π _ => ?_))
            rw [← sub_mul, abs_mul, abs_sub_comm]
      _ ≤ ∑ π : Setoid (coreV n), |q π - bg π| * (2 : ℝ) ^ 18 :=
            sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (abs_signedCutVal_le hn role π)
              (abs_nonneg _)
      _ = (∑ π : Setoid (coreV n), |q π - bg π|) * (2 : ℝ) ^ 18 := (sum_mul _ _ _).symm
      _ ≤ (2 * errTV) * (2 : ℝ) ^ 18 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (2 : ℝ) ^ 19 * errTV := by ring
  -- Step 3: replace `signedCutVal` with indicator of `roleMatchesCut` outside `¬NoAnchorLeak`
  have hprob_q : ∀ E : Set (Setoid (coreV n)),
      lawProb μ {π' | π'.comap Subtype.val ∈ E} = ∑ π : Setoid (coreV n),
        if π ∈ E then q π else 0 := by
    intro E
    unfold lawProb q
    calc ∑ π' : Setoid (Fin n), (if π'.comap Subtype.val ∈ E then μ π' else 0)
        = ∑ π' : Setoid (Fin n), ∑ π : Setoid (coreV n),
            if π ∈ E ∧ π'.comap Subtype.val = π then μ π' else 0 := by
          refine sum_congr rfl fun π' _ => ?_
          rw [sum_eq_single (π'.comap Subtype.val)
            (fun π _ hne => by simp [hne.symm]) (fun h => absurd (mem_univ _) h)]
          simp
      _ = ∑ π : Setoid (coreV n), ∑ π' : Setoid (Fin n),
            if π ∈ E ∧ π'.comap Subtype.val = π then μ π' else 0 := sum_comm
      _ = ∑ π : Setoid (coreV n), if π ∈ E then
            ∑ π' : Setoid (Fin n), (if π'.comap Subtype.val = π then μ π' else 0) else 0 := by
          refine sum_congr rfl fun π _ => ?_
          by_cases hE : π ∈ E <;> simp [hE]
  have hq_nn : ∀ π : Setoid (coreV n), 0 ≤ q π := fun π => lawProb_nonneg hnn _
  have hstep3 : |(∑ π : Setoid (coreV n), q π * signedCutVal hn role π) -
      lawProb μ {π | roleMatchesCut hn role (π.comap Subtype.val)}| ≤
      ((2 : ℝ) ^ 18 + 1) * errLeak := by
    have hE := hprob_q {π | roleMatchesCut hn role π}
    have hL := hprob_q {π | ¬NoAnchorLeak hn π}
    rw [show {π : Setoid (Fin n) | roleMatchesCut hn role (π.comap Subtype.val)} =
        {π' | π'.comap Subtype.val ∈ {π | roleMatchesCut hn role π}} from rfl, hE]
    rw [← sum_sub_distrib]
    calc |∑ π : Setoid (coreV n), (q π * signedCutVal hn role π -
            if π ∈ {π | roleMatchesCut hn role π} then q π else 0)|
        ≤ ∑ π : Setoid (coreV n), |q π * signedCutVal hn role π -
            if roleMatchesCut hn role π then q π else 0| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ π : Setoid (coreV n),
            if ¬NoAnchorLeak hn π then ((2 : ℝ) ^ 18 + 1) * q π else 0 := by
          refine sum_le_sum fun π _ => ?_
          by_cases hno : NoAnchorLeak hn π
          · rw [ite_eq_right (not_not.2 hno), signedCutVal_eq_indicator hn role hno]
            by_cases hm : roleMatchesCut hn role π <;>
              simp only [hm, ↓reduceIte, mul_one, mul_zero, sub_self, abs_zero, le_refl]
          · rw [ite_eq_left hno]
            have h1 : |q π * signedCutVal hn role π| ≤ (2 : ℝ) ^ 18 * q π := by
              rw [abs_mul, abs_of_nonneg (hq_nn π), mul_comm]
              exact mul_le_mul_of_nonneg_right (abs_signedCutVal_le hn role π) (hq_nn π)
            have h2 : |if roleMatchesCut hn role π then q π else 0| ≤ q π := by
              split_ifs <;> simp [abs_of_nonneg (hq_nn π), hq_nn π]
            have htri := abs_sub (q π * signedCutVal hn role π)
              (if roleMatchesCut hn role π then q π else 0)
            linarith
      _ = ((2 : ℝ) ^ 18 + 1) *
            ∑ π : Setoid (coreV n), if π ∈ {π | ¬NoAnchorLeak hn π} then q π else 0 := by
          rw [mul_sum]; refine sum_congr rfl fun π _ => ?_
          by_cases hno : NoAnchorLeak hn π <;> simp [hno]
      _ = ((2 : ℝ) ^ 18 + 1) * lawProb μ {π | ¬NoAnchorLeak hn (π.comap Subtype.val)} := by
          refine congrArg (((2 : ℝ) ^ 18 + 1) * ·) ?_
          rw [show {π : Setoid (Fin n) | ¬NoAnchorLeak hn (π.comap Subtype.val)} =
              {π' | π'.comap Subtype.val ∈ {π | ¬NoAnchorLeak hn π}} from rfl, hL]
          refine sum_congr rfl fun π _ => ?_
          by_cases hno : NoAnchorLeak hn π <;> simp [hno]
      _ ≤ ((2 : ℝ) ^ 18 + 1) * errLeak :=
          mul_le_mul_of_nonneg_left hleaks (by positivity)
  have htri1 := abs_sub_le (starCutInterp hn r μ id)
    (∑ π : Setoid (coreV n), bg π * signedCutVal hn role π)
    (lawProb μ {π | roleMatchesCut hn role (π.comap Subtype.val)})
  have htri2 := abs_sub_le (∑ π : Setoid (coreV n), bg π * signedCutVal hn role π)
    (∑ π : Setoid (coreV n), q π * signedCutVal hn role π)
    (lawProb μ {π | roleMatchesCut hn role (π.comap Subtype.val)})
  linarith

end Percolation.SiteMain
