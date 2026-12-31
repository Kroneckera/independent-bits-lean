/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.StarterMonotonicity

/-!
# Biases realizing a prescribed law in the fixed box

We solve the two probability equations by monotonicity and the intermediate value theorem.

See `GUIDE.md` §6.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.Influence.LowerBound

private theorem oneBlock_singleton_iff {v : Fin 6} (ω : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3 → Bool) :
    OneBlock {v} ω ↔ ∀ i j : Fin 3, ω (.inr (v, i)) = true → ω (.inr (v, j)) = true → i = j := by
  constructor
  · intro H i j hi hj
    exact H v (Finset.mem_singleton_self v) v (Finset.mem_singleton_self v) i j hi hj
  · intro H a ha b hb i j hi hj
    rw [Finset.mem_singleton] at ha hb
    subst ha
    subst hb
    exact H i j hi hj

private theorem isBias_completeBias_three {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    IsBias (completeBias (Fin 6) (1 - p) (fun _ : Fin 3 => x)) := by
  rintro (e | ⟨v, j⟩)
  · exact ⟨by simp only [completeBias, Sum.elim_inl]; linarith,
      by simp only [completeBias, Sum.elim_inl]; linarith⟩
  · exact ⟨by simp only [completeBias, Sum.elim_inr]; linarith,
      by simp only [completeBias, Sum.elim_inr]; linarith⟩

/-- The eighteen spokes of the starter. -/
private def starterSpokes : Finset (Sym2 (Fin 6) ⊕ Fin 6 × Fin 3) :=
  (Finset.univ : Finset (Fin 6 × Fin 3)).map ⟨Sum.inr, Sum.inr_injective⟩

private theorem card_starterSpokes : starterSpokes.card = 18 := by
  rw [starterSpokes, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- All spokes closed makes the starter completely good, so `x ^ 18 ≤ starterB p x`. -/
private theorem pow18_le_starterB {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : x ^ 18 ≤ starterB p x := by
  have hbias := isBias_completeBias_three hp0 hp1 hx0 hx1
  have hgood := bernProb_completeGood (1 - p) (fun _ : Fin 3 => x) (univ : Finset (Fin 6))
  rw [card_univ, Fintype.card_fin] at hgood
  change x ^ 18 ≤ completeSep (1 - p) (fun _ : Fin 3 => x) 6
  rw [← hgood]
  have hsub : {ω : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3 → Bool | ∀ e ∈ starterSpokes, ω e = false} ⊆
      {ω | CompleteGood univ ω} := by
    intro ω hω x' _ y _ i j hi
    have h0 := hω (.inr (x', i)) (by simp [starterSpokes])
    rw [h0] at hi
    exact absurd hi (by decide)
  have hval : ∀ e ∈ starterSpokes,
      1 - completeBias (Fin 6) (1 - p) (fun _ : Fin 3 => x) e = x := by
    intro e he
    obtain ⟨⟨v, j⟩, -, rfl⟩ := Finset.mem_map.1 he
    simp [completeBias]
  have hprod : bernProb (completeBias (Fin 6) (1 - p) (fun _ : Fin 3 => x))
      {ω | ∀ e ∈ starterSpokes, ω e = false} = x ^ 18 := by
    rw [bernProb_forall_mem_false, Finset.prod_congr rfl hval, Finset.prod_const,
      card_starterSpokes]
  rw [← hprod]
  exact bernProb_mono hbias hsub

/-- `starterB p x ≤ (3 x² - 2 x³)⁶`: each vertex has at most one block, independently. -/
private theorem starterB_le_pow {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : starterB p x ≤ (3 * x ^ 2 - 2 * x ^ 3) ^ 6 := by
  have hbias := isBias_completeBias_three hp0 hp1 hx0 hx1
  have hgood := bernProb_completeGood (1 - p) (fun _ : Fin 3 => x) (univ : Finset (Fin 6))
  rw [card_univ, Fintype.card_fin] at hgood
  change completeSep (1 - p) (fun _ : Fin 3 => x) 6 ≤ _
  rw [← hgood]
  have hdep : ∀ v : Fin 6, DependsOn
      (fun ω : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3 → Bool => ω ∈ {ω | OneBlock {v} ω})
      {e | ∃ j, e = .inr (v, j)} := by
    intro v ω ω' h
    apply propext
    change OneBlock {v} ω ↔ OneBlock {v} ω'
    rw [oneBlock_singleton_iff, oneBlock_singleton_iff]
    exact forall₂_congr fun i j => by
      rw [h (.inr (v, i)) ⟨i, rfl⟩, h (.inr (v, j)) ⟨j, rfl⟩]
  have hpair : Pairwise (Function.onFun Disjoint fun v : Fin 6 =>
      ({e : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3 | ∃ j, e = .inr (v, j)} : Set _)) := by
    intro v w hvw
    refine Set.disjoint_left.2 fun e he he' => ?_
    obtain ⟨j, rfl⟩ := he
    obtain ⟨j', hj'⟩ := he'
    exact hvw (congrArg Prod.fst (Sum.inr_injective hj'))
  have hsub : {ω : Sym2 (Fin 6) ⊕ Fin 6 × Fin 3 → Bool | CompleteGood univ ω} ⊆
      ⋂ v : Fin 6, {ω | OneBlock {v} ω} := by
    intro ω hω
    refine Set.mem_iInter.2 fun v => ?_
    intro a ha b hb i j hi hj
    rw [Finset.mem_singleton] at ha hb
    subst ha
    subst hb
    exact hω _ (Finset.mem_univ _) _ (self_mem_componentIn _ _ _) i j hi hj
  have hone : ∀ v : Fin 6, bernProb (completeBias (Fin 6) (1 - p) (fun _ : Fin 3 => x))
      {ω | OneBlock {v} ω} = 3 * x ^ 2 - 2 * x ^ 3 := by
    intro v
    rw [bernProb_oneBlock, card_singleton, blockFactor_const3, pow_one]
  calc bernProb (completeBias (Fin 6) (1 - p) (fun _ : Fin 3 => x)) {ω | CompleteGood univ ω}
      ≤ bernProb (completeBias (Fin 6) (1 - p) (fun _ : Fin 3 => x))
          (⋂ v : Fin 6, {ω | OneBlock {v} ω}) := bernProb_mono hbias hsub
    _ = ∏ v : Fin 6, bernProb (completeBias (Fin 6) (1 - p) (fun _ : Fin 3 => x))
          {ω | OneBlock {v} ω} :=
        bernProb_iInter_of_dependsOn _ hpair hdep
    _ = (3 * x ^ 2 - 2 * x ^ 3) ^ 6 := by
        simp only [hone, Finset.prod_const, card_univ, Fintype.card_fin]

/-- The rational probes, cast to the reals: the starter weights. -/
private theorem starterBQ_cast (p x : ℚ) :
    ((starterBQ p x : ℚ) : ℝ) = starterB (p : ℝ) (x : ℝ) := by
  rw [starterBQ_eq, completeSep_ratCast]
  simp only [starterB, Rat.cast_sub, Rat.cast_one]

private theorem starterYQ_cast (p x : ℚ) :
    ((starterYQ p x : ℚ) : ℝ) = starterY (p : ℝ) (x : ℝ) := by
  rw [starterYQ_eq, completeSep_ratCast]
  have hv : (fun j : Fin 2 => ((![x, x ^ 2] j : ℚ) : ℝ)) = ![(x : ℝ), (x : ℝ) ^ 2] := by
    funext j
    fin_cases j <;> simp
  rw [hv]
  simp only [starterY, Rat.cast_sub, Rat.cast_one]

/-! ### Specialisation to the starter -/

private theorem continuous_starterB' : Continuous fun pq : ℝ × ℝ => starterB pq.1 pq.2 :=
  continuous_completeSep (fun pq : ℝ × ℝ => fun _ : Fin 3 => pq.2) (fun k => by
    simp only [blockFactor_const3]
    fun_prop) 6

private theorem continuous_starterY' : Continuous fun pq : ℝ × ℝ => starterY pq.1 pq.2 :=
  continuous_completeSep (fun pq : ℝ × ℝ => (![pq.2, pq.2 ^ 2] : Fin 2 → ℝ)) (fun k => by
    simp only [blockFactor_pair]
    fun_prop) 6

private theorem starterB_strictMonoOn {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    StrictMonoOn (fun x : ℝ => starterB p x) (Set.Icc (0 : ℝ) 1) :=
  completeSep_strictMonoOn (q := 1 - p) (by linarith) (by linarith) 5

private theorem starterY_monoOn {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MonotoneOn (fun x : ℝ => starterY p x) (Set.Icc (0 : ℝ) 1) :=
  completeSep_monotoneOn (q := 1 - p) (by linarith) (by linarith)
    (fun x : ℝ => (![x, x ^ 2] : Fin 2 → ℝ))
    (fun x hx j => by
      fin_cases j
      · exact ⟨hx.1, hx.2⟩
      · change 0 ≤ x ^ 2 ∧ x ^ 2 ≤ 1
        exact ⟨by positivity, by nlinarith [hx.1, hx.2]⟩)
    (fun k => blockFactor_pair_monoOn k) (fun k x hx => blockFactor_pair_nonneg k x hx) 6

private theorem starter_endpoint_bounds {a b : ℝ} (hab : FixedBox a b) :
    b < starterB (12 / 100) (782544 / 10 ^ 6) ∧
    starterY (12 / 100) (782544 / 10 ^ 6) < (1 - a + 2 * b) / 3 ∧
    starterB 1 (856355 / 10 ^ 6) < b ∧
    (1 - a + 2 * b) / 3 < starterY 1 (856355 / 10 ^ 6) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → starterB p (7 / 10) < b) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 1 → b < starterB p (95 / 100) := by
  obtain ⟨ha, hb⟩ := hab
  have hbox : boxRadius = 1 / 10 ^ 9 := by unfold boxRadius; norm_num
  rw [hbox, abs_le] at ha hb
  unfold a0 at ha
  unfold b0 at hb
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have hpr := starter_rat_probes
  dsimp only at hpr
  obtain ⟨hp1B, hp1Y, hp2B, hp2Y, -, hp6, hp7⟩ := hpr
  -- the probes, as real inequalities
  have B1 : b < starterB (12 / 100) (782544 / 10 ^ 6) := by
    have h := (Rat.cast_lt (K := ℝ)).2 hp1B
    rw [starterBQ_cast] at h
    push_cast at h
    linarith only [h, ha1, ha2, hb1, hb2]
  have Y1 : starterY (12 / 100) (782544 / 10 ^ 6) < (1 - a + 2 * b) / 3 := by
    have h := (Rat.cast_lt (K := ℝ)).2 hp1Y
    rw [starterYQ_cast] at h
    push_cast at h
    linarith only [h, ha1, ha2, hb1, hb2]
  have B2 : starterB 1 (856355 / 10 ^ 6) < b := by
    have h := (Rat.cast_lt (K := ℝ)).2 hp2B
    rw [starterBQ_cast] at h
    push_cast at h
    linarith only [h, ha1, ha2, hb1, hb2]
  have Y2 : (1 - a + 2 * b) / 3 < starterY 1 (856355 / 10 ^ 6) := by
    have h := (Rat.cast_lt (K := ℝ)).2 hp2Y
    rw [starterYQ_cast] at h
    push_cast at h
    linarith only [h, ha1, ha2, hb1, hb2]
  -- the starter values at the endpoints `7/10` and `95/100`
  have hB7 : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → starterB p (7 / 10) < b := by
    intro p hp0 hp1
    have h6 : (3 * (7 / 10 : ℝ) ^ 2 - 2 * (7 / 10 : ℝ) ^ 3) ^ 6 < b := by
      have h := (Rat.cast_lt (K := ℝ)).2 hp6
      push_cast at h
      linarith only [h, hb1]
    have h := starterB_le_pow hp0 hp1 (by norm_num : (0 : ℝ) ≤ 7 / 10)
      (by norm_num : (7 / 10 : ℝ) ≤ 1)
    exact h.trans_lt h6
  have hB95 : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → b < starterB p (95 / 100) := by
    intro p hp0 hp1
    have h7 : b < (95 / 100 : ℝ) ^ 18 := by
      have h := (Rat.cast_lt (K := ℝ)).2 hp7
      push_cast at h
      linarith only [h, hb2]
    have h := pow18_le_starterB hp0 hp1 (by norm_num : (0 : ℝ) ≤ 95 / 100)
      (by norm_num : (95 / 100 : ℝ) ≤ 1)
    exact h7.trans_le h
  exact ⟨B1, Y1, B2, Y2, hB7, hB95⟩

private theorem exists_starter_root {b : ℝ}
    (hB7 : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → starterB p (7 / 10) < b)
    (hB95 : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → b < starterB p (95 / 100)) :
    ∃ xf : ℝ → ℝ, ∀ p ∈ Set.Icc (12 / 100 : ℝ) 1,
      xf p ∈ Set.Ioo (7 / 10 : ℝ) (95 / 100) ∧ starterB p (xf p) = b := by
  have hcont : ∀ p : ℝ, ContinuousOn (fun x : ℝ => starterB p x)
      (Set.Icc (7 / 10 : ℝ) (95 / 100)) := fun p =>
    (continuous_starterB'.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hroot : ∀ p ∈ Set.Icc (12 / 100 : ℝ) 1, ∃ x ∈ Set.Ioo (7 / 10 : ℝ) (95 / 100),
      starterB p x = b := by
    intro p hp
    have hlo := hB7 p (by linarith [hp.1]) hp.2
    have hhi := hB95 p (by linarith [hp.1]) hp.2
    obtain ⟨x, hx, hxb⟩ := intermediate_value_Icc (by norm_num : (7 / 10 : ℝ) ≤ 95 / 100)
      (hcont p) (show b ∈ Set.Icc (starterB p (7 / 10)) (starterB p (95 / 100)) from
        ⟨hlo.le, hhi.le⟩)
    refine ⟨x, ⟨?_, ?_⟩, hxb⟩
    · rcases hx.1.eq_or_lt with h | h
      · rw [← h] at hxb
        linarith
      · exact h
    · rcases hx.2.eq_or_lt with h | h
      · rw [h] at hxb
        linarith
      · exact h
  have hex : ∀ p : ℝ, ∃ x : ℝ, p ∈ Set.Icc (12 / 100 : ℝ) 1 →
      (x ∈ Set.Ioo (7 / 10 : ℝ) (95 / 100) ∧ starterB p x = b) := by
    intro p
    by_cases hp : p ∈ Set.Icc (12 / 100 : ℝ) 1
    · obtain ⟨x, hx, hxb⟩ := hroot p hp
      exact ⟨x, fun _ => ⟨hx, hxb⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose xf hxf using hex
  exact ⟨xf, hxf⟩

private theorem continuousOn_starter_root {b : ℝ} {xf : ℝ → ℝ}
    (hxf : ∀ p ∈ Set.Icc (12 / 100 : ℝ) 1,
      xf p ∈ Set.Ioo (7 / 10 : ℝ) (95 / 100) ∧ starterB p (xf p) = b) :
    ContinuousOn xf (Set.Icc (12 / 100 : ℝ) 1) := by
  have hu {p : ℝ} (hp : p ∈ Set.Icc (12 / 100 : ℝ) 1) : xf p ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_trans (by norm_num) (hxf p hp).1.1, lt_trans (hxf p hp).1.2 (by norm_num)⟩
  have hm {p : ℝ} (hp : p ∈ Set.Icc (12 / 100 : ℝ) 1) :=
    starterB_strictMonoOn (lt_of_lt_of_le (by norm_num) hp.1) hp.2
  intro p hp
  have hc (z : ℝ) : ContinuousWithinAt (fun t => starterB t z) (Set.Icc (12 / 100 : ℝ) 1) p :=
    (continuous_starterB'.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro y hy
    obtain ⟨z, hz, hzx⟩ := exists_between (max_lt hy (hu hp).1)
    have hz' : z ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(le_max_right _ _).trans hz.le, hzx.le.trans (hu hp).2.le⟩
    have hb : starterB p z < b := ((hm hp) hz' (Set.Ioo_subset_Icc_self (hu hp)) hzx).trans_eq
      (hxf p hp).2
    filter_upwards [self_mem_nhdsWithin, (hc z).eventually (gt_mem_nhds hb)] with t ht h
    exact ((le_max_left _ _).trans_lt hz).trans <|
      ((hm ht).lt_iff_lt hz' (Set.Ioo_subset_Icc_self (hu ht))).mp (h.trans_eq (hxf t ht).2.symm)
  · intro y hy
    obtain ⟨z, hxz, hz⟩ := exists_between (lt_min hy (hu hp).2)
    have hz' : z ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(hu hp).1.le.trans hxz.le, hz.le.trans (min_le_right _ _)⟩
    have hb : b < starterB p z := (hxf p hp).2 ▸
      (hm hp) (Set.Ioo_subset_Icc_self (hu hp)) hz' hxz
    filter_upwards [self_mem_nhdsWithin, (hc z).eventually (lt_mem_nhds hb)] with t ht h
    exact lt_trans (((hm ht).lt_iff_lt (Set.Ioo_subset_Icc_self (hu ht)) hz').mp
      ((hxf t ht).2.trans_lt h)) (hz.trans_le (min_le_left _ _))

/-- Existence of starter parameters `(p, x) ∈ [12/100, 1] × (7/10, 95/100)` realizing
`(a, b) ∈ FixedBox` via `starterB` and `starterY` (by strict monotonicity, compactness, and IVT). -/
theorem exists_starter_params {a b : ℝ} (hab : FixedBox a b) :
    ∃ p x : ℝ, (12 / 100 : ℝ) ≤ p ∧ p ≤ 1 ∧ (7 / 10 : ℝ) < x ∧ x < (95 / 100 : ℝ) ∧
      starterB p x = b ∧ starterY p x = (1 - a + 2 * b) / 3 := by
  obtain ⟨B1, Y1, B2, Y2, hB7, hB95⟩ := starter_endpoint_bounds hab
  obtain ⟨xf, hxf⟩ := exists_starter_root hB7 hB95
  have hxfc := continuousOn_starter_root hxf
  -- the endpoint comparisons for the roots
  have hxf1 : xf (12 / 100) ≤ 782544 / 10 ^ 6 := by
    have hmem : (12 / 100 : ℝ) ∈ Set.Icc (12 / 100 : ℝ) 1 := ⟨le_refl _, by norm_num⟩
    obtain ⟨hxI, hbI⟩ := hxf (12 / 100) hmem
    by_contra hcon
    have hcon' := not_le.mp hcon
    have hmono := (starterB_strictMonoOn (by norm_num : (0 : ℝ) < 12 / 100)
      (by norm_num : (12 / 100 : ℝ) ≤ 1)).monotoneOn
    have := hmono (show (782544 / 10 ^ 6 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
      (show xf (12 / 100) ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith [hxI.1], by linarith [hxI.2]⟩)
      hcon'.le
    linarith
  have hxf2 : 856355 / 10 ^ 6 ≤ xf 1 := by
    have hmem : (1 : ℝ) ∈ Set.Icc (12 / 100 : ℝ) 1 := ⟨by norm_num, le_refl _⟩
    obtain ⟨hxI, hbI⟩ := hxf 1 hmem
    by_contra hcon
    have hcon' := not_le.mp hcon
    have hmono := (starterB_strictMonoOn (by norm_num : (0 : ℝ) < 1) (le_refl (1 : ℝ))).monotoneOn
    have := hmono (show xf 1 ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith [hxI.1], by linarith [hxI.2]⟩)
      (show (856355 / 10 ^ 6 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
      hcon'.le
    linarith
  -- continuity of `p ↦ starterY p (xf p)` on `[12/100, 1]`
  have hφc : ContinuousOn (fun p : ℝ => starterY p (xf p)) (Set.Icc (12 / 100 : ℝ) 1) := by
    intro p0 hp0
    exact continuous_starterY'.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_id.prodMk (hxfc p0 hp0))
  have hφa : starterY (12 / 100) (xf (12 / 100)) ≤ (1 - a + 2 * b) / 3 := by
    have hmem : (12 / 100 : ℝ) ∈ Set.Icc (12 / 100 : ℝ) 1 := ⟨le_refl _, by norm_num⟩
    obtain ⟨hxI, -⟩ := hxf (12 / 100) hmem
    have hmono := starterY_monoOn (p := 12 / 100) (by norm_num) (by norm_num)
    have hxmem : xf (12 / 100) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
    have hx1mem : (782544 / 10 ^ 6 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have := hmono hxmem hx1mem hxf1
    linarith
  have hφb : (1 - a + 2 * b) / 3 ≤ starterY 1 (xf 1) := by
    have hmem : (1 : ℝ) ∈ Set.Icc (12 / 100 : ℝ) 1 := ⟨by norm_num, le_refl _⟩
    obtain ⟨hxI, -⟩ := hxf 1 hmem
    have hmono := starterY_monoOn (p := 1) (by norm_num) (le_refl (1 : ℝ))
    have := hmono (show (856355 / 10 ^ 6 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
      (show xf 1 ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith [hxI.1], by linarith [hxI.2]⟩) hxf2
    linarith
  -- the intermediate value theorem in `p`
  have hcmem : (1 - a + 2 * b) / 3 ∈
      Set.Icc (starterY (12 / 100) (xf (12 / 100))) (starterY 1 (xf 1)) := ⟨hφa, hφb⟩
  obtain ⟨p, hp, hpφ⟩ := intermediate_value_Icc (by norm_num : (12 / 100 : ℝ) ≤ 1) hφc hcmem
  obtain ⟨hxI, hxB⟩ := hxf p hp
  exact ⟨p, xf p, hp.1, hp.2, hxI.1, hxI.2, hxB, hpφ⟩

end Percolation.Influence.LowerBound
