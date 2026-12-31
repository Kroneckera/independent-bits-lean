/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.Equation
public import Percolation.Undecidability.Lattice.FixedBias.Packed.Witness.Group1
public import Percolation.Undecidability.Lattice.FixedBias.Packed.Witness.Group2

/-!
# Completeness of the station tests

The auxiliary box, sign, scale and arithmetic tests accept the axial placement of a
positive integral solution for sufficiently large distance.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open Filter Finset PosetLaws
open scoped Topology

namespace Percolation.Lattice.Packed

variable {d : ℕ} {K : Site d → ℝ}

/-- The two box sites have the correct weights and limiting coordinates. -/
private lemma witness_accepts_boxTests (hd : 2 ≤ d) (E : KernelExpansion d K) {r : ℕ}
    (hr : 2 ≤ r) (hrd : r ≤ d) (hlt : r < d) (param : PackedParam) (sol : ℕ → ℕ)
    (hbox : (param.prec : ℝ) *
      |(param.boxApprox : ℝ) -
        K (param.boxL • step (axis₀ hd) + param.boxL • step (axis₁ hd))| <
      1 / (32 * r + 32)) :
    ∀ᶠ n in atTop, AcceptsWithin (1 / 32) (boxTests param r)
      (pairReadingK K (axialWitness param d r hd hr hrd sol n)) := by
  let ν : ℕ → ℕ × ℕ → ℝ := fun n => pairReadingK K (axialWitness param d r hd hr hrd sol n)
  have h01 := axis₀_ne_axis₁ hd
  have h0bp : (0 : ℕ) ≠ bPosLabel r := by unfold bPosLabel; omega
  have h0bm : (0 : ℕ) ≠ bNegLabel r := by unfold bNegLabel bPosLabel; omega
  set ε : ℝ := 1 / (32 * r + 32 : ℝ)
  have hε_pos : 0 < ε := by positivity
  let B : Site d := param.boxL • step (axis₀ hd) + param.boxL • step (axis₁ hd)
  have hB0 : (B (axis₀ hd) : ℝ) = param.boxL := by simp [B, step_of_ne h01]
  have hB1 : (B (axis₁ hd) : ℝ) = param.boxL := by simp [B, step_of_ne h01.symm]
  have hbp_z : ∀ i < r, bPosLabel r ≠ zLabel r i := fun i hi => by
    unfold bPosLabel zLabel; omega
  have hbp_y : ∀ i < r, bPosLabel r ≠ yLabel (basePerm r i) := fun i hi => by
    unfold bPosLabel yLabel; have := basePerm_lt hr hi; omega
  have hbm_z : ∀ i < r, bNegLabel r ≠ zLabel r i := fun i hi => by
    unfold bNegLabel bPosLabel zLabel; omega
  have hbm_y : ∀ i < r, bNegLabel r ≠ yLabel (basePerm r i) := fun i hi => by
    unfold bNegLabel bPosLabel yLabel; have := basePerm_lt hr hi; omega
  have hz_case : ∀ (k : ℕ) (hk : k < r) (lbl : ℕ) (site : Site d) (q : ℚ),
      (∀ n, axialWitness param d r hd hr hrd sol n lbl = site) →
      lbl ≠ zLabel r k → lbl ≠ yLabel (basePerm r k) → (site ⟨k, by omega⟩ : ℝ) = (q : ℝ) →
      (∀ᶠ n in atTop,
        (.const (param.prec : ℚ) * (zForm r k lbl - .const q)).Defined (ν n)) ∧
      ∃ a : ℝ, Tendsto (fun n =>
        (.const (param.prec : ℚ) * (zForm r k lbl - .const q)).eval (ν n)) atTop (𝓝 a) ∧
        |a| < ε := fun k hk lbl site q hsite hne_z hne_y hval => by
    have hz := tendsto_witness_zForm hd E hr hrd param sol hk site hsite hne_z hne_y
    refine ⟨hz.1.mono fun n hn => by dsimp only [ν]; simp [hn], 0, ?_, by simpa using hε_pos⟩
    rw [hval] at hz
    have h0 : Tendsto (fun n =>
        (param.prec : ℝ) * ((zForm r k lbl).eval (ν n) - (q : ℝ))) atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero] using
        (hz.2.sub (tendsto_const_nhds (x := (q : ℝ)))).const_mul (param.prec : ℝ)
    refine h0.congr' ?_
    filter_upwards [hz.1] with n hn
    rw [RatForm.eval_mul, RatForm.eval_const, eval_sub_const hn, Rat.cast_natCast]
  refine eventually_acceptsWithin_const_bound (ε := ε) (by norm_num) (fun u hu => ?_) ?_
  · simp only [boxTests, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨Eventually.of_forall fun _ => by simp,
        (param.prec : ℝ) * (K B - (param.boxApprox : ℝ)), ?_, ?_⟩
      · refine tendsto_const_nhds.congr fun n => ?_
        rw [RatForm.eval_mul, RatForm.eval_const, eval_sub_const (defined_pairVar _ _ _),
          Rat.cast_natCast, eval_pairVar_of_ne E h0bp, axialWitness_zero,
          axialWitness_bPosLabel param hd hr hrd sol n hlt, sub_zero]
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm]; exact hbox
    · refine ⟨Eventually.of_forall fun _ => by simp,
        (param.prec : ℝ) * (K B - (param.boxApprox : ℝ)), ?_, ?_⟩
      · refine tendsto_const_nhds.congr fun n => ?_
        rw [RatForm.eval_mul, RatForm.eval_const, eval_sub_const (defined_pairVar _ _ _),
          Rat.cast_natCast, eval_pairVar_of_ne E h0bm, axialWitness_zero,
          axialWitness_bNegLabel param hd hr hrd sol n hlt, sub_zero, E.kernel_neg]
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm]; exact hbox
    · exact hz_case 0 (by omega) (bPosLabel r) B (param.boxL : ℚ)
        (fun n => axialWitness_bPosLabel param hd hr hrd sol n hlt)
        (hbp_z 0 (by omega)) (hbp_y 0 (by omega)) (by rw [hB0, Rat.cast_natCast])
    · exact hz_case 1 (by omega) (bPosLabel r) B (param.boxL : ℚ)
        (fun n => axialWitness_bPosLabel param hd hr hrd sol n hlt)
        (hbp_z 1 (by omega)) (hbp_y 1 (by omega)) (by rw [hB1, Rat.cast_natCast])
    · exact hz_case 0 (by omega) (bNegLabel r) (-B) (-(param.boxL : ℚ))
        (fun n => axialWitness_bNegLabel param hd hr hrd sol n hlt)
        (hbm_z 0 (by omega)) (hbm_y 0 (by omega))
        (by simp only [Pi.neg_apply, Int.cast_neg, hB0, Rat.cast_neg, Rat.cast_natCast])
    · exact hz_case 1 (by omega) (bNegLabel r) (-B) (-(param.boxL : ℚ))
        (fun n => axialWitness_bNegLabel param hd hr hrd sol n hlt)
        (hbm_z 1 (by omega)) (hbm_y 1 (by omega))
        (by simp only [Pi.neg_apply, Int.cast_neg, hB1, Rat.cast_neg, Rat.cast_natCast])
  · rw [length_boxTests, Nat.cast_ofNat]
    have hden : (0 : ℝ) < (32 * r + 32) ^ 2 := by positivity
    rw [show ε ^ 2 = 1 / (32 * (r : ℝ) + 32) ^ 2 by dsimp only [ε]; rw [div_pow, one_pow],
      mul_one_div, div_le_div_iff₀ hden (by norm_num)]
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith

/-- Group 3 acceptance along `axialWitness`. -/
private lemma witness_accepts_group3 (hd : 2 ≤ d) (E : KernelExpansion d K) {r : ℕ}
    (hr : 2 ≤ r) (hrd : r ≤ d) (hcase : r = d ∨ r = 2) (param : PackedParam)
    (hρ : 0 < param.rhoDen) (sol : ℕ → ℕ)
    (hslack_rho : r < d →
      let lam := E.norm (Pi.single (axis₀ hd) 1)
      let rho := E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / lam
      1 < (param.rhoNumLo : ℝ) / param.rhoDen ∧
      (param.rhoNumLo : ℝ) / param.rhoDen < rho ∧
      rho < (param.rhoNumHi : ℝ) / param.rhoDen ∧
      (param.rhoNumHi : ℝ) / param.rhoDen < 2)
    (hbox : r < d → (param.prec : ℝ) *
      |(param.boxApprox : ℝ) -
        K (param.boxL • step (axis₀ hd) + param.boxL • step (axis₁ hd))| <
      1 / (32 * r + 32)) :
    ∀ᶠ n in atTop, AcceptsWithin (1 / 8) (group3Tests param d r)
      (pairReadingK K (axialWitness param d r hd hr hrd sol n)) := by
  let ν : ℕ → ℕ × ℕ → ℝ := fun n => pairReadingK K (axialWitness param d r hd hr hrd sol n)
  change ∀ᶠ n in atTop, AcceptsWithin (1 / 8) (group3Tests param d r) (ν n)
  unfold group3Tests
  split_ifs with hlt
  · have hr2 : r = 2 := hcase.elim (fun h => by omega) id
    obtain ⟨hlam_pos, _, _, _, hc0_pos⟩ := calibration_bounds hd E
    obtain ⟨_, hlo, hhi, _⟩ := hslack_rho hlt
    have hρ_pos : (0 : ℝ) < param.rhoDen := Nat.cast_pos.2 hρ
    have h01 := axis₀_ne_axis₁ hd
    have hy01 : yLabel 0 ≠ yLabel 1 := by unfold yLabel; omega
    let B : Site d := param.boxL • step (axis₀ hd) + param.boxL • step (axis₁ hd)
    have hbr : ∀ᶠ n in atTop, AcceptsWithin (1 / 32)
        [pairVar (yLabel 0) (yLabel 1) ^ param.rhoDen / aForm 0 ^ param.rhoNumLo,
         aForm 0 ^ param.rhoNumHi / pairVar (yLabel 0) (yLabel 1) ^ param.rhoDen] (ν n) := by
      refine eventually_acceptsWithin (by norm_num) fun u hu => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · refine ⟨Eventually.of_forall fun n => by
          rw [RatForm.defined_div]
          refine ⟨(defined_pairVar _ _ _).pow _, (defined_aForm _ 0).pow _, ?_⟩
          rw [RatForm.eval_pow, eval_aForm E]; exact pow_ne_zero _ (E.pos _).ne', ?_⟩
        have hgap : (param.rhoNumLo : ℝ) * E.norm (Pi.single (axis₀ hd) 1) <
            (param.rhoDen : ℝ) *
              E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) := by
          have h1 := (div_lt_div_iff₀ hρ_pos hlam_pos).1 hlo
          linarith
        exact (tendsto_pow_ratio_axial hd E h01 hgap).congr fun n => by
          dsimp only [ν]
          rw [RatForm.eval_div, RatForm.eval_pow, RatForm.eval_pow, eval_pairVar_of_ne E hy01,
            eval_aForm E, axialWitness_zero,
            axialWitness_yLabel param hd hr hrd sol n (i := 1) (by omega),
            axialWitness_yLabel param hd hr hrd sol n (i := 0) (by omega), sub_zero,
            ← E.kernel_neg (n • step (axis₁ hd) - n • step (axis₀ hd)),
            neg_sub]
      · refine ⟨Eventually.of_forall fun n => by
          rw [RatForm.defined_div]
          refine ⟨(defined_aForm _ 0).pow _, (defined_pairVar _ _ _).pow _, ?_⟩
          rw [RatForm.eval_pow, eval_pairVar_of_ne E hy01]; exact pow_ne_zero _ (E.pos _).ne', ?_⟩
        have hgap : (param.rhoDen : ℝ) * E.norm (Pi.single (axis₀ hd) 1 -
            Pi.single (axis₁ hd) 1) <
            (param.rhoNumHi : ℝ) * E.norm (Pi.single (axis₀ hd) 1) := by
          have h1 := (div_lt_div_iff₀ hlam_pos hρ_pos).1 hhi
          linarith
        exact (tendsto_pow_ratio_axial_rev hd E h01 hgap).congr fun n => by
          dsimp only [ν]
          rw [RatForm.eval_div, RatForm.eval_pow, RatForm.eval_pow, eval_pairVar_of_ne E hy01,
            eval_aForm E, axialWitness_zero,
            axialWitness_yLabel param hd hr hrd sol n (i := 1) (by omega),
            axialWitness_yLabel param hd hr hrd sol n (i := 0) (by omega), sub_zero,
            ← E.kernel_neg (n • step (axis₁ hd) - n • step (axis₀ hd)),
            neg_sub]
    have hbt := witness_accepts_boxTests hd E hr hrd hlt param sol (hbox hlt)
    have hs := tendsto_witness_sForm hd E hr hrd param sol
    have hs_pos : ∀ᶠ n in atTop, 0 < (sForm r).eval (ν n) := by
      filter_upwards [eventually_ge_atTop 1, hs.2.eventually (lt_mem_nhds hc0_pos)] with n hn hp
      exact pos_of_mul_pos_right hp (Nat.cast_pos.2 (by omega)).le
    have hex : ∀ᶠ n in atTop, AcceptsWithin (1 / 32)
        ((List.range 2).map fun i =>
          (pairVar (yLabel i) (bPosLabel r) * pairVar (yLabel i) (bNegLabel r) / aForm i ^ 2 -
            (1 - qForm r i 0) ^ (2 * param.boxL ^ 2)) ^ 2 / sForm r ^ 3) (ν n) := by
      refine eventually_acceptsWithin (by norm_num) fun u hu => ?_
      simp only [List.mem_map, List.mem_range] at hu
      obtain ⟨i, hi, rfl⟩ := hu
      have hir : i < r := by omega
      have hybp : yLabel i ≠ bPosLabel r := by unfold yLabel bPosLabel; omega
      have hybm : yLabel i ≠ bNegLabel r := by unfold yLabel bNegLabel bPosLabel; omega
      have h0zi : (0 : ℕ) ≠ zLabel r i := by unfold zLabel; omega
      have h0yp : (0 : ℕ) ≠ yLabel (basePerm r i) := by unfold yLabel; omega
      have hq_def : ∀ n, (qForm r i 0).Defined (ν n) := fun n => by
        simp only [qForm, RatForm.defined_sub, RatForm.defined_one, RatForm.defined_div,
          defined_pairVar, true_and]
        rw [eval_pairVar_of_ne E h0yp]; exact (E.pos _).ne'
      have hdef : ∀ᶠ n in atTop, ((pairVar (yLabel i) (bPosLabel r) *
            pairVar (yLabel i) (bNegLabel r) / aForm i ^ 2 -
            (1 - qForm r i 0) ^ (2 * param.boxL ^ 2)) ^ 2 / sForm r ^ 3).Defined (ν n) := by
        filter_upwards [hs_pos] with n hsp
        rw [RatForm.defined_div]
        refine ⟨(RatForm.defined_sub.2 ⟨RatForm.defined_div.2 ⟨RatForm.defined_mul.2
          ⟨defined_pairVar _ _ _, defined_pairVar _ _ _⟩, (defined_aForm _ i).pow 2, by
            rw [RatForm.eval_pow, eval_aForm E]; exact pow_ne_zero 2 (E.pos _).ne'⟩,
          (RatForm.defined_sub.2 ⟨RatForm.defined_one, hq_def n⟩).pow _⟩).pow 2,
          (hs.1 n).pow 3, by rw [RatForm.eval_pow]; exact pow_ne_zero 3 hsp.ne'⟩
      refine ⟨hdef, ?_⟩
      let iFin : Fin d := ⟨i, by omega⟩
      let jFin : Fin d := ⟨basePerm r i, (basePerm_lt hr hir).trans_le hrd⟩
      have hij : iFin ≠ jFin := fun h => (basePerm_ne hir).symm (congrArg Fin.val h)
      have hB_eq : param.boxL • step iFin + param.boxL • step jFin = B := by
        have hcases : i = 0 ∨ i = 1 := by omega
        rcases hcases with rfl | rfl
        · have hbp : basePerm r 0 = 1 := by unfold basePerm; simp [hr2]
          simp only [iFin, jFin, hbp, B]
        · have hbp : basePerm r 1 = 0 := by unfold basePerm; simp [hr2]
          simp only [iFin, jFin, hbp, B]; abel
      have hnum := tendsto_extraSq_axial E hij param.boxL
      have hden : Tendsto (fun n : ℕ => ((n : ℝ) * (sForm r).eval (ν n)) ^ 3) atTop
          (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
            ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1] ^ 3)) := hs.2.pow 3
      have hq := hnum.div hden (pow_ne_zero 3 hc0_pos.ne')
      rw [zero_div] at hq
      refine hq.congr' ?_
      filter_upwards [eventually_ge_atTop 1, hs_pos] with n hn hsp
      have hnp : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have h1 : (pairVar (yLabel i) (bPosLabel r)).eval (ν n) = K (n • step iFin - B) := by
        rw [eval_pairVar_of_ne E hybp, axialWitness_yLabel param hd hr hrd sol n hir,
          axialWitness_bPosLabel param hd hr hrd sol n hlt, ← E.kernel_neg, neg_sub]
      have h2 : (pairVar (yLabel i) (bNegLabel r)).eval (ν n) = K (n • step iFin + B) := by
        rw [eval_pairVar_of_ne E hybm, axialWitness_yLabel param hd hr hrd sol n hir,
          axialWitness_bNegLabel param hd hr hrd sol n hlt, ← E.kernel_neg, neg_sub, sub_neg_eq_add]
      have h3 : (aForm i).eval (ν n) = K (n • step iFin) := by
        rw [eval_aForm E, axialWitness_zero, axialWitness_yLabel param hd hr hrd sol n hir,
          sub_zero]
      have h4 : (1 - qForm r i 0).eval (ν n) =
          K (n • step jFin + step iFin) / K (n • step jFin) := by
        rw [eval_one_sub (hq_def n), eval_qForm E _ h0zi h0yp, axialWitness_zero,
          axialWitness_zLabel param hd hr hrd sol n hir,
          axialWitness_yLabel param hd hr hrd sol n (basePerm_lt hr hir), sub_zero, sub_zero,
          sub_sub_cancel]
      have hd_lhs : (pairVar (yLabel i) (bPosLabel r) * pairVar (yLabel i) (bNegLabel r) /
          aForm i ^ 2).Defined (ν n) :=
        RatForm.defined_div.2 ⟨RatForm.defined_mul.2 ⟨defined_pairVar _ _ _, defined_pairVar _ _ _⟩,
          (defined_aForm _ i).pow 2, by
            rw [RatForm.eval_pow, eval_aForm E]; exact pow_ne_zero 2 (E.pos _).ne'⟩
      have hd_rhs : ((1 - qForm r i 0) ^ (2 * param.boxL ^ 2)).Defined (ν n) :=
        (RatForm.defined_sub.2 ⟨RatForm.defined_one, hq_def n⟩).pow _
      dsimp only [Pi.div_apply, ν]
      rw [RatForm.eval_div, RatForm.eval_pow, RatForm.eval_sub hd_lhs hd_rhs, RatForm.eval_div,
        RatForm.eval_mul, RatForm.eval_pow, RatForm.eval_pow, RatForm.eval_pow,
        h1, h2, h3, h4, hB_eq, mul_pow]
      field_simp [hnp, hsp.ne']
    filter_upwards [hbr, hbt, hex] with n h1 h2 h3
    have happ := (h1.append h2).append h3
    exact happ.mono (by norm_num)
  · exact Eventually.of_forall fun _ => ⟨fun _ h => by simp at h, by norm_num⟩

/-- Sign tests acceptance along `axialWitness`. -/
private lemma witness_accepts_sign (hd : 2 ≤ d) (E : KernelExpansion d K) {r b : ℕ}
    (hr : 2 ≤ r) (hrd : r ≤ d) (hb : 1 ≤ b) (param : PackedParam) (sol : ℕ → ℕ)
    (hsol_pos : ∀ s, 0 < sol s)
    (hslack_sign : 2 * Real.exp (-(param.signExp : ℝ) * E.norm (Pi.single (axis₀ hd) 1)) <
      1 / (10 * Real.sqrt b)) :
    ∀ᶠ n in atTop, AcceptsWithin (1 / 8) (signTests param d r b)
      (pairReadingK K (axialWitness param d r hd hr hrd sol n)) := by
  let ν : ℕ → ℕ × ℕ → ℝ := fun n => pairReadingK K (axialWitness param d r hd hr hrd sol n)
  change ∀ᶠ n in atTop, AcceptsWithin (1 / 8) (signTests param d r b) (ν n)
  obtain ⟨hlam_pos, _, _, _, _⟩ := calibration_bounds hd E
  set ε : ℝ := 1 / (10 * Real.sqrt b)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  refine eventually_acceptsWithin_const_bound (ε := ε) (by norm_num) (fun u hu => ?_) ?_
  · simp only [signTests, List.mem_map, List.mem_range] at hu
    obtain ⟨s, hs, rfl⟩ := hu
    have hmod : s % r < r := Nat.mod_lt s (by omega)
    have hms : 1 + 2 * r ≤ markStart d r := by unfold markStart; split_ifs <;> omega
    have hdiv0 : 0 ≤ s / r := Nat.zero_le _
    have hmy : markLabel d r (s / r) ≠ yLabel (s % r) := by
      unfold markLabel yLabel; omega
    let X : Site d := ∑ j : Fin r, (sol ((s / r) * r + j.val) : ℤ) • step (j.castLE hrd)
    let jFin : Fin d := ⟨s % r, by omega⟩
    have hdef : ∀ n, (RatForm.const 2 *
        (aForm (s % r) / pairVar (markLabel d r (s / r)) (yLabel (s % r))) ^ param.signExp).Defined
        (ν n) := fun n =>
      RatForm.defined_mul.2 ⟨RatForm.defined_const 2,
        (RatForm.defined_div.2 ⟨defined_aForm _ _, defined_pairVar _ _ _, by
          rw [eval_pairVar_of_ne E hmy]; exact (E.pos _).ne'⟩).pow _⟩
    refine ⟨Eventually.of_forall hdef,
      2 * (Real.exp (-E.norm (Pi.single jFin 1) * (X jFin : ℝ))) ^ param.signExp, ?_, ?_⟩
    · have hlim := tendsto_kernel_div_shift E jFin X
      have hpow := (hlim.pow param.signExp).const_mul (2 : ℝ)
      refine hpow.congr fun n => ?_
      dsimp only [ν]
      rw [RatForm.eval_mul, RatForm.eval_const, RatForm.eval_pow, RatForm.eval_div, eval_aForm E,
        eval_pairVar_of_ne E hmy, axialWitness_zero,
        axialWitness_yLabel param hd hr hrd sol n hmod,
        axialWitness_markLabel param hd hr hrd sol n (s / r), sub_zero, Rat.cast_ofNat]
    · have hXj : (X jFin : ℝ) = sol s := by
        have h1 := axialWitness_markLabel_apply param hd hr hrd sol 0 (s / r) hmod
        rw [axialWitness_markLabel] at h1
        have hdm : s / r * r + s % r = s := by rw [mul_comm]; exact Nat.div_add_mod s r
        rw [hdm] at h1
        exact_mod_cast h1
      have hsol_ge : (1 : ℝ) ≤ sol s := by exact_mod_cast (hsol_pos s)
      rw [abs_of_pos (by positivity), ← Real.exp_natCast_mul, hXj,
        E.norm_single_eq jFin (axis₀ hd)]
      have hexp_le : Real.exp ((param.signExp : ℝ) *
            (-E.norm (Pi.single (axis₀ hd) 1) * (sol s : ℝ))) ≤
          Real.exp (-(param.signExp : ℝ) * E.norm (Pi.single (axis₀ hd) 1)) := by
        refine Real.exp_le_exp.2 ?_
        have h1 : E.norm (Pi.single (axis₀ hd) 1) ≤
            E.norm (Pi.single (axis₀ hd) 1) * (sol s : ℝ) :=
          le_mul_of_one_le_right hlam_pos.le hsol_ge
        have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) param.signExp)
        linarith
      exact (mul_le_mul_of_nonneg_left hexp_le (by norm_num)).trans_lt hslack_sign
  · simp only [signTests, List.length_map, List.length_range]
    rw [show ε ^ 2 = 1 / (100 * (b : ℝ)) by
      dsimp only [ε]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hb_pos.le]; ring]
    field_simp [hb_pos.ne']
    norm_num

/-- Scale and arithmetic tests vanish along `axialWitness`. -/
private lemma witness_accepts_scale_arith (hd : 2 ≤ d) (E : KernelExpansion d K) {r b g : ℕ}
    (hr : 2 ≤ r) (hrd : r ≤ d) (param : PackedParam) {P : PolyList ℕ}
    (hP : P.UsesOnly {i | i < b}) (hgP : P.degree ≤ g) (sol : ℕ → ℕ)
    (hroot : P.eval (fun i => (sol i : ℝ)) = 0) :
    ∀ᶠ n in atTop, AcceptsWithin (1 / 8) [scaleTest param d r b P, arithTest d r b g P]
      (pairReadingK K (axialWitness param d r hd hr hrd sol n)) := by
  let ν : ℕ → ℕ × ℕ → ℝ := fun n => pairReadingK K (axialWitness param d r hd hr hrd sol n)
  change ∀ᶠ n in atTop, AcceptsWithin (1 / 8) [scaleTest param d r b P, arithTest d r b g P] (ν n)
  have hs := tendsto_witness_sForm hd E hr hrd param sol
  have hs0 : Tendsto (fun n => (sForm r).eval (ν n)) atTop (𝓝 0) := by
    have h1 := hs.2.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simp only [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [Function.comp_apply, ν]
    field_simp [Nat.cast_ne_zero.2 (by omega : n ≠ 0)]
  refine eventually_acceptsWithin (by norm_num) fun u hu => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · -- `scaleTest`
    set prodVal : ℝ := ((List.range (numMarks r b)).map fun k =>
      K (∑ j : Fin r, (sol (k * r + j.val) : ℤ) • step (j.castLE hrd))).prod
    have hprod_pos : 0 < prodVal :=
      List.prod_pos fun x hx => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx; exact E.pos _
    have hmp_def : ∀ n, (markProdA d r b).Defined (ν n) := fun n => by
      unfold markProdA
      exact RatForm.defined_list_prod.2 fun t ht => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.1 ht; exact defined_pairVar _ _ _
    have hmp_eval : ∀ n, (markProdA d r b).eval (ν n) = prodVal := fun n => by
      unfold markProdA
      rw [RatForm.eval_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun k _ => ?_
      have h0m : (0 : ℕ) ≠ markLabel d r k := by unfold markLabel markStart; omega
      dsimp only [Function.comp_apply, ν]
      rw [eval_pairVar_of_ne E h0m, axialWitness_zero, axialWitness_markLabel, sub_zero]
    refine ⟨Eventually.of_forall fun n => by
      simp only [scaleTest, RatForm.defined_div, RatForm.defined_mul, RatForm.defined_const,
        true_and, hmp_eval n]
      exact ⟨hs.1 n, hmp_def n, hprod_pos.ne'⟩, ?_⟩
    have hlim := (hs0.const_mul (((param.prec * (1 + P.coeffSum) ^ 16 : ℕ) : ℝ))).div_const prodVal
    simp only [mul_zero, zero_div] at hlim
    exact hlim.congr fun n => by
      simp only [scaleTest, RatForm.eval_div, RatForm.eval_mul, RatForm.eval_const,
        Rat.cast_natCast, hmp_eval n]
  · -- `arithTest`
    have hslot : ∀ s < b, (∀ᶠ n in atTop, (slotVal d r s).Defined (ν n)) ∧
        Tendsto (fun n => (slotVal d r s).eval (ν n)) atTop (𝓝 (sol s : ℝ)) := fun s hs' => by
      have hmod : s % r < r := Nat.mod_lt s (by omega)
      have hms : 1 + 2 * r ≤ markStart d r := by unfold markStart; split_ifs <;> omega
      have hdiv0 : 0 ≤ s / r := Nat.zero_le _
      have hm_z : markLabel d r (s / r) ≠ zLabel r (s % r) := by
        unfold markLabel zLabel; omega
      have hm_y : markLabel d r (s / r) ≠ yLabel (basePerm r (s % r)) := by
        unfold markLabel yLabel; have := basePerm_lt hr hmod; omega
      let X : Site d := ∑ j : Fin r, (sol ((s / r) * r + j.val) : ℤ) • step (j.castLE hrd)
      have hz := tendsto_witness_zForm hd E hr hrd param sol hmod X
        (fun n => axialWitness_markLabel param hd hr hrd sol n (s / r)) hm_z hm_y
      have hXs : (X ⟨s % r, by omega⟩ : ℝ) = sol s := by
        have h1 := axialWitness_markLabel_apply param hd hr hrd sol 0 (s / r) hmod
        rw [axialWitness_markLabel] at h1
        have hdm : s / r * r + s % r = s := by rw [mul_comm]; exact Nat.div_add_mod s r
        rw [hdm] at h1; exact_mod_cast h1
      rw [hXs] at hz
      exact hz
    have hdef_all : ∀ᶠ n in atTop, ∀ s < b, (slotVal d r s).Defined (ν n) := by
      have h1 := ((List.range b).finite_toSet.eventually_all (l := atTop)
        (p := fun s n => (slotVal d r s).Defined (ν n))).2 fun s hs' =>
        (hslot s (List.mem_range.1 hs')).1
      filter_upwards [h1] with n hn s hs'
      exact hn s (List.mem_range.2 hs')
    refine ⟨hdef_all.mono fun n hn => by
      simp only [arithTest, RatForm.defined_mul, RatForm.defined_const, true_and]
      exact PolyList.defined_comp.2 hn, ?_⟩
    have hpoly : Tendsto (fun n => P.eval fun s => (slotVal d r s).eval (ν n)) atTop
        (𝓝 (P.eval fun s => (sol s : ℝ))) := by
      unfold PolyList.eval
      refine tendsto_list_sum P fun t ht => ?_
      rcases t with ⟨c, L⟩
      have hprod : Tendsto (fun n => (L.map fun s => (slotVal d r s).eval (ν n)).prod) atTop
          (𝓝 ((L.map fun s => (sol s : ℝ)).prod)) := by
        have hmem_t : ∀ s ∈ L, s < b := hP ⟨c, L⟩ ht
        clear ht hP hgP
        induction L with
        | nil => simp
        | cons s l ih =>
          rw [List.forall_mem_cons] at hmem_t
          simpa only [List.map_cons, List.prod_cons] using
            (hslot s hmem_t.1).2.mul (ih hmem_t.2)
      exact hprod.const_mul (c : ℝ)
    rw [hroot] at hpoly
    have h2 := hpoly.const_mul (2 : ℝ)
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hdef_all] with n hn
    simp only [arithTest, RatForm.eval_mul, RatForm.eval_const, Rat.cast_ofNat,
      PolyList.eval_comp hP hgP hn]

/-- Sufficient slack in the finite rational certificate makes every positive integral
solution into an accepted axial placement at a sufficiently large distance. -/
theorem exists_accepts_packedTests_witness (hd : 2 ≤ d) (E : KernelExpansion d K)
    {r b g : ℕ} (hr : 2 ≤ r) (hrd : r ≤ d) (hcase : r = d ∨ r = 2) (hb : 1 ≤ b)
    (param : PackedParam) (hC : 0 < param.crossScale)
    (hρ : 0 < param.rhoDen)
    (hslack_sign : 2 * Real.exp (-(param.signExp : ℝ) * E.norm (Pi.single (axis₀ hd) 1)) <
      1 / (10 * Real.sqrt b))
    (hslack_rho : r < d →
      let lam := E.norm (Pi.single (axis₀ hd) 1)
      let rho := E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / lam
      1 < (param.rhoNumLo : ℝ) / param.rhoDen ∧
      (param.rhoNumLo : ℝ) / param.rhoDen < rho ∧
      rho < (param.rhoNumHi : ℝ) / param.rhoDen ∧
      (param.rhoNumHi : ℝ) / param.rhoDen < 2)
    (hslack_approx :
      let e0 : Fin d → ℝ := Pi.single (axis₀ hd) 1
      let e1 : Fin d → ℝ := Pi.single (axis₁ hd) 1
      let lam := E.norm e0
      let rho := E.norm (e0 - e1) / lam
      let kap := iteratedFDeriv ℝ 2 E.norm e1 ![e0, e0]
      let c0 := iteratedFDeriv ℝ 2 E.norm (e0 - e1) ![e0, e1]
      (param.prec : ℝ) * |(param.unitApprox : ℝ) - K (step (axis₀ hd))| < 1 / (32 * r + 32) ∧
      (param.prec : ℝ) * |(param.ratioApprox : ℝ) - kap / (2 * c0)| < 1 / (32 * r + 32) ∧
      (param.prec : ℝ) * |(param.diagWApprox : ℝ) - Real.exp (rho * lam / 2)| <
        1 / (32 * r + 32) ∧
      (r < d → (param.prec : ℝ) *
        |(param.boxApprox : ℝ) -
          K (param.boxL • step (axis₀ hd) + param.boxL • step (axis₁ hd))| <
        1 / (32 * r + 32)) ∧
      (∀ i j : Fin r, j.val ≠ i.val → j.val ≠ basePerm r i.val →
        |iteratedFDeriv ℝ 2 E.norm
            (Pi.single ⟨basePerm r i.val, (basePerm_lt hr i.isLt).trans_le hrd⟩ 1 -
              Pi.single (j.castLE hrd) 1)
            ![Pi.single (i.castLE hrd) 1, Pi.single (i.castLE hrd) 1]| /
          (2 * (param.crossScale : ℝ) * c0) < 1 / (32 * r * r + 32)))
    {P : PolyList ℕ} (hP : P.UsesOnly {i | i < b}) (hgP : P.degree ≤ g) (hsol : P.HasPosRoot) :
    ∃ x : ℕ → Site d, Accepts (packedTests param d r b g P) (pairReadingK K x) := by
  obtain ⟨sol, hsol_pos, hroot⟩ := (PolyList.hasPosRoot_iff ℝ).1 hsol
  obtain ⟨hunit, hratio, hdiag, hbox, hoff⟩ := hslack_approx
  have hlam_pos := E.norm_single_pos (axis₀ hd)
  have hdiag' : (param.prec : ℝ) * |(param.diagWApprox : ℝ) -
      Real.exp (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2)| <
      1 / (32 * r + 32) := by
    rwa [div_mul_cancel₀ _ hlam_pos.ne'] at hdiag
  have h1 := witness_accepts_group1 hd E hr hrd param sol hunit hratio
  have h2 := witness_accepts_group2 hd E hr hrd param hC sol hdiag' hoff
  have h3 := witness_accepts_group3 hd E hr hrd hcase param hρ sol hslack_rho hbox
  have h4 := witness_accepts_sign hd E hr hrd hb param sol hsol_pos hslack_sign
  have h5 := witness_accepts_scale_arith hd E hr hrd param hP hgP sol hroot
  have hall : ∀ᶠ n in atTop, Accepts (packedTests param d r b g P)
      (pairReadingK K (axialWitness param d r hd hr hrd sol n)) := by
    filter_upwards [h1, h2, h3, h4, h5] with n a1 a2 a3 a4 a5
    unfold packedTests staticTests
    exact ((((a1.append a2).append a3).append a4).append a5).accepts (by norm_num)
  obtain ⟨n, hn⟩ := hall.exists
  exact ⟨axialWitness param d r hd hr hrd sol n, hn⟩

end Percolation.Lattice.Packed
