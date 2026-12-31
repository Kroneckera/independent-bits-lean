/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Freeze.Measurable
public import Percolation.Influence.BondExponent.RankBill.BlockTerms

/-!
# Integrability of the ordinary bond step

At each placement the scaled child derivative is controlled by the crossing rate after
independent completion. This gives a uniform bound on the bill without any estimate on
the *mean* squared crossing rate. The short interval includes its right endpoint.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory

namespace Percolation.Influence.BondExponent

/-- The reference density is nonnegative on the whole line. -/
theorem bDens_nonneg (L : ℝ) : 0 ≤ bDens L :=
  mul_nonneg (by unfold bAlpha; norm_num) (Real.exp_pos _).le

/-- At a continuing node the long-step cutoff is beyond the minimum age. -/
theorem bL0_le_bondLongCutoff {Z : ℝ} (hZ : bZStar ≤ Z) : bL0 ≤ bondLongCutoff Z := by
  have hlog := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hZ)).mpr hZ
  rw [bondLongCutoff_def, bL0]
  linarith only [hlog]

/-- Exponentiating twice the positive part of the logarithm costs at most one plus
    the square. The zero case uses the total real logarithm. -/
theorem exp_two_mul_max_log_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (2 * max (Real.log x) 0) ≤ 1 + x ^ 2 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  rcases le_total (Real.log x) 0 with h | h
  · rw [max_eq_right h, mul_zero, Real.exp_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [max_eq_left h, two_mul, Real.exp_add, Real.exp_log hx, ← sq]
  exact le_add_of_nonneg_left zero_le_one

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Network V E) (eqv : Setoid V) (a b : V) {r : E → ℝ} {m : ℕ}

omit [DecidableEq E] in
private theorem scaled_crossing_le (hr : ∀ e, 0 ≤ r e) (L : ℝ) (π : Fin m → E)
    (u : Fin m → ℝ) (ω : E → Bool) :
    Real.exp L * termCrossRate G (bondNextState G eqv r a b L π u).1
      (bondNextState G eqv r a b L π u).2 ω a b ≤
    termCrossRate G eqv r ((bondExposure G eqv a b L π u).opened ⊔ ω) a b := by
  classical
  dsimp only [bondNextState]
  rw [termCrossRate_def, termCrossRate_def, Network.conn_sup, ← sup_assoc]
  split_ifs
  · rw [mul_zero]
  rw [Network.crossingRate_def, Network.crossingRate_def, mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← mul_assoc, mul_comm (Real.exp L)]
  exact mul_le_of_le_one_left (hr e) (bondFreezeFrac_mem G eqv a b π u L e).2

/-- Conditional Jensen bound, before integrating out the placement. The terminal crossing
rate on the right uses the original rates and the completed configuration. -/
theorem bondChildDeriv_scaled_sq_le (hr : ∀ e, 0 ≤ r e) (L : ℝ) (π : Fin m → E)
    (u : Fin m → ℝ) :
    Real.exp (2 * L) * bondChildDeriv G eqv r a b L π u ^ 2 ≤
      bernExp (rateBias (bondNextState G eqv r a b L π u).2) (fun ω =>
        termCrossRate G eqv r ((bondExposure G eqv a b L π u).opened ⊔ ω) a b ^ 2) := by
  let st := bondNextState G eqv r a b L π u
  have hp := isBias_rateBias (r := st.2) fun e =>
    mul_nonneg (bondFreezeTime_nonneg G eqv a b L π u e) (hr e)
  let f := fun ω => termCrossRate G eqv r ((bondExposure G eqv a b L π u).opened ⊔ ω) a b
  have h : Real.exp L * bondChildDeriv G eqv r a b L π u ≤ bernExp (rateBias st.2) f := by
    dsimp only [bondChildDeriv]
    rw [← bernExp_termCrossRate_eq_rateDeriv G st.1 st.2 a b, ← bernExp_const_mul]
    exact bernExp_mono hp (scaled_crossing_le G eqv a b hr L π u)
  rw [two_mul, Real.exp_add, ← sq, ← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
    (bondChildDeriv_nonneg G eqv a b π u hr L)) h 2).trans ?_
  simpa only [mul_one, one_pow, bernExp_const] using bernExp_mul_sq_le hp f (fun _ => 1)

private theorem scaled_sq_le_sum (hr : ∀ e, 0 ≤ r e) (L : ℝ) (π : Fin m → E)
    (u : Fin m → ℝ) :
    Real.exp (2 * L) * bondChildDeriv G eqv r a b L π u ^ 2 ≤
      ∑ ω, termCrossRate G eqv r ω a b ^ 2 := by
  have hp := isBias_rateBias (r := (bondNextState G eqv r a b L π u).2) fun e =>
    mul_nonneg (bondFreezeTime_nonneg G eqv a b L π u e) (hr e)
  refine (bondChildDeriv_scaled_sq_le G eqv a b hr L π u).trans ?_
  refine le_trans ?_ (bernExp_const (rateBias (bondNextState G eqv r a b L π u).2) _).le
  exact bernExp_mono hp fun _ => single_le_sum (f := fun ω => termCrossRate G eqv r ω a b ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ _)

omit [Fintype V] [DecidableEq E] in
private theorem integrableOn_density_mean (hr : ∀ e, 0 ≤ r e)
    {F : ℝ → ∀ m : ℕ, (Fin m → E) → (Fin m → ℝ) → ℝ} {B : ℝ}
    (hm : ∀ m (π : Fin m → E), Measurable fun p : ℝ × (Fin m → ℝ) => F p.1 m π p.2)
    (hb : ∀ L m π u, F L m π u ∈ Set.Icc 0 B) (c : ℝ) :
    IntegrableOn (fun L => bDens L * markedPoissonExp r (fun m π _ u => F L m π u))
      (Set.Ioi c) := by
  have hB : 0 ≤ B := (hb 0 0 Fin.elim0 Fin.elim0).1.trans (hb 0 0 Fin.elim0 Fin.elim0).2
  have hbound (L : ℝ) (m : ℕ) (π : Fin m → E) (u : Fin m → ℝ) : |F L m π u| ≤ B :=
    (abs_of_nonneg (hb L m π u).1).trans_le (hb L m π u).2
  simp_rw [← markedPoissonExp_swap_su r (F _)]
  have hmeas := measurable_markedPoissonExp_param hr (F := F) hm fun L => ⟨B, hbound L⟩
  have hd : Measurable bDens := by unfold bDens; fun_prop
  refine ((integrableOn_bDens_Ioi c).mul_const B).mono_nonneg
    (hd.mul hmeas).aestronglyMeasurable (Filter.Eventually.of_forall fun L =>
      mul_nonneg (bDens_nonneg L) (markedPoissonExp_nonneg hr fun m π u _ => (hb L m π u).1)) ?_
  refine Filter.Eventually.of_forall fun L => mul_le_mul_of_nonneg_left ?_ (bDens_nonneg L)
  refine le_trans ?_ (markedPoissonExp_const r B).le
  exact markedPoissonExp_mono_s hr (f := F L) (g := fun _ _ _ => B) (hbound L)
    (fun _ _ _ => (abs_of_nonneg hB).le)
    (fun m π => (hm m π).comp (measurable_const.prodMk measurable_id))
    (fun _ _ => measurable_const) (fun m π u => (hb L m π u).2)

/-- Integrability of the normalized outgoing volume on any right ray, including at zero
parent rank, where division by zero gives zero. -/
theorem integrableOn_bond_ordinary_bill (hr : ∀ e, 0 ≤ r e) (c : ℝ) :
    IntegrableOn (fun L => bDens L * markedPoissonExp r (fun _ π _ u =>
      Real.exp (2 * L) * bondOutVol G eqv r a b L π u / expOpenRank G eqv r)) (Set.Ioi c) := by
  let C := bondLongCutoff (expOpenRank G eqv r)
  let B := max (Real.exp (2 * C) * Fintype.card V) (∑ ω, termCrossRate G eqv r ω a b ^ 2)
  have hZ := expOpenRank_nonneg G eqv hr
  refine integrableOn_density_mean hr (B := B / expOpenRank G eqv r)
    (F := fun L _ π u => Real.exp (2 * L) * bondOutVol G eqv r a b L π u / expOpenRank G eqv r)
    (fun _ π => ((measurable_const.mul measurable_fst).exp.mul
      (measurable_bondOutVol G eqv a b π)).div_const _) ?_ c
  intro L m π u
  refine ⟨div_nonneg (mul_nonneg (Real.exp_pos _).le
    (bondOutVol_nonneg G eqv a b π u hr L)) hZ, div_le_div_of_nonneg_right ?_ hZ⟩
  rw [bondOutVol_def]
  split_ifs with hL
  · refine le_max_of_le_left (mul_le_mul_of_nonneg ?_ ?_ (Real.exp_pos _).le ?_)
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL zero_le_two)
    · rw [expOpenRank_def]
      have hp := isBias_rateBias (r := (bondNextState G eqv r a b L π u).2) fun e =>
        mul_nonneg (bondFreezeTime_nonneg G eqv a b L π u e) (hr e)
      exact (bernExp_mono hp (g := fun _ => (Fintype.card V : ℝ)) fun ω =>
        Nat.cast_le.mpr (openRank_le_card G _ ω)).trans_eq (bernExp_const _ _)
    · exact Nat.cast_nonneg _
  · exact le_max_of_le_right (scaled_sq_le_sum G eqv a b hr L π u)

/-- Integrability of the exponential moment of the long-step log loss. -/
theorem integrableOn_bond_long_moment (hr : ∀ e, 0 ≤ r e) (c : ℝ) :
    IntegrableOn (fun L => bDens L * markedPoissonExp r (fun _ π _ u =>
      Real.exp (if bondLongCutoff (expOpenRank G eqv r) < L then
        2 * max (Real.log (bondChildDeriv G eqv r a b L π u)) 0 else 0))) (Set.Ioi c) := by
  let C := bondLongCutoff (expOpenRank G eqv r)
  let B := ∑ ω, termCrossRate G eqv r ω a b ^ 2
  refine integrableOn_density_mean hr (B := 1 + B / Real.exp (2 * C))
    (F := fun L _ π u => Real.exp (if C < L then
      2 * max (Real.log (bondChildDeriv G eqv r a b L π u)) 0 else 0)) ?_ ?_ c
  · intro m π
    exact (Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (measurable_const.mul ((measurable_bondChildDeriv G eqv a b π).log.max measurable_const))
      measurable_const).exp
  intro L m π u
  refine ⟨(Real.exp_pos _).le, ?_⟩
  split_ifs with hL
  · refine (exp_two_mul_max_log_le (bondChildDeriv_nonneg G eqv a b π u hr L)).trans
      (add_le_add_right ?_ _)
    rw [le_div_iff₀' (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL.le zero_le_two)) (sq_nonneg _)).trans
        (scaled_sq_le_sum G eqv a b hr L π u)
  rw [Real.exp_zero]
  exact le_add_of_nonneg_right (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)

/-- Split the ordinary bill into the short and long integrals. No crossing estimate is
needed for additivity. -/
theorem bond_ordinary_bill_split (hr : ∀ e, 0 ≤ r e) (hZ : bZStar ≤ expOpenRank G eqv r) :
    (∫ L in Set.Ioi bL0, bDens L * markedPoissonExp r (fun _ π _ u =>
      Real.exp (2 * L) * bondOutVol G eqv r a b L π u / expOpenRank G eqv r)) =
    (∫ L in Set.Ioc bL0 (bondLongCutoff (expOpenRank G eqv r)), bDens L *
      markedPoissonExp r (fun _ π _ u =>
        Real.exp (2 * L) * bondOutVol G eqv r a b L π u / expOpenRank G eqv r)) +
    (∫ L in Set.Ioi (bondLongCutoff (expOpenRank G eqv r)), bDens L *
      markedPoissonExp r (fun _ π _ u =>
        Real.exp (2 * L) * bondOutVol G eqv r a b L π u / expOpenRank G eqv r)) := by
  have hi := integrableOn_bond_ordinary_bill G eqv a b hr
  rw [← Set.Ioc_union_Ioi_eq_Ioi (bL0_le_bondLongCutoff hZ)]
  exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    ((hi bL0).mono_set Set.Ioc_subset_Ioi_self) (hi _)

end Percolation.Influence.BondExponent
