/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Freeze.Word
public import Percolation.Influence.BondExponent.OpenRank.RateDeriv

/-!
# The child of a bond freeze

The placement API is the word search applied to the list of marked atoms. The child is a pair
of a partition and a rate vector, equivalently the result of a clock exposure. The outgoing
volume uses rank up to the long-step cutoff and the squared derivative above it.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory

namespace Percolation.Influence.BondExponent

/-- Last short age for a parent of expected open rank `Z`. -/
noncomputable def bondLongCutoff (Z : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log Z - 6

/-- Formula for the last short age. -/
theorem bondLongCutoff_def (Z : ℝ) : bondLongCutoff Z = (1 / 2 : ℝ) * Real.log Z - 6 := rfl

variable {V E : Type*} [Fintype V] (G : Network V E) (eqv : Setoid V) (a b : V)
  {m : ℕ} (π : Fin m → E) (mark : Fin m → ℝ)

/-- Residual length on an indexed placement. -/
noncomputable def bondFreezeTime (L : ℝ) (π : Fin m → E) (mark : Fin m → ℝ) : E → ℝ :=
  wbFreezeTime G eqv a b L (List.ofFn fun k => (π k, mark k))

/-- The placement uses the ordinary word search. -/
theorem bondFreezeTime_apply (L : ℝ) (e : E) : bondFreezeTime G eqv a b L π mark e =
    wbFreezeTime G eqv a b L (List.ofFn fun k => (π k, mark k)) e := rfl

/-- Nonnegative residual length. -/
theorem bondFreezeTime_nonneg (L : ℝ) (π : Fin m → E) (mark : Fin m → ℝ) (e : E) :
    0 ≤ bondFreezeTime G eqv a b L π mark e := wbFreezeTime_nonneg G eqv a b L _ e

/-- The residual length is bounded by the initial cut. -/
theorem bondFreezeTime_le_exp_neg (L : ℝ) (π : Fin m → E) (mark : Fin m → ℝ) (e : E) :
    bondFreezeTime G eqv a b L π mark e ≤ Real.exp (-L) := wbFreezeTime_le_exp_neg G eqv a b L _ e

/-- Fraction `U_e(L)` retained relative to the initial cut. -/
noncomputable def bondFreezeFrac (L : ℝ) (π : Fin m → E) (mark : Fin m → ℝ) (e : E) : ℝ :=
  bondFreezeTime G eqv a b L π mark e * Real.exp L

/-- Formula for the retained fraction. -/
theorem bondFreezeFrac_apply (L : ℝ) (e : E) : bondFreezeFrac G eqv a b L π mark e =
    bondFreezeTime G eqv a b L π mark e * Real.exp L := rfl

/-- The fraction retained belongs to the unit interval. -/
theorem bondFreezeFrac_mem (L : ℝ) (e : E) : bondFreezeFrac G eqv a b L π mark e ∈ Set.Icc 0 1 := by
  have hp := Real.exp_pos L
  refine ⟨mul_nonneg (bondFreezeTime_nonneg G eqv a b L π mark e) hp.le, ?_⟩
  exact (mul_le_mul_of_nonneg_right (bondFreezeTime_le_exp_neg G eqv a b L π mark e) hp.le).trans_eq
    (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])

/-- Integrated retained fraction `S_e(L)` from the minimum age. -/
noncomputable def bondFreezeCumul (e : E) (L : ℝ) : ℝ :=
  ∫ l in Set.Ioo bL0 L, bondFreezeFrac G eqv a b l π mark e

/-- Integral formula for the cumulative fraction. -/
theorem bondFreezeCumul_apply (e : E) (L : ℝ) : bondFreezeCumul G eqv a b π mark e L =
    ∫ l in Set.Ioo bL0 L, bondFreezeFrac G eqv a b l π mark e := rfl

/-- Exposure of all atoms with `mark ≥ T_e(L)`, retaining the remaining mark length. -/
noncomputable def bondExposure (L : ℝ) (π : Fin m → E) (mark : Fin m → ℝ) : Clock.Exposure E :=
  ⟨wbExposed G eqv a b L (List.ofFn fun k => (π k, mark k)),
    bondFreezeTime G eqv a b L π mark⟩

/-- Actual exposure uses `mark ≥ T_e(L)`, not the strict ordinary search test. -/
@[simp] theorem bondExposure_opened_iff (L : ℝ) (e : E) :
    (bondExposure G eqv a b L π mark).opened e = true ↔
      ∃ k, π k = e ∧ mark k ≥ bondFreezeTime G eqv a b L π mark e := by
  simp only [bondExposure, wbExposed_eq_true, List.mem_ofFn, exists_exists_eq_and, bondFreezeTime]

/-- The retained factor is the residual mark length. -/
@[simp] theorem bondExposure_keep (L : ℝ) :
    (bondExposure G eqv a b L π mark).keep = bondFreezeTime G eqv a b L π mark := rfl

/-- Every supported placement at nonnegative age defines a valid exposure. -/
theorem bondExposure_valid {r : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hπ : ∀ k, r (π k) ≠ 0) :
    (bondExposure G eqv a b L π mark).Valid ⟨eqv, r⟩ := by
  refine ⟨fun e => ⟨bondFreezeTime_nonneg G eqv a b L π mark e, ?_⟩, fun e he => ?_⟩
  · exact (bondFreezeTime_le_exp_neg G eqv a b L π mark e).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL))
  · refine Bool.eq_false_of_not_eq_true fun h => ?_
    obtain ⟨k, rfl, _⟩ := (bondExposure_opened_iff G eqv a b π mark L e).mp h
    exact hπ k he

variable (r : E → ℝ)

/-- Contract exposed atoms (`mark ≥ T_e(L)`) and multiply each rate by `T_e(L)`. -/
noncomputable def bondNextState (G : Network V E) (eqv : Setoid V) (r : E → ℝ) (a b : V)
    (L : ℝ) (π : Fin m → E) (mark : Fin m → ℝ) : Setoid V × (E → ℝ) :=
  (eqv ⊔ G.conn (bondExposure G eqv a b L π mark).opened,
    fun e => bondFreezeTime G eqv a b L π mark e * r e)

open Classical in
/-- The partition contracts exactly those edges with an atom of `mark ≥ T_e(L)`.
The rate vector retains the fraction `T_e(L)` of each original rate. -/
theorem bondNextState_def (L : ℝ) : bondNextState G eqv r a b L π mark =
    (eqv ⊔ G.conn (fun e => decide (∃ k, π k = e ∧ mark k ≥ bondFreezeTime G eqv a b L π mark e)),
      fun e => bondFreezeTime G eqv a b L π mark e * r e) := by
  have h : (bondExposure G eqv a b L π mark).opened =
      fun e => decide (∃ k, π k = e ∧ mark k ≥ bondFreezeTime G eqv a b L π mark e) := by
    funext e
    rw [Bool.eq_iff_iff, decide_eq_true_iff, bondExposure_opened_iff]
  rw [bondNextState, h]

/-- Translation of the pair-valued child into the common clock state. -/
theorem bondNextState_eq_child (L : ℝ) :
    (⟨(bondNextState G eqv r a b L π mark).1, (bondNextState G eqv r a b L π mark).2⟩ :
      Clock.ClockState V E) = (bondExposure G eqv a b L π mark).child G ⟨eqv, r⟩ := rfl

/-- The child's rate at one edge. -/
@[simp] theorem bondNextState_rate (L : ℝ) (e : E) :
    (bondNextState G eqv r a b L π mark).2 e = bondFreezeTime G eqv a b L π mark e * r e := rfl

variable [Fintype E] [DecidableEq E]

/-- Intensity derivative of the terminal connection in the child. -/
noncomputable def bondChildDeriv (G : Network V E) (eqv : Setoid V) (r : E → ℝ) (a b : V)
    (L : ℝ) (π : Fin m → E) (mark : Fin m → ℝ) : ℝ :=
  let st := bondNextState G eqv r a b L π mark
  rateDeriv st.2 ({ω | (st.1 ⊔ G.conn ω) a b}.indicator 1)

/-- Compute the child derivative on its residual Bernoulli cube. -/
theorem bondChildDeriv_def (L : ℝ) : bondChildDeriv G eqv r a b L π mark =
    let st := bondNextState G eqv r a b L π mark
    rateDeriv st.2 ({ω | (st.1 ⊔ G.conn ω) a b}.indicator 1) := rfl

/-- Outgoing volume: expected child rank for short ages, squared derivative for long ones. -/
noncomputable def bondOutVol (G : Network V E) (eqv : Setoid V) (r : E → ℝ) (a b : V)
    (L : ℝ) (π : Fin m → E) (mark : Fin m → ℝ) : ℝ :=
  let st := bondNextState G eqv r a b L π mark
  if L ≤ bondLongCutoff (expOpenRank G eqv r) then expOpenRank G st.1 st.2
  else bondChildDeriv G eqv r a b L π mark ^ 2

/-- The cutoff itself belongs to the short branch. -/
theorem bondOutVol_def (L : ℝ) : bondOutVol G eqv r a b L π mark =
    if L ≤ bondLongCutoff (expOpenRank G eqv r) then
      expOpenRank G (bondNextState G eqv r a b L π mark).1 (bondNextState G eqv r a b L π mark).2
    else bondChildDeriv G eqv r a b L π mark ^ 2 := rfl

variable {r}

/-- Nonnegative rates give nonnegative outgoing volume on either branch. -/
theorem bondOutVol_nonneg (hr : ∀ e, 0 ≤ r e) (L : ℝ) : 0 ≤ bondOutVol G eqv r a b L π mark := by
  rw [bondOutVol_def]
  split
  · exact expOpenRank_nonneg G _ fun e =>
      mul_nonneg (bondFreezeTime_nonneg G eqv a b L π mark e) (hr e)
  · exact sq_nonneg _

/-- The child derivative is nonnegative by its terminal crossing representation. -/
theorem bondChildDeriv_nonneg (hr : ∀ e, 0 ≤ r e) (L : ℝ) :
    0 ≤ bondChildDeriv G eqv r a b L π mark := by
  have hr' (e : E) : 0 ≤ (bondNextState G eqv r a b L π mark).2 e :=
    mul_nonneg (bondFreezeTime_nonneg G eqv a b L π mark e) (hr e)
  dsimp only [bondChildDeriv]
  rw [← bernExp_termCrossRate_eq_rateDeriv G (bondNextState G eqv r a b L π mark).1
    (bondNextState G eqv r a b L π mark).2 a b]
  refine bernExp_nonneg (isBias_rateBias hr') fun ω => ?_
  rw [termCrossRate_def]
  split
  · exact le_rfl
  · exact G.crossingRate_nonneg hr' _ _

/-- The child derivative is at most the total parent rate at nonnegative ages. -/
theorem bondChildDeriv_le_sum (hr : ∀ e, 0 ≤ r e) {L : ℝ} (hL : 0 ≤ L) :
    bondChildDeriv G eqv r a b L π mark ≤ ∑ e, r e := by
  have hr' (e : E) : 0 ≤ (bondNextState G eqv r a b L π mark).2 e :=
    mul_nonneg (bondFreezeTime_nonneg G eqv a b L π mark e) (hr e)
  dsimp only [bondChildDeriv]
  rw [← bernExp_termCrossRate_eq_rateDeriv G (bondNextState G eqv r a b L π mark).1
    (bondNextState G eqv r a b L π mark).2 a b]
  refine (bernExp_mono (isBias_rateBias hr') (g := fun _ => ∑ e, r e) ?_).trans_eq
    (bernExp_const _ _)
  intro ω
  rw [termCrossRate_def]
  split
  · exact sum_nonneg fun e _ => hr e
  · classical
    rw [Network.crossingRate_def]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e _ _ => hr' e)).trans ?_
    refine sum_le_sum fun e _ => mul_le_of_le_one_left (hr e) ?_
    exact (bondFreezeTime_le_exp_neg G eqv a b L π mark e).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL))

end Percolation.Influence.BondExponent
