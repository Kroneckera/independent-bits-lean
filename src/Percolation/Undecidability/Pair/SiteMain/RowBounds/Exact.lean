/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.Compiler.Rows
public import Percolation.Undecidability.Pair.SiteMain.Scalars.Formulas

/-!
# Exact evaluation of monitor rows and the single-port output estimate

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws
open PosetLaws.PolyList (UsesOnly)
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Exact evaluations on `exactScalarEnv` -/

/-- For any two terminals `i, j < n` other than `scalarRoot`, `connPoly i j` evaluates on
`exactScalarEnv g H (pairConn μ)` to the exact connection probability `connProb μ ⟨i, _⟩ ⟨j, _⟩`. -/
theorem eval_connPoly_exactScalarEnv {n g : ℕ} {H : ℤ} {μ : Setoid (Fin n) → ℝ}
    (hsum : ∑ π, μ π = 1) {i j : ℕ} (hi : i < n) (hj : j < n)
    (hi' : i ≠ scalarRoot) (hj' : j ≠ scalarRoot) :
    (connPoly i j).eval (exactScalarEnv g H (pairConn μ)) = connProb μ ⟨i, hi⟩ ⟨j, hj⟩ := by
  have heq : (connPoly i j).eval (exactScalarEnv g H (pairConn μ)) =
      (connPoly i j).eval (pairConn μ) := by
    refine UsesOnly.eval_congr
      (S := {e | exactScalarEnv g H (pairConn μ) e = pairConn μ e}) ?_ fun _ ha => ha
    intro t ht e he
    refine exactScalarEnv_of_ne_gate g H (pairConn μ) e fun k hEq => ?_
    unfold connPoly at ht
    split_ifs at ht with hEq'
    · simp only [PolyList.const, List.mem_singleton] at ht; subst ht; simp at he
    · simp only [PolyList.var, List.mem_singleton] at ht; subst ht
      simp only [List.mem_singleton] at he; subst he
      have hf := congrArg Prod.fst hEq
      unfold pairVar scalarVar at hf; split_ifs at hf <;> omega
  rw [heq, eval_connPoly_pairConn μ hsum hi hj]

/-- Evaluation of the endpoint half-rate at the exact scalars. -/
theorem eval_starArmRateYPoly_exact {n g : ℕ} (hn : siteMainOverhead ≤ n) {H : ℤ}
    (base : ℕ × ℕ → ℝ) (j : Fin siteMainArms) :
    let s := base (scalarVar idxS)
    let x := base (scalarVar idxX)
    let r := (exactA g H s x) ^ 2000
    (starArmRateYPoly j).eval (exactScalarEnv g H base) =
      ((siteMainStarData n hn r).arm j).rateY := by
  dsimp only
  set s := base (scalarVar idxS); set x := base (scalarVar idxX)
  set r := (exactA g H s x) ^ 2000
  dsimp only [starArmRateYPoly, siteMainStarData, armRateY]
  generalize decodeArm j = dec
  rcases dec with ⟨layer, port, kind⟩
  dsimp only
  split_ifs with hopt
  · rw [eval_sVar, exactScalarEnv_scalarVar g H base
      (by have := layer.isLt; unfold idxLayerOptY siteMainLayers siteMainUsedScalars at *; omega)]
    exact exactScalarVal_idxLayerOptY g H s x layer
  · rw [PolyList.eval_smul, eval_sVar, exactScalarEnv_scalarVar g H base
      (by unfold idxR idxAExp idxAExpStep siteMainUsedScalars; omega), exactScalarVal_idxR]
    simp [r, s, x]

/-- The exact scalar environment recovers the rate of each half-port. -/
theorem eval_starHalfRatePoly_exact {n g : ℕ} (hn : siteMainOverhead ≤ n) {H : ℤ}
    (base : ℕ × ℕ → ℝ) (i : Fin (2 * siteMainArms)) :
    let s := base (scalarVar idxS)
    let x := base (scalarVar idxX)
    let r := (exactA g H s x) ^ 2000
    (starHalfRatePoly i).eval (exactScalarEnv g H base) =
      (siteMainStarData n hn r).halfRate i := by
  dsimp only
  unfold starHalfRatePoly StarData.halfRate
  split_ifs with hi
  · rw [eval_sVar, exactScalarEnv_scalarVar g H base
      (by unfold idxR idxAExp idxAExpStep siteMainUsedScalars; omega), exactScalarVal_idxR]
    rfl
  · exact eval_starArmRateYPoly_exact hn base ⟨i.val - siteMainArms, by omega⟩

/-- The left tag scalar gives the product of closed first-half rates. -/
theorem eval_tagLOMRIdx_exact {n g : ℕ} (hn : siteMainOverhead ≤ n) {H : ℤ}
    (base : ℕ × ℕ → ℝ) (a : Fin siteMainTagsPerSide) :
    let s := base (scalarVar idxS)
    let x := base (scalarVar idxX)
    let r := (exactA g H s x) ^ 2000
    exactScalarEnv g H base (scalarVar (tagLOMRIdx a)) =
      ∏ j ∈ (siteMainStarData n hn r).setL a, (1 - ((siteMainStarData n hn r).arm j).rateX) := by
  dsimp only
  set s := base (scalarVar idxS); set x := base (scalarVar idxX)
  set r := (exactA g H s x) ^ 2000
  have hprod : ∏ j ∈ (siteMainStarData n hn r).setL a,
      (1 - ((siteMainStarData n hn r).arm j).rateX) = (1 - r) ^ (disabledArms false a).card := by
    simp [siteMainStarData]
  rw [hprod, card_disabledArms_false]
  unfold tagLOMRIdx
  cases decodeTagIdx a with
  | none =>
    dsimp only
    rw [exactScalarEnv_scalarVar g H base (by unfold idxOMRL siteMainUsedScalars; omega)]
    exact exactScalarVal_idxOMRL g H s x (k := 36) (by omega)
  | some p =>
    rcases p with ⟨layer, aFin⟩
    dsimp only
    cases finToAssign aFin
    case tripleSepOmit g' t' =>
      dsimp only
      rw [exactScalarEnv_scalarVar g H base (by unfold idxOMRL siteMainUsedScalars; omega)]
      exact exactScalarVal_idxOMRL g H s x (k := 19) (by omega)
    all_goals
      dsimp only
      rw [exactScalarEnv_scalarVar g H base (by unfold idxOMRL siteMainUsedScalars; omega)]
      exact exactScalarVal_idxOMRL g H s x (k := 18) (by omega)

/-- The right tag scalar gives the product of closed first-half rates. -/
theorem eval_tagROMRIdx_exact {n g : ℕ} (hn : siteMainOverhead ≤ n) {H : ℤ}
    (base : ℕ × ℕ → ℝ) (b : Fin siteMainTagsPerSide) :
    let s := base (scalarVar idxS)
    let x := base (scalarVar idxX)
    let r := (exactA g H s x) ^ 2000
    exactScalarEnv g H base (scalarVar (tagROMRIdx b)) =
      ∏ j ∈ (siteMainStarData n hn r).setR b, (1 - ((siteMainStarData n hn r).arm j).rateX) := by
  dsimp only
  set s := base (scalarVar idxS); set x := base (scalarVar idxX)
  set r := (exactA g H s x) ^ 2000
  have hprod : ∏ j ∈ (siteMainStarData n hn r).setR b,
      (1 - ((siteMainStarData n hn r).arm j).rateX) = (1 - r) ^ (disabledArms true b).card := by
    simp [siteMainStarData]
  rw [hprod, card_disabledArms_true]
  unfold tagROMRIdx
  cases decodeTagIdx b with
  | none =>
    dsimp only
    rw [exactScalarEnv_scalarVar g H base (by unfold idxOMRR siteMainUsedScalars; omega)]
    exact exactScalarVal_idxOMRR g H s x (k := 36) (by omega)
  | some p =>
    rcases p with ⟨layer, aFin⟩
    dsimp only
    cases finToAssign aFin
    case tripleSepOmit g' t' =>
      dsimp only
      rw [exactScalarEnv_scalarVar g H base (by unfold idxOMRR siteMainUsedScalars; omega)]
      exact exactScalarVal_idxOMRR g H s x (k := 19) (by omega)
    all_goals
      dsimp only
      rw [exactScalarEnv_scalarVar g H base (by unfold idxOMRR siteMainUsedScalars; omega)]
      exact exactScalarVal_idxOMRR g H s x (k := 18) (by omega)

/-- Evaluate the cleared sign weight at a power of the common step. -/
theorem eval_twoPWSPowPoly_exact {g : ℕ} {H : ℤ} (base : ℕ × ℕ → ℝ)
    {d : ℕ} (hd1 : 1 ≤ d) (hd16 : d ≤ 16) (u : ZMod 3) :
    let s := base (scalarVar idxS)
    (twoPWSPowPoly d u).eval (exactScalarEnv g H base) = 2 * s ^ d * pairWeightZ s u := by
  dsimp only
  set s := base (scalarVar idxS); set x := base (scalarVar idxX)
  unfold twoPWSPowPoly pairWeightZ
  by_cases hu : u = 0
  · rw [ite_eq_left hu, ite_eq_left hu, PolyList.eval_smul, eval_sVar,
      exactScalarEnv_scalarVar g H base
        (by unfold idxSPow idxS siteMainUsedScalars; split_ifs <;> omega),
      exactScalarVal_idxSPow g H s x (j := d + 1) (by omega) (by omega), pow_succ]
    push_cast; ring
  · rw [ite_eq_right hu, ite_eq_right hu, PolyList.eval_sub, eval_sVar, eval_sVar,
      exactScalarEnv_scalarVar g H base
        (by unfold idxSPow idxS siteMainUsedScalars; split_ifs <;> omega),
      exactScalarEnv_scalarVar g H base
        (by unfold idxSPow idxS siteMainUsedScalars; split_ifs <;> omega),
      exactScalarVal_idxSPow g H s x (j := d) (by omega) (by omega),
      exactScalarVal_idxSPow g H s x (j := d + 1) (by omega) (by omega), pow_succ]
    ring

/-! ### Common algebra helpers -/

/-- Extract `|body| ≤ E / 500` from `|sc * body| ≤ (sc * E) / 500` when `0 < sc`. -/
theorem abs_le_of_mul_le_div_500 {sc body E : ℝ} (hsc : 0 < sc)
    (h : |sc * body| ≤ (sc * E) / 500) : |body| ≤ E / 500 := by
  rw [abs_mul, abs_of_pos hsc, mul_div_assoc] at h
  exact le_of_mul_le_mul_left h hsc

/-- Helper splitting `y(idxW) = y(idxScaleE i) * a ^ e` when `aTargetExp ⟨i + 5, _⟩ + e = M`. -/
theorem exactScalarVal_idxW_eq_scaleE_mul {g : ℕ} {H : ℤ} {s x : ℝ} {i e : ℕ} (hi : i < 8)
    (hsum : aTargetExp ⟨i + 5, by omega⟩ + e = siteMainM) :
    exactScalarVal g H s x idxW =
      exactScalarVal g H s x (idxScaleE i) * (exactA g H s x) ^ e := by
  rw [exactScalarVal_idxW, exactScalarVal_idxScaleE g H s x hi, mul_assoc, ← pow_add, hsum]

/-- Factor the common scale out of an alternating pair residual. -/
lemma alt_factor_alg {sc x1 x2 x3 x4 q r1 r2 : ℝ} :
    sc * (x1 - x2 - x3 + x4) - sc * q * (1 - r1) * (1 - r2) =
      sc * ((x1 - x2 - x3 + x4) - q * (1 - r1) * (1 - r2)) := by ring

/-- The mass of a fixed guard pattern at a common rate depends only on its size. -/
lemma patternProb_const_eq {m : ℕ} (t : ℝ) (S : Finset (Fin m)) :
    patternProb (fun _ : Fin m => t) S = t ^ S.card * (1 - t) ^ (m - S.card) := by
  unfold patternProb
  rw [prod_const, prod_const, card_compl, Fintype.card_fin]

/-- A conditional pattern average of a unit-interval observable lies in the unit interval. -/
lemma condPatternExp_mem_Icc {m : ℕ} {L : Type*} {t : Fin m → ℝ}
    (ce : ContactExperiment m L t) (ht : ∀ i, 0 < t i) (S : Finset (Fin m))
    {φ : PortObs m L → ℝ} (hφ : ∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) (z : ce.Env) :
    ce.condPatternExp S φ z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold ContactExperiment.condPatternExp
  have hw_nn : ∀ W : (i : Fin m) → Finset (Fin (ce.numSites z i)),
      0 ≤ ∏ i, ce.activeWordProb z i (W i) := fun W =>
    prod_nonneg fun i _ => ce.activeWordProb_nonneg z i (ht i).le _
  have hw_sum : ∑ W : (i : Fin m) → Finset (Fin (ce.numSites z i)),
      ∏ i, ce.activeWordProb z i (W i) = 1 := by
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun i _ => ce.sum_activeWordProb z i (ht i)
  refine ⟨sum_nonneg fun W _ => mul_nonneg (hw_nn W) (hφ _).1, ?_⟩
  calc ∑ W, (∏ i, ce.activeWordProb z i (W i)) * φ (ce.viewObs z S W)
      ≤ ∑ W, (∏ i, ce.activeWordProb z i (W i)) * 1 :=
        sum_le_sum fun W _ => mul_le_mul_of_nonneg_left (hφ _).2 (hw_nn W)
    _ = 1 := by simp [hw_sum]

/-! ### Output-connection vs `a ^ 2 * outputHit` comparison -/

open scoped Classical in
/-- In any 18-port `ContactExperiment` with uniform guard rate `a ^ 2` (`0 < a ≤ 1 / 1000000`),
the unconditional active-and-connected output probability lies within `34 * a ^ 4` of
`a ^ 2 * outputHit ce l x`. -/
theorem abs_ce_exp_out_sub_t_mul_outputHit_le {L : Type*} {a : ℝ}
    (ha0 : 0 < a) (ha2_sm : a ^ 2 ≤ (1000000 : ℝ)⁻¹)
    (ce : ContactExperiment 18 L (fun _ => a ^ 2)) (l : L) (x : Port18) :
    |ce.exp (fun y => if y.1 (port18Equiv x) = true ∧ y.2 (.inl l) (.inr (port18Equiv x))
        then 1 else 0) - a ^ 2 * outputHit ce l x| ≤ 34 * a ^ 4 := by
  classical
  set k : Fin 18 := port18Equiv x
  let φ_on : PortObs 18 L → ℝ := fun y =>
    if y.1 k = true ∧ y.2 (.inl l) (.inr k) then 1 else 0
  let φ_sing : PortObs 18 L → ℝ := fun y =>
    if y.1 = (fun i => decide (i ∈ ({k} : Finset (Fin 18)))) then
      (if y.2 (.inl l) (.inr k) then 1 else 0) else 0
  have ha2_lt1 : a ^ 2 < 1 := ha2_sm.trans_lt (by norm_num)
  have hsing_eq : ce.exp φ_sing = a ^ 2 * (1 - a ^ 2) ^ 17 * outputHit ce l x := by
    unfold ContactExperiment.exp outputHit condOutputHit
    have hcond : ce.condExp φ_sing =
        fun z => patternProb (fun _ => a ^ 2) {k} *
          ce.condPatternExp {k} (fun y => if y.2 (.inl l) (.inr k) then 1 else 0) z :=
      funext fun z => ce.condExp_pattern_eq (fun _ => sq_pos_of_pos ha0) {k} _ z
    rw [hcond, ce.envExp_const_mul, patternProb_const_eq, card_singleton, pow_one]
  have hmulti : |ce.exp φ_on - ce.exp φ_sing| ≤ 17 * a ^ 4 := by
    have hpt : ∀ z (σ : ce.SiteIdx z → Bool),
        0 ≤ φ_on (ce.obs z σ) - φ_sing (ce.obs z σ) ∧
        φ_on (ce.obs z σ) - φ_sing (ce.obs z σ) ≤
          ∑ j ∈ univ.erase k,
            if (ce.obs z σ).1 k = true ∧ (ce.obs z σ).1 j = true then (1 : ℝ) else 0 := by
      intro z σ
      set y := ce.obs z σ
      by_cases hk1 : y.1 k = true
      · by_cases hother : ∃ j : Fin 18, j ≠ k ∧ y.1 j = true
        · obtain ⟨j₀, hj₀ne, hj₀⟩ := hother
          have hneq : y.1 ≠ (fun i => decide (i ∈ ({k} : Finset (Fin 18)))) := fun h => by
            have := congrFun h j₀; simp [hj₀, hj₀ne] at this
          have hsing0 : φ_sing y = 0 := by dsimp [φ_sing]; rw [ite_eq_right hneq]
          have hj_mem : j₀ ∈ univ.erase k := mem_erase.2 ⟨hj₀ne, mem_univ _⟩
          have hle_sum : (1 : ℝ) ≤ ∑ j ∈ univ.erase k,
              if y.1 k = true ∧ y.1 j = true then (1 : ℝ) else 0 := by
            have h := Finset.single_le_sum (f := fun j => if y.1 k = true ∧ y.1 j = true then
                (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hj_mem
            simpa [hk1, hj₀] using h
          rw [hsing0, sub_zero]
          dsimp [φ_on]; split_ifs <;> constructor <;> linarith
        · push Not at hother
          have heq_pat : y.1 = (fun i => decide (i ∈ ({k} : Finset (Fin 18)))) := funext fun j => by
            by_cases hj : j = k
            · subst hj; simp [hk1]
            · simp [hj, Bool.eq_false_iff.2 (hother j hj)]
          have hdiff0 : φ_on y - φ_sing y = 0 := by
            dsimp [φ_on, φ_sing]; rw [ite_eq_left heq_pat]
            by_cases hc : y.2 (.inl l) (.inr k) <;> simp [hk1, hc]
          rw [hdiff0]
          exact ⟨le_rfl, sum_nonneg fun _ _ => by split_ifs <;> norm_num⟩
      · have hneq : y.1 ≠ (fun i => decide (i ∈ ({k} : Finset (Fin 18)))) := fun h => by
          have := congrFun h k; simp [hk1] at this
        have hdiff0 : φ_on y - φ_sing y = 0 := by
          dsimp [φ_on, φ_sing]; rw [ite_eq_right hneq, ite_eq_right (fun h => hk1 h.1), sub_self]
        rw [hdiff0]
        exact ⟨le_rfl, sum_nonneg fun _ _ => by split_ifs <;> norm_num⟩
    have hnn : 0 ≤ ce.exp φ_on - ce.exp φ_sing := by
      unfold ContactExperiment.exp; rw [← ce.envExp_sub]
      refine ce.envExp_nonneg fun z => ?_
      unfold ContactExperiment.condExp; rw [← bernExp_sub]
      exact bernExp_nonneg (ce.isBias_siteBias z) fun σ => (hpt z σ).1
    rw [abs_of_nonneg hnn]
    have hpair_prob : ∀ z (j : Fin 18), j ≠ k →
        bernExp (ce.siteBias z) (fun σ =>
          if (ce.obs z σ).1 k = true ∧ (ce.obs z σ).1 j = true then (1 : ℝ) else 0) = a ^ 4 := by
      intro z j hjk
      have hind : ∀ σ : ce.SiteIdx z → Bool,
          (if (ce.obs z σ).1 k = true ∧ (ce.obs z σ).1 j = true then (1 : ℝ) else 0) =
          (if (ce.obs z σ).1 k = true then (1 : ℝ) else 0) *
            (if (ce.obs z σ).1 j = true then (1 : ℝ) else 0) := fun σ => by
        by_cases h1 : (ce.obs z σ).1 k = true <;> by_cases h2 : (ce.obs z σ).1 j = true <;>
          simp [h1, h2]
      simp_rw [hind]
      let eqv : (ce.SiteIdx z → Bool) ≃ ((i : Fin 18) → Fin (ce.numSites z i) → Bool) :=
        { toFun := fun σ i s => σ ⟨i, s⟩
          invFun := fun τ u => τ u.1 u.2
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hwt : ∀ τ : (i : Fin 18) → Fin (ce.numSites z i) → Bool,
          bernWeight (ce.siteBias z) (eqv.symm τ) =
            ∏ i : Fin 18, bernWeight (ce.siteP z i) (τ i) := fun τ => by
        rw [bernWeight, Fintype.prod_sigma]; rfl
      let fi : (i : Fin 18) → (Fin (ce.numSites z i) → Bool) → ℝ := fun i τi =>
        if i = k ∨ i = j then (if ∃ s, τi s = true then 1 else 0) else 1
      have hprod_f : ∀ τ : (i : Fin 18) → Fin (ce.numSites z i) → Bool,
          (if (ce.obs z (eqv.symm τ)).1 k = true then (1 : ℝ) else 0) *
            (if (ce.obs z (eqv.symm τ)).1 j = true then (1 : ℝ) else 0) =
          ∏ i : Fin 18, fi i (τ i) := fun τ => by
        rw [← mul_prod_erase univ _ (mem_univ k),
          ← mul_prod_erase (univ.erase k) _ (mem_erase.2 ⟨hjk, mem_univ j⟩)]
        have hrest : ∏ i ∈ (univ.erase k).erase j, fi i (τ i) = 1 :=
          prod_eq_one fun i hi => by
            have h1 := (mem_erase.1 hi).1
            have h2 := (mem_erase.1 (mem_erase.1 hi).2).1
            simp [fi, h1, h2]
        rw [hrest, mul_one]
        simp only [fi, ContactExperiment.obs, eqv, Equiv.coe_fn_symm_mk, true_or, or_true,
          ↓reduceIte, decide_eq_true_eq]
      rw [bernExp, ← Equiv.sum_comp eqv.symm]
      simp_rw [hwt, hprod_f, ← prod_mul_distrib]
      have hps := Fintype.prod_sum (fun (i : Fin 18) (τi : Fin (ce.numSites z i) → Bool) =>
        bernWeight (ce.siteP z i) τi * fi i τi)
      rw [← hps]
      have hport_sum : ∀ i : Fin 18,
          ∑ τi : Fin (ce.numSites z i) → Bool, bernWeight (ce.siteP z i) τi * fi i τi =
            if i = k ∨ i = j then a ^ 2 else 1 := fun i => by
        by_cases hij : i = k ∨ i = j
        · rw [ite_eq_left hij]
          have hfi : ∀ τi, fi i τi = if ∃ s, τi s = true then 1 else 0 := fun τi =>
            ite_eq_left hij
          simp_rw [hfi]
          have htot := sum_bernWeight (ce.siteP z i)
          have hfalse : bernWeight (ce.siteP z i) (fun _ => false) = 1 - a ^ 2 := by
            simp only [bernWeight, Bool.false_eq_true, ↓reduceIte]
            exact ce.prod_one_sub_siteP z i
          have hsplit : ∑ τi : Fin (ce.numSites z i) → Bool, bernWeight (ce.siteP z i) τi *
                (if ∃ s, τi s = true then (1 : ℝ) else 0) +
              bernWeight (ce.siteP z i) (fun _ => false) =
              ∑ τi : Fin (ce.numSites z i) → Bool, bernWeight (ce.siteP z i) τi := by
            rw [← sum_erase_add _ _ (mem_univ (fun _ => false))]
            nth_rw 1 [← sum_erase_add _ _ (mem_univ (fun _ => false))]
            have h0 : bernWeight (ce.siteP z i) (fun _ => false) *
                (if ∃ s, (fun _ : Fin (ce.numSites z i) => false) s = true then (1 : ℝ) else 0) =
                0 := by simp
            rw [h0, add_zero]
            congr 1
            refine sum_congr rfl fun τi hτi => ?_
            have hex : ∃ s, τi s = true := by
              by_contra hn; push Not at hn
              exact (mem_erase.1 hτi).1 (funext fun s => Bool.eq_false_iff.2 (hn s))
            simp [hex]
          linarith only [htot, hfalse, hsplit]
        · simp only [fi, hij, ↓reduceIte, mul_one]; exact sum_bernWeight _
      simp_rw [hport_sum]
      rw [← mul_prod_erase univ _ (mem_univ k),
        ← mul_prod_erase (univ.erase k) _ (mem_erase.2 ⟨hjk, mem_univ j⟩)]
      have hrest : ∏ i ∈ (univ.erase k).erase j, (if i = k ∨ i = j then a ^ 2 else 1) = 1 :=
        prod_eq_one fun i hi => by
          have h1 := (mem_erase.1 hi).1
          have h2 := (mem_erase.1 (mem_erase.1 hi).2).1
          simp [h1, h2]
      rw [hrest, mul_one]; simp only [true_or, or_true, ↓reduceIte]; ring
    unfold ContactExperiment.exp; rw [← ce.envExp_sub]
    calc ce.envExp (fun z => ce.condExp φ_on z - ce.condExp φ_sing z)
        ≤ ce.envExp (fun _ => 17 * a ^ 4) := ce.envExp_mono fun z => by
          unfold ContactExperiment.condExp; rw [← bernExp_sub]
          calc bernExp (ce.siteBias z) (fun σ => φ_on (ce.obs z σ) - φ_sing (ce.obs z σ))
              ≤ bernExp (ce.siteBias z) (fun σ => ∑ j ∈ univ.erase k,
                  if (ce.obs z σ).1 k = true ∧ (ce.obs z σ).1 j = true then (1 : ℝ) else 0) :=
                bernExp_mono (ce.isBias_siteBias z) fun σ => (hpt z σ).2
            _ = ∑ j ∈ univ.erase k, bernExp (ce.siteBias z) (fun σ =>
                  if (ce.obs z σ).1 k = true ∧ (ce.obs z σ).1 j = true then (1 : ℝ) else 0) :=
                bernExp_finset_sum _ _ _
            _ = ∑ _j ∈ univ.erase k, a ^ 4 := sum_congr rfl fun j hj =>
                  hpair_prob z j (mem_erase.1 hj).1
            _ = 17 * a ^ 4 := by
                rw [sum_const, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
                norm_num
      _ = 17 * a ^ 4 := ce.envExp_const _
  have h1mt17 : |a ^ 2 * (1 - a ^ 2) ^ 17 - a ^ 2| ≤ 17 * a ^ 4 := by
    have h1 : 1 - 17 * a ^ 2 ≤ (1 - a ^ 2) ^ 17 := by
      simpa [sub_eq_add_neg] using
        one_add_mul_le_pow (by linarith only [ha2_sm] : (-2 : ℝ) ≤ -(a ^ 2)) 17
    have h2 : (1 - a ^ 2) ^ 17 ≤ 1 :=
      pow_le_one₀ (sub_nonneg.2 ha2_lt1.le) (sub_le_self 1 (sq_nonneg a))
    have hsub : 0 ≤ a ^ 2 - a ^ 2 * (1 - a ^ 2) ^ 17 := by nlinarith only [h2, sq_nonneg a]
    rw [abs_sub_comm, abs_of_nonneg hsub]; nlinarith only [h1, sq_nonneg a]
  have hout_mem : outputHit ce l x ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨ce.envExp_nonneg fun z => (condPatternExp_mem_Icc ce (fun _ => sq_pos_of_pos ha0)
        {k} (fun y => by split_ifs <;> norm_num) z).1, ?_⟩
    exact (ce.envExp_mono fun z => (condPatternExp_mem_Icc ce (fun _ => sq_pos_of_pos ha0)
      {k} (fun y => by split_ifs <;> norm_num) z).2).trans_eq (ce.envExp_const 1)
  have hstep3b : |a ^ 2 * (1 - a ^ 2) ^ 17 * outputHit ce l x - a ^ 2 * outputHit ce l x| ≤
      17 * a ^ 4 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hout_mem.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hout_mem.2).trans h1mt17
  have htri := abs_sub_le (ce.exp φ_on) (ce.exp φ_sing) (a ^ 2 * outputHit ce l x)
  rw [hsing_eq] at htri hmulti
  change |ce.exp φ_on - a ^ 2 * outputHit ce l x| ≤ 34 * a ^ 4
  linarith only [htri, hmulti, hstep3b]

end Percolation.SiteMain
