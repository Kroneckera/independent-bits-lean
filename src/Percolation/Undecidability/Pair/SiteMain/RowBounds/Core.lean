/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.RowBounds.Exact
public import Percolation.Undecidability.Pair.SiteMain.RowBounds.Propagation
public import Percolation.Undecidability.Pair.SiteMain.SignedCut.AnchorLeak

/-!
# Core monitors and the pair tests for each output

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws
open PosetLaws.PolyList (eval_append eval_mul eval_sub)
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### List membership helpers for core and star terminal sets -/

private lemma mem_allPorts18 (x : Port18) : x ∈ allPorts18 := by
  unfold allPorts18
  exact List.mem_map.2 ⟨port18Equiv x, List.mem_finRange _, Equiv.symm_apply_apply _ _⟩

private lemma mem_coreFixedTested_of_lt54 {v : ℕ} (hv : v < 54) : v ∈ coreFixedTested := by
  unfold coreFixedTested; simp [hv]

private lemma mem_coreFixedTested_coreU : coreU ∈ coreFixedTested := by
  unfold coreFixedTested; simp

private lemma monitorTest_of_res {T : Type*} [Finite T] {μ : Setoid T → ℝ}
    (hnn : ∀ π, 0 ≤ μ π) (hsum : ∑ π, μ π = 1) {B A z : T} {S : Finset T} {σ tol δ : ℝ}
    (hσ : 0 < σ) (hBA : connProb μ B A ≤ 1 / 4) (htol : tol ≤ σ / 8)
    (hδ : 4 * tol ≤ δ * σ)
    (hzB : |connProb μ z B - σ| ≤ tol) (hzA : |connProb μ z A - σ| ≤ tol)
    (hzv : ∀ v ∈ S, v ≠ A → v ≠ B → |connProb μ z v - σ * connProb μ A v| ≤ tol) :
    MonitorTest μ B A z S δ := by
  have hzB_lo : σ - tol ≤ connProb μ z B := by linarith [(abs_sub_le_iff.1 hzB).2]
  have hzA_hi : connProb μ z A ≤ σ + tol := by linarith [(abs_sub_le_iff.1 hzA).1]
  have hzA_lo : σ - tol ≤ connProb μ z A := by linarith [(abs_sub_le_iff.1 hzA).2]
  have hBA_nn : 0 ≤ connProb μ B A := lawProb_nonneg hnn _
  have hX_lo : σ / 2 ≤ connProb μ z B - connProb μ z A * connProb μ B A := by
    have hm : connProb μ z A * connProb μ B A ≤ (σ + tol) * (1 / 4) :=
      mul_le_mul hzA_hi hBA hBA_nn (by linarith)
    linarith
  refine ⟨by linarith, fun v hv hvA hvB => ?_⟩
  have hAv_mem : connProb μ A v ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨lawProb_nonneg hnn _, lawProb_le_one hnn hsum _⟩
  have h1mBA_nn : 0 ≤ 1 - connProb μ B A := by linarith [lawProb_le_one hnn hsum {π | π B A}]
  have h1mBA_le1 : 1 - connProb μ B A ≤ 1 := by linarith
  have htol_nn : 0 ≤ tol := (abs_nonneg _).trans hzB
  have hnum : connProb μ z v - connProb μ z A * connProb μ A v ≤ 2 * tol := by
    have h1 : connProb μ z v ≤ σ * connProb μ A v + tol := by
      linarith [(abs_sub_le_iff.1 (hzv v hv hvA hvB)).1]
    have h2 : (σ - tol) * connProb μ A v ≤ connProb μ z A * connProb μ A v :=
      mul_le_mul_of_nonneg_right hzA_lo hAv_mem.1
    have h3 : tol * connProb μ A v ≤ tol := mul_le_of_le_one_right htol_nn hAv_mem.2
    linarith
  have hleft : (1 - connProb μ B A) * (connProb μ z v - connProb μ z A * connProb μ A v) ≤
      2 * tol := by
    by_cases hpos : 0 ≤ connProb μ z v - connProb μ z A * connProb μ A v
    · exact (mul_le_of_le_one_left hpos h1mBA_le1).trans hnum
    · push Not at hpos
      exact (mul_nonpos_of_nonneg_of_nonpos h1mBA_nn hpos.le).trans (by linarith)
  have hδ_nn : 0 ≤ δ := by
    by_contra hlt; push Not at hlt
    have : δ * σ < 0 := mul_neg_of_neg_of_pos hlt hσ
    linarith
  calc (1 - connProb μ B A) * (connProb μ z v - connProb μ z A * connProb μ A v)
      ≤ 2 * tol := hleft
    _ ≤ δ * (σ / 2) := by linarith
    _ ≤ δ * (connProb μ z B - connProb μ z A * connProb μ B A) :=
        mul_le_mul_of_nonneg_left hX_lo hδ_nn

/-- Extract `CoreMonitorHyp hn_ov μ a` directly from the `fixedCoreRows` bounds on `y`. -/
theorem coreMonitorHyp_of_row_bounds {n g : ℕ} (hn : siteMainOverhead ≤ n)
    {H : ℤ} {μ : Setoid (Fin n) → ℝ} (hsum : ∑ π, μ π = 1)
    {a s : ℝ} (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s)
    (hrows : ∀ R ∈ fixedCoreRows,
      |R.eval (exactScalarEnv g H (pairConn μ))| ≤
        exactScalarEnv g H (pairConn μ) (scalarVar idxW) / 500) :
    CoreMonitorHyp hn μ a := by
  set y := exactScalarEnv g H (pairConn μ)
  set s0 := pairConn μ (scalarVar idxS); set x0 := pairConn μ (scalarVar idxX)
  have ha_sm := a_le_inv_million hp
  have hy_idx : ∀ k < siteMainUsedScalars, y (scalarVar k) = exactScalarVal g H s0 x0 k :=
    fun k hk => exactScalarEnv_scalarVar g H (pairConn μ) hk
  have hsc_pos : ∀ i < 8, 0 < y (scalarVar (idxScaleE i)) := fun i hi => by
    rw [hy_idx _ (by unfold idxScaleE siteMainUsedScalars; omega),
      exactScalarVal_idxScaleE g H s0 x0 hi, ← ha]
    exact mul_pos (pow_pos (sq_pos_of_pos hp.a_pos) g) (pow_pos hp.a_pos _)
  have hW_e : ∀ i e : ℕ, (hi : i < 8) → aTargetExp ⟨i + 5, by omega⟩ + e = siteMainM →
      y (scalarVar idxW) = y (scalarVar (idxScaleE i)) * a ^ e := fun i e hi hs => by
    rw [hy_idx idxW (by unfold idxW siteMainUsedScalars; omega),
      hy_idx (idxScaleE i) (by unfold idxScaleE siteMainUsedScalars; omega), ha]
    exact exactScalarVal_idxW_eq_scaleE_mul hi hs
  have hconn : ∀ {i j : ℕ} (hi : i < 74) (hj : j < 74),
      (connPoly i j).eval y =
        connProb μ ⟨i, hi.trans_le (by unfold siteMainOverhead at hn; omega)⟩
          ⟨j, hj.trans_le (by unfold siteMainOverhead at hn; omega)⟩ := fun hi hj =>
    eval_connPoly_exactScalarEnv hsum _ _
      (by have := scalarBase_ge_coreCount; unfold scalarRoot siteMainCoreCount at *; omega)
      (by have := scalarBase_ge_coreCount; unfold scalarRoot siteMainCoreCount at *; omega)
  have hsig : y (scalarVar idxSigCore) = a ^ 640 := by
    rw [hy_idx _ (by unfold idxSigCore idxAExp idxAExpStep siteMainUsedScalars; omega),
      exactScalarVal_idxSigCore, ha]
  have ht : y (scalarVar idxT) = a ^ 2 := by
    rw [hy_idx _ (by unfold idxT siteMainUsedScalars; omega), exactScalarVal_idxT, ha]
  have hW4 := hW_e 4 1200 (by omega) (by have := siteMainM_ge_48M; dsimp [aTargetExp]; omega)
  have hW3 := hW_e 3 750 (by omega) (by have := siteMainM_ge_48M; dsimp [aTargetExp]; omega)
  have hW2 := hW_e 2 480 (by omega) (by have := siteMainM_ge_48M; dsimp [aTargetExp]; omega)
  have hBl74 : ∀ x : Port18, coreB x < 74 := fun x => (coreB_lt x).trans (by omega)
  have hAl74 : ∀ x : Port18, coreA x < 74 := fun x => (coreA_lt x).trans (by omega)
  have hZl74 : ∀ x : Port18, coreZ x < 74 := fun x => (coreZ_lt x).trans (by omega)
  refine ⟨hp.a_pos, hp.a_le, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hmem : PolyList.mul (sVar (idxScaleE 4)) (PolyList.sub (connPoly (coreZ x) (coreB x)) (sVar
        idxSigCore)) ∈
        fixedCoreRows := by
      unfold fixedCoreRows; simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl (List.mem_flatMap.2 ⟨x, mem_allPorts18 x, by
        simp [monitorRows]⟩))))
    have hr := hrows _ hmem
    simp only [eval_mul, eval_sub, eval_sVar, hconn (hZl74 x) (hBl74 x), hsig, hW4] at hr
    exact (abs_le_of_mul_le_div_500 (hsc_pos 4 (by omega)) hr).trans
      (by linarith [pow_nonneg hp.a_pos.le 1200])
  · intro x
    have hmem : PolyList.mul (sVar (idxScaleE 4)) (PolyList.sub (connPoly (coreZ x) (coreA x)) (sVar
        idxSigCore)) ∈
        fixedCoreRows := by
      unfold fixedCoreRows; simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl (List.mem_flatMap.2 ⟨x, mem_allPorts18 x, by
        simp [monitorRows]⟩))))
    have hr := hrows _ hmem
    simp only [eval_mul, eval_sub, eval_sVar, hconn (hZl74 x) (hAl74 x), hsig, hW4] at hr
    exact (abs_le_of_mul_le_div_500 (hsc_pos 4 (by omega)) hr).trans
      (by linarith [pow_nonneg hp.a_pos.le 1200])
  · intro x y' hne
    have hBne : coreB y' ≠ coreB x ∧ coreB y' ≠ coreA x := by
      unfold coreB coreA; have h1 := port18Equiv.injective.ne hne
      have h2 := (port18Equiv y').isLt; have h3 := (port18Equiv x).isLt
      constructor <;> intro hEq <;> [exact h1 (Fin.ext hEq); omega]
    have hAne : coreA y' ≠ coreB x ∧ coreA y' ≠ coreA x := by
      unfold coreB coreA; have h1 := port18Equiv.injective.ne hne
      have h2 := (port18Equiv y').isLt; have h3 := (port18Equiv x).isLt
      constructor <;> intro hEq <;> [omega; exact h1 (Fin.ext (by omega))]
    have hget : ∀ (v : ℕ) (hv : v < 54), v ≠ coreB x → v ≠ coreA x →
        |connProb μ ⟨coreZ x, (coreZ_lt x).trans (by unfold siteMainOverhead at hn; omega)⟩
            ⟨v, Nat.lt_of_lt_of_le hv (by unfold siteMainOverhead at hn; omega)⟩ -
          a ^ 640 * connProb μ ⟨coreA x, (coreA_lt x).trans
            (by unfold siteMainOverhead at hn; omega)⟩
            ⟨v, Nat.lt_of_lt_of_le hv (by unfold siteMainOverhead at hn; omega)⟩| ≤
          a ^ 1200 := fun v hv hvB hvA => by
      have hmem : PolyList.mul (sVar (idxScaleE 4))
          (PolyList.sub (connPoly (coreZ x) v) (PolyList.mul (sVar idxSigCore) (connPoly
            (coreA x) v))) ∈
          fixedCoreRows := by
        unfold fixedCoreRows; simp only [List.mem_append]
        exact .inl (.inl (.inl (.inl (List.mem_flatMap.2 ⟨x, mem_allPorts18 x, by
          unfold monitorRows; simp only [List.mem_append]
          exact .inr (List.mem_map.2 ⟨v, List.mem_filter.2 ⟨mem_coreFixedTested_of_lt54 hv,
            by simp [hvB, hvA]⟩, rfl⟩)⟩))))
      have hr := hrows _ hmem
      simp only [eval_mul, eval_sub, eval_sVar, hconn (hZl74 x) (by omega : v < 74),
        hconn (hAl74 x) (by omega : v < 74), hsig, hW4] at hr
      exact (abs_le_of_mul_le_div_500 (hsc_pos 4 (by omega)) hr).trans
        (by linarith [pow_nonneg hp.a_pos.le 1200])
    exact ⟨hget (coreB y') (by unfold coreB; have := (port18Equiv y').isLt; omega) hBne.1 hBne.2,
      hget (coreA y') (by unfold coreA; have := (port18Equiv y').isLt; omega) hAne.1 hAne.2⟩
  · intro x y' hne
    have hBne : coreB y' ≠ coreB x ∧ coreB y' ≠ coreA x := by
      unfold coreB coreA; have h1 := port18Equiv.injective.ne hne
      have h2 := (port18Equiv y').isLt; have h3 := (port18Equiv x).isLt
      constructor <;> intro hEq <;> [exact h1 (Fin.ext hEq); omega]
    have hAne : coreA y' ≠ coreB x ∧ coreA y' ≠ coreA x := by
      unfold coreB coreA; have h1 := port18Equiv.injective.ne hne
      have h2 := (port18Equiv y').isLt; have h3 := (port18Equiv x).isLt
      constructor <;> intro hEq <;> [omega; exact h1 (Fin.ext (by omega))]
    have hget : ∀ (v : ℕ) (hv : v < 36), v ≠ coreB x → v ≠ coreA x →
        |connProb μ ⟨coreZ x, (coreZ_lt x).trans (by unfold siteMainOverhead at hn; omega)⟩
            ⟨v, Nat.lt_of_lt_of_le hv (by unfold siteMainOverhead at hn; omega)⟩ -
          a ^ 640 * connProb μ ⟨coreB x, (coreB_lt x).trans
            (by unfold siteMainOverhead at hn; omega)⟩
            ⟨v, Nat.lt_of_lt_of_le hv (by unfold siteMainOverhead at hn; omega)⟩| ≤
          a ^ 750 := fun v hv hvB hvA => by
      have hmem : PolyList.mul (sVar (idxScaleE 3))
          (PolyList.sub (connPoly (coreZ x) v) (PolyList.mul (sVar idxSigCore) (connPoly
            (coreB x) v))) ∈
          fixedCoreRows := by
        unfold fixedCoreRows; simp only [List.mem_append]
        exact .inl (.inl (.inr (List.mem_flatMap.2 ⟨x, mem_allPorts18 x,
          List.mem_map.2 ⟨v, List.mem_filter.2 ⟨by simp [coreMarksAndSockets, hv],
            by simp [hvB, hvA]⟩, rfl⟩⟩)))
      have hr := hrows _ hmem
      simp only [eval_mul, eval_sub, eval_sVar, hconn (hZl74 x) (by omega : v < 74),
        hconn (hBl74 x) (by omega : v < 74), hsig, hW3] at hr
      exact (abs_le_of_mul_le_div_500 (hsc_pos 3 (by omega)) hr).trans
        (by linarith [pow_nonneg hp.a_pos.le 750])
    exact ⟨hget (coreB y') (by unfold coreB; have := (port18Equiv y').isLt; omega) hBne.1 hBne.2,
      hget (coreA y') (by unfold coreA; have := (port18Equiv y').isLt; omega) hAne.1 hAne.2⟩
  · intro x
    have hmem : PolyList.mul (sVar (idxScaleE 2)) (PolyList.sub (connPoly (coreB x) (coreA x))
        (sVar idxT)) ∈
        fixedCoreRows := by
      unfold fixedCoreRows; simp only [List.mem_append]
      exact .inl (.inr (List.mem_flatMap.2 ⟨x, mem_allPorts18 x, by simp⟩))
    have hr := hrows _ hmem
    simp only [eval_mul, eval_sub, eval_sVar, hconn (hBl74 x) (hAl74 x), ht, hW2] at hr
    have hba := abs_le_of_mul_le_div_500 (hsc_pos 2 (by omega)) hr
    have ha2 : a ^ 2 ≤ (1000000 : ℝ)⁻¹ :=
      (pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega : 1 ≤ 2)).trans
        (by rw [pow_one]; exact ha_sm)
    have ha480 : a ^ 480 ≤ (1000000 : ℝ)⁻¹ :=
      (pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega : 1 ≤ 480)).trans
        (by rw [pow_one]; exact ha_sm)
    linarith [(abs_sub_le_iff.1 hba).1]

/-- The core monitor data augmented with at most one chosen output terminal. -/
def outputCore {n b : ℕ} (hn : b + siteMainOverhead ≤ n) (outOpt : Option (Fin b)) :
    PortMonitorData 18 (Fin n) :=
  let hn_ov : siteMainOverhead ≤ n := by omega
  let outFin : Option (Fin n) := outOpt.map fun i => ⟨outLabel i.val, outLabel_lt i.isLt hn⟩
  siteMainCoreData n hn_ov outFin (fun o ho => by
    dsimp only [outFin] at ho
    cases hopt : outOpt with
    | none => rw [hopt] at ho; cases ho
    | some i =>
      rw [hopt] at ho
      simp only [Option.map_some, Option.some.injEq] at ho
      rw [← ho]; dsimp only [outLabel, siteMainOverhead, siteMainCoreCount]; omega)

private lemma core_calibration {n b g : ℕ} (hn : b + siteMainOverhead ≤ n)
    {H : ℤ} {μ : Setoid (Fin n) → ℝ} (hsum : ∑ π, μ π = 1)
    {a s : ℝ} (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s)
    (hcore : ∀ R ∈ fixedCoreRows,
      |R.eval (exactScalarEnv g H (pairConn μ))| ≤
        exactScalarEnv g H (pairConn μ) (scalarVar idxW) / 500)
    (outOpt : Option (Fin b)) :
    let pm := outputCore hn outOpt
    (∀ i, |connProb μ (pm.B i) (pm.A i) - a ^ 2| ≤ a ^ 480 / 500) ∧
    (∀ i, |connProb μ (pm.B i) (pm.C i) - a ^ 2| ≤ a ^ 480 / 500) ∧
    (∀ i, |connProb μ (pm.A i) (pm.C i) - a ^ 2| ≤ a ^ 480 / 500) ∧
    (∀ i, |connProb μ pm.U (pm.A i) - a ^ 128| ≤ a ^ 480 / 500) ∧
    (∀ i, |connProb μ pm.U (pm.B i) - a ^ 128 * a ^ 2| ≤ a ^ 480 / 500) := by
  intro pm
  have hn_ov : siteMainOverhead ≤ n := by omega
  set y := exactScalarEnv g H (pairConn μ)
  set s0 := pairConn μ (scalarVar idxS); set x0 := pairConn μ (scalarVar idxX)
  have hy_idx : ∀ k < siteMainUsedScalars, y (scalarVar k) = exactScalarVal g H s0 x0 k :=
    fun k hk => exactScalarEnv_scalarVar g H (pairConn μ) hk
  have hsc_pos : ∀ i < 8, 0 < y (scalarVar (idxScaleE i)) := fun i hi => by
    rw [hy_idx _ (by unfold idxScaleE siteMainUsedScalars; omega),
      exactScalarVal_idxScaleE g H s0 x0 hi, ← ha]
    exact mul_pos (pow_pos (sq_pos_of_pos hp.a_pos) g) (pow_pos hp.a_pos _)
  have hW_e : ∀ i e : ℕ, (hi : i < 8) → aTargetExp ⟨i + 5, by omega⟩ + e = siteMainM →
      y (scalarVar idxW) = y (scalarVar (idxScaleE i)) * a ^ e := fun i e hi hs => by
    rw [hy_idx idxW (by unfold idxW siteMainUsedScalars; omega),
      hy_idx (idxScaleE i) (by unfold idxScaleE siteMainUsedScalars; omega), ha]
    exact exactScalarVal_idxW_eq_scaleE_mul hi hs
  have hq : y (scalarVar idxQCore) = a ^ 128 := by
    rw [hy_idx _ (by simp only [idxQCore, idxAPow2, siteMainUsedScalars]; norm_num),
      exactScalarVal_idxQCore, ha]
  have ht : y (scalarVar idxT) = a ^ 2 := by
    rw [hy_idx _ (by unfold idxT siteMainUsedScalars; omega), exactScalarVal_idxT, ha]
  have hW2 := hW_e 2 480 (by omega) (by have := siteMainM_ge_48M; dsimp [aTargetExp]; omega)
  have hne_sr : ∀ {v : ℕ}, (v < 74 ∨ siteMainOverhead ≤ v) → v ≠ scalarRoot := by
    intro v hv; have := scalarBase_ge_coreCount; have := scalarBase_add_leaves_lt_overhead
    unfold scalarRoot siteMainCoreCount siteMainScalarLeaves at *; omega
  have hconn74 : ∀ {i j : ℕ} (hi : i < 74) (hj : j < 74),
      (connPoly i j).eval y =
        connProb μ ⟨i, hi.trans_le (by unfold siteMainOverhead at hn_ov; omega)⟩
          ⟨j, hj.trans_le (by unfold siteMainOverhead at hn_ov; omega)⟩ := fun hi hj =>
    eval_connPoly_exactScalarEnv hsum _ _ (hne_sr (.inl hi)) (hne_sr (.inl hj))
  have hBl74 : ∀ x : Port18, coreB x < 74 := fun x => (coreB_lt x).trans (by omega)
  have hAl74 : ∀ x : Port18, coreA x < 74 := fun x => (coreA_lt x).trans (by omega)
  have hCl74 : ∀ x : Port18, coreC x < 74 := fun x => (coreC_lt x).trans (by omega)
  have hU74 : coreU < 74 := by unfold coreU; omega
  have hBA : ∀ i : Fin 18, |connProb μ (pm.B i) (pm.A i) - a ^ 2| ≤ a ^ 480 / 500 := fun i => by
    set x := port18Equiv.symm i
    have hmem : PolyList.mul (sVar (idxScaleE 2)) (PolyList.sub (connPoly (coreB x) (coreA x))
        (sVar idxT)) ∈
        fixedCoreRows := by
      unfold fixedCoreRows; simp only [List.mem_append]
      exact .inl (.inr (List.mem_flatMap.2 ⟨x, mem_allPorts18 x, by simp⟩))
    have hr := hcore _ hmem
    simp only [eval_mul, eval_sub, eval_sVar, hconn74 (hBl74 x) (hAl74 x), ht, hW2] at hr
    exact abs_le_of_mul_le_div_500 (hsc_pos 2 (by omega)) hr
  have hBC : ∀ i : Fin 18, |connProb μ (pm.B i) (pm.C i) - a ^ 2| ≤ a ^ 480 / 500 := fun i => by
    set x := port18Equiv.symm i
    have hmem : PolyList.mul (sVar (idxScaleE 2)) (PolyList.sub (connPoly (coreB x) (coreC x))
        (sVar idxT)) ∈
        fixedCoreRows := by
      unfold fixedCoreRows; simp only [List.mem_append]
      exact .inl (.inr (List.mem_flatMap.2 ⟨x, mem_allPorts18 x, by simp⟩))
    have hr := hcore _ hmem
    simp only [eval_mul, eval_sub, eval_sVar, hconn74 (hBl74 x) (hCl74 x), ht, hW2] at hr
    exact abs_le_of_mul_le_div_500 (hsc_pos 2 (by omega)) hr
  have hAC : ∀ i : Fin 18, |connProb μ (pm.A i) (pm.C i) - a ^ 2| ≤ a ^ 480 / 500 := fun i => by
    set x := port18Equiv.symm i
    have hmem : PolyList.mul (sVar (idxScaleE 2)) (PolyList.sub (connPoly (coreA x) (coreC x))
        (sVar idxT)) ∈
        fixedCoreRows := by
      unfold fixedCoreRows; simp only [List.mem_append]
      exact .inl (.inr (List.mem_flatMap.2 ⟨x, mem_allPorts18 x, by simp⟩))
    have hr := hcore _ hmem
    simp only [eval_mul, eval_sub, eval_sVar, hconn74 (hAl74 x) (hCl74 x), ht, hW2] at hr
    exact abs_le_of_mul_le_div_500 (hsc_pos 2 (by omega)) hr
  have hUA : ∀ i : Fin 18, |connProb μ pm.U (pm.A i) - a ^ 128| ≤ a ^ 480 / 500 := fun i => by
    set x := port18Equiv.symm i
    have hmem : PolyList.mul (sVar (idxScaleE 2)) (PolyList.sub (connPoly coreU (coreA x)) (sVar
        idxQCore)) ∈
        fixedCoreRows := by
      unfold fixedCoreRows; simp only [List.mem_append]
      exact .inl (.inr (List.mem_flatMap.2 ⟨x, mem_allPorts18 x, by simp⟩))
    have hr := hcore _ hmem
    simp only [eval_mul, eval_sub, eval_sVar, hconn74 hU74 (hAl74 x), hq, hW2] at hr
    exact abs_le_of_mul_le_div_500 (hsc_pos 2 (by omega)) hr
  have hUB : ∀ i : Fin 18, |connProb μ pm.U (pm.B i) - a ^ 128 * a ^ 2| ≤ a ^ 480 / 500 :=
    fun i => by
      set x := port18Equiv.symm i
      have hmem : PolyList.mul (sVar (idxScaleE 2))
          (PolyList.sub (connPoly coreU (coreB x)) (PolyList.mul (sVar idxQCore) (sVar idxT))) ∈
          fixedCoreRows := by
        unfold fixedCoreRows; simp only [List.mem_append]
        exact .inl (.inr (List.mem_flatMap.2 ⟨x, mem_allPorts18 x, by simp⟩))
      have hr := hcore _ hmem
      simp only [eval_mul, eval_sub, eval_sVar, hconn74 hU74 (hBl74 x), hq, ht, hW2] at hr
      exact abs_le_of_mul_le_div_500 (hsc_pos 2 (by omega)) hr
  exact ⟨hBA, hBC, hAC, hUA, hUB⟩

private lemma core_monitor_of_rows {n b g : ℕ} (hn : b + siteMainOverhead ≤ n)
    {H : ℤ} {μ : Setoid (Fin n) → ℝ} (hnn : ∀ π, 0 ≤ μ π) (hsum : ∑ π, μ π = 1)
    {a s : ℝ} (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s) (U A Z : Fin n) (S : Finset (Fin n))
    (hu : U.val < 74) (ha' : A.val < 74) (hz : Z.val < 74)
    (hut : connProb μ U A ≤ 1 / 4)
    (htested : ∀ v ∈ S, v.val ∈ coreFixedTested ∨ ∃ i : Fin b, v.val = outLabel i.val)
    (hmon : ∀ R ∈ monitorRows (idxScaleE 4) idxSigCore U.val A.val Z.val coreFixedTested,
      |R.eval (exactScalarEnv g H (pairConn μ))| ≤ exactScalarEnv g H (pairConn μ) (scalarVar
        idxW) / 500)
    (hout : ∀ i : Fin b,
      |(PolyList.mul (sVar (idxScaleE 4)) (PolyList.sub (connPoly Z.val (outLabel i.val))
        (PolyList.mul (sVar idxSigCore) (connPoly A.val (outLabel i.val))))).eval
          (exactScalarEnv g H (pairConn μ))| ≤ exactScalarEnv g H (pairConn μ) (scalarVar
            idxW) / 500) :
    MonitorTest μ U A Z S (a ^ 480) := by
  have hn_ov : siteMainOverhead ≤ n := by omega
  set y := exactScalarEnv g H (pairConn μ)
  set s0 := pairConn μ (scalarVar idxS); set x0 := pairConn μ (scalarVar idxX)
  have ha_sm := a_le_inv_million hp
  have hpow_le : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → a ^ k₂ ≤ a ^ k₁ := fun h =>
    pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le h
  have hy_idx : ∀ k < siteMainUsedScalars, y (scalarVar k) = exactScalarVal g H s0 x0 k :=
    fun k hk => exactScalarEnv_scalarVar g H (pairConn μ) hk
  have hsc_pos : ∀ i < 8, 0 < y (scalarVar (idxScaleE i)) := fun i hi => by
    rw [hy_idx _ (by unfold idxScaleE siteMainUsedScalars; omega),
      exactScalarVal_idxScaleE g H s0 x0 hi, ← ha]
    exact mul_pos (pow_pos (sq_pos_of_pos hp.a_pos) g) (pow_pos hp.a_pos _)
  have hW_e : ∀ i e : ℕ, (hi : i < 8) → aTargetExp ⟨i + 5, by omega⟩ + e = siteMainM →
      y (scalarVar idxW) = y (scalarVar (idxScaleE i)) * a ^ e := fun i e hi hs => by
    rw [hy_idx idxW (by unfold idxW siteMainUsedScalars; omega),
      hy_idx (idxScaleE i) (by unfold idxScaleE siteMainUsedScalars; omega), ha]
    exact exactScalarVal_idxW_eq_scaleE_mul hi hs
  have hsig : y (scalarVar idxSigCore) = a ^ 640 := by
    rw [hy_idx _ (by unfold idxSigCore idxAExp idxAExpStep siteMainUsedScalars; omega),
      exactScalarVal_idxSigCore, ha]
  have hW4 := hW_e 4 1200 (by omega) (by have := siteMainM_ge_48M; dsimp [aTargetExp]; omega)
  have hne_sr : ∀ {v : ℕ}, (v < 74 ∨ siteMainOverhead ≤ v) → v ≠ scalarRoot := by
    intro v hv; have := scalarBase_ge_coreCount; have := scalarBase_add_leaves_lt_overhead
    unfold scalarRoot siteMainCoreCount siteMainScalarLeaves at *; omega
  have hconn74 : ∀ {i j : ℕ} (hi : i < 74) (hj : j < 74),
      (connPoly i j).eval y =
        connProb μ ⟨i, hi.trans_le (by unfold siteMainOverhead at hn_ov; omega)⟩
          ⟨j, hj.trans_le (by unfold siteMainOverhead at hn_ov; omega)⟩ := fun hi hj =>
    eval_connPoly_exactScalarEnv hsum _ _ (hne_sr (.inl hi)) (hne_sr (.inl hj))
  have hconnOut : ∀ {i : ℕ} (hi : i < 74) (k : Fin b),
      (connPoly i (outLabel k.val)).eval y =
        connProb μ ⟨i, hi.trans_le (by unfold siteMainOverhead at hn_ov; omega)⟩
          ⟨outLabel k.val, outLabel_lt k.isLt hn⟩ := fun hi k =>
    eval_connPoly_exactScalarEnv hsum _ _ (hne_sr (.inl hi))
      (hne_sr (.inr (by unfold outLabel; omega)))
  have htol_sm : a ^ 1200 ≤ a ^ 640 / 8 := by
    have h1 : a ^ 560 ≤ 1 / 8 :=
      (hpow_le (by omega : 1 ≤ 560)).trans (by rw [pow_one]; exact ha_sm.trans (by norm_num))
    calc a ^ 1200 = a ^ 640 * a ^ 560 := by rw [← pow_add]
      _ ≤ a ^ 640 * (1 / 8) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hp.a_pos.le 640)
      _ = a ^ 640 / 8 := by ring
  have h4tol_le : 4 * a ^ 1200 ≤ a ^ 480 * a ^ 640 := by
    have h1 : 4 * a ^ 80 ≤ 1 := by
      have : a ^ 80 ≤ (1000000 : ℝ)⁻¹ :=
        (hpow_le (by omega : 1 ≤ 80)).trans (by rw [pow_one]; exact ha_sm)
      linarith
    calc 4 * a ^ 1200 = (4 * a ^ 80) * (a ^ 480 * a ^ 640) := by
          rw [show (1200 : ℕ) = 80 + (480 + 640) by rfl, pow_add, pow_add]; ring
      _ ≤ 1 * (a ^ 480 * a ^ 640) := mul_le_mul_of_nonneg_right h1 (by positivity [hp.a_pos])
      _ = a ^ 480 * a ^ 640 := one_mul _
  have hdiv : ∀ {d : ℝ}, |y (scalarVar (idxScaleE 4)) * d| ≤ y (scalarVar idxW) / 500 →
      |d| ≤ a ^ 1200 := fun hd => by
    rw [hW4] at hd
    exact (abs_le_of_mul_le_div_500 (hsc_pos 4 (by omega)) hd).trans
      (div_500_le (pow_nonneg hp.a_pos.le 1200))
  refine monitorTest_of_res hnn hsum (pow_pos hp.a_pos 640) hut htol_sm h4tol_le ?_ ?_ ?_
  · have hr := hmon _ (List.mem_append.2 (.inl (.head _)))
    simp only [eval_mul, eval_sub, eval_sVar, hconn74 hz hu, hsig] at hr
    exact hdiv hr
  · have hr := hmon _ (List.mem_append.2 (.inl (.tail _ (.head _))))
    simp only [eval_mul, eval_sub, eval_sVar, hconn74 hz ha', hsig] at hr
    exact hdiv hr
  · intro v hv hvA hvU
    rcases htested v hv with hfix | ⟨i, hvi⟩
    · have hneU : v.val ≠ U.val := fun h => hvU (Fin.ext h)
      have hneA : v.val ≠ A.val := fun h => hvA (Fin.ext h)
      have hvlt : v.val < 74 := by
        simp only [coreFixedTested, List.mem_append, List.mem_range, List.mem_singleton] at hfix
        unfold coreU at hfix; omega
      have hr := hmon _ (List.mem_append.2 (.inr (List.mem_map.2
        ⟨v.val, List.mem_filter.2 ⟨hfix, by simp [hneU, hneA]⟩, rfl⟩)))
      simp only [eval_mul, eval_sub, eval_sVar, hconn74 hz hvlt,
        hconn74 ha' hvlt, hsig] at hr
      exact hdiv hr
    · have hr := hout i
      have hv_eq : (⟨outLabel i.val, outLabel_lt i.isLt hn⟩ : Fin n) = v := Fin.ext hvi.symm
      simp only [eval_mul, eval_sub, eval_sVar, hconnOut hz i,
        hconnOut ha' i, hv_eq, hsig] at hr
      exact hdiv hr

private lemma core_monitors {n b g : ℕ} (hn : b + siteMainOverhead ≤ n)
    {H : ℤ} {μ : Setoid (Fin n) → ℝ} (hnn : ∀ π, 0 ≤ μ π) (hsum : ∑ π, μ π = 1)
    {a s : ℝ} (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s)
    (hcore : ∀ R ∈ fixedCoreRows,
      |R.eval (exactScalarEnv g H (pairConn μ))| ≤
        exactScalarEnv g H (pairConn μ) (scalarVar idxW) / 500)
    (hout_rows : ∀ R ∈ dynOutRows b,
      |R.eval (exactScalarEnv g H (pairConn μ))| ≤
        exactScalarEnv g H (pairConn μ) (scalarVar idxW) / 500)
    (outOpt : Option (Fin b)) :
    let pm := outputCore hn outOpt
    (∀ i, |connProb μ (pm.B i) (pm.A i) - a ^ 2| ≤ a ^ 480 / 500) →
    (∀ i, |connProb μ pm.U (pm.A i) - a ^ 128| ≤ a ^ 480 / 500) →
    MonitorTest μ pm.U (pm.A ⟨0, by omega⟩) pm.w pm.testedSet (a ^ 480) ∧
    ∀ k, MonitorTest μ (pm.B k) (pm.A k) (pm.z k) pm.testedSet (a ^ 480) := by
  dsimp only [outputCore]
  intro hBA hUA
  have hn_ov : siteMainOverhead ≤ n := by omega
  set outFin : Option (Fin n) := outOpt.map fun i => ⟨outLabel i.val, outLabel_lt i.isLt hn⟩
  set pm := siteMainCoreData n hn_ov outFin (fun o ho => by
    dsimp only [outFin] at ho
    cases hopt : outOpt with
    | none => rw [hopt] at ho; cases ho
    | some i =>
      rw [hopt] at ho
      simp only [Option.map_some, Option.some.injEq] at ho
      rw [← ho]; dsimp only [outLabel, siteMainOverhead, siteMainCoreCount]; omega)
  have hBl74 : ∀ x : Port18, coreB x < 74 := fun x => (coreB_lt x).trans (by omega)
  have hAl74 : ∀ x : Port18, coreA x < 74 := fun x => (coreA_lt x).trans (by omega)
  have hZl74 : ∀ x : Port18, coreZ x < 74 := fun x => (coreZ_lt x).trans (by omega)
  have hU74 : coreU < 74 := by unfold coreU; omega
  have hW74 : coreW < 74 := by unfold coreW; omega
  -- Tested-set membership splits into `coreFixedTested` or `outLabel i` (`i : Fin b`)
  have htested_cases : ∀ v ∈ pm.testedSet,
      v.val ∈ coreFixedTested ∨ ∃ i : Fin b, v.val = outLabel i.val := by
    intro v hv
    unfold PortMonitorData.testedSet at hv
    simp only [mem_union, mem_image, mem_univ, true_and, mem_singleton] at hv
    rcases hv with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hvL) | rfl
    · exact .inl (mem_coreFixedTested_of_lt54 (by
        dsimp [pm, siteMainCoreData, coreB]; have := i.isLt; simp [Equiv.apply_symm_apply]; omega))
    · exact .inl (mem_coreFixedTested_of_lt54 (by
        dsimp [pm, siteMainCoreData, coreA]; have := i.isLt; simp [Equiv.apply_symm_apply]; omega))
    · exact .inl (mem_coreFixedTested_of_lt54 (by
        dsimp [pm, siteMainCoreData, coreC]; have := i.isLt; simp [Equiv.apply_symm_apply]; omega))
    · dsimp [pm, siteMainCoreData] at hvL
      cases outOpt with
      | none => simp [outFin] at hvL
      | some i =>
        simp only [outFin, Option.map_some, mem_singleton] at hvL
        exact .inr ⟨i, congrArg Fin.val hvL⟩
    · exact .inl mem_coreFixedTested_coreU
  constructor
  · refine core_monitor_of_rows hn hnn hsum ha hp _ _ _ _ hU74 (hAl74 _) hW74 ?_ htested_cases ?_ ?_
    · have ha128 := a_pow_le_inv_million hp (k := 128) (by omega)
      have ha480 := a_pow_le_inv_million hp (k := 480) (by omega)
      linarith only [ha128, ha480, (abs_sub_le_iff.1 (hUA ⟨0, by omega⟩)).1]
    · intro R hR
      apply hcore
      unfold fixedCoreRows; simp only [List.mem_append]
      exact .inl (.inl (.inl (.inr hR)))
    · intro i
      apply hout_rows
      refine List.mem_flatMap.2 ⟨i.val, List.mem_range.2 i.isLt, ?_⟩
      exact List.mem_append.2 (.inr (.head _))
  · intro k
    let x := port18Equiv.symm k
    refine core_monitor_of_rows hn hnn hsum ha hp _ _ _ _ (hBl74 x) (hAl74 x) (hZl74 x) ?_
      htested_cases ?_ ?_
    · have ha2 := a_pow_le_inv_million hp (k := 2) (by omega)
      have ha480 := a_pow_le_inv_million hp (k := 480) (by omega)
      linarith only [ha2, ha480, (abs_sub_le_iff.1 (hBA k)).1]
    · intro R hR
      apply hcore
      unfold fixedCoreRows; simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl (List.mem_flatMap.2 ⟨x, mem_allPorts18 x, hR⟩))))
    · intro i
      apply hout_rows
      refine List.mem_flatMap.2 ⟨i.val, List.mem_range.2 i.isLt, ?_⟩
      exact List.mem_append.2 (.inl (List.mem_map.2 ⟨x, mem_allPorts18 x, rfl⟩))

/-- Extract `PortMonitorData.PairTests` (tolerance `a ^ 480`), guard/switch rate calibrations, and
output complementarity for `siteMainCoreData` with optional output terminal `outLabel i` (`i < b`).
-/
theorem corePairTests_of_row_bounds {n b g : ℕ} (hn : b + siteMainOverhead ≤ n)
    {H : ℤ} {μ : Setoid (Fin n) → ℝ} (hnn : ∀ π, 0 ≤ μ π) (hsum : ∑ π, μ π = 1)
    {a s : ℝ} (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s)
    (hcore : ∀ R ∈ fixedCoreRows,
      |R.eval (exactScalarEnv g H (pairConn μ))| ≤
        exactScalarEnv g H (pairConn μ) (scalarVar idxW) / 500)
    (hout_rows : ∀ R ∈ dynOutRows b,
      |R.eval (exactScalarEnv g H (pairConn μ))| ≤
        exactScalarEnv g H (pairConn μ) (scalarVar idxW) / 500)
    (outOpt : Option (Fin b)) :
    let pm := outputCore hn outOpt
    pm.PairTests (by omega) μ (a ^ 480) ∧
    (∀ i : Fin 18, |connProb μ (pm.B i) (pm.A i) - a ^ 2| ≤ a ^ 480 / 500) ∧
    |connProb μ pm.U (pm.A ⟨0, by omega⟩) - a ^ 128| ≤ a ^ 480 / 500 ∧
    (∀ i : Fin b,
      |connProb μ ⟨coreB outPortX0, coreB_lt_n hn _⟩
          ⟨outLabel i.val, outLabel_lt i.isLt hn⟩ +
        connProb μ ⟨coreB outPortY0, coreB_lt_n hn _⟩
          ⟨outLabel i.val, outLabel_lt i.isLt hn⟩ - a ^ 2| ≤ a ^ 3 / 500) := by
  intro pm
  obtain ⟨hBA, hBC, hAC, hUA, hUB⟩ := core_calibration hn hsum ha hp hcore outOpt
  obtain ⟨hmon_w, hmon_z⟩ := core_monitors hn hnn hsum ha hp hcore hout_rows outOpt hBA hUA
  have hn_ov : siteMainOverhead ≤ n := by omega
  set y := exactScalarEnv g H (pairConn μ)
  set s0 := pairConn μ (scalarVar idxS); set x0 := pairConn μ (scalarVar idxX)
  have hpow_le : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → a ^ k₂ ≤ a ^ k₁ := fun h =>
    pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le h
  have hy_idx : ∀ k < siteMainUsedScalars, y (scalarVar k) = exactScalarVal g H s0 x0 k :=
    fun k hk => exactScalarEnv_scalarVar g H (pairConn μ) hk
  have hsc_pos : ∀ i < 8, 0 < y (scalarVar (idxScaleE i)) := fun i hi => by
    rw [hy_idx _ (by unfold idxScaleE siteMainUsedScalars; omega),
      exactScalarVal_idxScaleE g H s0 x0 hi, ← ha]
    exact mul_pos (pow_pos (sq_pos_of_pos hp.a_pos) g) (pow_pos hp.a_pos _)
  have hW_e : ∀ i e : ℕ, (hi : i < 8) → aTargetExp ⟨i + 5, by omega⟩ + e = siteMainM →
      y (scalarVar idxW) = y (scalarVar (idxScaleE i)) * a ^ e := fun i e hi hs => by
    rw [hy_idx idxW (by unfold idxW siteMainUsedScalars; omega),
      hy_idx (idxScaleE i) (by unfold idxScaleE siteMainUsedScalars; omega), ha]
    exact exactScalarVal_idxW_eq_scaleE_mul hi hs
  have hq : y (scalarVar idxQCore) = a ^ 128 := by
    rw [hy_idx _ (by simp only [idxQCore, idxAPow2, siteMainUsedScalars]; norm_num),
      exactScalarVal_idxQCore, ha]
  have ht : y (scalarVar idxT) = a ^ 2 := by
    rw [hy_idx _ (by unfold idxT siteMainUsedScalars; omega), exactScalarVal_idxT, ha]
  have h1mt2 : y (scalarVar (idxOneMinusTPow 1)) = (1 - a ^ 2) ^ 2 := by
    rw [hy_idx _ (by unfold idxOneMinusTPow siteMainUsedScalars; omega),
      exactScalarVal_idxOneMinusTPow g H s0 x0 (k := 1) (by omega), ha]
  have hW2 := hW_e 2 480 (by omega) (by have := siteMainM_ge_48M; dsimp [aTargetExp]; omega)
  have hW1 := hW_e 1 3 (by omega) (by have := siteMainM_ge_48M; dsimp [aTargetExp]; omega)
  have hne_sr : ∀ {v : ℕ}, (v < 74 ∨ siteMainOverhead ≤ v) → v ≠ scalarRoot := by
    intro v hv; have := scalarBase_ge_coreCount; have := scalarBase_add_leaves_lt_overhead
    unfold scalarRoot siteMainCoreCount siteMainScalarLeaves at *; omega
  have hconn74 : ∀ {i j : ℕ} (hi : i < 74) (hj : j < 74),
      (connPoly i j).eval y =
        connProb μ ⟨i, hi.trans_le (by unfold siteMainOverhead at hn_ov; omega)⟩
          ⟨j, hj.trans_le (by unfold siteMainOverhead at hn_ov; omega)⟩ := fun hi hj =>
    eval_connPoly_exactScalarEnv hsum _ _ (hne_sr (.inl hi)) (hne_sr (.inl hj))
  have hconnOut : ∀ {i : ℕ} (hi : i < 74) (k : Fin b),
      (connPoly i (outLabel k.val)).eval y =
        connProb μ ⟨i, hi.trans_le (by unfold siteMainOverhead at hn_ov; omega)⟩
          ⟨outLabel k.val, outLabel_lt k.isLt hn⟩ := fun hi k =>
    eval_connPoly_exactScalarEnv hsum _ _ (hne_sr (.inl hi))
      (hne_sr (.inr (by unfold outLabel; omega)))
  have hBl74 : ∀ x : Port18, coreB x < 74 := fun x => (coreB_lt x).trans (by omega)
  have hAl74 : ∀ x : Port18, coreA x < 74 := fun x => (coreA_lt x).trans (by omega)
  -- PairTests
  refine ⟨?_, hBA, hUA ⟨0, by omega⟩, ?_⟩
  · set q := connProb μ pm.U (pm.A ⟨0, by omega⟩)
    have hq_err : |q - a ^ 128| ≤ a ^ 480 / 500 := hUA ⟨0, by omega⟩
    have hq_pos : 0 < q := by
      have h1 : a ^ 480 ≤ a ^ 128 := hpow_le (by omega)
      have h2 := (abs_sub_le_iff.1 hq_err).2
      linarith [pow_pos hp.a_pos 128]
    refine ⟨hq_pos, hmon_w, hmon_z, fun i => ?_, fun i j hij => ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 := abs_sub_le (connProb μ (pm.B i) (pm.C i)) (a ^ 2) (connProb μ (pm.B i) (pm.A i))
        rw [abs_sub_comm (a ^ 2)] at h1; linarith [hBC i, hBA i, pow_nonneg hp.a_pos.le 480]
      · have h1 := abs_sub_le (connProb μ (pm.A i) (pm.C i)) (a ^ 2) (connProb μ (pm.B i) (pm.A i))
        rw [abs_sub_comm (a ^ 2)] at h1; linarith [hAC i, hBA i, pow_nonneg hp.a_pos.le 480]
      · have h1 := abs_sub_le (connProb μ pm.U (pm.A i)) (a ^ 128) q
        rw [abs_sub_comm (a ^ 128)] at h1; linarith [hUA i, hq_err, pow_nonneg hp.a_pos.le 480]
      · set ti := connProb μ (pm.B i) (pm.A i)
        have hti_mem : ti ∈ Set.Icc (0 : ℝ) 1 := ⟨lawProb_nonneg hnn _, lawProb_le_one hnn hsum _⟩
        have hqti : |q * ti - a ^ 128 * a ^ 2| ≤ 2 * (a ^ 480 / 500) := by
          rw [show q * ti - a ^ 128 * a ^ 2 = (q - a ^ 128) * ti + a ^ 128 * (ti - a ^ 2) by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hti_mem.1, abs_of_nonneg (pow_nonneg hp.a_pos.le 128)]
          have h1 : |q - a ^ 128| * ti ≤ a ^ 480 / 500 :=
            (mul_le_of_le_one_right (abs_nonneg _) hti_mem.2).trans hq_err
          have h2 : a ^ 128 * |ti - a ^ 2| ≤ a ^ 480 / 500 :=
            (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hp.a_pos.le hp.a_lt_one.le)).trans
              (hBA i)
          linarith
        have htri := abs_sub_le (connProb μ pm.U (pm.B i)) (a ^ 128 * a ^ 2) (q * ti)
        rw [abs_sub_comm (a ^ 128 * a ^ 2)] at htri
        linarith [hUB i, pow_nonneg hp.a_pos.le 480]
    · set xi := port18Equiv.symm i; set xj := port18Equiv.symm j
      set ti := connProb μ (pm.B i) (pm.A i); set tj := connProb μ (pm.B j) (pm.A j)
      have hmem : PolyList.sub (PolyList.mul (sVar (idxScaleE 2))
            (((PolyList.sub (PolyList.sub (connPoly (coreA xi) (coreA xj)) (connPoly (coreA xi)
              (coreB xj)))
              (connPoly (coreB xi) (coreA xj))) ++ (connPoly (coreB xi) (coreB xj)))))
          (PolyList.mul (PolyList.mul (sVar (idxScaleE 2)) (sVar idxQCore)) (sVar
            (idxOneMinusTPow 1))) ∈
          fixedCoreRows := by
        unfold fixedCoreRows; simp only [List.mem_append]
        exact .inr (List.mem_flatMap.2 ⟨i, List.mem_finRange _,
          List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_finRange _, by simp [hij]⟩, rfl⟩⟩)
      have hr := hcore _ hmem
      simp only [eval_sub, eval_mul, eval_append, eval_sVar,
        hconn74 (hAl74 _) (hAl74 _), hconn74 (hAl74 _) (hBl74 _),
        hconn74 (hBl74 _) (hAl74 _), hconn74 (hBl74 _) (hBl74 _),
        hq, h1mt2, hW2] at hr
      change |y (scalarVar (idxScaleE 2)) * (connProb μ (pm.A i) (pm.A j) -
          connProb μ (pm.A i) (pm.B j) - connProb μ (pm.B i) (pm.A j) +
          connProb μ (pm.B i) (pm.B j)) -
          y (scalarVar (idxScaleE 2)) * a ^ 128 * (1 - a ^ 2) ^ 2| ≤
        y (scalarVar (idxScaleE 2)) * a ^ 480 / 500 at hr
      rw [show y (scalarVar (idxScaleE 2)) * (connProb μ (pm.A i) (pm.A j) -
            connProb μ (pm.A i) (pm.B j) - connProb μ (pm.B i) (pm.A j) +
            connProb μ (pm.B i) (pm.B j)) -
          y (scalarVar (idxScaleE 2)) * a ^ 128 * (1 - a ^ 2) ^ 2 =
          y (scalarVar (idxScaleE 2)) * ((connProb μ (pm.A i) (pm.A j) -
            connProb μ (pm.A i) (pm.B j) - connProb μ (pm.B i) (pm.A j) +
            connProb μ (pm.B i) (pm.B j)) - a ^ 128 * (1 - a ^ 2) ^ 2) by ring] at hr
      have halt := abs_le_of_mul_le_div_500 (hsc_pos 2 (by omega)) hr
      have hti_mem : 1 - ti ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [show ti ≤ 1 from lawProb_le_one hnn hsum _],
         by linarith [show 0 ≤ ti from lawProb_nonneg hnn _]⟩
      have htj_mem : 1 - tj ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [show tj ≤ 1 from lawProb_le_one hnn hsum _],
         by linarith [show 0 ≤ tj from lawProb_nonneg hnn _]⟩
      have h1mt_mem : 1 - a ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hp.t_lt_one], by linarith [hp.t_pos]⟩
      have hqdiff : |q * (1 - ti) * (1 - tj) - a ^ 128 * (1 - a ^ 2) ^ 2| ≤ 3 *
          (a ^ 480 / 500) := by
        rw [show q * (1 - ti) * (1 - tj) - a ^ 128 * (1 - a ^ 2) ^ 2 =
          (q - a ^ 128) * ((1 - ti) * (1 - tj)) +
          a ^ 128 * ((a ^ 2 - ti) * (1 - tj) + (1 - a ^ 2) * (a ^ 2 - tj)) by ring]
        refine (abs_add_le _ _).trans ?_
        have hp1 : (1 - ti) * (1 - tj) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hti_mem.1 htj_mem.1,
           (mul_le_mul_of_nonneg_left htj_mem.2 hti_mem.1).trans (by linarith [hti_mem.2])⟩
        have h1 : |(q - a ^ 128) * ((1 - ti) * (1 - tj))| ≤ a ^ 480 / 500 := by
          rw [abs_mul, abs_of_nonneg hp1.1]
          exact (mul_le_of_le_one_right (abs_nonneg _) hp1.2).trans hq_err
        have h2 : |a ^ 128 * ((a ^ 2 - ti) * (1 - tj) + (1 - a ^ 2) * (a ^ 2 - tj))| ≤
            2 * (a ^ 480 / 500) := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hp.a_pos.le 128)]
          refine (mul_le_of_le_one_left (abs_nonneg _)
            (pow_le_one₀ hp.a_pos.le hp.a_lt_one.le)).trans ((abs_add_le _ _).trans ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg htj_mem.1, abs_of_nonneg h1mt_mem.1,
            abs_sub_comm (a ^ 2) ti, abs_sub_comm (a ^ 2) tj]
          have h2a := (mul_le_of_le_one_right (abs_nonneg _) htj_mem.2).trans (hBA i)
          have h2b := (mul_le_of_le_one_left (abs_nonneg _) h1mt_mem.2).trans (hBA j)
          linarith
        linarith
      linarith [(abs_sub_le_iff.1 halt).1, (abs_sub_le_iff.1 hqdiff).2,
        pow_nonneg hp.a_pos.le 480]
  · intro i
    have hmem : PolyList.mul (sVar (idxScaleE 1))
        (PolyList.sub (((connPoly (coreB outPortX0) (outLabel i.val)) ++ (connPoly (coreB outPortY0)
          (outLabel i.val)))) (sVar idxT)) ∈ dynOutRows b := by
      unfold dynOutRows
      refine List.mem_flatMap.2 ⟨i.val, List.mem_range.2 i.isLt, ?_⟩
      unfold dynOutRowsOne; simp
    have hr := hout_rows _ hmem
    simp only [eval_mul, eval_sub, eval_append, eval_sVar, hconnOut (hBl74 _) i, ht, hW1] at hr
    exact abs_le_of_mul_le_div_500 (hsc_pos 1 (by omega)) hr

end Percolation.SiteMain
