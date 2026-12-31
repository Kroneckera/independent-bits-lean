/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.FixedBias.MixedRuler.Defs
public import Percolation.Undecidability.Lattice.Statements
public import Percolation.Undecidability.Syntax.PairLabels

/-!
# Degree and labels of the mixed ruler

Outline: `GUIDE.md` §10.17. The common denominator is linear in the pair readings.
The two homogeneous tests have degrees at most `max g 3` and `1`, respectively.
-/

@[expose] public section

open PosetLaws

namespace Percolation.Lattice.MixedRuler

private theorem degree_sPoly_le : sPoly.degree ≤ 1 := by
  simp [sPoly, tAY, tBZ, tAZ, tBY]

private theorem degree_wPoly_le (i : ℕ) : (wPoly i).degree ≤ 1 := by
  simp [wPoly, tXZ, tXY, tAZ, tAY]

private theorem degree_prod_linear {l : List ℕ} {f : ℕ → PolyList (ℕ × ℕ)}
    (hf : ∀ i, (f i).degree ≤ 1) : (PolyList.prod (l.map f)).degree ≤ l.length := by
  refine (PolyList.degree_prod_le _).trans ?_
  refine (List.sum_le_length_nsmul _ 1 fun m hm => ?_).trans_eq (by simp)
  rw [List.map_map] at hm
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hm
  exact hf i

private theorem degree_pPoly_le (b : ℕ) : (pPoly b).degree ≤ b :=
  (degree_prod_linear (l := List.range b) (f := tAX) (fun _ => le_rfl)).trans_eq List.length_range

private theorem degree_p'Poly_le (b : ℕ) : (p'Poly b).degree ≤ b :=
  (degree_prod_linear (l := List.range b) (f := tBX) (fun _ => le_rfl)).trans_eq List.length_range

private theorem degree_qPoly_le (b : ℕ) : (qPoly b).degree ≤ b := by
  rw [qPoly, PolyList.degree_append]
  exact max_le (degree_pPoly_le b) (degree_p'Poly_le b)

private theorem degree_argPoly_le (param : MixedRulerParam) (b i : ℕ) :
    (argPoly param b i).degree ≤ 1 := by
  rw [argPoly, PolyList.degree_append]
  refine max_le ?_ ?_
  · rw [PolyList.degree_smul]; exact degree_wPoly_le i
  · rw [PolyList.degree_smul]; exact degree_sPoly_le

private theorem degree_gHomPoly_le (param : MixedRulerParam) (b g : ℕ) {D : PolyList ℕ}
    (hg : D.degree ≤ g) : (gHomPoly param b g D).degree ≤ max g 3 := by
  refine PolyList.degree_flatMap_le fun t ht => ?_
  rw [PolyList.degree_smul]
  have hlen : t.2.length ≤ max g 3 := ((PolyList.degree_le_iff.1 hg) t ht).trans (le_max_left g 3)
  have h1 : (PolyList.pow sPoly (max g 3 - t.2.length)).degree ≤ max g 3 - t.2.length :=
    (PolyList.degree_pow_le _ _).trans
      ((Nat.mul_le_mul_left _ degree_sPoly_le).trans_eq (mul_one _))
  have h2 := degree_prod_linear (l := t.2) (degree_argPoly_le param b)
  exact (PolyList.degree_mul_le _ _).trans ((add_le_add h1 h2).trans_eq (Nat.sub_add_cancel hlen))

private theorem degree_jHomPoly_le (param : MixedRulerParam) (b : ℕ) :
    (jHomPoly param b).degree ≤ 1 := by
  unfold jHomPoly
  dsimp only
  rw [PolyList.degree_sub]
  refine max_le (PolyList.degree_flatMap_le fun i _ => ?_) ?_
  · rw [PolyList.degree_smul, PolyList.degree_sub, PolyList.degree_smul]
    exact max_le (degree_wPoly_le i) degree_sPoly_le
  · simp only [PolyList.degree_smul, PolyList.degree_append, PolyList.degree_sub,
      tAY, tAZ, PolyList.degree_var]
    exact max_le degree_sPoly_le (by decide)

private theorem degree_xSumPoly_le (b : ℕ) : (xSumPoly b).degree ≤ 4 := by
  refine PolyList.degree_flatMap_le fun i _ => ?_
  simpa [tXY, tAY] using PolyList.degree_pow_le ((tXY i).sub tAY) 4

/-- **Degree bound of `mixedRulerPoly`**: at most `b + 2 * max g 3 + 4`, independent of `p` and of
the coefficients of `D`. -/
theorem degree_mixedRulerPoly_le (param : MixedRulerParam) (b g : ℕ) {D : PolyList ℕ}
    (hg : D.degree ≤ g) :
    (mixedRulerPoly param b g D).degree ≤ b + 2 * max g 3 + 4 := by
  set l := max g 3
  have hl3 : 3 ≤ l := le_max_right g 3
  have hs : sPoly.degree ≤ 1 := degree_sPoly_le
  have hpow_s : ∀ k, (PolyList.pow sPoly k).degree ≤ k := fun k =>
    (PolyList.degree_pow_le _ _).trans ((Nat.mul_le_mul_left k hs).trans_eq (mul_one k))
  have ha2 : (PolyList.pow tAY 2).degree ≤ 2 := by
    simpa [tAY] using PolyList.degree_pow_le tAY 2
  have hQ : (qPoly b).degree ≤ b := degree_qPoly_le b
  have hQa2 : (PolyList.mul (qPoly b) (PolyList.pow tAY 2)).degree ≤ b + 2 :=
    (PolyList.degree_mul_le _ _).trans (add_le_add hQ ha2)
  have hQa2s2l : (PolyList.mul (PolyList.mul (qPoly b) (PolyList.pow tAY 2))
      (PolyList.pow sPoly (2 * l))).degree ≤ b + 2 + 2 * l :=
    (PolyList.degree_mul_le _ _).trans (add_le_add hQa2 (hpow_s _))
  unfold mixedRulerPoly anchorPenalty ratioPenalty arithmeticReward
  dsimp only
  simp only [PolyList.degree_append, PolyList.degree_smul, max_le_iff]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · have herr (e : ℕ × ℕ) :
        (PolyList.pow (((PolyList.var e).smul param.unitApprox.den).sub
          (.const param.unitApprox.num)) 2).degree ≤ 2 := by
      refine (PolyList.degree_pow_le _ _).trans ?_
      simp
    refine (PolyList.degree_mul_le _ _).trans ?_
    rw [PolyList.degree_append]
    exact (add_le_add hQa2s2l (max_le (herr (0, 1)) (herr (2, 3)))).trans (by omega)
  · exact (PolyList.degree_mul_le _ _).trans ((add_le_add hQa2s2l ha2).trans (by omega))
  · exact (hpow_s (2 * l + 2)).trans (by omega)
  · have hduv (e : ℕ × ℕ) : (PolyList.pow ((PolyList.var e).sub tAY) 8).degree ≤ 8 := by
      refine (PolyList.degree_pow_le _ _).trans ?_
      simp [tAY]
    have hQs := (PolyList.degree_mul_le (qPoly b) (PolyList.pow sPoly (2 * l - 6))).trans
      (add_le_add hQ (hpow_s _))
    refine (PolyList.degree_mul_le _ _).trans ?_
    rw [PolyList.degree_append]
    exact (add_le_add hQs (max_le (hduv (0, 3)) (hduv (1, 2)))).trans (by omega)
  · have hQs := (PolyList.degree_mul_le (qPoly b) (PolyList.pow sPoly (2 * l - 2))).trans
      (add_le_add hQ (hpow_s _))
    exact (PolyList.degree_mul_le _ _).trans
      ((add_le_add hQs (degree_xSumPoly_le b)).trans (by omega))
  · have hg2 : (PolyList.pow (gHomPoly param b g D) 2).degree ≤ 2 * l :=
      (PolyList.degree_pow_le _ _).trans (Nat.mul_le_mul_left 2 (degree_gHomPoly_le param b g hg))
    exact (PolyList.degree_mul_le _ _).trans ((add_le_add hQa2 hg2).trans (by omega))
  · have hj2 : (PolyList.pow (jHomPoly param b) 2).degree ≤ 2 :=
      (PolyList.degree_pow_le _ _).trans (Nat.mul_le_mul_left 2 (degree_jHomPoly_le param b))
    have hQs := (PolyList.degree_mul_le _ (PolyList.pow sPoly (2 * l - 2))).trans
      (add_le_add hQa2 (hpow_s _))
    exact (PolyList.degree_mul_le _ _).trans ((add_le_add hQs hj2).trans (by omega))
  · have hrew : (((p'Poly b).smul param.signThresh.den).sub
        ((pPoly b).smul param.signThresh.num)).degree ≤ b := by
      rw [PolyList.degree_sub, PolyList.degree_smul, PolyList.degree_smul]
      exact max_le (degree_p'Poly_le b) (degree_pPoly_le b)
    have ha2s := (PolyList.degree_mul_le _ _).trans (add_le_add ha2 (hpow_s (2 * l)))
    exact (PolyList.degree_mul_le _ _).trans ((add_le_add ha2s hrew).trans (by omega))

/-- **Label bound of `mixedRulerPoly`**: uses only pairs `i < j < b + 4`. -/
theorem usesLabels_mixedRulerPoly (param : MixedRulerParam) (b g : ℕ) {D : PolyList ℕ}
    (hD : D.UsesOnly {i | i < b}) :
    UsesLabels (b + 4) (mixedRulerPoly param b g D) := by
  change PolyList.UsesOnly (labelPairs (b + 4)) (mixedRulerPoly param b g D)
  have hv : ∀ {i j : ℕ}, i < j → j < b + 4 → (PolyList.var (i, j)).UsesOnly (labelPairs (b + 4)) :=
    fun hij hj => PolyList.usesOnly_var ⟨hij, hj⟩
  have hAB : tAB.UsesOnly (labelPairs (b + 4)) := hv (by omega) (by omega)
  have hAY : tAY.UsesOnly (labelPairs (b + 4)) := hv (by omega) (by omega)
  have hAZ : tAZ.UsesOnly (labelPairs (b + 4)) := hv (by omega) (by omega)
  have hBY : tBY.UsesOnly (labelPairs (b + 4)) := hv (by omega) (by omega)
  have hBZ : tBZ.UsesOnly (labelPairs (b + 4)) := hv (by omega) (by omega)
  have hYZ : tYZ.UsesOnly (labelPairs (b + 4)) := hv (by omega) (by omega)
  have hAX : ∀ i < b, (tAX i).UsesOnly (labelPairs (b + 4)) := fun i hi => hv (by omega) (by omega)
  have hBX : ∀ i < b, (tBX i).UsesOnly (labelPairs (b + 4)) := fun i hi => hv (by omega) (by omega)
  have hXY : ∀ i < b, (tXY i).UsesOnly (labelPairs (b + 4)) := fun i hi => hv (by omega) (by omega)
  have hXZ : ∀ i < b, (tXZ i).UsesOnly (labelPairs (b + 4)) := fun i hi => hv (by omega) (by omega)
  have hs : sPoly.UsesOnly (labelPairs (b + 4)) := ((hAY.append hBZ).sub hAZ).sub hBY
  have hw : ∀ i < b, (wPoly i).UsesOnly (labelPairs (b + 4)) := fun i hi =>
    (((hXZ i hi).sub (hXY i hi)).sub hAZ).append hAY
  have hP : (pPoly b).UsesOnly (labelPairs (b + 4)) :=
    PolyList.usesOnly_prod (List.forall_mem_map.2 fun i hi => hAX i (List.mem_range.1 hi))
  have hP' : (p'Poly b).UsesOnly (labelPairs (b + 4)) :=
    PolyList.usesOnly_prod (List.forall_mem_map.2 fun i hi => hBX i (List.mem_range.1 hi))
  have hQ : (qPoly b).UsesOnly (labelPairs (b + 4)) := hP.append hP'
  have harg : ∀ i < b, (argPoly param b i).UsesOnly (labelPairs (b + 4)) := fun i hi =>
    ((hw i hi).smul _).append (hs.smul _)
  have hg : (gHomPoly param b g D).UsesOnly (labelPairs (b + 4)) :=
    PolyList.usesOnly_flatMap fun t ht =>
      ((hs.pow _).mul (PolyList.usesOnly_prod (List.forall_mem_map.2 fun i hi =>
        harg i (hD t ht i hi)))).smul _
  have hj : (jHomPoly param b).UsesOnly (labelPairs (b + 4)) :=
    PolyList.UsesOnly.sub (PolyList.usesOnly_flatMap fun i hi =>
      (PolyList.UsesOnly.sub (hw i (List.mem_range.1 hi)) (hs.smul _)).smul _)
      ((PolyList.UsesOnly.append hs ((PolyList.UsesOnly.sub hAZ hAY).smul _)).smul _)
  have hx : (xSumPoly b).UsesOnly (labelPairs (b + 4)) :=
    PolyList.usesOnly_flatMap fun i hi => ((hXY i (List.mem_range.1 hi)).sub hAY).pow 4
  have ha2 := hAY.pow 2
  have hs2l := hs.pow (2 * max g 3)
  have hQa2 := hQ.mul ha2
  have hQa2s2l := hQa2.mul hs2l
  unfold mixedRulerPoly anchorPenalty ratioPenalty arithmeticReward
  dsimp only
  have hab := (hAB.smul param.unitApprox.den).sub (PolyList.usesOnly_const param.unitApprox.num)
  have hyz := (hYZ.smul param.unitApprox.den).sub (PolyList.usesOnly_const param.unitApprox.num)
  have hduv := ((hAZ.sub hAY).pow 8).append ((hBY.sub hAY).pow 8)
  refine PolyList.UsesOnly.append (PolyList.UsesOnly.append ?_ ?_) ?_
  · exact (((hQa2s2l.mul ((hab.pow 2).append (hyz.pow 2))).smul _).append
      ((hQa2s2l.mul ha2).smul _)).append ((hs.pow _).smul _)
  · exact (((hQ.mul (hs.pow _)).mul hduv).smul _).append (((hQ.mul (hs.pow _)).mul hx).smul _)
  · exact (((hQa2.mul (hg.pow 2)).smul _).append
      (((hQa2.mul (hs.pow _)).mul (hj.pow 2)).smul _)).append
        (((ha2.mul hs2l).mul ((hP'.smul _).sub (hP.smul _))).smul _)

end Percolation.Lattice.MixedRuler
