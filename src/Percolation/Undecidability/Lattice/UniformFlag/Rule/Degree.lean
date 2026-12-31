/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Tests

/-!
# Degree and label budget of the substitution rule

Outline: `GUIDE.md` §10.18. Clearing all denominators costs at most the number of inputs per
degree. The coefficient height affects only constants inside logarithmic tests, so the degree
bound is independent of the coefficients.
-/

@[expose] public section

open Filter Finset PosetLaws

namespace Percolation.Lattice.UniformFlag

/-- Degree of `intCheckPoly d b` is at most `arithDeg d b g`. -/
theorem degree_intCheckPoly_le (d b g : ℕ) : (intCheckPoly d b).degree ≤ arithDeg d b g := by
  unfold intCheckPoly arithDeg
  rw [PolyList.degree_sub]
  refine max_le (by rw [PolyList.degree_var]; unfold intExp; omega) ?_
  refine PolyList.degree_flatMap_le fun i _ => ?_
  rw [PolyList.degree_smul]
  refine (PolyList.degree_pow_le (.var i) (intExp d b)).trans ?_
  rw [PolyList.degree_var, mul_one]
  exact le_max_left _ _

/-- `intCheckPoly d b` uses only unknowns `< b + 3`. -/
theorem usesOnly_intCheckPoly (d b : ℕ) : (intCheckPoly d b).UsesOnly {i | i < b + 3} := by
  unfold intCheckPoly
  refine (PolyList.usesOnly_var (show b + 2 < b + 3 by omega)).sub
    (PolyList.usesOnly_flatMap fun i hi => ?_)
  exact ((PolyList.usesOnly_var
    (show i < b + 3 by have := List.mem_range.1 hi; omega)).pow _).smul _

/-- Degree of `multPoly b i` is at most `1`. -/
private theorem degree_multPoly_le (b i : ℕ) : (multPoly b i).degree ≤ 1 := by
  unfold multPoly
  rw [PolyList.degree_append, PolyList.degree_const, PolyList.degree_smul, PolyList.degree_var]
  omega

/-- `multPoly b i` uses only unknown `b` (`< b + 1`). -/
private theorem usesOnly_multPoly_succ (b i : ℕ) : (multPoly b i).UsesOnly {j | j < b + 1} :=
  (PolyList.usesOnly_const 1).append
    ((PolyList.usesOnly_var (show b < b + 1 by omega)).smul _)


private theorem degree_commonFactor_le (b : ℕ) : (commonFactor b).degree ≤ b := by
  refine (PolyList.degree_prod_le _).trans ?_
  refine (List.sum_le_length_nsmul _ 1 fun m hm => ?_).trans_eq (by simp)
  rw [List.map_map, List.mem_map] at hm
  obtain ⟨i, _, rfl⟩ := hm
  exact degree_multPoly_le b i

private theorem usesOnly_commonFactor (b : ℕ) : (commonFactor b).UsesOnly {j | j < b + 1} :=
  PolyList.usesOnly_prod (List.forall_mem_map.2 fun i _ => usesOnly_multPoly_succ b i)

private theorem usesOnly_clearedVar {b i : ℕ} (hi : i < b) :
    (clearedVar b i).UsesOnly {j | j < b + 1} := by
  refine (PolyList.usesOnly_var (Nat.lt_succ_of_lt hi)).mul
    (PolyList.usesOnly_prod (List.forall_mem_map.2 fun j _ => ?_))
  split_ifs
  · exact PolyList.usesOnly_const 1
  · exact usesOnly_multPoly_succ b j

/-- Only the original inputs and the multiplier variable are used by the cleared target. -/
theorem usesOnly_clearedTargetPoly_succ {b g : ℕ} {P : PolyList ℕ}
    (hP : P.UsesOnly {i | i < b}) : (clearedTargetPoly b g P).UsesOnly {i | i < b + 1} := by
  refine PolyList.usesOnly_flatMap fun t ht => ?_
  exact (((usesOnly_commonFactor b).pow _).mul (PolyList.usesOnly_prod
    (List.forall_mem_map.2 fun i hi => usesOnly_clearedVar (hP t ht i hi)))).smul _

/-- The cofactor identity does not involve the last (power-sum) variable. -/
theorem usesOnly_coprimeCheckPoly (b : ℕ) : (coprimeCheckPoly b).UsesOnly {i | i < b + 2} := by
  have hsub : {i : ℕ | i < b + 1} ⊆ {i | i < b + 2} := fun _ hi => Nat.lt_succ_of_lt hi
  refine ((PolyList.usesOnly_var (Nat.lt_succ_self (b + 1))).mul
    ((usesOnly_commonFactor b).mono hsub)).sub (PolyList.usesOnly_flatMap fun i hi => ?_)
  exact (usesOnly_clearedVar (List.mem_range.mp hi)).mono hsub

private theorem degree_clearedVar_le {b i : ℕ} (hi : i < b) : (clearedVar b i).degree ≤ b := by
  refine (PolyList.degree_mul_le _ _).trans ?_
  rw [PolyList.degree_var]
  have hpi := PolyList.degree_prod_le ((List.range b).map fun j =>
    if j = i then .const 1 else multPoly b j)
  rw [List.map_map, List.sum_map_range, ← add_sum_erase _ _ (mem_range.mpr hi)] at hpi
  have hsum : ∑ j ∈ (range b).erase i,
      (if j = i then (PolyList.const 1 : PolyList ℕ) else multPoly b j).degree ≤ b - 1 := by
    refine (sum_le_card_nsmul _ _ 1 fun j hj => ?_).trans_eq ?_
    · rw [ite_eq_right (mem_erase.mp hj).1]; exact degree_multPoly_le b j
    · rw [smul_eq_mul, mul_one, card_erase_of_mem (mem_range.mpr hi), card_range]
  simp only [Function.comp_apply, ↓reduceIte, PolyList.degree_const, zero_add] at hpi
  have := hpi.trans hsum
  omega

/-- The cofactor check satisfies the common arithmetic degree bound. -/
theorem degree_coprimeCheckPoly_le (d b g : ℕ) : (coprimeCheckPoly b).degree ≤ arithDeg d b g := by
  refine le_trans ?_ ((le_max_left (b + 1) _).trans (le_max_right _ _))
  rw [coprimeCheckPoly, PolyList.degree_sub]
  refine max_le ((PolyList.degree_mul_le _ _).trans ?_) (PolyList.degree_flatMap_le ?_)
  · rw [PolyList.degree_var, add_comm]; exact Nat.add_le_add_right (degree_commonFactor_le b) 1
  · exact fun i hi => Nat.le_succ_of_le (degree_clearedVar_le (List.mem_range.mp hi))

/-- The homogenized target satisfies the common arithmetic degree bound. -/
theorem degree_clearedTargetPoly_le (d b g : ℕ) {P : PolyList ℕ} (hP : P.UsesOnly {i | i < b})
    (hg : P.degree ≤ g) : (clearedTargetPoly b g P).degree ≤ arithDeg d b g := by
  refine PolyList.degree_flatMap_le fun t ht => ?_
  rw [PolyList.degree_smul]
  have hlen := PolyList.degree_le_iff.mp hg t ht
  have h1 : (PolyList.pow (commonFactor b) (g - t.2.length)).degree ≤ (g - t.2.length) * b :=
    (PolyList.degree_pow_le _ _).trans (Nat.mul_le_mul_left _ (degree_commonFactor_le b))
  have h2 : (PolyList.prod (t.2.map (clearedVar b))).degree ≤ t.2.length * b := by
    refine (PolyList.degree_prod_le _).trans ?_
    refine (List.sum_le_length_nsmul _ b fun m hm => ?_).trans_eq (by simp)
    rw [List.map_map, List.mem_map] at hm
    obtain ⟨i, hi, rfl⟩ := hm
    exact degree_clearedVar_le (hP t ht i hi)
  refine (PolyList.degree_mul_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← add_mul, Nat.sub_add_cancel hlen, mul_comm]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- The cofactor check fits into the common list of slots. -/
theorem usesOnly_coprimeCheckPoly_slots (b : ℕ) :
    (coprimeCheckPoly b).UsesOnly {i | i < b + 3} :=
  (usesOnly_coprimeCheckPoly b).mono fun _ h => Nat.lt_succ_of_lt h

/-- **Degree bound of `rulePoly`**: independent of the coefficients of `P`. -/
theorem degree_rulePoly_le (ph : ScaleBlock) (cl : ClockBlock) (N d b g : ℕ) {P : PolyList ℕ}
    (hP : P.UsesOnly {i | i < b}) (hg : P.degree ≤ g) :
    (rulePoly ph cl N d b g P).degree ≤ ruleDegree ph cl N d b g := by
  have hscale_deg : ∀ H H' : ℕ,
      (scaleForms ph cl N d H).map LogForm.degreeBound =
        (scaleForms ph cl N d H').map LogForm.degreeBound := by
    intro H H'
    have hconst : ∀ (E : LogForm (ℕ × ℕ)) (c c' : ℚ),
        (E - (N : ℚ) • (.log (.const c) - .log ph.scale)).degreeBound =
          (E - (N : ℚ) • (.log (.const c') - .log ph.scale)).degreeBound := fun E c c' => by
      have hcl : ((N : ℚ) • (.log (.const c) - .log ph.scale) : LogForm (ℕ × ℕ)).clearing =
          ((N : ℚ) • (.log (.const c') - .log ph.scale) : LogForm (ℕ × ℕ)).clearing := rfl
      simp only [LogForm.degreeBound, LogForm.clearing_sub, hcl, LogForm.weight_sub,
        LogForm.weight_smul, LogForm.weight_log, LogForm.size_sub, LogForm.size_smul,
        LogForm.size_log, RatForm.degree_const]
    simp only [scaleForms, scaleFormsRaw, List.map_cons, List.map_append, List.map_map,
      Function.comp_def]
    congr 1; congr 1
    exact List.map_congr_left fun D1 _ => hconst _ _ _
  have h1 : (((scaleForms ph cl N d (arithHeight d b g P)).map LogForm.testPos).map
      RatForm.degree).sum ≤ ((scaleForms ph cl N d 1).map LogForm.degreeBound).sum := by
    rw [← hscale_deg (arithHeight d b g P) 1, List.map_map]
    exact List.sum_le_sum fun E _ => LogForm.degree_testPos_le_degreeBound E
  have hcl_u : (clearedTargetPoly b g P).UsesOnly {i | i < b + 3} :=
    (usesOnly_clearedTargetPoly_succ hP).mono fun _ h => by
      exact show _ < b + 3 by change _ < b + 1 at h; omega
  have hcl_d : (clearedTargetPoly b g P).degree ≤ arithDeg d b g :=
    degree_clearedTargetPoly_le d b g hP hg
  set S_slot :=
    ((List.range (b + 3)).map fun s => (slotForm ph.labels cl.extraLabels d s).degree).sum
  have ha {F : PolyList ℕ} (hu : F.UsesOnly {i | i < b + 3}) (hf : F.degree ≤ arithDeg d b g) :
      (.const ((2 * frameDenom d ^ arithDeg d b g : ℕ) : ℚ) *
        PolyList.comp (b + 3) (arithDeg d b g) F (slotForm ph.labels cl.extraLabels d)).degree ≤
        (arithDeg d b g + 1) * S_slot := by
    refine (RatForm.degree_mul_le _ _).trans ?_
    simpa only [RatForm.degree_const, zero_add] using PolyList.degree_comp_le hu hf
  have ha1 := ha (usesOnly_intCheckPoly d b) (degree_intCheckPoly_le d b g)
  have ha2 := ha (usesOnly_coprimeCheckPoly_slots b) (degree_coprimeCheckPoly_le d b g)
  have ha3 := ha hcl_u hcl_d
  refine (degree_testPoly_le _).trans (Nat.mul_le_mul_left 2 ?_)
  simp only [ruleTests, arithTests, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero] at h1 ⊢
  dsimp only [S_slot] at ha1 ha2 ha3
  unfold slotDegSum
  omega

/-- **Label bound of `rulePoly`**: uses only pairs
`i < j < ruleLabels ph.labels cl.extraLabels d b`. -/
theorem usesLabels_rulePoly (ph : ScaleBlock) (cl : ClockBlock) (N : ℕ) {d b g : ℕ}
    (hd : 2 ≤ d) (hph0 : 1 ≤ ph.labels)
    (hph_t : ∀ r ∈ ph.tests, r.UsesOnly (labelPairs ph.labels))
    (hph_s : ph.scale.UsesOnly (labelPairs ph.labels))
    (hcl_t : ∀ o M, o + cl.extraLabels ≤ M →
      ∀ r ∈ cl.tests o, r.UsesOnly (labelPairs M))
    (hcl_time : ∀ o M, o + cl.extraLabels ≤ M → (cl.time o).UsesOnly (labelPairs M))
    (hcl_dists : ∀ o M, o + cl.extraLabels ≤ M →
      ∀ E ∈ cl.dists o, E.UsesOnly (labelPairs M))
    {P : PolyList ℕ} (hP : P.UsesOnly {i | i < b}) :
    UsesLabels (ruleLabels ph.labels cl.extraLabels d b) (rulePoly ph cl N d b g P) := by
  set nP := ph.labels
  set nC := cl.extraLabels
  set M := ruleLabels nP nC d b
  have hsub_ph : labelPairs nP ⊆ labelPairs M := fun e he =>
    ⟨he.1, he.2.trans_le (by unfold M ruleLabels markOff frameOff; omega)⟩
  have h0 : 0 < M := by unfold M ruleLabels markOff frameOff; omega
  have hc1 : clock1Off nP + nC ≤ M := by unfold M ruleLabels markOff frameOff clock1Off; omega
  have hc2 : clock2Off nP nC + nC ≤ M := by unfold M ruleLabels markOff frameOff clock2Off; omega
  have hu : ∀ j < d, uLabel nP nC j < M := fun j hj => by
    unfold M ruleLabels markOff uLabel frameOff; omega
  have hc : cLabel nP nC d < M := by unfold M ruleLabels markOff cLabel frameOff; omega
  have hy : ∀ i < d, yLabel nP nC d i < M := fun i hi => by
    unfold M ruleLabels markOff yLabel frameOff; omega
  have hy' : ∀ i < d, y'Label nP nC d i < M := fun i hi => by
    unfold M ruleLabels markOff y'Label yLabel frameOff; omega
  have hmk : ∀ k < numMarks d b, markLabel nP nC d k < M := fun k hk => by
    unfold M ruleLabels markLabel; omega
  have hdiv_lt : ∀ s < b + 3, s / d < numMarks d b := fun _ => div_lt_numMarks (by omega)
  have hrF : ∀ i < d, ∀ X < M, (rForm nP nC d i X).UsesOnly (labelPairs M) := fun i hi X hX =>
    (usesOnly_pairVar (hy i hi) hX).div (usesOnly_pairVar (hy i hi) h0)
  have hvF : ∀ i < d, ∀ X < M, (vForm nP nC d i X).UsesOnly (labelPairs M) := fun i hi X hX =>
    ((usesOnly_pairVar (hy' i hi) hX).div
      ((usesOnly_pairVar (hy' i hi) h0).mul (hrF i hi X hX))).sub RatForm.usesOnly_one
  have hslot : ∀ s < b + 3, (slotForm nP nC d s).UsesOnly (labelPairs M) := fun s hs => by
    unfold slotForm slotCoordForm
    have hj : s % d < d := Nat.mod_lt s (by omega)
    have hi : (s % d + d - 1) % d < d := Nat.mod_lt _ (by omega)
    exact (hvF _ hi _ (hmk (s / d) (hdiv_lt s hs))).div (hvF _ hi _ (hu _ hj))
  have hS2 : (cl.time (clock2Off nP nC)).UsesOnly (labelPairs M) := hcl_time _ M hc2
  have hws : ph.scale.UsesOnly (labelPairs M) := hph_s.mono hsub_ph
  refine usesLabels_testPoly ?_
  intro r hr
  simp only [ruleTests, staticTests, List.mem_append, List.mem_map] at hr
  rcases hr with (((((hr | hr) | hr) | hr) | hr) | ⟨E, hE, rfl⟩) | hr
  · exact (hph_t r hr).mono hsub_ph
  · exact hcl_t _ M hc1 r hr
  · exact hcl_t _ M hc2 r hr
  · -- frameTests
    simp only [frameTests, frameTestsRaw, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (⟨j, hj, rfl⟩ | (rfl | rfl | rfl)) | ⟨e, he, rfl | rfl⟩
    · exact hws.div (usesOnly_pairVar h0 (hu j hj))
    · exact (RatForm.usesOnly_one.sub (usesOnly_pairVar (hu 0 (by omega)) h0)).neZero
    · exact (RatForm.usesOnly_one.sub (usesOnly_pairVar h0 hc)).neZero
    · exact (((usesOnly_pairVar (hu 0 (by omega)) hc).sub
        ((usesOnly_pairVar (hu 0 (by omega)) h0).mul (usesOnly_pairVar h0 hc))).pow 2).div
        (((RatForm.usesOnly_const _).mul ((usesOnly_pairVar (hu 0 (by omega)) h0).pow 5)).mul
          ((usesOnly_pairVar h0 hc).pow 2))
    · have heM : e.1 < M ∧ e.2 < M := by
        rcases he with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
        · exact ⟨h0, hu j hj⟩
        · exact ⟨hy i hi, hy' i hi⟩
      exact (RatForm.usesOnly_one.sub (usesOnly_pairVar heM.1 heM.2)).neZero
    · have heM : e.1 < M ∧ e.2 < M := by
        rcases he with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
        · exact ⟨h0, hu j hj⟩
        · exact ⟨hy i hi, hy' i hi⟩
      exact ((usesOnly_pairVar (hu 0 (by omega)) h0).div
        ((RatForm.usesOnly_const 2).mul (usesOnly_pairVar heM.1 heM.2))).pow _
  · -- readoutTests
    simp only [readoutTests, readoutTestsRaw, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
    have hG : (rForm nP nC d 0 (uLabel nP nC 0)).UsesOnly (labelPairs M) :=
      hrF 0 (by omega) _ (hu 0 (by omega))
    rcases hr with (((((rfl | ⟨i, hi, j, hj, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, j, hj, hmem⟩) |
        ⟨k, hk, rfl⟩) | ⟨s, hs, rfl⟩) | rfl
    · exact hws.div (hG.sub RatForm.usesOnly_one)
    · split_ifs
      · exact hS2.testExpMul (((hrF i hi _ (hu j hj)).div hG).sub RatForm.usesOnly_one)
      · exact hS2.testExpMul ((hrF i hi _ (hu j hj)).sub RatForm.usesOnly_one)
    · exact hS2.testExpMul (((usesOnly_pairVar (hy' i hi) h0).div
        (usesOnly_pairVar (hy i hi) h0)).sub RatForm.usesOnly_one)
    · split_ifs at hmem with hji
      · simp at hmem
      · simp only [List.mem_singleton] at hmem; subst hmem
        exact hS2.testExpMul ((hvF i hi _ (hu j hj)).div
          (hvF i hi _ (hu ((i + 1) % d) (Nat.mod_lt _ (by omega)))))
    · exact hS2.neg.testExpMul (usesOnly_pairVar h0 (hmk k hk)).inv
    · exact (RatForm.usesOnly_const 2).div
        (hrF (s % d) (Nat.mod_lt s (by omega)) _ (hmk (s / d) (hdiv_lt s (by omega))))
    · exact RatForm.usesOnly_one.div (hws.mul (hslot b (by omega)))
  · -- scaleForms
    refine LogForm.UsesOnly.testPos ?_
    simp only [scaleForms, scaleFormsRaw, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_flatMap, List.mem_range] at hE
    rcases hE with rfl | ⟨D1, hD1, rfl⟩ | ⟨D2, hD2, i, hi, rfl⟩
    · exact (hcl_time _ M hc1).sub
        (LogForm.UsesOnly.smul
          ((LogForm.usesOnly_log (RatForm.usesOnly_const 2)).sub (LogForm.usesOnly_log hws))
          (N : ℚ))
    · exact (hS2.sub (hcl_dists _ M hc1 D1 hD1)).sub
        (LogForm.UsesOnly.smul
          ((LogForm.usesOnly_log (RatForm.usesOnly_const _)).sub (LogForm.usesOnly_log hws))
          (N : ℚ))
    · exact ((usesOnly_pairLog h0 (hy i hi)).sub (hcl_dists _ M hc2 D2 hD2)).add
        (LogForm.usesOnly_log hws)
  · -- arithTests
    simp only [arithTests, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (RatForm.usesOnly_const _).mul
        (PolyList.usesOnly_comp (usesOnly_intCheckPoly d b) hslot)
    · exact (RatForm.usesOnly_const _).mul
        (PolyList.usesOnly_comp (usesOnly_coprimeCheckPoly_slots b) hslot)
    · have hcl_u : (clearedTargetPoly b g P).UsesOnly {i | i < b + 3} :=
        (usesOnly_clearedTargetPoly_succ hP).mono fun _ h => by
          exact show _ < b + 3 by change _ < b + 1 at h; omega
      exact (RatForm.usesOnly_const _).mul (PolyList.usesOnly_comp hcl_u hslot)

end Percolation.Lattice.UniformFlag
