/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.QuadValidity.WitnessLaws

/-!
# The display residuals vanish at a solution

Outline: GUIDE.md §6.9.

Statement in words: under the display laws of `WitnessLaws` (built from natural numbers `n`
and a scale `x`), every display residual of the instance has value zero, except the forcing
residual, the output `x z` of the gate multiplying `x` and `z`. Gate residuals vanish because
the bits of a gate are independent with the intended means and the inputs are consistent; the
complement tests because complementary bits have complementary means; the comparison residuals
by the explicit polynomial `720 D₀³ w₁₂ = ∑ c(y, a, j) sᵃ tʲ` and `q D₀³ = 1`; the equation
residual of equation `p` equals `x²` times the value of the equation at `n`, which is zero when
`n` solves the system.
-/

@[expose] public section

namespace PosetLaws.Undecidability.Witness

open Finset PosetLaws.Tools

variable {S : QuadSystem} {n : ℕ → ℕ} {x : ℝ}

/-! ### Residuals that do not depend on the system -/

theorem lawVal_law_regRes : ∀ r ∈ regRes, lawVal (law S n x) r = 0 := by
  intro r hr
  simp only [regRes, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map] at hr
  have hx0 : ¬(524 ≤ xDisp ∧ xDisp < 999) := by unfold xDisp; omega
  rcases hr with ⟨g, hg, rfl | rfl⟩ | ⟨i, hi, rfl⟩
  · rw [lawVal_cons, lawVal_cons, lawVal_nil, evMass_law_bitEv (by omega) (by norm_num),
      bias_reg_ten hg, evMass_law_bitEv hx0 (by norm_num), bias_xDisp]
    push_cast
    ring
  · rw [lawVal_cons, lawVal_cons, lawVal_cons, lawVal_nil,
      evMass_law_bitEv (by omega) (by norm_num), bias_reg_eleven hg, evMass_law_zero (by omega),
      evMass_law_bitEv hx0 (by norm_num), bias_xDisp]
    push_cast
    ring
  · have hi' : i < 480 := by unfold nReg at hi; omega
    have hk : ¬(524 ≤ regDisp i ∧ regDisp i < 999) := by unfold regDisp; omega
    have hg : i / 10 < 48 := by omega
    have h10 : bias S n x (regDisp i) 10 = x := bias_reg_ten hg
    have h11 : bias S n x (regDisp i) 11 = 1 - x := bias_reg_eleven hg
    rw [lawVal_cons, lawVal_cons, lawVal_cons, lawVal_nil,
      evMass_law_pairEv hk (by norm_num) (by omega) (by omega),
      evMass_law_pairEv hk (by norm_num) (by omega) (by omega), evMass_law_bitEv hk (by omega),
      h10, h11, bias_regDisp hi']
    push_cast
    ring

theorem lawVal_law_chainRes : ∀ r ∈ chainRes, lawVal (law S n x) r = 0 := by
  intro r hr
  simp only [chainRes, List.mem_flatMap, List.mem_range] at hr
  obtain ⟨k, hk, hr⟩ := hr
  exact lawVal_law_gateRes (by rw [lawVal_law_chainR (by omega), gateIn_chain hk])
    (by rw [lawVal_law_chainR (by omega), gateIn_chain hk]; simp) r hr

theorem lawVal_law_pairRes : ∀ r ∈ pairRes, lawVal (law S n x) r = 0 := by
  intro r hr
  simp only [pairRes, List.mem_flatMap, List.mem_range] at hr
  obtain ⟨p, hp, hr⟩ := hr
  have hs := scalePair_lt p
  exact lawVal_law_gateRes (by rw [lawVal_law_scaleR (by omega), gateIn_pair hp])
    (by rw [lawVal_law_scaleR (by omega), gateIn_pair hp]; simp) r hr

theorem lawVal_law_forceRes : ∀ r ∈ forceRes, lawVal (law S n x) r = 0 ∨ r = outR 22 := by
  intro r hr
  simp only [forceRes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | rfl
  · left
    refine lawVal_law_gateRes (by rw [lawVal_law_xR, gateIn_force]) ?_ r hr
    rw [lawVal_law_outR, gateIn_chain (by norm_num), gateIn_force, zVal, ← pow_add]
    norm_num
  · right
    rfl

theorem lawVal_law_recRes : ∀ r ∈ recRes, lawVal (law S n x) r = 0 := by
  intro r hr
  simp only [recRes, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  obtain ⟨i, hi, hr | rfl⟩ := hr <;> rw [nReg] at hi
  · refine lawVal_law_gateRes (by rw [lawVal_law_aR hi, gateIn_rec hi]) ?_ r hr
    rw [lawVal_append, lawVal_law_vR (by omega), lawVal_smulR, lawVal_law_xR, gateIn_rec hi]
    push_cast
    ring
  · have hrec : aVal n i * (vVal n x i + 8 * x) = 8 * x := by
      have h8 : ((n i + 8 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [aVal, sVal, vVal]
      field_simp
      push_cast
      ring
    rw [lawVal_append, lawVal_smulR, lawVal_smulR, lawVal_law_outR, gateIn_rec hi, lawVal_law_xR]
    push_cast
    linear_combination hrec

theorem lawVal_law_tabResOf {i : ℕ} (hi : i < 475) :
    ∀ r ∈ tabResOf i, lawVal (law S n x) r = 0 := by
  have hk : ¬(524 ≤ tabDisp i ∧ tabDisp i < 999) := by unfold tabDisp; omega
  have hcopy : ∀ j < 5, bias S n x (tabDisp i) j = aVal n i := fun j hj => bias_tab_copy hi hj
  intro r hr
  simp only [tabResOf, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
    or_assoc] at hr
  rcases hr with ⟨r', hr', rfl⟩ | rfl | rfl | ⟨s, hs, rfl⟩ | ⟨u, hu, w, ⟨hw, hwu⟩, rfl⟩ |
    ⟨p, hp, rfl⟩
  · rw [lawVal_cons, lawVal_cons, lawVal_nil, evMass_law_bitEv hk (by omega),
      evMass_law_bitEv hk (by norm_num), hcopy _ (by omega), hcopy _ (by norm_num)]
    push_cast
    ring
  · rw [lawVal_cons, lawVal_cons, lawVal_cons, lawVal_nil, evMass_law_bitEv hk (by norm_num),
      evMass_law_zero hk, evMass_law_bitEv hk (by norm_num), bias_tab_ten hi, hcopy 0 (by norm_num)]
    push_cast
    ring
  · rw [lawVal_cons, lawVal_cons, lawVal_cons, lawVal_nil, evMass_law_bitEv hk (by norm_num),
      evMass_law_zero hk, evMass_law_bitEv hk (by norm_num), bias_tab_eleven hi, bias_tab_five hi]
    push_cast
    ring
  · rw [lawVal_cons, lawVal_negR, lawVal_law_scaleR (by omega), evMass_law_bitEv hk (by omega),
      bias_tab_scale hi hs]
    push_cast
    ring
  · have hb : bias S n x (tabDisp i) (if u < 5 then 10 else 11) =
        1 - bias S n x (tabDisp i) u := by
      split_ifs with h
      · rw [bias_tab_ten hi, hcopy u h]
      · have h5 : u = 5 := by omega
        subst h5
        rw [bias_tab_eleven hi, bias_tab_five hi]
    rw [lawVal_cons, lawVal_cons, lawVal_cons, lawVal_nil,
      evMass_law_pairEv hk (by omega) (by omega) (by omega),
      evMass_law_pairEv hk (by split_ifs <;> norm_num) (by omega) (by split_ifs <;> omega),
      evMass_law_bitEv hk (by omega), hb]
    push_cast
    ring
  · have hs := scalePair_lt p
    have hne := (scalePair_fst_lt_snd hp).1.ne
    rw [lawVal_cons, lawVal_negR, lawVal_law_outR, gateIn_pair hp,
      evMass_law_pairEv hk (by omega) (by omega) (by omega), bias_tab_scale hi hs.1,
      bias_tab_scale hi hs.2]
    push_cast
    ring

theorem lawVal_law_tabRes : ∀ r ∈ tabRes, lawVal (law S n x) r = 0 := by
  intro r hr
  simp only [tabRes, List.mem_flatMap, List.mem_range] at hr
  obtain ⟨i, hi, hr⟩ := hr
  exact lawVal_law_tabResOf (by simpa [nReg] using hi) r hr

theorem lawVal_law_cmpResOf {i : ℕ} (hi : i < 475) :
    ∀ r ∈ cmpResOf i, lawVal (law S n x) r = 0 := by
  intro r hr
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hr
  have hs1 := sVal_lt_one (n := n) i
  have ht0 : 0 ≤ tVal x := by rw [tVal]; positivity
  have hw := w12_eq_combCoeff hs1.ne ((countNorm_pos hs1.le ht0).ne') y
  have hq : qVal n x i * countNorm (sVal n i) (tVal x) ^ 3 = 1 := qVal_mul_countNorm i
  have hsum : ∑ b ∈ range 6, ∑ j ∈ range 10,
      (combCoeff y b j : ℝ) * 8 ^ (5 - b) * evMass (law S n x (tabDisp i)) (monoEv b j) =
      8 ^ 5 * qVal n x i * ∑ b ∈ range 6, ∑ j ∈ range 10,
        (combCoeff y b j : ℝ) * sVal n i ^ b * tVal x ^ j := by
    simp only [mul_sum]
    refine sum_congr rfl fun b hb => sum_congr rfl fun j hj => ?_
    have hb5 : b ≤ 5 := Nat.lt_succ_iff.1 (mem_range.1 hb)
    have h8 : (8 : ℝ) ^ (5 - b) * aVal n i ^ b = 8 ^ 5 * sVal n i ^ b := by
      rw [aVal, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hb5]
    rw [evMass_law_monoEv_tabDisp hi hb5 (mem_range.1 hj)]
    linear_combination ((combCoeff y b j : ℝ) * qVal n x i * tVal x ^ j) * h8
  rw [lawVal_cmp, law_cmpDisp hi, hsum]
  linear_combination (8 ^ 5 * qVal n x i) * hw -
    (720 * 8 ^ 5 * w12 (sVal n i) (tVal x) y) * hq

theorem lawVal_law_cmpRes : ∀ r ∈ cmpRes, lawVal (law S n x) r = 0 := by
  intro r hr
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
  exact lawVal_law_cmpResOf (by simpa [nReg] using hi) r hr

/-! ### Residuals of the system -/

theorem lawVal_law_prodRes (hS : S.Small) : ∀ r ∈ prodRes S, lawVal (law S n x) r = 0 := by
  intro r hr
  obtain ⟨o, -, hr⟩ := List.mem_flatMap.1 hr
  have hlt := lt_of_getD_occs hS o
  exact lawVal_law_gateRes (by rw [gateIn_prod, lawVal_law_vR (by omega)])
    (by rw [gateIn_prod, lawVal_law_vR (by omega), Int.cast_one, one_mul]) r hr

/-- Equation `p` multiplied by `x²`. -/
theorem lawVal_law_eqResOf (hS : S.Small) {p : ℕ} (hp : p < S.length) :
    lawVal (law S n x) (eqResOf S p) = x ^ 2 * ((S[p].eval fun i => (n i : ℤ) : ℤ) : ℝ) := by
  have hA : ((List.range S[p].1.length).map fun r => ((S[p].1.getD r (0, 0, 0)).1 : ℝ) *
      lawVal (law S n x) (outR (498 + occOffset S p + r))).sum =
      x ^ 2 * (S[p].1.map fun t => (t.1 : ℝ) * n t.2.1 * n t.2.2).sum := by
    rw [← List.map_range_getD S[p].1 (0, 0, 0), ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    rw [add_assoc, lawVal_law_outR, gateIn_prod, (getD_occs_occOffset hp (List.mem_range.1 hr)).2,
      vVal, vVal]
    ring
  have hB : (S[p].2.1.map fun t => (t.1 : ℝ) * evMass (law S n x (regDisp t.2))
      (pairEv 10 (t.2 % 10))).sum = x ^ 2 * (S[p].2.1.map fun t => (t.1 : ℝ) * n t.2).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    have hi : t.2 < 475 := (hS.1 _ (List.getElem_mem hp)).2 t ht
    have h10 : bias S n x (regDisp t.2) 10 = x := bias_reg_ten (g := t.2 / 10) (by omega)
    rw [evMass_law_pairEv (by rw [regDisp]; omega) (by norm_num) (by omega) (by omega), h10,
      bias_regDisp (by omega), vVal]
    ring
  rw [lawVal_eqResOf _ hp, hA, hB, lawVal_law_outR, gateIn_chain (by norm_num), QuadEq.eval]
  simp only [Int.cast_add, Int.cast_list_sum, List.map_map, Function.comp_def, Int.cast_mul,
    Int.cast_natCast]
  ring

theorem lawVal_law_eqRes (hS : S.Small) (hsol : S.Holds n) :
    ∀ r ∈ eqRes S, lawVal (law S n x) r = 0 := by
  intro r hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
  rw [List.mem_range] at hp
  rw [lawVal_law_eqResOf hS hp, hsol _ (List.getElem_mem hp)]
  simp

/-- **Every display residual vanishes except the forcing residual.** -/
theorem lawVal_law_dispRes (hS : S.Small) (hsol : S.Holds n) :
    ∀ r ∈ dispRes S, lawVal (law S n x) r = 0 ∨ r = outR 22 := by
  intro r hr
  simp only [dispRes, fixedRes, List.mem_append, or_assoc] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact Or.inl (lawVal_law_regRes r hr)
  · exact Or.inl (lawVal_law_chainRes r hr)
  · exact Or.inl (lawVal_law_pairRes r hr)
  · exact lawVal_law_forceRes r hr
  · exact Or.inl (lawVal_law_recRes r hr)
  · exact Or.inl (lawVal_law_tabRes r hr)
  · exact Or.inl (lawVal_law_cmpRes r hr)
  · exact Or.inl (lawVal_law_prodRes hS r hr)
  · exact Or.inl (lawVal_law_eqRes hS hsol r hr)

end PosetLaws.Undecidability.Witness
