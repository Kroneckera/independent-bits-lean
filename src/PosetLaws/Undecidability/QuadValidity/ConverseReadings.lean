/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Algebra.ProductEstimates
public import PosetLaws.Tools.Analysis.PowEstimates
public import PosetLaws.Undecidability.QuadValidity.ConverseGates
public import PosetLaws.Undecidability.QuadValidity.ConverseRounding

/-!
# Display residuals on genuine laws force the approximate readings

Outline: GUIDE.md §6.9.

Statement in words: let genuine payload laws `νₖ` (one per display, in the closure of the finite
image laws of `B 12`) make every display residual of a small system at most `η` in absolute value
(`LawSol`). Then the readings satisfy the relations of `ApproxSol` at level `2⁶² (K + 1) η`, with
`K` the sum of the absolute values of the coefficients of the system. The gates multiply
(`LawSol.abs_out_sub_le`), so the squaring chain gives `z = x^65536` and the scale readings
`x^(512 · 2ˢ)`, the forcing gate `x z ≈ 0`, the register displays `x vᵢ`, the reciprocal gates
`aᵢ (vᵢ + 8x) ≈ 8x`. On a table display all pair covariances of the first ten bits are `O(η)`
(complement tests for pairs with one of the first six bits, the pair gates for two scale bits), so
sum minus product gives the monomials `qᵢ aᵢᵃ tʲ`; the comparison residuals then give the comparison
law as the explicit polynomial, and the equation residuals give each equation multiplied by `x²`.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset PosetLaws.Tools

/-! ### Where the residuals are

The residuals read below are display residuals: the families of the construction, and the
members of each family that the proofs use. -/

section Members

variable {S : QuadSystem} {r : List Term}

theorem mem_chainRes {k : ℕ} (hk : k < 16) (hr : r ∈ gateRes k (chainR k) (chainR k) 1) :
    r ∈ dispRes S := by
  have h : r ∈ chainRes := List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, hr⟩
  simp [dispRes, fixedRes, h]

theorem mem_pairRes {p : ℕ} (hp : p < 6)
    (hr : r ∈ gateRes (16 + p) (scaleR (scalePair p).1) (scaleR (scalePair p).2) 1) :
    r ∈ dispRes S := by
  have h : r ∈ pairRes := List.mem_flatMap.2 ⟨p, List.mem_range.2 hp, hr⟩
  simp [dispRes, fixedRes, h]

theorem mem_forceRes (hr : r ∈ forceRes) : r ∈ dispRes S := by
  simp [dispRes, fixedRes, hr]

theorem mem_recRes {i : ℕ} (hi : i < nReg)
    (hr : r ∈ gateRes (23 + i) (aR i) (vR i ++ smulR 8 xR) 9 ++
      [smulR 9 (outR (23 + i)) ++ smulR (-8) xR]) : r ∈ dispRes S := by
  have h : r ∈ recRes := List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hr⟩
  simp [dispRes, fixedRes, h]

theorem mem_regRes (hr : r ∈ regRes) : r ∈ dispRes S := by
  simp [dispRes, fixedRes, hr]

theorem mem_tabResOf {i : ℕ} (hi : i < nReg) (hr : r ∈ tabResOf i) : r ∈ dispRes S := by
  have h : r ∈ tabRes := List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hr⟩
  simp [dispRes, fixedRes, h]

theorem compl_mem_regRes {g : ℕ} (hg : g < 48) :
    [(1 + g, bitEv 10, 1), (xDisp, bitEv 0, -1)] ∈ regRes ∧
      [(1 + g, bitEv 11, 1), (1 + g, 0, -1), (xDisp, bitEv 0, 1)] ∈ regRes := by
  unfold regRes
  exact ⟨List.mem_append_left _ (List.mem_flatMap.2 ⟨g, List.mem_range.2 hg, by simp⟩),
    List.mem_append_left _ (List.mem_flatMap.2 ⟨g, List.mem_range.2 hg, by simp⟩)⟩

theorem test_mem_regRes {i : ℕ} (hi : i < nReg) :
    [(regDisp i, pairEv 10 (i % 10), 1), (regDisp i, pairEv 11 (i % 10), 1),
      (regDisp i, bitEv (i % 10), -1)] ∈ regRes :=
  List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)

theorem copy_mem_tabResOf (i : ℕ) {c : ℕ} (hc : c < 4) :
    [(tabDisp i, bitEv (c + 1), 1), (tabDisp i, bitEv 0, -1)] ∈ tabResOf i := by
  simp only [tabResOf, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩))))

theorem compl_mem_tabResOf (i : ℕ) :
    [(tabDisp i, bitEv 10, 1), (tabDisp i, 0, -1), (tabDisp i, bitEv 0, 1)] ∈ tabResOf i ∧
      [(tabDisp i, bitEv 11, 1), (tabDisp i, 0, -1), (tabDisp i, bitEv 5, 1)] ∈ tabResOf i := by
  simp only [tabResOf, List.mem_append]
  exact ⟨Or.inl (Or.inl (Or.inl (Or.inr (by simp)))), Or.inl (Or.inl (Or.inl (Or.inr (by simp))))⟩

theorem scale_mem_tabResOf (i : ℕ) {s : ℕ} (hs : s < 4) :
    (tabDisp i, bitEv (6 + s), 1) :: negR (scaleR s) ∈ tabResOf i := by
  simp only [tabResOf, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩)))

theorem test_mem_tabResOf (i : ℕ) {u w : ℕ} (hu : u < 6) (hw : w < 10) (huw : w ≠ u) :
    [(tabDisp i, pairEv u w, 1), (tabDisp i, pairEv (if u < 5 then 10 else 11) w, 1),
      (tabDisp i, bitEv w, -1)] ∈ tabResOf i := by
  simp only [tabResOf, List.mem_append]
  exact Or.inl (Or.inr (List.mem_flatMap.2 ⟨u, List.mem_range.2 hu,
    List.mem_map.2 ⟨w, List.mem_filter.2 ⟨List.mem_range.2 hw, by simpa using huw⟩, rfl⟩⟩))

theorem pair_mem_tabResOf (i : ℕ) {p : ℕ} (hp : p < 6) :
    (tabDisp i, pairEv (6 + (scalePair p).1) (6 + (scalePair p).2), 1) :: negR (outR (16 + p)) ∈
      tabResOf i := by
  simp only [tabResOf, List.mem_append]
  exact Or.inr (List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩)

theorem cmp_mem_dispRes {i : ℕ} (hi : i < nReg) (y : Cube 12) :
    ((cmpDisp i, atomEv y, 720 * 8 ^ 5) :: ((List.range 6).flatMap fun a => (List.range 10).map
      fun j => (tabDisp i, monoEv a j, -(combCoeff y a j * 8 ^ (5 - a))))) ∈ dispRes S := by
  have h : _ ∈ cmpRes :=
    List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨y, by simp [payList], rfl⟩⟩
  simp only [dispRes, fixedRes, List.mem_append]
  exact Or.inl (Or.inl (Or.inr h))

theorem mem_prodRes {o : ℕ} (ho : o < (occs S).length)
    (hr : r ∈ gateRes (498 + o) (vR ((occs S).getD o (0, 0, 0)).2.1)
      (vR ((occs S).getD o (0, 0, 0)).2.2) 1) : r ∈ dispRes S := by
  have h : r ∈ prodRes S := List.mem_flatMap.2 ⟨o, List.mem_range.2 ho, hr⟩
  simp [dispRes, h]

theorem eqResOf_mem_dispRes {p : ℕ} (hp : p < S.length) : eqResOf S p ∈ dispRes S := by
  have h : eqResOf S p ∈ eqRes S := List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩
  simp [dispRes, h]

end Members

/-! ### The squaring chain and the forcing gate -/

variable {S : QuadSystem} {ν : ℕ → Cube 12 → ℝ} {η : ℝ}

theorem LawSol.chainR_mem (hν : LawSol S ν η) {k : ℕ} (hk : k ≤ 16) :
    0 ≤ lawVal ν (chainR k) ∧ lawVal ν (chainR k) ≤ 1 := by
  rcases k with _ | j
  · exact hν.lawVal_single_mem (k := xDisp) (e := bitEv 0) (by decide)
  · exact hν.lawVal_single_mem (k := gateDisp j) (e := gPH j) (gateDisp_lt (by omega))

/-- **The squaring chain**: its `k`-th reading is `x^(2^k)` up to `5 (2^k - 1) η`. -/
theorem LawSol.abs_chain_sub_le (hν : LawSol S ν η) {k : ℕ} (hk : k ≤ 16) :
    |lawVal ν (chainR k) - lawVal ν xR ^ 2 ^ k| ≤ 5 * (2 ^ k - 1) * η := by
  refine (abs_sub_pow_two_pow_le (c := fun k => lawVal ν (chainR k)) (η := 5 * η)
    (fun k' hk' => hν.chainR_mem (by omega)) fun k' hk' => ?_).trans_eq (by ring)
  have h := hν.abs_out_sub_le (γ := k') (a := chainR k') (b := chainR k') (β := 1) (by omega)
    le_rfl (hν.chainR_mem (by omega)).1 (hν.chainR_mem (by omega)).2
    fun r hr => mem_chainRes (by omega) hr
  rwa [Int.cast_one, div_one, ← pow_two] at h

/-- **The forcing gate**: `x z ≈ 0`. -/
theorem LawSol.abs_force_le (hν : LawSol S ν η) :
    |lawVal ν xR * lawVal ν (outR 15)| ≤ 6 * η := by
  have hx := hν.lawVal_single_mem (k := xDisp) (e := bitEv 0) (by decide)
  have h := hν.abs_out_sub_le (γ := 22) (a := xR) (b := outR 15) (β := 1) (by norm_num)
    le_rfl hx.1 hx.2 fun r hr => mem_forceRes (List.mem_append_left _ hr)
  have h2 := hν.res _ (mem_forceRes (S := S) (by simp [forceRes] : outR 22 ∈ forceRes))
  rw [Int.cast_one, div_one] at h
  calc |lawVal ν xR * lawVal ν (outR 15)|
      = |lawVal ν (outR 22) - (lawVal ν (outR 22) - lawVal ν xR * lawVal ν (outR 15))| := by
        congr 1; ring
    _ ≤ |lawVal ν (outR 22)| + |lawVal ν (outR 22) - lawVal ν xR * lawVal ν (outR 15)| :=
        abs_sub _ _
    _ ≤ 6 * η := by linarith

/-! ### Registers and reciprocals -/

/-- The displays of a register are displays. -/
theorem nReg_lt {i : ℕ} (hi : i < nReg) :
    regDisp i < numDisplays ∧ tabDisp i < numDisplays ∧ cmpDisp i < numDisplays := by
  simp only [regDisp, tabDisp, cmpDisp, numDisplays, nReg] at hi ⊢
  omega

theorem LawSol.vR_mem (hν : LawSol S ν η) {i : ℕ} (hi : i < nReg) :
    0 ≤ lawVal ν (vR i) ∧ lawVal ν (vR i) ≤ 1 :=
  hν.lawVal_single_mem (nReg_lt hi).1

theorem LawSol.outR_mem (hν : LawSol S ν η) {γ : ℕ} (hγ : γ < 1044) :
    0 ≤ lawVal ν (outR γ) ∧ lawVal ν (outR γ) ≤ 1 :=
  hν.lawVal_single_mem (gateDisp_lt hγ)

theorem LawSol.aR_mem (hν : LawSol S ν η) {i : ℕ} (hi : i < nReg) :
    0 ≤ lawVal ν (aR i) ∧ lawVal ν (aR i) ≤ 1 :=
  hν.lawVal_single_mem (nReg_lt hi).2.1

/-- The register display of `vᵢ`, tested against the bits `x` and `1 - x`, carries `x vᵢ`. -/
theorem LawSol.abs_regPair_sub_le (hν : LawSol S ν η) {i : ℕ} (hi : i < nReg) :
    |evMass (ν (regDisp i)) (pairEv 10 (i % 10)) - lawVal ν xR * lawVal ν (vR i)| ≤ 4 * η := by
  have hk := hν.mem _ (nReg_lt hi).1
  have hg : i / 10 < 48 := by simp only [nReg] at hi; omega
  have h1 := hν.res _ (mem_regRes (compl_mem_regRes hg).1)
  have h2 := hν.res _ (mem_regRes (compl_mem_regRes hg).2)
  have h3 := hν.res _ (mem_regRes (test_mem_regRes hi))
  simp only [lawVal_cons, lawVal_nil, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, add_zero,
    ← sub_eq_add_neg, show 1 + i / 10 = regDisp i from rfl, evMass_zero hk] at h1 h2 h3
  have h := abs_evMass_pairEv_sub_le hk (P := 10) (C := 11) (H := i % 10) (by norm_num)
    (by norm_num) (by omega) (by omega) (by omega) (a := lawVal ν xR) (by simpa [xR] using h1)
    (by convert h2 using 2; simp [xR]; ring) (by convert h3 using 2; ring)
  simpa [vR] using h.trans (by linarith)

/-- **The reciprocal gate**: `aᵢ (vᵢ + 8x) ≈ 8x`. -/
theorem LawSol.abs_recip_le (hν : LawSol S ν η) {i : ℕ} (hi : i < nReg) :
    |lawVal ν (aR i) * (lawVal ν (vR i) + 8 * lawVal ν xR) - 8 * lawVal ν xR| ≤ 46 * η := by
  have hout := hν.abs_out_sub_le (γ := 23 + i) (a := aR i) (b := vR i ++ smulR 8 xR) (β := 9)
    (by simp only [nReg] at hi; omega) (by norm_num) (hν.aR_mem hi).1 (hν.aR_mem hi).2
    fun r hr => mem_recRes hi (List.mem_append_left _ hr)
  have hrec := hν.res _ (mem_recRes hi (r := smulR 9 (outR (23 + i)) ++ smulR (-8) xR)
    (by simp))
  simp only [lawVal_append, lawVal_smulR] at hout hrec
  push_cast at hout hrec
  rw [abs_le] at hout hrec ⊢
  constructor <;> linarith [hout.1, hout.2, hrec.1, hrec.2]

/-! ### Table displays -/

section Tables

variable {i : ℕ}

/-- On a table display, the first five bits copy the reading `aᵢ` of bit `0`. -/
theorem LawSol.abs_tab_copy_sub_le (hν : LawSol S ν η) (hi : i < nReg) {c : ℕ} (hc : c < 5) :
    |evMass (ν (tabDisp i)) (bitEv c) - lawVal ν (aR i)| ≤ η := by
  rcases c with _ | c
  · simpa [aR] using hν.nonneg
  · have h := hν.res _ (mem_tabResOf hi (copy_mem_tabResOf i (c := c) (by omega)))
    simpa [aR, ← sub_eq_add_neg] using h

/-- On a table display, bit `6 + s` reads the scale `t^(2^s)`, `t = x⁵¹²`. -/
theorem LawSol.abs_tab_scale_sub_le (hν : LawSol S ν η) (hi : i < nReg) {s : ℕ} (hs : s < 4) :
    |evMass (ν (tabDisp i)) (bitEv (6 + s)) - (lawVal ν xR ^ 512) ^ 2 ^ s| ≤ 2 ^ 15 * η := by
  have h := hν.res _ (mem_tabResOf hi (scale_mem_tabResOf i hs))
  simp only [lawVal_cons, lawVal_negR, Int.cast_one, one_mul, ← sub_eq_add_neg] at h
  have hch := hν.abs_chain_sub_le (k := 9 + s) (by omega)
  rw [show chainR (9 + s) = scaleR s by rw [show 9 + s = 8 + s + 1 by omega]; rfl,
    show 2 ^ (9 + s) = 512 * 2 ^ s by rw [pow_add]; norm_num, pow_mul] at hch
  have hX : 5 * ((2 : ℝ) ^ (9 + s) - 1) ≤ 2 ^ 15 - 1 := by interval_cases s <;> norm_num
  calc _ ≤ |evMass (ν (tabDisp i)) (bitEv (6 + s)) - lawVal ν (scaleR s)| +
        |lawVal ν (scaleR s) - (lawVal ν xR ^ 512) ^ 2 ^ s| := abs_sub_le _ _ _
    _ ≤ η + (2 ^ 15 - 1) * η :=
        add_le_add h (hch.trans (mul_le_mul_of_nonneg_right hX hν.nonneg))
    _ = 2 ^ 15 * η := by ring

/-- On a table display, bit `u < 6` and its complement bit sum to `1` up to `2η`. -/
theorem LawSol.abs_tab_compl_le (hν : LawSol S ν η) (hi : i < nReg) {u : ℕ} (hu : u < 6) :
    |evMass (ν (tabDisp i)) (bitEv u) +
      evMass (ν (tabDisp i)) (bitEv (if u < 5 then 10 else 11)) - 1| ≤ 2 * η := by
  have hk := hν.mem _ (nReg_lt hi).2.1
  have h₁ := hν.res _ (mem_tabResOf hi (compl_mem_tabResOf i).1)
  have h₂ := hν.res _ (mem_tabResOf hi (compl_mem_tabResOf i).2)
  simp only [lawVal_cons, lawVal_nil, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, add_zero,
    evMass_zero hk] at h₁ h₂
  split_ifs with h5
  · have hc := hν.abs_tab_copy_sub_le hi h5
    simp only [aR, lawVal_cons, lawVal_nil, Int.cast_one, one_mul, add_zero] at hc
    rw [abs_le] at h₁ hc ⊢
    constructor <;> linarith [h₁.1, h₁.2, hc.1, hc.2]
  · obtain rfl : u = 5 := by omega
    rw [abs_le] at h₂ ⊢
    constructor <;> linarith [h₂.1, h₂.2, hν.nonneg]

/-- On a table display, bits `6 + s < 6 + s'` have covariance at most `8η`: the pair test, the
gate `16 + p` and the two scale tests. -/
theorem LawSol.bitCov_tab_scale_le (hν : LawSol S ν η) (hi : i < nReg) {s s' : ℕ} (hs : s < s')
    (hs' : s' < 4) : bitCov (ν (tabDisp i)) (6 + s) (6 + s') ≤ 8 * η := by
  have hk := hν.mem _ (nReg_lt hi).2.1
  obtain ⟨p, hp, hsp⟩ := exists_scalePair hs hs'
  have hP := hν.res _ (mem_tabResOf hi (pair_mem_tabResOf i hp))
  have hO := hν.abs_out_sub_le (γ := 16 + p) (by omega) (β := 1) (a := scaleR (scalePair p).1)
    (b := scaleR (scalePair p).2) le_rfl
    (hν.outR_mem (by have := scalePair_fst_lt_snd hp; omega)).1
    (hν.outR_mem (by have := scalePair_fst_lt_snd hp; omega)).2
    fun r hr => mem_pairRes hp hr
  have hA := hν.res _ (mem_tabResOf hi (scale_mem_tabResOf i (s := s) (by omega)))
  have hB := hν.res _ (mem_tabResOf hi (scale_mem_tabResOf i hs'))
  simp only [hsp, lawVal_cons, lawVal_negR, Int.cast_one, one_mul, div_one,
    ← sub_eq_add_neg] at hP hO hA hB
  have hc : |lawVal ν (scaleR s)| ≤ 1 := by
    have h : 0 ≤ lawVal ν (scaleR s) ∧ lawVal ν (scaleR s) ≤ 1 :=
      hν.outR_mem (γ := 8 + s) (by omega)
    exact abs_le.2 ⟨by linarith [h.1], h.2⟩
  have hb : |evMass (ν (tabDisp i)) (bitEv (6 + s'))| ≤ 1 :=
    abs_le.2 ⟨by linarith [evMass_nonneg hk (bitEv (6 + s'))], evMass_le_one hk _⟩
  have hm := abs_mul_sub_mul_le_of_abs_le_one (a := evMass (ν (tabDisp i)) (bitEv (6 + s)))
    (d := lawVal ν (scaleR s')) hb hc
  rw [bitCov_eq (by omega) (by omega) (by omega)]
  linarith [(abs_le.1 hP).2, (abs_le.1 hO).2, (abs_le.1 hm).1]

/-- On a table display, two of the first ten bits have covariance at most `8η`. -/
theorem LawSol.bitCov_tab_le (hν : LawSol S ν η) (hi : i < nReg) {u w : ℕ} (hu : u < 10)
    (hw : w < 10) (huw : u ≠ w) : bitCov (ν (tabDisp i)) u w ≤ 8 * η := by
  have hk := hν.mem _ (nReg_lt hi).2.1
  have hcompl : ∀ {u w : ℕ}, u < 6 → w < 10 → u ≠ w → bitCov (ν (tabDisp i)) u w ≤ 8 * η := by
    intro u w hu hw huw
    have h₂ := hν.res _ (mem_tabResOf hi (test_mem_tabResOf i hu hw (Ne.symm huw)))
    simp only [lawVal_cons, lawVal_nil, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
      add_zero, ← sub_eq_add_neg] at h₂
    have hc : (if u < 5 then 10 else 11) < 12 := by split_ifs <;> norm_num
    have hcw : (if u < 5 then 10 else 11) ≠ w := by split_ifs <;> omega
    refine (bitCov_le_of_compl hk (by omega) hc (by omega) huw hcw (hν.abs_tab_compl_le hi hu)
      (by convert h₂ using 2; ring)).trans ?_
    linarith [hν.nonneg]
  rcases lt_or_ge u 6 with hu6 | hu6
  · exact hcompl hu6 hw huw
  rcases lt_or_ge w 6 with hw6 | hw6
  · rw [bitCov_comm]; exact hcompl hw6 hu (Ne.symm huw)
  obtain ⟨s, rfl⟩ : ∃ s, u = 6 + s := ⟨u - 6, by omega⟩
  obtain ⟨s', rfl⟩ : ∃ s', w = 6 + s' := ⟨w - 6, by omega⟩
  rcases lt_or_gt_of_ne (show s ≠ s' by omega) with h | h
  · exact hν.bitCov_tab_scale_le hi h (by omega)
  · rw [bitCov_comm]; exact hν.bitCov_tab_scale_le hi h (by omega)

/-- **The monomials of a table display**: `E[Q A₀ ⋯ A_{a-1} S(j)] ≈ q aᵃ tʲ`. -/
theorem LawSol.abs_tab_mono_sub_le (hν : LawSol S ν η) (hi : i < nReg) {a j : ℕ} (ha : a ≤ 5)
    (hj : j < 10) :
    |evMass (ν (tabDisp i)) (monoEv a j) -
      evMass (ν (tabDisp i)) (bitEv 5) * lawVal ν (aR i) ^ a * (lawVal ν xR ^ 512) ^ j| ≤
      2 ^ 19 * η := by
  have hk := hν.mem _ (nReg_lt hi).2.1
  have hlt := fun {r} (hr : r ∈ monoBits a j) => lt_ten_of_mem_monoBits ha (by omega) hr
  have h1 := abs_evMass_monoEv_sub_prod_le hk ha (by omega) (by linarith [hν.nonneg])
    fun u hu w hw huw => hν.bitCov_tab_le hi (hlt hu) (hlt hw) huw
  set q := evMass (ν (tabDisp i)) (bitEv 5)
  set A := lawVal ν (aR i)
  set T := lawVal ν xR ^ 512
  have hx := hν.lawVal_single_mem (k := xDisp) (e := bitEv 0) (by decide)
  have hT : 0 ≤ T ∧ T ≤ 1 := ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩
  have hterm : ∀ r ∈ monoBits a j,
      |evMass (ν (tabDisp i)) (bitEv r) - monoFactor A q T r| ≤ 2 ^ 15 * η := fun r hr => by
    unfold monoFactor
    split_ifs with h5 h5'
    · exact (hν.abs_tab_copy_sub_le hi h5).trans (by linarith [hν.nonneg])
    · simp [h5', q, hν.nonneg]
    · obtain ⟨s, rfl⟩ : ∃ s, r = 6 + s := ⟨r - 6, by omega⟩
      simpa using hν.abs_tab_scale_sub_le hi (s := s) (by have := hlt hr; omega)
  have h2 := Finset.abs_prod_sub_prod_le_of_mem_Icc (monoBits a j) (g := monoFactor A q T)
    (fun r _ => ⟨evMass_nonneg hk (bitEv r), evMass_le_one hk _⟩) fun r _ => by
      unfold monoFactor
      split_ifs
      · exact hν.aR_mem hi
      · exact ⟨evMass_nonneg hk _, evMass_le_one hk _⟩
      · exact ⟨pow_nonneg hT.1 _, pow_le_one₀ hT.1 hT.2⟩
  rw [prod_monoFactor A q T ha (by omega)] at h2
  have hcard : ((monoBits a j).card : ℝ) ≤ 12 := by
    exact_mod_cast (card_filter_le _ _).trans_eq (card_range 12)
  have h3 : ∑ r ∈ monoBits a j, |evMass (ν (tabDisp i)) (bitEv r) - monoFactor A q T r| ≤
      12 * (2 ^ 15 * η) :=
    (sum_le_sum hterm).trans (by rw [sum_const, nsmul_eq_mul]; gcongr; linarith [hν.nonneg])
  calc _ ≤ |evMass (ν (tabDisp i)) (monoEv a j) - ∏ r ∈ monoBits a j,
        evMass (ν (tabDisp i)) (bitEv r)| + |∏ r ∈ monoBits a j, evMass (ν (tabDisp i)) (bitEv r)
          - q * A ^ a * T ^ j| := abs_sub_le _ _ _
    _ ≤ 144 * (8 * η) + 12 * (2 ^ 15 * η) := add_le_add h1 (h2.trans h3)
    _ ≤ 2 ^ 19 * η := by linarith [hν.nonneg]

end Tables

/-! ### Comparison displays -/

/-- **The comparison law**: `νᵢ ≈ qᵢ D₀³ w₁₂(aᵢ/8, x⁵¹²)`, as the polynomial of the comparison
coefficients. -/
theorem LawSol.abs_cmp_sub_le (hν : LawSol S ν η) {i : ℕ} (hi : i < nReg) (y : Cube 12) :
    |ν (cmpDisp i) y - evMass (ν (tabDisp i)) (bitEv 5) * ∑ b ∈ range 6, ∑ j ∈ range 10,
      (combCoeff y b j : ℝ) * (lawVal ν (aR i) / 8) ^ b * (lawVal ν xR ^ 512) ^ j / 720| ≤
      (1 + 2 ^ 19 * combCoeffMass) * η := by
  have hres := hν.res _ (cmp_mem_dispRes hi y)
  rw [lawVal_cmp] at hres
  set q := evMass (ν (tabDisp i)) (bitEv 5)
  set A := lawVal ν (aR i)
  set T := lawVal ν xR ^ 512
  have hD : |∑ b ∈ range 6, ∑ j ∈ range 10,
      (combCoeff y b j : ℝ) * 8 ^ (5 - b) * evMass (ν (tabDisp i)) (monoEv b j) -
      ∑ b ∈ range 6, ∑ j ∈ range 10, (combCoeff y b j : ℝ) * 8 ^ (5 - b) * (q * A ^ b * T ^ j)|
      ≤ combCoeffMass * (8 ^ 5 * (2 ^ 19 * η)) := by
    simp only [← sum_sub_distrib, ← mul_sub]
    calc _ ≤ ∑ b ∈ range 6, ∑ j ∈ range 10, |(combCoeff y b j : ℝ)| * (8 ^ 5 * (2 ^ 19 * η)) :=
          (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun b hb =>
            (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun j hj => by
              have h8 : (8 : ℝ) ^ (5 - b) ≤ 8 ^ 5 :=
                pow_le_pow_right₀ (by norm_num) (Nat.sub_le 5 b)
              rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 ^ (5 - b)), mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul h8 (hν.abs_tab_mono_sub_le hi
                (Nat.lt_succ_iff.1 (mem_range.1 hb)) (mem_range.1 hj)) (abs_nonneg _)
                (by positivity)) (abs_nonneg _)
      _ ≤ combCoeffMass * (8 ^ 5 * (2 ^ 19 * η)) := by
          simp only [← sum_mul]
          exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun y => ∑ b ∈ range 6,
            ∑ j ∈ range 10, |(combCoeff y b j : ℝ)|) (fun _ _ => sum_nonneg fun _ _ =>
              sum_nonneg fun _ _ => abs_nonneg _) (mem_univ y)) (by positivity [hν.nonneg])
  have hW : 720 * 8 ^ 5 * (q * ∑ b ∈ range 6, ∑ j ∈ range 10,
      (combCoeff y b j : ℝ) * (A / 8) ^ b * T ^ j / 720) =
      ∑ b ∈ range 6, ∑ j ∈ range 10, (combCoeff y b j : ℝ) * 8 ^ (5 - b) * (q * A ^ b * T ^ j) := by
    simp only [mul_sum]
    refine sum_congr rfl fun b hb => sum_congr rfl fun j _ => ?_
    have hb6 := mem_range.1 hb
    interval_cases b <;> ring
  have hmain : 720 * 8 ^ 5 * |ν (cmpDisp i) y - q * ∑ b ∈ range 6, ∑ j ∈ range 10,
      (combCoeff y b j : ℝ) * (A / 8) ^ b * T ^ j / 720| ≤
      η + combCoeffMass * (8 ^ 5 * (2 ^ 19 * η)) := by
    have h := (abs_sub_le _ _ _).trans (add_le_add hres hD)
    rwa [← hW, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 720 * 8 ^ 5)] at h
  linarith [hν.nonneg, mul_nonneg combCoeffMass_nonneg hν.nonneg]

/-! ### Products and equations -/

/-- **A product gate**: occurrence `o` outputs the product of its two register readings. -/
theorem LawSol.abs_prod_sub_le (hν : LawSol S ν η) (hS : S.Small) {o : ℕ}
    (ho : o < (occs S).length) :
    |lawVal ν (outR (498 + o)) - lawVal ν (vR ((occs S).getD o (0, 0, 0)).2.1) *
      lawVal ν (vR ((occs S).getD o (0, 0, 0)).2.2)| ≤ 5 * η := by
  have hlen := length_occs_le hS
  have hA := hν.vR_mem (lt_of_getD_occs hS o).1
  simpa using hν.abs_out_sub_le (γ := 498 + o) (β := 1) (by omega) le_rfl hA.1 hA.2
    fun r hr => mem_prodRes ho hr

/-- The quadratic part of an equation against its residual: the product gates differ by at most
`5η` each. -/
theorem LawSol.abs_quad_sub_le (hν : LawSol S ν η) (hS : S.Small) {p : ℕ} (hp : p < S.length) :
    |(S[p].1.map fun t => (t.1 : ℝ) * lawVal ν (vR t.2.1) * lawVal ν (vR t.2.2)).sum -
      ((List.range S[p].1.length).map fun r => ((S[p].1.getD r (0, 0, 0)).1 : ℝ) *
        lawVal ν (outR (498 + occOffset S p + r))).sum| ≤
      (S[p].1.map fun t => |(t.1 : ℝ)|).sum * (5 * η) := by
  rw [← List.map_range_getD S[p].1 (0, 0, 0), ← List.sum_map_mul_right,
    ← List.map_range_getD S[p].1 (0, 0, 0)]
  refine Tools.abs_list_sum_map_sub_le _ _ _ _ fun r hr => ?_
  obtain ⟨ho, hg⟩ := getD_occs_occOffset hp (List.mem_range.1 hr)
  have h5 := hν.abs_prod_sub_le hS ho
  rw [hg, ← Nat.add_assoc, abs_sub_comm] at h5
  rw [mul_assoc, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)

/-- The linear part of an equation against its residual: the register pairs differ by at most
`4η` each. -/
theorem LawSol.abs_lin_sub_le (hν : LawSol S ν η) (hS : S.Small) {p : ℕ} (hp : p < S.length) :
    |(S[p].2.1.map fun t => (t.1 : ℝ) * lawVal ν xR * lawVal ν (vR t.2)).sum -
      (S[p].2.1.map fun t => (t.1 : ℝ) * evMass (ν (regDisp t.2)) (pairEv 10 (t.2 % 10))).sum| ≤
      (S[p].2.1.map fun t => |(t.1 : ℝ)|).sum * (4 * η) := by
  rw [← List.sum_map_mul_right]
  refine Tools.abs_list_sum_map_sub_le _ _ _ _ fun t ht => ?_
  have h4 := hν.abs_regPair_sub_le ((hS.1 _ (List.getElem_mem hp)).2 t ht)
  rw [abs_sub_comm] at h4
  rw [mul_assoc, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)

/-- **The equations**: every equation of the system, multiplied by `x²`, holds at the readings
`vᵢ = x uᵢ` up to `(1 + 5 K) η`, `K` the coefficient bound. -/
theorem LawSol.abs_homog_le (hν : LawSol S ν η) (hS : S.Small) {e : QuadEq} (he : e ∈ S) :
    |e.homog (lawVal ν xR) (fun i => lawVal ν (vR i))| ≤ (1 + 5 * coeffBound S) * η := by
  obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 he
  have hR := hν.res _ (eqResOf_mem_dispRes hp)
  rw [lawVal_eqResOf ν hp] at hR
  have hQ := hν.abs_quad_sub_le hS hp
  have hL := hν.abs_lin_sub_le hS hp
  have hK : |(S[p].2.2 : ℝ) * (lawVal ν xR ^ 2 - lawVal ν (outR 0))| ≤
      |(S[p].2.2 : ℝ)| * (5 * η) := by
    have h := hν.abs_chain_sub_le (k := 1) (by norm_num)
    norm_num [chainR] at h
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hcb := coeffSum_le_coeffBound (List.getElem_mem hp)
  unfold QuadEq.coeffSum at hcb
  have hη := hν.nonneg
  have hB : 0 ≤ (S[p].2.1.map fun t => |(t.1 : ℝ)|).sum :=
    List.sum_nonneg fun _ h => by obtain ⟨t, -, rfl⟩ := List.mem_map.1 h; exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hcb hη
  simp only [QuadEq.homog]
  rw [abs_le] at hQ hL hR hK ⊢
  constructor <;> linarith [mul_nonneg hB hη]

/-! ### The approximate readings -/

/-- **Display residuals on genuine laws force the approximate readings.** -/
theorem LawSol.approxSol (hν : LawSol S ν η) (hS : S.Small) :
    ApproxSol S (2 ^ 62 * (S.coeffSize + 1) * η) (lawVal ν xR) (lawVal ν (outR 15))
      (fun i => lawVal ν (vR i)) (fun i => lawVal ν (aR i))
      (fun i => evMass (ν (tabDisp i)) (bitEv 5)) (fun i => ν (cmpDisp i)) := by
  have hb : 0 ≤ coeffBound S := coeffBound_nonneg S
  have hc := combCoeffMass_le
  rw [← coeffBound_eq]
  have hle : ∀ c : ℝ, c ≤ 2 ^ 19 + 2 ^ 19 * 2 ^ 42 + 5 * coeffBound S →
      c * η ≤ 2 ^ 62 * (coeffBound S + 1) * η :=
    fun c hc => mul_le_mul_of_nonneg_right (hc.trans (by linarith)) hν.nonneg
  have hx := hν.lawVal_single_mem (k := xDisp) (e := bitEv 0) (by decide)
  refine ⟨hx.1, ?_, (hν.abs_force_le).trans (hle _ (by linarith)),
    fun i hi => (hν.vR_mem hi).1, fun i hi => (hν.vR_mem hi).2,
    fun i hi => (hν.aR_mem hi).1, fun i hi => (hν.aR_mem hi).2,
    fun i hi => (hν.abs_recip_le hi).trans (hle _ (by linarith)),
    fun i hi => hν.mem _ (nReg_lt hi).2.2,
    fun i hi y => (hν.abs_cmp_sub_le hi y).trans (hle _ (by linarith)),
    fun e he => (hν.abs_homog_le hS he).trans (hle _ (by linarith))⟩
  have h := hν.abs_chain_sub_le (k := 16) le_rfl
  norm_num [chainR] at h
  exact h.trans (hle _ (by linarith))

end PosetLaws.Undecidability
