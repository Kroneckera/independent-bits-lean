/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.QuadValidity.Evaluation
public import BernoulliCube.Basic

/-!
# The display laws of a solution

Outline: GUIDE.md §6.9.

Statement in words: for a quadratic system `S`, natural numbers `n` and a scale `x`, we fix on
every display of the construction a law on `B 12` with the intended means: products of
independent bits (`bias k j` is the mean of bit `j` on display `k`) on the scalar, register,
table and gate displays, and the comparison law `w₁₂(sᵢ, t)` on the comparison displays. The
intended values are `t = x⁵¹²`, `z = x⁶⁵⁵³⁶`, `sᵢ = 1/(nᵢ + 8)`, `aᵢ = 8 sᵢ`, `vᵢ = x nᵢ` and
`qᵢ = 1/D₀(sᵢ, t)³`; gate `γ` has inputs `gateIn γ`. This file computes the probabilities
`evMass (law S n x k) e` of the events used by the residuals and the values
`lawVal (law S n x) r` of the readings, and shows that every gate residual vanishes at
consistent inputs. For `0 < x ≤ 1` with `x nᵢ ≤ 1` all laws are finite image laws.
-/

@[expose] public section

namespace PosetLaws.Undecidability.Witness

open Finset BernoulliCube PosetLaws.Laws

/-! ### Intended values -/

/-- The exposure `t = x⁵¹²`. -/
noncomputable def tVal (x : ℝ) : ℝ := x ^ 512

/-- The output of the last squaring gate, `z = x⁶⁵⁵³⁶`. -/
noncomputable def zVal (x : ℝ) : ℝ := x ^ 65536

/-- `sᵢ = 1/(nᵢ + 8)`. -/
noncomputable def sVal (n : ℕ → ℕ) (i : ℕ) : ℝ := 1 / ((n i + 8 : ℕ) : ℝ)

/-- `aᵢ = 8 sᵢ`. -/
noncomputable def aVal (n : ℕ → ℕ) (i : ℕ) : ℝ := 8 * sVal n i

/-- The register value `vᵢ = x nᵢ`. -/
noncomputable def vVal (n : ℕ → ℕ) (x : ℝ) (i : ℕ) : ℝ := x * n i

/-- The probability of no guard of the comparison law, `qᵢ = 1/D₀(sᵢ, t)³`. -/
noncomputable def qVal (n : ℕ → ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  1 / countNorm (sVal n i) (tVal x) ^ 3

/-- The inputs `(a, b)` of gate `γ`. -/
noncomputable def gateIn (S : QuadSystem) (n : ℕ → ℕ) (x : ℝ) (γ : ℕ) : ℝ × ℝ :=
  if γ < 16 then (x ^ 2 ^ γ, x ^ 2 ^ γ)
  else if γ < 22 then
    (tVal x ^ 2 ^ (scalePair (γ - 16)).1, tVal x ^ 2 ^ (scalePair (γ - 16)).2)
  else if γ = 22 then (x, zVal x)
  else if γ < 498 then (aVal n (γ - 23), (vVal n x (γ - 23) + 8 * x) / 9)
  else (vVal n x ((occs S).getD (γ - 498) (0, 0, 0)).2.1,
    vVal n x ((occs S).getD (γ - 498) (0, 0, 0)).2.2)

/-- The mean of bit `j` on display `k` (displays of independent bits). -/
noncomputable def bias (S : QuadSystem) (n : ℕ → ℕ) (x : ℝ) (k j : ℕ) : ℝ :=
  if k = 0 then (if j = 0 then x else 0)
  else if k < 49 then
    (if j < 10 then vVal n x (10 * (k - 1) + j) else if j = 10 then x else 1 - x)
  else if k < 524 then
    (if j < 5 then aVal n (k - 49) else if j = 5 then qVal n x (k - 49)
      else if j < 10 then tVal x ^ 2 ^ (j - 6) else if j = 10 then 1 - aVal n (k - 49)
      else 1 - qVal n x (k - 49))
  else if k < 999 then 0
  else if j % 3 = 0 then (gateIn S n x (4 * (k - 999) + j / 3)).1
  else if j % 3 = 1 then 1 - (gateIn S n x (4 * (k - 999) + j / 3)).1
  else (gateIn S n x (4 * (k - 999) + j / 3)).2

/-- The law on display `k`. -/
noncomputable def law (S : QuadSystem) (n : ℕ → ℕ) (x : ℝ) (k : ℕ) : Cube 12 → ℝ :=
  if 524 ≤ k ∧ k < 999 then w12 (sVal n (k - 524)) (tVal x)
  else bernWeight fun j : Fin 12 => bias S n x k j

variable {S : QuadSystem} {n : ℕ → ℕ} {x : ℝ}

/-! ### The laws and the probabilities of events -/

theorem law_of_not_cmp {k : ℕ} (hk : ¬(524 ≤ k ∧ k < 999)) :
    law S n x k = bernWeight fun j : Fin 12 => bias S n x k j := by
  simp only [law, hk, ite_false]

theorem law_cmpDisp {i : ℕ} (hi : i < 475) :
    law S n x (cmpDisp i) = w12 (sVal n i) (tVal x) := by
  simp [law, cmpDisp, show 524 + i < 999 by omega]

/-- On a display that is not a comparison display, the intersection of the bit events of the
bits `J` has probability the product of their means. -/
theorem evMass_law_eq_prod {k e : ℕ} (hk : ¬(524 ≤ k ∧ k < 999)) {J : Finset ℕ}
    (hJ : J ⊆ range 12) (he : evSet e = J.inf fun r => evSet (bitEv r)) :
    evMass (law S n x k) e = ∏ r ∈ J, bias S n x k r := by
  have hJ' : (range 12).filter (· ∈ J) = J := by rw [filter_mem_eq_inter, inter_eq_right.2 hJ]
  rw [← hJ', prod_filter,
    ← Fin.prod_univ_eq_prod_range (fun r => if r ∈ J then bias S n x k r else 1), ← prod_filter,
    evMass, law_of_not_cmp hk, ← bernProb_forall_mem, bernProb_setOf_eq_sum]
  refine sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [he, mem_inf, mem_filter, mem_univ, true_and]
  refine ⟨fun h i hi => (mem_evSet_bitEv i.isLt).1 (h i hi), fun h r hr => ?_⟩
  exact (mem_evSet_bitEv (mem_range.1 (hJ hr))).2 (h ⟨r, mem_range.1 (hJ hr)⟩ hr)

theorem evMass_law_zero {k : ℕ} (hk : ¬(524 ≤ k ∧ k < 999)) : evMass (law S n x k) 0 = 1 := by
  rw [evMass_law_eq_prod hk (J := ∅) (empty_subset _) (by simp [evSet_zero]), prod_empty]

theorem evMass_law_bitEv {k j : ℕ} (hk : ¬(524 ≤ k ∧ k < 999)) (hj : j < 12) :
    evMass (law S n x k) (bitEv j) = bias S n x k j := by
  rw [evMass_law_eq_prod hk (J := {j}) (by simpa using hj) (by simp), prod_singleton]

theorem evMass_law_pairEv {k j j' : ℕ} (hk : ¬(524 ≤ k ∧ k < 999)) (hj : j < 12) (hj' : j' < 12)
    (hne : j ≠ j') :
    evMass (law S n x k) (pairEv j j') = bias S n x k j * bias S n x k j' := by
  rw [evMass_law_eq_prod hk (J := {j, j'}) (by simp [insert_subset_iff, hj, hj'])
    (by simp [evSet_pairEv hj hj' hne]), prod_pair hne]

/-! ### Means of the bits -/

theorem bias_xDisp : bias S n x xDisp 0 = x := by
  simp [bias, xDisp]

theorem bias_regDisp {i : ℕ} (hi : i < 480) : bias S n x (regDisp i) (i % 10) = vVal n x i := by
  simp [bias, regDisp, show 1 + i / 10 < 49 by omega, Nat.mod_lt, Nat.div_add_mod]

theorem bias_reg_ten {g : ℕ} (hg : g < 48) : bias S n x (1 + g) 10 = x := by
  simp [bias, show 1 + g < 49 by omega]

theorem bias_reg_eleven {g : ℕ} (hg : g < 48) : bias S n x (1 + g) 11 = 1 - x := by
  simp [bias, show 1 + g < 49 by omega]

theorem bias_tab_copy {i j : ℕ} (hi : i < 475) (hj : j < 5) :
    bias S n x (tabDisp i) j = aVal n i := by
  simp [bias, tabDisp, hj, show 49 + i < 524 by omega]

theorem bias_tab_five {i : ℕ} (hi : i < 475) : bias S n x (tabDisp i) 5 = qVal n x i := by
  simp [bias, tabDisp, show 49 + i < 524 by omega]

theorem bias_tab_scale {i s : ℕ} (hi : i < 475) (hs : s < 4) :
    bias S n x (tabDisp i) (6 + s) = tVal x ^ 2 ^ s := by
  simp [bias, tabDisp, show 49 + i < 524 by omega, show 6 + s < 10 by omega,
    show ¬6 + s < 5 by omega, show 6 + s ≠ 5 by omega]

theorem bias_tab_ten {i : ℕ} (hi : i < 475) : bias S n x (tabDisp i) 10 = 1 - aVal n i := by
  simp [bias, tabDisp, show 49 + i < 524 by omega]

theorem bias_tab_eleven {i : ℕ} (hi : i < 475) :
    bias S n x (tabDisp i) 11 = 1 - qVal n x i := by
  simp [bias, tabDisp, show 49 + i < 524 by omega]

/-- The means of the bits `P`, `C`, `H` (`j = 0, 1, 2`) of gate `γ`. -/
theorem bias_gateDisp (γ : ℕ) {j : ℕ} (hj : j < 3) :
    bias S n x (gateDisp γ) (3 * (γ % 4) + j) =
      if j = 0 then (gateIn S n x γ).1 else if j = 1 then 1 - (gateIn S n x γ).1
      else (gateIn S n x γ).2 := by
  have h : 4 * (gateDisp γ - 999) + (3 * (γ % 4) + j) / 3 = γ := by rw [gateDisp]; omega
  simp only [bias, h, show gateDisp γ ≠ 0 by rw [gateDisp]; omega,
    show ¬gateDisp γ < 49 by rw [gateDisp]; omega, show ¬gateDisp γ < 524 by rw [gateDisp]; omega,
    show ¬gateDisp γ < 999 by rw [gateDisp]; omega, show (3 * (γ % 4) + j) % 3 = j by omega,
    ↓reduceIte]

/-! ### Table events -/

theorem evMass_law_monoEv_tabDisp {i a j : ℕ} (hi : i < 475) (ha : a ≤ 5) (hj : j < 10) :
    evMass (law S n x (tabDisp i)) (monoEv a j) = qVal n x i * aVal n i ^ a * tVal x ^ j := by
  rw [evMass_law_eq_prod (by rw [tabDisp]; omega) (filter_subset _ _)
    (evSet_monoEv ha (by omega)), ← prod_monoFactor _ _ _ ha (by omega)]
  refine prod_congr rfl fun r hr => ?_
  have hr10 := lt_ten_of_mem_monoBits ha (by omega) hr
  unfold monoFactor
  split_ifs with h5 h5'
  · exact bias_tab_copy hi h5
  · rw [h5']
    exact bias_tab_five hi
  · obtain ⟨s, rfl⟩ : ∃ s, r = 6 + s := ⟨r - 6, by omega⟩
    simpa using bias_tab_scale hi (s := s) (by omega)

/-! ### Gate inputs and gate events -/

theorem gateIn_chain {γ : ℕ} (hγ : γ < 16) : gateIn S n x γ = (x ^ 2 ^ γ, x ^ 2 ^ γ) := by
  simp [gateIn, hγ]

theorem gateIn_pair {p : ℕ} (hp : p < 6) :
    gateIn S n x (16 + p) = (tVal x ^ 2 ^ (scalePair p).1, tVal x ^ 2 ^ (scalePair p).2) := by
  simp [gateIn, show 16 + p < 22 by omega]

theorem gateIn_force : gateIn S n x 22 = (x, zVal x) := by
  simp [gateIn]

theorem gateIn_rec {i : ℕ} (hi : i < 475) :
    gateIn S n x (23 + i) = (aVal n i, (vVal n x i + 8 * x) / 9) := by
  simp [gateIn, show ¬23 + i < 16 by omega, show ¬23 + i < 22 by omega,
    show 23 + i ≠ 22 by omega, show 23 + i < 498 by omega]

theorem gateIn_prod (o : ℕ) :
    gateIn S n x (498 + o) = (vVal n x ((occs S).getD o (0, 0, 0)).2.1,
      vVal n x ((occs S).getD o (0, 0, 0)).2.2) := by
  simp only [gateIn, show ¬498 + o < 16 by omega, show ¬498 + o < 22 by omega,
    show 498 + o ≠ 22 by omega, show ¬498 + o < 498 by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem not_cmp_gateDisp (γ : ℕ) : ¬(524 ≤ gateDisp γ ∧ gateDisp γ < 999) := by
  rw [gateDisp]
  omega

theorem evMass_law_gate_zero (γ : ℕ) : evMass (law S n x (gateDisp γ)) 0 = 1 :=
  evMass_law_zero (not_cmp_gateDisp γ)

theorem bias_gate_P (γ : ℕ) : bias S n x (gateDisp γ) (3 * (γ % 4)) = (gateIn S n x γ).1 := by
  simpa using bias_gateDisp (S := S) (n := n) (x := x) γ (j := 0) (by norm_num)

theorem bias_gate_C (γ : ℕ) :
    bias S n x (gateDisp γ) (3 * (γ % 4) + 1) = 1 - (gateIn S n x γ).1 := by
  simpa using bias_gateDisp (S := S) (n := n) (x := x) γ (j := 1) (by norm_num)

theorem bias_gate_H (γ : ℕ) : bias S n x (gateDisp γ) (3 * (γ % 4) + 2) = (gateIn S n x γ).2 := by
  simpa using bias_gateDisp (S := S) (n := n) (x := x) γ (j := 2) (by norm_num)

theorem evMass_law_gP (γ : ℕ) : evMass (law S n x (gateDisp γ)) (gP γ) = (gateIn S n x γ).1 := by
  rw [gP, evMass_law_bitEv (not_cmp_gateDisp γ) (by omega), bias_gate_P]

theorem evMass_law_gC (γ : ℕ) :
    evMass (law S n x (gateDisp γ)) (gC γ) = 1 - (gateIn S n x γ).1 := by
  rw [gC, evMass_law_bitEv (not_cmp_gateDisp γ) (by omega), bias_gate_C]

theorem evMass_law_gH (γ : ℕ) : evMass (law S n x (gateDisp γ)) (gH γ) = (gateIn S n x γ).2 := by
  rw [gH, evMass_law_bitEv (not_cmp_gateDisp γ) (by omega), bias_gate_H]

theorem evMass_law_gPH (γ : ℕ) :
    evMass (law S n x (gateDisp γ)) (gPH γ) = (gateIn S n x γ).1 * (gateIn S n x γ).2 := by
  rw [gPH, evMass_law_pairEv (not_cmp_gateDisp γ) (by omega) (by omega) (by omega), bias_gate_P,
    bias_gate_H]

theorem evMass_law_gCH (γ : ℕ) :
    evMass (law S n x (gateDisp γ)) (gCH γ) = (1 - (gateIn S n x γ).1) * (gateIn S n x γ).2 := by
  rw [gCH, evMass_law_pairEv (not_cmp_gateDisp γ) (by omega) (by omega) (by omega), bias_gate_C,
    bias_gate_H]

/-! ### Values of lists of terms -/

theorem lawVal_law_xR : lawVal (law S n x) xR = x := by
  rw [xR, lawVal_cons, lawVal_nil, evMass_law_bitEv (by simp [xDisp]) (by norm_num), bias_xDisp]
  simp

theorem lawVal_law_outR (γ : ℕ) :
    lawVal (law S n x) (outR γ) = (gateIn S n x γ).1 * (gateIn S n x γ).2 := by
  simp [outR, lawVal_cons, evMass_law_gPH]

theorem lawVal_law_vR {i : ℕ} (hi : i < 480) : lawVal (law S n x) (vR i) = vVal n x i := by
  rw [vR, lawVal_cons, lawVal_nil, evMass_law_bitEv (by rw [regDisp]; omega) (by omega),
    bias_regDisp hi]
  simp

theorem lawVal_law_aR {i : ℕ} (hi : i < 475) : lawVal (law S n x) (aR i) = aVal n i := by
  rw [aR, lawVal_cons, lawVal_nil, evMass_law_bitEv (by rw [tabDisp]; omega) (by norm_num),
    bias_tab_copy hi (by norm_num)]
  simp

theorem lawVal_law_chainR {k : ℕ} (hk : k ≤ 16) : lawVal (law S n x) (chainR k) = x ^ 2 ^ k := by
  rcases k with _ | k
  · simp [chainR, lawVal_law_xR]
  · rw [chainR, lawVal_law_outR, gateIn_chain (by omega), ← pow_add, ← two_mul, ← pow_succ']

theorem lawVal_law_scaleR {s : ℕ} (hs : s < 8) :
    lawVal (law S n x) (scaleR s) = tVal x ^ 2 ^ s := by
  rw [scaleR, lawVal_law_outR, gateIn_chain (by omega), ← pow_add, tVal, ← pow_mul, pow_add]
  ring_nf

/-- **Gate residuals vanish** at consistent inputs. -/
theorem lawVal_law_gateRes {γ : ℕ} {a b : List Term} {β : ℤ}
    (ha : lawVal (law S n x) a = (gateIn S n x γ).1)
    (hb : lawVal (law S n x) b = β * (gateIn S n x γ).2) :
    ∀ r ∈ gateRes γ a b β, lawVal (law S n x) r = 0 := by
  intro r hr
  simp only [gateRes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [lawVal_cons, lawVal_negR, ha, evMass_law_gP]
    push_cast
    ring
  · rw [lawVal_cons, lawVal_cons, ha, evMass_law_gC, evMass_law_gate_zero]
    push_cast
    ring
  · rw [lawVal_cons, lawVal_negR, hb, evMass_law_gH]
    ring
  · rw [lawVal_cons, lawVal_cons, lawVal_cons, lawVal_nil, evMass_law_gPH, evMass_law_gCH,
      evMass_law_gH]
    push_cast
    ring

/-! ### Finite image laws -/

theorem sVal_lt_one (i : ℕ) : sVal n i < 1 := by
  rw [sVal, div_lt_one (by positivity)]
  exact_mod_cast (by omega : 1 < n i + 8)

theorem qVal_mul_countNorm (i : ℕ) : qVal n x i * countNorm (sVal n i) (tVal x) ^ 3 = 1 := by
  have := (countNorm_pos (sVal_lt_one (n := n) i).le (by rw [tVal]; positivity : 0 ≤ tVal x)).ne'
  rw [qVal]
  field_simp

/-- Bounds on the intended values. -/
theorem tVal_mem (hx0 : 0 < x) (hx1 : x ≤ 1) : 0 < tVal x ∧ tVal x ≤ 1 :=
  ⟨by rw [tVal]; positivity, pow_le_one₀ hx0.le hx1⟩

theorem aVal_mem (i : ℕ) : 0 ≤ aVal n i ∧ aVal n i ≤ 1 := by
  rw [aVal, sVal, mul_one_div, div_le_one (by positivity)]
  exact ⟨by positivity, by exact_mod_cast (by omega : 8 ≤ n i + 8)⟩

theorem qVal_mem (hx0 : 0 < x) (hx1 : x ≤ 1) (i : ℕ) : 0 ≤ qVal n x i ∧ qVal n x i ≤ 1 := by
  have h := one_le_countNorm (sVal_lt_one (n := n) i).le (tVal_mem hx0 hx1).1.le
  rw [qVal, div_le_one (by positivity)]
  exact ⟨by positivity, one_le_pow₀ h⟩

theorem vVal_mem (hx0 : 0 < x) (hxn : ∀ i, x * n i ≤ 1) (i : ℕ) :
    0 ≤ vVal n x i ∧ vVal n x i ≤ 1 :=
  ⟨by rw [vVal]; positivity, hxn i⟩

theorem gateIn_mem (hx0 : 0 < x) (hx1 : x ≤ 1) (hxn : ∀ i, x * n i ≤ 1) (γ : ℕ) :
    (0 ≤ (gateIn S n x γ).1 ∧ (gateIn S n x γ).1 ≤ 1) ∧
      0 ≤ (gateIn S n x γ).2 ∧ (gateIn S n x γ).2 ≤ 1 := by
  have hpow {c : ℝ} (h : 0 ≤ c ∧ c ≤ 1) (m : ℕ) : 0 ≤ c ^ m ∧ c ^ m ≤ 1 :=
    ⟨pow_nonneg h.1 m, pow_le_one₀ h.1 h.2⟩
  have hx : 0 ≤ x ∧ x ≤ 1 := ⟨hx0.le, hx1⟩
  have ht : 0 ≤ tVal x ∧ tVal x ≤ 1 := ⟨(tVal_mem hx0 hx1).1.le, (tVal_mem hx0 hx1).2⟩
  unfold gateIn
  split_ifs
  · exact ⟨hpow hx _, hpow hx _⟩
  · exact ⟨hpow ht _, hpow ht _⟩
  · exact ⟨hx, hpow hx 65536⟩
  · have hv := vVal_mem hx0 hxn (γ - 23)
    exact ⟨aVal_mem _, by linarith [hv.1], by linarith [hv.2]⟩
  · exact ⟨vVal_mem hx0 hxn _, vVal_mem hx0 hxn _⟩

theorem isBias_bias (hx0 : 0 < x) (hx1 : x ≤ 1) (hxn : ∀ i, x * n i ≤ 1) (k : ℕ) :
    IsBias fun j : Fin 12 => bias S n x k j := by
  have hx : 0 ≤ x ∧ x ≤ 1 := ⟨hx0.le, hx1⟩
  have ht := tVal_mem hx0 hx1
  have h1 {c : ℝ} (h : 0 ≤ c ∧ c ≤ 1) : 0 ≤ 1 - c ∧ 1 - c ≤ 1 := ⟨by linarith, by linarith⟩
  intro j
  change 0 ≤ bias S n x k j ∧ bias S n x k j ≤ 1
  unfold bias
  split_ifs
  · exact hx
  · exact ⟨le_rfl, zero_le_one⟩
  · exact vVal_mem hx0 hxn _
  · exact hx
  · exact h1 hx
  · exact aVal_mem _
  · exact qVal_mem hx0 hx1 _
  · exact ⟨pow_nonneg ht.1.le _, pow_le_one₀ ht.1.le ht.2⟩
  · exact h1 (aVal_mem _)
  · exact h1 (qVal_mem hx0 hx1 _)
  · exact ⟨le_rfl, zero_le_one⟩
  · exact (gateIn_mem hx0 hx1 hxn _).1
  · exact h1 (gateIn_mem hx0 hx1 hxn _).1
  · exact (gateIn_mem hx0 hx1 hxn _).2

theorem law_mem (hx0 : 0 < x) (hx1 : x ≤ 1) (hxn : ∀ i, x * n i ≤ 1) (k : ℕ) :
    law S n x k ∈ finiteImageLaws (Cube 12) := by
  unfold law
  split_ifs with hk
  · exact w12_mem_finiteImageLaws (by omega) (tVal_mem hx0 hx1).1 (tVal_mem hx0 hx1).2
  · have h : (bernWeight fun j : Fin 12 => bias S n x k j) =
        readingLaw (fun j : Fin 12 => bias S n x k j) id :=
      funext fun v => (bernExp_ite_eq _ v).symm
    rw [h]
    exact readingLaw_mem_finiteImageLaws (isBias_bias hx0 hx1 hxn k) monotone_id

end PosetLaws.Undecidability.Witness
