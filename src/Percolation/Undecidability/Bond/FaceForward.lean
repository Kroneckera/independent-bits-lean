/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.Equation
public import Percolation.Law.JoinTrace
public import Percolation.Undecidability.Bond.Clearing
public import Percolation.Undecidability.Chain.ColourWord.Network
public import Percolation.Undecidability.Compactness.Face.Approximation

/-!
# Soundness of the eight-terminal face test

See `GUIDE.md` §10. The mesh powers in the tolerance pay for two polynomial evaluations:
the decoder on a box of radius proportional to `s⁻⁴` and the shifted product on a box of
radius proportional to `s⁻¹`. The denominator gap forces every shifted argument to be a
positive integer. A product of integer values of absolute value less than one must vanish.
-/

@[expose] public section

open Finset PosetLaws
open scoped Percolation.Partitions

namespace Percolation

open BondChain WordCode

/-! ### Ranges of the network readings -/

private theorem weight_mem_unit {μ : Setoid (Fin 8) → ℝ} (hA : 0 < massA μ)
    (hO : 0 < massO μ) (i : Fin 9) : (nineWRat i).eval μ ∈ Set.Icc (0 : ℝ) 1 := by
  have hρ := ratioRho_pos hA hO
  have hu (j : Fin 8) : auxU μ j ∈ Set.Icc (0 : ℝ) 1 := by
    unfold auxU
    split <;> exact ⟨by positivity, (div_le_one (by positivity)).2
      (le_add_of_nonneg_right (by positivity))⟩
  have hv (l : ℕ) : (if hl : l < 8 then 1 - auxU μ ⟨l, hl⟩ else 1) ∈ Set.Icc (0 : ℝ) 1 := by
    split
    · exact ⟨sub_nonneg.mpr (hu _).2, sub_le_self _ (hu _).1⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hi : (if h : i.val < 8 then auxU μ ⟨i.val, h⟩ else 1) ∈ Set.Icc (0 : ℝ) 1 := by
    split
    · exact hu _
    · exact ⟨zero_le_one, le_rfl⟩
  rw [(nineWRat_spec hA hO i).2]
  have hp := prod_nonneg (s := range i.val) (fun l _ => (hv l).1)
  exact ⟨mul_nonneg hi.1 hp, (mul_le_of_le_one_left hp hi.2).trans
    (prod_le_one₀ (fun l _ => (hv l).1) (fun l _ => (hv l).2))⟩

private theorem face_reading_bounds {μ : Setoid (Fin 8) → ℝ}
    (hμ : μ ∈ simplex (Setoid (Fin 8))) (hA : 0 < massA μ) (hO : 0 < massO μ) :
    let s := nineSRat.eval μ
    0 < s ∧ s ≤ 1 / 4 ∧ ∀ i, (nineMRat i).eval μ ∈ Set.Icc 1 (1 / s) := by
  intro s
  have hmiss (i : Fin 6) := hA.trans_le (massA_le_probeMissProb hμ.1 hμ.2 i)
  have hv : auxV μ ≤ 1 := (div_le_one (add_pos (hmiss screenProbeC) (hmiss screenProbeD))).2
    (le_add_of_nonneg_right (hmiss _).le)
  obtain ⟨_, hs, he⟩ := nineSRat_spec hμ hA
  have hs' : s ≤ 1 / (9 * 76) := he.trans_le (div_le_div_of_nonneg_right hv (by norm_num))
  refine ⟨hs, hs'.trans (by norm_num), fun i => ?_⟩
  have hL : 9 ≤ 1 / (76 * s) := (le_div_iff₀ (by positivity)).2 (by linarith only [hs'])
  have hU : 1 / (76 * s) ≤ 1 / s :=
    div_le_div_of_nonneg_left zero_le_one hs (le_mul_of_one_le_left hs.le (by norm_num))
  have hw := weight_mem_unit hA hO i
  rw [(nineMRat_spec hμ hA hO i).2, ← he]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hL) hw.1),
    (add_le_add_right (mul_le_of_le_one_right (sub_nonneg.mpr hL) hw.2) 1).trans
      (by linarith only [hU])⟩

/-! ### Polynomial errors at the two scales -/

/-- On a box growing as `1 / r`, an input error of order `r ^ d` cancels the growth of
any polynomial of degree at most `d`. Only one input needs a separate box estimate. -/
private theorem scaled_eval_error {σ : Type*} {S : Set σ} {P : PolyList σ} {d : ℕ}
    (hP : P.UsesOnly S) (hd : P.degree ≤ d) {A r ε : ℝ} (hA : 0 ≤ A)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) {x z : σ → ℝ}
    (hx : ∀ i ∈ S, |x i| ≤ A / r) (hxz : ∀ i ∈ S, |x i - z i| ≤ ε * r ^ d) :
    |P.eval x - P.eval z| ≤ P.coeffSum * (d : ℝ) * (A + 1) ^ d * ε := by
  have hT : 1 ≤ (A + 1) / r := (one_le_div hr).2 (hr₁.trans (le_add_of_nonneg_left hA))
  have hδ : 0 ≤ ε * r ^ d := mul_nonneg hε.1 (pow_nonneg hr.le _)
  have hδ' : ε * r ^ d ≤ 1 / r :=
    ((mul_le_of_le_one_left (pow_nonneg hr.le d) hε.2).trans
      (pow_le_one₀ hr.le hr₁)).trans ((one_le_div hr).2 hr₁)
  have hz (i) (hi : i ∈ S) : |z i| ≤ (A + 1) / r := by
    rw [add_div]
    have h := abs_sub_le (0 : ℝ) (x i) (z i)
    simp only [zero_sub, abs_neg] at h
    exact h.trans (add_le_add (hx i hi) ((hxz i hi).trans hδ'))
  have h := hP.abs_eval_sub_le hd hT hδ
    (fun i hi => (hx i hi).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right
      zero_le_one) hr.le)) hz hxz
  refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hT (Nat.sub_le d 1)) (by positivity)) hδ).trans_eq ?_)
  rw [div_pow]
  field_simp

private theorem word_reading_bound {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℕ) (i : Fin 9) :
    |wordReadings w i| ≤ 3 * (k : ℝ) ^ 4 := by
  rw [wordReadings, abs_of_nonneg (Nat.cast_nonneg _)]
  suffices wordReadingsNat w i ≤ 3 * k ^ 4 by exact_mod_cast this
  have hm (j r : ℕ) (hr : r ≤ 3) : wordMoment w j r ≤ 3 * k ^ 4 := by
    calc
      _ ≤ ∑ _ : Fin k, 3 * k ^ 3 := by
        refine sum_le_sum fun l _ => ?_
        split
        · exact Nat.mul_le_mul (show wordWeight k l ≤ 3 by unfold wordWeight; split <;> decide)
            ((Nat.pow_le_pow_left l.isLt.le r).trans (Nat.pow_le_pow_right hk hr))
        · exact Nat.zero_le _
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  fin_cases i
  · exact (le_self_pow₀ hk (by decide : 4 ≠ 0)).trans (Nat.le_mul_of_pos_left _ (by decide))
  all_goals exact hm _ _ (by decide)

private theorem decoder_error_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {s ε : ℝ}, 0 < s → s ≤ 1 → ε ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {k : ℕ} {w : Fin k → ℕ} {z : Fin 9 → ℝ}, 1 ≤ k → z 0 = 1 / s →
        (∀ i, |z i - wordReadings w i| ≤ ε * (s ^ 4) ^ 8) →
        ∀ i, |wordCodeDecode (wordReadings w) i - wordCodeDecode z i| ≤ K * ε := by
  let B := univ.sup fun i => (wordCodeDecodeIntPoly i).coeffSum
  refine ⟨(B : ℝ) * 8 * 49 ^ 8, by positivity, ?_⟩
  intro s ε hs hs₁ hε k w z hk hz herr i
  have hk' : (k : ℝ) ≤ 2 / s := by
    have h := herr 0
    rw [hz] at h
    have h₁ : ε * (s ^ 4) ^ 8 ≤ 1 := (mul_le_of_le_one_left (by positivity) hε.2).trans
      (pow_le_one₀ (by positivity) (pow_le_one₀ hs.le hs₁))
    have h₂ : -(1 : ℝ) ≤ 1 / s - (k : ℝ) := (abs_le.mp (h.trans h₁)).1
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_div]
    linarith only [h₂, (one_le_div hs).2 hs₁]
  have hbox (j : Fin 9) : |wordReadings w j| ≤ 48 / s ^ 4 := by
    calc
      _ ≤ 3 * (k : ℝ) ^ 4 := word_reading_bound hk w j
      _ ≤ 3 * (2 / s) ^ 4 := by gcongr
      _ = _ := by rw [div_pow, ← mul_div_assoc]; norm_num
  have hu : (wordCodeDecodeIntPoly i).UsesOnly Set.univ := fun _ _ _ _ => Set.mem_univ _
  have h := scaled_eval_error hu (degree_wordCodeDecodeIntPoly_le i) (by norm_num : (0 : ℝ) ≤ 48)
    (pow_pos hs 4) (pow_le_one₀ hs.le hs₁) hε (fun j _ => hbox j)
    (z := z) (fun j _ => (abs_sub_comm _ _).trans_le (herr j))
  rw [eval_wordCodeDecodeIntPoly, eval_wordCodeDecodeIntPoly, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)] at h
  have hD : (1 : ℝ) ≤ wordCodeDenom := by exact_mod_cast wordCodeDenom_pos
  have hB : (wordCodeDecodeIntPoly i).coeffSum ≤ B := le_sup (f := fun j =>
    (wordCodeDecodeIntPoly j).coeffSum) (mem_univ i)
  refine (le_mul_of_one_le_left (abs_nonneg _) hD).trans (h.trans ?_)
  rw [show (48 : ℝ) + 1 = 49 by norm_num, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (by gcongr) hε.1

private theorem scale_estimates {s M : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hM : 1 ≤ M) (d : ℕ) :
    let y := (s / M) ^ (72 * (d + 4 * 8 + 30))
    let e := s ^ d / M
    0 < y ∧ y ^ 2 ≤ e ∧ y ^ (1 / 36 : ℝ) ≤ M⁻¹ * s ^ 20 ∧
      y ^ (1 / 72 : ℝ) * s ^ (-9 : ℤ) ≤ e * (s ^ 4) ^ 8 := by
  intro y e
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hy : 0 < y := pow_pos (div_pos hs hM₀) _
  have hy₁ : y ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hM₀).2 (hs₁.trans hM))
  have hroot : y ^ (1 / 72 : ℝ) = (s / M) ^ (d + 4 * 8 + 30) := by
    unfold y
    rw [Nat.mul_comm 72, pow_mul, one_div]
    exact Real.pow_rpow_inv_natCast (by positivity) (by decide : 72 ≠ 0)
  have hpow {n : ℕ} (hn : n ≤ d + 4 * 8 + 30) : y ^ (1 / 72 : ℝ) ≤ s ^ n / M := by
    rw [hroot, div_pow]
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hs.le hs₁ hn) hM₀
      (le_self_pow₀ hM (by omega))
  refine ⟨hy, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast y 2]
    exact (Real.rpow_le_rpow_of_exponent_ge hy hy₁ (by norm_num : (1 / 72 : ℝ) ≤ (2 : ℕ))).trans
      (hpow (by omega))
  · rw [inv_mul_eq_div]
    exact (Real.rpow_le_rpow_of_exponent_ge hy hy₁ (by norm_num : (1 / 72 : ℝ) ≤ 1 / 36)).trans
      (hpow (by omega))
  · rw [zpow_neg, show (9 : ℤ) = (9 : ℕ) from rfl, zpow_natCast, ← div_eq_mul_inv,
      div_le_iff₀ (pow_pos hs 9)]
    refine (hpow (n := d + 4 * 8 + 9) (by omega)).trans_eq ?_
    rw [pow_add, pow_add, pow_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]

/-! ### Integer gaps -/

private theorem decoder_ge_one {k : ℕ} (w : Fin k → ℕ) (i : Fin 9) {m : ℝ} (hm : 1 ≤ m)
    (he : |wordCodeDecode (wordReadings w) i - m| < (wordCodeDenom : ℝ)⁻¹) :
    1 ≤ wordCodeDecode (wordReadings w) i := by
  obtain ⟨c, hc⟩ := exists_int_wordCodeDenom_mul_decode w i
  have hD := Nat.cast_pos (α := ℝ) |>.2 wordCodeDenom_pos
  have h : (wordCodeDenom : ℝ) - 1 < (c : ℝ) := by
    have hl : 1 - (wordCodeDenom : ℝ)⁻¹ < wordCodeDecode (wordReadings w) i := by
      linarith only [hm, (abs_lt.mp he).1]
    have hlt := mul_lt_mul_of_pos_left hl hD
    rwa [mul_sub, mul_one, mul_inv_cancel₀ hD.ne', hc] at hlt
  have hc' : (wordCodeDenom : ℤ) - 1 < c := by exact_mod_cast h
  rw [← le_mul_iff_one_le_right hD, hc]
  exact_mod_cast Int.sub_one_lt_iff.mp hc'

private theorem root_of_small_product {Q : PolyList ℕ} (hU : Q.UsesOnly {i | i < 9})
    {k : ℕ} (w : Fin k → ℕ) (hlo : ∀ i, 1 ≤ wordCodeDecode (wordReadings w) i)
    (hsmall : |(shiftedProductPoly wordCodeDenom Q).eval fun i =>
      if hi : i < 9 then wordCodeDecode (wordReadings w) ⟨i, hi⟩ else 0| < 1) : Q.HasPosRoot := by
  by_contra hroot
  apply hsmall.not_ge
  rw [(shiftedProductPoly_spec wordCodeDenom Q hU).2.2, Finset.abs_prod]
  refine one_le_prod₀ fun a _ => ?_
  obtain ⟨n, hn, he⟩ := wordCode_shifts_pos w hlo (fun i => (a i).isLt)
  let N (i : ℕ) := if hi : i < 9 then n ⟨i, hi⟩ else 1
  have hN (i : ℕ) : 0 < N i := by
    unfold N
    split
    · exact hn _
    · exact one_pos
  have hne : Q.eval (fun i => (N i : ℤ)) ≠ 0 := fun h => hroot ⟨N, hN, h⟩
  have heval := hU.eval_congr (ν := fun i => (N i : ℝ)) (μ := fun i => if hi : i < 9 then
    (wordCodeDenom : ℝ) * (if h : i < 9 then wordCodeDecode (wordReadings w) ⟨i, h⟩ else 0) -
      ((a ⟨i, hi⟩ : ℕ) : ℝ) else 0) (fun i (hi : i < 9) => by
        simp only [N, dite_eq_left hi]; exact he ⟨i, hi⟩)
  rw [heval, PolyList.eval_natCast, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hne

private theorem face_errors {μ : Setoid (Fin 8) → ℝ} (hμ : μ ∈ simplex (Setoid (Fin 8)))
    (hA : 0 < massA μ) (hO : 0 < massO μ) {y p : ℝ}
    (h : 0 < y ^ 4 - p ^ 2 - (nineTestRatList.map fun r => (r.eval μ) ^ 2).sum) :
    |p| < y ^ 2 ∧ (∀ e ∈ colourWordResiduals μ (nineSRat.eval μ), |e| ≤ y ^ 2) ∧
      ∀ i, |wordCodeDecode (netWordReadings μ (nineSRat.eval μ)) i - (nineMRat i).eval μ| ≤
        y ^ 2 := by
  obtain ⟨hd, he⟩ := nineTestRatList_spec hμ hA hO
  have hy : (y ^ 2) ^ 2 = y ^ 4 := (pow_mul y 2 2).symm
  have ht : AcceptsWithin ((y ^ 2) ^ 2 - p ^ 2) nineTestRatList μ :=
    ⟨hd, by rw [hy]; exact sub_pos.mp h⟩
  have hnn : 0 ≤ (nineTestRatList.map fun r => (r.eval μ) ^ 2).sum :=
    List.sum_nonneg (List.forall_mem_map.2 fun r _ => sq_nonneg _)
  have hp := abs_lt_of_sq_lt_sq (sub_pos.mp (hnn.trans_lt ht.2)) (sq_nonneg y)
  have hle : ∀ e ∈ nineTestRatList.map (fun r => r.eval μ), |e| ≤ y ^ 2 := by
    rw [List.forall_mem_map]
    exact fun r hr => abs_le_of_sq_le_sq
      ((ht.sq_eval_lt hr).le.trans (sub_le_self _ (sq_nonneg p))) (sq_nonneg y)
  rw [he] at hle
  exact ⟨hp, fun e he => hle e (List.mem_append.mpr (.inl he)), fun i => hle _
    (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))⟩

/-- Passing to the decoded vector costs less than the integer gap, independently of the
coefficients: their sum is absorbed by `B` in the error tolerance. -/
private theorem shifted_value_small {P : PolyList ℕ} {d : ℕ} (hu : P.UsesOnly {i | i < 9})
    (hd : P.degree ≤ d) {H B L s : ℝ} (hH : 1 ≤ H) (hB : 1 ≤ B) (hc : P.coeffSum ≤ B)
    (hL : 0 ≤ L) (hlarge : d * (2 : ℝ) ^ d * L + 1 < H) (hs : 0 < s) (hs₁ : s ≤ 1)
    {x z : Fin 9 → ℝ} (hx : ∀ i, x i ∈ Set.Icc 1 (1 / s))
    (hclose : ∀ i, |z i - x i| ≤ L * (s ^ d / (H * B))) (hδ : L / H ≤ 1)
    (hval : |P.eval fun i => if hi : i < 9 then x ⟨i, hi⟩ else 0| ≤ 1 / H) :
    |P.eval fun i => if hi : i < 9 then z ⟨i, hi⟩ else 0| < 1 := by
  have hH₀ := zero_lt_one.trans_le hH
  have hB₀ := zero_lt_one.trans_le hB
  have hε : L / (H * B) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity,
    (div_le_div_of_nonneg_left hL hH₀ (le_mul_of_one_le_right hH₀.le hB)).trans hδ⟩
  let ext (f : Fin 9 → ℝ) (i : ℕ) := if hi : i < 9 then f ⟨i, hi⟩ else 0
  have hdiff := scaled_eval_error hu hd zero_le_one hs hs₁ hε (x := ext x) (z := ext z)
    (fun i (hi : i < 9) => by
      simp only [ext, dite_eq_left hi, abs_of_nonneg (zero_le_one.trans (hx ⟨i, hi⟩).1)]
      exact (hx _).2)
    (fun i (hi : i < 9) => by
      simp only [ext, dite_eq_left hi]
      rw [abs_sub_comm, div_mul_eq_mul_div, mul_div_assoc]
      exact hclose _)
  have htri := abs_sub_le (0 : ℝ) (P.eval (ext x)) (P.eval (ext z))
  simp only [zero_sub, abs_neg] at htri
  refine htri.trans_lt ((add_le_add hval hdiff).trans_lt ?_)
  calc
    _ ≤ 1 / H + B * d * (1 + 1) ^ d * (L / (H * B)) := by gcongr
    _ = (d * (2 : ℝ) ^ d * L + 1) / H := by
      rw [one_add_one_eq_two]
      field_simp
      ring
    _ < 1 := (div_lt_one hH₀).2 hlarge

/-- For every input degree a single positive scale works for all equations on nine
unknowns: positivity at a bond law on the anchor face implies a positive integral root. -/
theorem faceScaleH_forward (g : ℕ) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ {Q : PolyList ℕ}, Q.UsesOnly {i | i < 9} → Q.degree ≤ g →
      ∀ {μ : Setoid (Fin 8) → ℝ}, μ ∈ bondLaws (Fin 8) →
        μ ∈ zeroFace (anchorForbiddenEvent (0 : Fin 8) 1) →
        0 < (clearFacePosPoly g H Q).eval μ → Q.HasPosRoot := by
  obtain ⟨c, C, hc, hC, extract⟩ := colourWord_network_extract
  obtain ⟨K, hK, decode⟩ := decoder_error_bound
  let L := K * C + 1
  have hL : 0 < L := by positivity
  let d := wordCodeDenom ^ 9 * g
  obtain ⟨H, h⟩ := exists_nat_gt (max (max c⁻¹ C)
    (max (L * wordCodeDenom) (d * (2 : ℝ) ^ d * L + 1)))
  rw [max_lt_iff, max_lt_iff, max_lt_iff] at h
  have hH₀ := hC.trans h.1.2
  have hH : 1 ≤ H := Nat.cast_pos.mp hH₀
  have hH₁ : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hD₀ : (0 : ℝ) < wordCodeDenom := Nat.cast_pos.mpr wordCodeDenom_pos
  have hgap : L / H < (wordCodeDenom : ℝ)⁻¹ := by
    rw [div_lt_iff₀ hH₀, inv_mul_eq_div, lt_div_iff₀ hD₀]
    exact h.2.1
  have hδ := hgap.le.trans (inv_le_one_of_one_le₀ (by exact_mod_cast wordCodeDenom_pos))
  refine ⟨H, hH, fun {Q} hU hdeg {μ} hμ hface hpos => ?_⟩
  have hμS := bondClosure_subset_simplex (subset_closure hμ)
  have hZ : massZ μ = 0 := (mem_zeroFace_iff_lawProb_eq_zero hμS.1).mp hface
  obtain ⟨hA, hO, htest⟩ := ((clearFacePosPoly_spec hH hU hdeg).2.2 μ hμS).mp hpos
  let P := shiftedProductPoly wordCodeDenom Q
  let B := 1 + P.coeffSum
  let M := ((H * B : ℕ) : ℝ)
  let s := nineSRat.eval μ
  let y := (s / M) ^ (72 * (d + 4 * 8 + 30))
  let e := s ^ d / M
  let x (i : Fin 9) := (nineMRat i).eval μ
  have hB : (1 : ℝ) ≤ B := by exact_mod_cast (Nat.le_add_right 1 P.coeffSum)
  have hM : (H : ℝ) ≤ M := (le_mul_of_one_le_right hH₀.le hB).trans_eq (Nat.cast_mul H B).symm
  obtain ⟨hs, hs₄, hx⟩ := face_reading_bounds hμS hA hO
  have hs₁ : s ≤ 1 := hs₄.trans (by norm_num)
  obtain ⟨hy, hy₂, hy₃₆, hy₇₂⟩ := scale_estimates hs hs₁ (hH₁.trans hM) d
  have he : e ≤ 1 / H := div_le_div₀ zero_le_one (pow_le_one₀ hs.le hs₁) hH₀ hM
  have he₀ : 0 < e := div_pos (pow_pos hs _) (hH₀.trans_le hM)
  obtain ⟨hp, hr, hm⟩ := face_errors hμS hA hO (y := y) (p := P.eval fun i =>
    if hi : i < 9 then x ⟨i, hi⟩ else 0) htest
  have hcM := (inv_le_comm₀ (hH₀.trans_le hM) hc).mpr (h.1.1.le.trans hM)
  obtain ⟨k, w, hk, _, _, hz⟩ := extract hμ hO hA hZ hs hs₄ hy
    (hy₃₆.trans (mul_le_mul_of_nonneg_right hcM (by positivity))) hr
  have hCe : C * e ≤ 1 := (mul_le_mul_of_nonneg_left he hC.le).trans
    (by rw [mul_one_div]; exact (div_le_one hH₀).mpr h.1.2.le)
  have hdec := decode hs hs₁ ⟨(mul_pos hC he₀).le, hCe⟩ (w := w)
    (z := netWordReadings μ s) (le_trans (by decide) hk) rfl (fun i => by
      have hi := hz i
      rw [mul_assoc] at hi
      rw [mul_assoc]
      exact hi.trans (mul_le_mul_of_nonneg_left hy₇₂ hC.le))
  have hclose (i) : |wordCodeDecode (wordReadings w) i - x i| ≤ L * e := by
    rw [show L = K * C + 1 from rfl, add_mul, one_mul, mul_assoc]
    exact (abs_sub_le _ _ _).trans (add_le_add (hdec i) ((hm i).trans hy₂))
  have hLe : L * e ≤ L / H := (mul_le_mul_of_nonneg_left he hL.le).trans_eq (mul_one_div _ _)
  refine root_of_small_product hU w (fun i => decoder_ge_one w i (hx i).1
    (((hclose i).trans hLe).trans_lt hgap)) ?_
  obtain ⟨hu, hd, _⟩ := shiftedProductPoly_spec wordCodeDenom Q hU
  apply shifted_value_small hu (hd.trans (Nat.mul_le_mul_left _ hdeg)) hH₁ hB
    (by exact_mod_cast Nat.le_add_left P.coeffSum 1) hL.le h.2.2 hs hs₁ hx _ hδ
    ((hp.le.trans hy₂).trans he)
  intro i
  rw [← Nat.cast_mul]
  exact hclose i

end Percolation
