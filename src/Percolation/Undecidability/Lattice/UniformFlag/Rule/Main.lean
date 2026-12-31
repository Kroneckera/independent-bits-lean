/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Computable
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.SlotReading
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Witness.Main

/-!
# The uniform substitution rule

Outline: `GUIDE.md` §10.18. The rational coordinates have a common denominator bounded by the
frame determinant estimate. Their arithmetic errors are smaller than the least possible nonzero
value. The power sum forces integrality and the cofactor check gives a positive root. The converse
uses the axial placement.
-/

@[expose] public section

open Filter Finset PosetLaws

namespace Percolation.Lattice.UniformFlag

/-- Clearing denominators of a polynomial of degree `≤ k` at rationals of denominator `D`:
if `|F.eval y| < 1 / D^k` and every `D * y i` is an integer, then `F.eval y = 0`. -/
private theorem eval_eq_zero_of_abs_lt_inv_pow {m k D : ℕ} {F : PolyList ℕ}
    (hFu : F.UsesOnly {i | i < m}) (hFd : F.degree ≤ k) (hDpos : 1 ≤ D) {y : ℕ → ℚ}
    (hden : ∀ i < m, ∃ n : ℤ, y i = (n : ℚ) / (D : ℚ))
    (hlt : |F.eval fun i => (y i : ℝ)| < 1 / (D : ℝ) ^ k) :
    F.eval (fun i => (y i : ℝ)) = 0 := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  choose n0 hn0 using hden
  let n : ℕ → ℤ := fun i => if hi : i < m then n0 i hi else 0
  have hn : ∀ i < m, (y i : ℝ) = (n i : ℝ) / (D : ℝ) := fun i hi => by
    simp only [n, hi, ↓reduceDIte]
    exact_mod_cast hn0 i hi
  have hint : ∃ z : ℤ, (z : ℝ) = (D : ℝ) ^ k * F.eval fun i => (y i : ℝ) := by
    refine ⟨(F.map fun t => t.1 * (D : ℤ) ^ (k - t.2.length) * (t.2.map n).prod).sum, ?_⟩
    rw [PolyList.eval, ← List.sum_map_mul_left, Int.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    have hlen : t.2.length ≤ k := (PolyList.degree_le_iff.1 hFd) t ht
    have hprod : ∀ l : List ℕ, (∀ i ∈ l, i < m) →
        (l.map fun i => (y i : ℝ)).prod = ((l.map n).prod : ℝ) / (D : ℝ) ^ l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.forall_mem_cons] at hl
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Int.cast_mul,
          List.length_cons, pow_succ, hn i hl.1, ih hl.2]
        field_simp [hD0.ne']
    dsimp only [Function.comp_def]
    rw [hprod t.2 (hFu t ht), Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    have hpow : (D : ℝ) ^ (k - t.2.length) * (D : ℝ) ^ t.2.length = (D : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hlen]
    field_simp [hD0.ne']
    linear_combination (t.1 : ℝ) * ((t.2.map n).prod : ℝ) * hpow
  obtain ⟨z, hz⟩ := hint
  have habs : |(z : ℝ)| < 1 := by
    rw [hz, abs_mul, abs_of_pos (pow_pos hD0 k)]
    exact (mul_lt_mul_of_pos_left hlt (pow_pos hD0 k)).trans_eq
      (mul_one_div_cancel (pow_pos hD0 k).ne')
  have hz0 : z = 0 := by
    have : (|z| : ℝ) < 1 := by simpa using habs
    have h1 : |z| < 1 := by exact_mod_cast this
    have ⟨h2, h3⟩ := abs_lt.1 h1
    omega
  rw [hz0, Int.cast_zero, eq_comm, mul_eq_zero] at hz
  exact hz.resolve_left (pow_pos hD0 k).ne'

/-- Algebraic denominator-clearing bound for `eval_eq_zero_of_accepts_arith`. -/
private theorem arith_perturbation_bound {d k : ℕ} {B S D0 Escale H w_inv Fsum c1 : ℝ}
    (hB0 : 0 ≤ B) (hS0 : 0 ≤ S) (hD0_one : 1 ≤ D0) (hE1 : 1 ≤ Escale) (hw_inv1 : 1 ≤ w_inv)
    (hc1_pos : 0 < c1) (hF_le : Fsum ≤ H) (hF_nn : 0 ≤ Fsum)
    (habsorb : 10 ^ 6 * (d + 1 : ℝ) ^ 8 * (k + 1 : ℝ) * Escale ^ 4 *
      (1 + B * S) ^ (k + 10) * H * D0 ^ (2 * k) * w_inv ^ 4 ≤ Real.exp (c1 * S / 4)) :
    2 * D0 ^ k * (Fsum * (k : ℝ) * (1 + D0 * B * S) ^ (k - 1)) ≤ Real.exp (c1 * S / 2) := by
  have hBS_nn : 0 ≤ B * S := mul_nonneg hB0 hS0
  have h1BS : 1 ≤ 1 + B * S := by linarith only [hBS_nn]
  have hT_le : 1 + D0 * B * S ≤ D0 * (1 + B * S) := by nlinarith only [hD0_one, hBS_nn]
  have hT_pow : (1 + D0 * B * S) ^ (k - 1) ≤ D0 ^ k * (1 + B * S) ^ (k + 10) := by
    calc (1 + D0 * B * S) ^ (k - 1)
        ≤ (D0 * (1 + B * S)) ^ (k - 1) :=
          pow_le_pow_left₀ (by positivity) hT_le _
      _ = D0 ^ (k - 1) * (1 + B * S) ^ (k - 1) := mul_pow _ _ _
      _ ≤ D0 ^ k * (1 + B * S) ^ (k + 10) :=
          mul_le_mul (pow_le_pow_right₀ hD0_one (Nat.sub_le k 1))
            (pow_le_pow_right₀ h1BS (by omega)) (by positivity) (by positivity)
  have hD2 : D0 ^ k * D0 ^ k = D0 ^ (2 * k) := by rw [← pow_add, two_mul]
  have hH_nn : 0 ≤ H := hF_nn.trans hF_le
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (k : ℝ) ≤ k + 1 := by linarith only
  have hstep : 2 * D0 ^ k * (Fsum * (k : ℝ) * (1 + D0 * B * S) ^ (k - 1)) ≤
      2 * ((k + 1 : ℝ) * (1 + B * S) ^ (k + 10) * H * D0 ^ (2 * k)) := by
    calc 2 * D0 ^ k * (Fsum * (k : ℝ) * (1 + D0 * B * S) ^ (k - 1))
        ≤ 2 * D0 ^ k * (H * (k + 1 : ℝ) * (D0 ^ k * (1 + B * S) ^ (k + 10))) := by gcongr
      _ = 2 * ((k + 1 : ℝ) * (1 + B * S) ^ (k + 10) * H * (D0 ^ k * D0 ^ k)) := by ring
      _ = _ := by rw [hD2]
  have hbig : (2 : ℝ) ≤ 10 ^ 6 * (d + 1 : ℝ) ^ 8 * Escale ^ 4 * w_inv ^ 4 := by
    have hd1' : (1 : ℝ) ≤ (d + 1 : ℝ) ^ 8 :=
      one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg d))
    have hE4 : (1 : ℝ) ≤ Escale ^ 4 := one_le_pow₀ hE1
    have hw4 : (1 : ℝ) ≤ w_inv ^ 4 := one_le_pow₀ hw_inv1
    have hprod1 : (1 : ℝ) ≤ (d + 1 : ℝ) ^ 8 * Escale ^ 4 * w_inv ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1' hE4) hw4
    linarith only [hprod1]
  have hnonneg : 0 ≤ (k + 1 : ℝ) * (1 + B * S) ^ (k + 10) * H * D0 ^ (2 * k) := by positivity
  have h1 : 2 * D0 ^ k * (Fsum * (k : ℝ) * (1 + D0 * B * S) ^ (k - 1)) ≤
      10 ^ 6 * (d + 1 : ℝ) ^ 8 * (k + 1 : ℝ) * Escale ^ 4 *
        (1 + B * S) ^ (k + 10) * H * D0 ^ (2 * k) * w_inv ^ 4 := by
    calc 2 * D0 ^ k * (Fsum * (k : ℝ) * (1 + D0 * B * S) ^ (k - 1))
        ≤ 2 * ((k + 1 : ℝ) * (1 + B * S) ^ (k + 10) * H * D0 ^ (2 * k)) := hstep
      _ ≤ (10 ^ 6 * (d + 1 : ℝ) ^ 8 * Escale ^ 4 * w_inv ^ 4) *
            ((k + 1 : ℝ) * (1 + B * S) ^ (k + 10) * H * D0 ^ (2 * k)) :=
          mul_le_mul_of_nonneg_right hbig hnonneg
      _ = _ := by ring
  exact h1.trans (habsorb.trans (Real.exp_le_exp.2 (by linarith only [mul_nonneg hc1_pos.le hS0])))

/-- Perturbation + denominator clearing: an accepted arithmetic residual `2 D_0^k F(slotForm)`
implies exact vanishing `F(y) = 0`. -/
private theorem eval_eq_zero_of_accepts_arith {d b g C_cl D : ℕ} (hd : 2 ≤ d)
    {ph : ScaleBlock} {cl : ClockBlock} {p : unitInterval} {P F : PolyList ℕ}
    {x : ℕ → Site d} {y : ℕ → ℚ}
    (hacc : Accepts (ruleTests ph cl (ruleMargin d b g C_cl) d b g P) (pairReading p x))
    (hDpos : 1 ≤ D) (hDle : D ≤ frameDenom d)
    (hden : ∀ i ≤ b + 2, ∃ n : ℤ, y i = (n : ℚ) / (D : ℚ))
    (hr : RuleReadings d b g C_cl ph cl p P x)
    (hy_bdd : ∀ i ≤ b + 2, |(y i : ℝ)| ≤ (frameDenom d : ℝ) * subcriticalScale d p *
      (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x))
    (hqy : ∀ i ≤ b + 2,
      |(slotForm ph.labels cl.extraLabels d i).eval (pairReading p x) - (y i : ℝ)| ≤
        Real.exp (-(1 / (3 * (max C_cl 1 : ℕ)) *
          (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x) / 2)))
    (hFu : F.UsesOnly {i | i < b + 3}) (hFd : F.degree ≤ arithDeg d b g)
    (hFH : F.coeffSum ≤ arithHeight d b g P)
    (hmem : (.const ((2 * frameDenom d ^ arithDeg d b g : ℕ) : ℚ) *
      PolyList.comp (b + 3) (arithDeg d b g) F (slotForm ph.labels cl.extraLabels d)) ∈
      ruleTests ph cl (ruleMargin d b g C_cl) d b g P) :
    F.eval (fun i => (y i : ℝ)) = 0 := by
  set S := (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x)
  set c1 : ℝ := 1 / (3 * (max C_cl 1 : ℕ))
  set B := subcriticalScale d p
  set D0 := frameDenom d
  set k := arithDeg d b g
  set H := arithHeight d b g P
  set w := ph.scale.eval (pairReading p x)
  have ⟨hw0, hw_half, hS_low, _, habsorb⟩ := hr
  have hS0 : 0 ≤ S := (Real.rpow_nonneg (div_nonneg zero_le_two hw0.le) _).trans hS_low
  set q : ℕ → ℝ := fun s => (slotForm ph.labels cl.extraLabels d s).eval (pairReading p x)
  have hB0 : 0 ≤ B := (subcriticalScale_pos d p).le
  have hc1_pos : 0 < c1 := by positivity
  have hD0_ge : 1 ≤ D0 := one_le_frameDenom (by omega)
  have hD0_pos : (0 : ℝ) < D0 := by exact_mod_cast (by omega : 0 < D0)
  have hD0_one : (1 : ℝ) ≤ D0 := by exact_mod_cast hD0_ge
  have hE1 : 1 ≤ ruleExpansionScale d p := one_le_ruleExpansionScale d p
  have hw_inv1 : 1 ≤ w⁻¹ := (one_le_inv₀ hw0).2 (hw_half.le.trans (by norm_num))
  have hdef := hacc.defined hmem
  have hlt1 := hacc.abs_eval_lt_one hmem
  rw [RatForm.defined_mul, PolyList.defined_comp] at hdef
  rw [RatForm.eval_mul, RatForm.eval_const, PolyList.eval_comp hFu hFd hdef.2,
    Rat.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * (D0 : ℝ) ^ k)] at hlt1
  have hFq : |F.eval q| < 1 / (2 * (D0 : ℝ) ^ k) := by
    rwa [lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * (D0 : ℝ) ^ k)]
  set T : ℝ := 1 + (D0 : ℝ) * B * S
  have hT1 : 1 ≤ T := by
    dsimp only [T]; linarith only [mul_nonneg (mul_nonneg hD0_pos.le hB0) hS0]
  have hexp_le1 : Real.exp (-(c1 * S / 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith only [mul_nonneg hc1_pos.le hS0])
  have hyT : ∀ i < b + 3, |(y i : ℝ)| ≤ T := fun i hi => by
    dsimp only [T]; linarith only [hy_bdd i (by omega)]
  have hqT : ∀ i < b + 3, |q i| ≤ T := fun i hi => by
    have h1 := hqy i (by omega)
    have h2 := hy_bdd i (by omega)
    have h3 : |q i| ≤ |q i - (y i : ℝ)| + |(y i : ℝ)| := by
      simpa [sub_add_cancel] using abs_add_le (q i - (y i : ℝ)) (y i : ℝ)
    dsimp only [T]
    linarith only [h1, h2, h3, hexp_le1]
  have hpert := hFu.abs_eval_sub_le hFd hT1 (Real.exp_pos _).le
    (fun i (hi : i < b + 3) => hqT i hi) (fun i (hi : i < b + 3) => hyT i hi)
    (fun i (hi : i < b + 3) => hqy i (by omega))
  have hnum_le : 2 * (D0 : ℝ) ^ k * ((F.coeffSum : ℝ) * (k : ℝ) * T ^ (k - 1)) ≤
      Real.exp (c1 * S / 2) :=
    arith_perturbation_bound hB0 hS0 hD0_one hE1 hw_inv1 hc1_pos (by exact_mod_cast hFH)
      (Nat.cast_nonneg _) habsorb
  have hpert_le : (F.coeffSum : ℝ) * (k : ℝ) * T ^ (k - 1) * Real.exp (-(c1 * S / 2)) ≤
      1 / (2 * (D0 : ℝ) ^ k) := by
    rw [le_div_iff₀' (by positivity : (0 : ℝ) < 2 * (D0 : ℝ) ^ k), Real.exp_neg]
    calc 2 * (D0 : ℝ) ^ k * ((F.coeffSum : ℝ) * (k : ℝ) * T ^ (k - 1) *
            (Real.exp (c1 * S / 2))⁻¹)
        = (2 * (D0 : ℝ) ^ k * ((F.coeffSum : ℝ) * (k : ℝ) * T ^ (k - 1))) *
            (Real.exp (c1 * S / 2))⁻¹ := by ring
      _ ≤ Real.exp (c1 * S / 2) * (Real.exp (c1 * S / 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hnum_le (inv_nonneg.2 (Real.exp_pos _).le)
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
  have hFy_lt : |F.eval fun i => (y i : ℝ)| < 1 / (D : ℝ) ^ k := by
    have htri : |F.eval fun i => (y i : ℝ)| ≤
        |F.eval q| + |F.eval q - F.eval fun i => (y i : ℝ)| := by
      have h := abs_add_le (F.eval q) (-(F.eval q - F.eval fun i => (y i : ℝ)))
      have heq : F.eval q + -(F.eval q - F.eval fun i => (y i : ℝ)) =
          F.eval fun i => (y i : ℝ) := by ring
      rw [heq, abs_neg] at h
      exact h
    have hDk : (D : ℝ) ^ k ≤ (D0 : ℝ) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg D) (by exact_mod_cast hDle) k
    have hinv : 1 / (D0 : ℝ) ^ k ≤ 1 / (D : ℝ) ^ k :=
      one_div_le_one_div_of_le (by exact_mod_cast (pow_pos (by omega : 0 < D) k)) hDk
    have hsum : 1 / (2 * (D0 : ℝ) ^ k) + 1 / (2 * (D0 : ℝ) ^ k) = 1 / (D0 : ℝ) ^ k := by
      field_simp [hD0_pos.ne']; ring
    linarith only [htri, hFq, hpert, hpert_le, hinv, hsum]
  exact eval_eq_zero_of_abs_lt_inv_pow hFu hFd hDpos (fun i hi => hden i (by omega)) hFy_lt

private theorem hasPosRoot_of_checks {b g : ℕ} {P : PolyList ℕ}
    (hP : P.UsesOnly {i | i < b}) (hg : P.degree ≤ g) {m : ℕ → ℤ} {s : ℤ}
    (hs : s = 1 ∨ s = -1) (hM : 2 ≤ |m b|) (hpos : ∀ i ≤ b, 0 < s * m i)
    (hcop : (coprimeCheckPoly b).eval m = 0) (htarget : (clearedTargetPoly b g P).eval m = 0) :
    P.HasPosRoot := by
  let u := fun i => (multPoly b i).eval m
  have hu : ∀ i, 0 < s * u i := by
    intro i
    have hfac : (1 : ℤ) ≤ ((i + 1) * b.factorial : ℕ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos i) (Nat.factorial_pos b)
    have h2 : 2 ≤ s * m b := by
      rw [← abs_of_pos (hpos b le_rfl), abs_mul]
      have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
      rwa [hsabs, one_mul]
    have hs1 : -1 ≤ s := by omega
    have hm := mul_le_mul hfac h2 (by decide : (0 : ℤ) ≤ 2) (by omega)
    dsimp only [u]
    rw [eval_multPoly]
    linarith only [hs1, hm]
  have hdiv : ∀ i ∈ range b, u i ∣ m i := by
    rw [eval_coprimeCheckPoly, eval_commonFactor, sub_eq_zero] at hcop
    simp_rw [eval_clearedVar] at hcop
    refine (prod_dvd_sum_cofactors_iff (a := m) (pairwise_coprime_multPoly b m)).mp ?_
    rw [← hcop]
    exact dvd_mul_left _ _
  choose z hz using fun i : Fin b => hdiv i.val (mem_range.mpr i.isLt)
  have hzpos (i : Fin b) : 0 < z i := by
    have h := hpos i.val i.isLt.le
    rw [hz i, ← mul_assoc] at h
    exact pos_of_mul_pos_right h (hu i.val).le
  let k : ℕ → ℕ := fun i => if hi : i < b then (z ⟨i, hi⟩).toNat else 1
  have hk : ∀ i < b, m i = u i * (k i : ℤ) := by
    intro i hi
    simp only [k, hi, ↓reduceDIte, Int.toNat_of_nonneg (hzpos ⟨i, hi⟩).le]
    exact hz ⟨i, hi⟩
  refine ⟨k, fun i => ?_, ?_⟩
  · dsimp only [k]; split_ifs with hi
    · exact Int.pos_iff_toNat_pos.mp (hzpos ⟨i, hi⟩)
    · exact zero_lt_one
  rw [eval_clearedTargetPoly_of_mul hP hg hk, eval_commonFactor] at htarget
  have hne : (∏ i ∈ range b, u i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ hi => by simpa [hi] using hu i
  exact (mul_eq_zero.mp htarget).resolve_left (pow_ne_zero g hne)

private theorem hasPosRoot_of_rational_checks {d b g D : ℕ} {P : PolyList ℕ}
    (hP : P.UsesOnly {i | i < b}) (hgP : P.degree ≤ g) {y : ℕ → ℚ} {s : ℤ}
    (hDpos : 1 ≤ D) (hDle : D ≤ frameDenom d)
    (hden : ∀ i ≤ b + 2, ∃ n : ℤ, y i = (n : ℚ) / (D : ℚ))
    (hs : s = 1 ∨ s = -1) (hy_sign : ∀ i ≤ b, 0 < (s : ℝ) * (y i : ℝ))
    (hyM : 3 / 2 < |(y b : ℝ)|)
    (hv1 : (intCheckPoly d b).eval (fun i => (y i : ℝ)) = 0)
    (hv2 : (coprimeCheckPoly b).eval (fun i => (y i : ℝ)) = 0)
    (hv3 : (clearedTargetPoly b g P).eval (fun i => (y i : ℝ)) = 0) : P.HasPosRoot := by
  rw [PolyList.eval_ratCast, Rat.cast_eq_zero, eval_intCheckPoly, sub_eq_zero] at hv1
  have hint := Rat.exists_int_eq_of_weighted_pow_sum hDpos hDle (le_refl _) hden hv1
  choose z hz using hint
  let m := fun i => if hi : i < b + 2 then z i hi else 0
  have hm : ∀ i < b + 2, (y i : ℝ) = (m i : ℝ) := by
    intro i hi
    rw [hz i hi, Rat.cast_intCast]; simp only [m, hi, ↓reduceDIte]
  have hcast : ∀ F : PolyList ℕ, F.UsesOnly {i | i < b + 2} →
      F.eval (fun i => (y i : ℝ)) = 0 → F.eval m = 0 := by
    intro F hF hv
    rw [hF.eval_congr hm, PolyList.eval_intCast, Int.cast_eq_zero] at hv
    exact hv
  refine hasPosRoot_of_checks hP hgP hs ?_ ?_ (hcast _ (usesOnly_coprimeCheckPoly b) hv2)
    (hcast _ ((usesOnly_clearedTargetPoly_succ hP).mono fun _ hi => Nat.lt_succ_of_lt hi) hv3)
  · rw [hm b (by omega), ← Int.cast_abs] at hyM
    have h : (1 : ℤ) < |m b| := by
      exact_mod_cast (show (1 : ℝ) < (↑|m b| : ℝ) by linarith only [hyM])
    omega
  · intro i hi
    have h := hy_sign i hi
    rw [hm i (by omega), ← Int.cast_mul] at h
    exact_mod_cast h

/-- An accepted placement at a positive subcritical bias gives a positive integer root. -/
theorem hasPosRoot_of_accepts_ruleTests {d b g C_cl : ℕ}
    (hd : 2 ≤ d) (_hb : 1 ≤ b) (_hg : 1 ≤ g) {ph : ScaleBlock} {cl : ClockBlock}
    (hph : ph.Sound d) (hcl : cl.Sound d C_cl)
    {p : unitInterval} (hp : 0 < p) (hpc : p < criticalBias d)
    {P : PolyList ℕ} (hP : P.UsesOnly {i | i < b}) (hgP : P.degree ≤ g)
    {x : ℕ → Site d}
    (hacc : Accepts (ruleTests ph cl (ruleMargin d b g C_cl) d b g P) (pairReading p x)) :
    P.HasPosRoot := by
  have hr := scale_hierarchy_of_accepts hd hph hcl hp hpc hacc
  obtain ⟨D, y, s, hDpos, hDle, hs, hden, hy_bdd, hqy, hy_sign, hyM⟩ :=
    readout_accuracy_of_accepts hd hcl hp hpc hacc hr
  refine hasPosRoot_of_rational_checks hP hgP hDpos hDle hden hs hy_sign hyM ?_ ?_ ?_
  · exact eval_eq_zero_of_accepts_arith hd hacc hDpos hDle hden hr hy_bdd hqy
      (usesOnly_intCheckPoly d b) (degree_intCheckPoly_le d b g) (by unfold arithHeight; omega)
      (List.mem_append_right _ List.mem_cons_self)
  · exact eval_eq_zero_of_accepts_arith hd hacc hDpos hDle hden hr hy_bdd hqy
      (usesOnly_coprimeCheckPoly_slots b) (degree_coprimeCheckPoly_le d b g)
      (by unfold arithHeight; omega)
      (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · have hcl_u : (clearedTargetPoly b g P).UsesOnly {i | i < b + 3} :=
      (usesOnly_clearedTargetPoly_succ hP).mono fun _ hi => Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hi)
    exact eval_eq_zero_of_accepts_arith hd hacc hDpos hDle hden hr hy_bdd hqy hcl_u
      (degree_clearedTargetPoly_le d b g hP hgP) (by unfold arithHeight; omega)
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- **Uniform substitution rule.** For sound and complete scale and clock blocks, the compiled
pair polynomial has a strict violation at a positive subcritical bias exactly when the input
polynomial has a root in positive integers. -/
theorem not_valid_rulePoly_iff {d b g C_cl : ℕ}
    (hd : 2 ≤ d) (hb : 1 ≤ b) (hg : 1 ≤ g) {ph : ScaleBlock} {cl : ClockBlock}
    (hph0 : 1 ≤ ph.labels)
    (hph_su : ph.scale.UsesOnly (labelPairs ph.labels))
    (hcl_t : ∀ o M, o + cl.extraLabels ≤ M → ∀ r ∈ cl.tests o, r.UsesOnly (labelPairs M))
    (hcl_time : ∀ o M, o + cl.extraLabels ≤ M → (cl.time o).UsesOnly (labelPairs M))
    (hcl_dists : ∀ o M, o + cl.extraLabels ≤ M → ∀ E ∈ cl.dists o, E.UsesOnly (labelPairs M))
    (hph_s : ph.Sound d) (hph_c : ph.Complete d)
    (hcl_s : cl.Sound d C_cl) (hcl_c : cl.Complete d)
    {p : unitInterval} (hp : 0 < p) (hpc : p < criticalBias d)
    {P : PolyList ℕ} (hP : P.UsesOnly {i | i < b}) (hgP : P.degree ≤ g) :
    ¬Valid d p (rulePoly ph cl (ruleMargin d b g C_cl) d b g P) ↔ P.HasPosRoot := by
  rw [rulePoly, not_valid_testPoly_iff]
  exact ⟨fun ⟨x, hx⟩ => hasPosRoot_of_accepts_ruleTests hd hb hg hph_s hcl_s hp hpc hP hgP hx,
    exists_accepts_ruleTests hd hb hph0 hph_su hcl_t hcl_time hcl_dists hph_c hcl_c
      hp hpc hP hgP⟩

end Percolation.Lattice.UniformFlag
