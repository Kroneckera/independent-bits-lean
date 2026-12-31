/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.FixedBias.Packed.AxialAlignment
public import Percolation.Undecidability.Lattice.FixedBias.Packed.Box
public import Percolation.Undecidability.Lattice.FixedBias.Packed.Rigidity.Extract

/-!
# Bounds from the scale and box tests

The scale test limits both the coefficient height and the mark distances. In the case
of two stations in higher dimension the box tests give quantitative alignment.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open Filter PosetLaws
open scoped Topology

namespace Percolation.Lattice.Packed

variable {d : ℕ} {K : Site d → ℝ}

/-- Product of real numbers in `[0, 1]` is at most `1`. -/
private lemma list_prod_le_one {L : List ℝ} (h0 : ∀ x ∈ L, 0 ≤ x)
    (h1 : ∀ x ∈ L, x ≤ 1) : L.prod ≤ 1 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h0 h1
    rw [List.prod_cons]
    exact (mul_le_of_le_one_left (List.prod_nonneg h0.2) h1.1).trans (ih h0.2 h1.2)

/-- Every entry of a product of real numbers in `[0, 1]` dominates the product. -/
private lemma list_prod_le_mem_of_le_one {L : List ℝ} (h0 : ∀ x ∈ L, 0 ≤ x)
    (h1 : ∀ x ∈ L, x ≤ 1) {a : ℝ} (ha : a ∈ L) : L.prod ≤ a := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h0 h1
    rw [List.prod_cons]
    rcases List.mem_cons.1 ha with rfl | hxs
    · exact mul_le_of_le_one_right h0.1 (list_prod_le_one h0.2 h1.2)
    · exact (mul_le_of_le_one_left (List.prod_nonneg h0.2) h1.1).trans (ih h0.2 h1.2 hxs)

/-- Recover the six box readings and the two squared residual bounds in deficient rank. -/
private lemma accepts_group3_full_extract (E : KernelExpansion d K) (hlt : 2 < d)
    {param : PackedParam} {x : ℕ → Site d} (hx0 : x 0 = 0)
    (hacc : Accepts (group3Tests param d 2) (pairReadingK K x)) :
    let ν := pairReadingK K x
    let bp := bPosLabel 2
    let bm := bNegLabel 2
    |((param.prec : ℝ)) * (K (x bp) - (param.boxApprox : ℝ))| < 1 ∧
    |((param.prec : ℝ)) * (K (x bm) - (param.boxApprox : ℝ))| < 1 ∧
    |((param.prec : ℝ)) * ((zForm 2 0 bp).eval ν - (param.boxL : ℝ))| < 1 ∧
    |((param.prec : ℝ)) * ((zForm 2 1 bp).eval ν - (param.boxL : ℝ))| < 1 ∧
    |((param.prec : ℝ)) * ((zForm 2 0 bm).eval ν - (-(param.boxL : ℝ)))| < 1 ∧
    |((param.prec : ℝ)) * ((zForm 2 1 bm).eval ν - (-(param.boxL : ℝ)))| < 1 ∧
    (∀ i < 2,
      |(K (x bp - x (yLabel i)) * K (x bm - x (yLabel i)) / K (x (yLabel i)) ^ 2 -
        (1 - (qForm 2 i 0).eval ν) ^ (2 * param.boxL ^ 2)) ^ 2 / ((sForm 2).eval ν) ^ 3| < 1) := by
  let ν := pairReadingK K x
  let bp := bPosLabel 2
  let bm := bNegLabel 2
  unfold group3Tests at hacc
  simp only [hlt, ↓reduceIte] at hacc
  have hb_sub : Accepts (boxTests param 2) ν := hacc.left.right
  simp only [boxTests] at hb_sub
  have he_sub : Accepts ((List.range 2).map fun i =>
      (pairVar (yLabel i) bp * pairVar (yLabel i) bm / aForm i ^ 2 -
        (1 - qForm 2 i 0) ^ (2 * param.boxL ^ 2)) ^ 2 / sForm 2 ^ 3) ν := hacc.right
  have hbp0 : (0 : ℕ) ≠ bp := by unfold bp bPosLabel; omega
  have hbm0 : (0 : ℕ) ≠ bm := by unfold bm bNegLabel bPosLabel; omega
  have h1 := hb_sub.abs_eval_lt_one List.mem_cons_self
  have h2 := hb_sub.abs_eval_lt_one (List.mem_cons_of_mem _ List.mem_cons_self)
  have h3 :=
    hb_sub.abs_eval_lt_one (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h4 := hb_sub.abs_eval_lt_one
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h5 := hb_sub.abs_eval_lt_one
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
  have h6 := hb_sub.abs_eval_lt_one
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have hd3 := hb_sub.defined (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hd4 := hb_sub.defined
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hd5 := hb_sub.defined
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hd6 := hb_sub.defined
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  simp only [RatForm.defined_mul, RatForm.defined_sub, RatForm.defined_const, true_and, and_true]
    at hd3 hd4 hd5 hd6
  rw [RatForm.eval_mul, RatForm.eval_const, eval_sub_const (defined_pairVar _ _ _),
    eval_pairVar_of_ne E hbp0, hx0, sub_zero, Rat.cast_natCast] at h1
  rw [RatForm.eval_mul, RatForm.eval_const, eval_sub_const (defined_pairVar _ _ _),
    eval_pairVar_of_ne E hbm0, hx0, sub_zero, Rat.cast_natCast] at h2
  rw [RatForm.eval_mul, RatForm.eval_const, eval_sub_const hd3, Rat.cast_natCast,
    Rat.cast_natCast] at h3
  rw [RatForm.eval_mul, RatForm.eval_const, eval_sub_const hd4, Rat.cast_natCast,
    Rat.cast_natCast] at h4
  rw [RatForm.eval_mul, RatForm.eval_const, eval_sub_const hd5, Rat.cast_natCast, Rat.cast_neg,
    Rat.cast_natCast] at h5
  rw [RatForm.eval_mul, RatForm.eval_const, eval_sub_const hd6, Rat.cast_natCast, Rat.cast_neg,
    Rat.cast_natCast] at h6
  refine ⟨h1, h2, h3, h4, h5, h6, fun i hi => ?_⟩
  have hmem : ((pairVar (yLabel i) bp * pairVar (yLabel i) bm / aForm i ^ 2 -
      (1 - qForm 2 i 0) ^ (2 * param.boxL ^ 2)) ^ 2 / sForm 2 ^ 3) ∈
      ((List.range 2).map fun i =>
        (pairVar (yLabel i) bp * pairVar (yLabel i) bm / aForm i ^ 2 -
          (1 - qForm 2 i 0) ^ (2 * param.boxL ^ 2)) ^ 2 / sForm 2 ^ 3) :=
    List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
  have hlti := he_sub.abs_eval_lt_one hmem
  have hy_bp : yLabel i ≠ bp := by unfold yLabel bp bPosLabel; omega
  have hy_bm : yLabel i ≠ bm := by unfold yLabel bm bNegLabel bPosLabel; omega
  have hq0_def : (qForm 2 i 0).Defined ν :=
    defined_qForm E x (by unfold yLabel; omega)
  have h1q_def : (1 - qForm 2 i 0).Defined ν :=
    RatForm.defined_sub.2 ⟨RatForm.defined_one, hq0_def⟩
  have hlhs_def : (pairVar (yLabel i) bp * pairVar (yLabel i) bm / aForm i ^ 2).Defined ν := by
    simp only [RatForm.defined_div, RatForm.defined_mul, defined_pairVar, true_and]
    refine ⟨(defined_aForm x i).pow 2, ?_⟩
    rw [RatForm.eval_pow, eval_aForm E]; exact pow_ne_zero 2 (E.pos _).ne'
  have hrhs_def : ((1 - qForm 2 i 0) ^ (2 * param.boxL ^ 2)).Defined ν :=
    h1q_def.pow (2 * param.boxL ^ 2)
  rw [RatForm.eval_div, RatForm.eval_pow, RatForm.eval_pow,
    RatForm.eval_sub hlhs_def hrhs_def, RatForm.eval_div, RatForm.eval_mul,
    eval_pairVar_of_ne E hy_bp, eval_pairVar_of_ne E hy_bm, RatForm.eval_pow, eval_aForm E,
    hx0, sub_zero, RatForm.eval_pow, eval_one_sub hq0_def] at hlti
  exact hlti

/-- Extract `signTests`, `scaleTest`, and `arithTest` from `Accepts (packedTests ...)`. -/
theorem accepts_scale_arith_sign_extract (E : KernelExpansion d K)
    {r b g : ℕ} (hr : 2 ≤ r) {param : PackedParam} {P : PolyList ℕ}
    (hP : P.UsesOnly {i | i < b}) (hgP : P.degree ≤ g)
    {x : ℕ → Site d} (hx0 : x 0 = 0)
    (hacc : Accepts (packedTests param d r b g P) (pairReadingK K x)) :
    let ν := pairReadingK K x
    (∀ s < b, 2 * (K (x (yLabel (s % r))) /
        K (x (yLabel (s % r)) - x (markLabel d r (s / r)))) ^ param.signExp < 1) ∧
    |((param.prec * (1 + P.coeffSum) ^ 16 : ℕ) : ℝ) * (sForm r).eval ν /
        ((List.range (numMarks r b)).map fun k => K (x (markLabel d r k))).prod| < 1 ∧
    |P.eval (fun s => (slotVal d r s).eval ν)| < 1 / 2 := by
  let ν := pairReadingK K x
  have hsign : Accepts (signTests param d r b) ν := hacc.left.right
  have hsa : Accepts [scaleTest param d r b P, arithTest d r b g P] ν := hacc.right
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · have hmem : (.const 2 * (aForm (s % r) / pairVar (markLabel d r (s / r)) (yLabel (s % r))) ^
        param.signExp) ∈ signTests param d r b :=
      List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩
    have hlt := hsign.abs_eval_lt_one hmem
    have hm_ne : markLabel d r (s / r) ≠ yLabel (s % r) := by
      have : s % r < r := Nat.mod_lt s (by omega)
      have : 0 ≤ s / r := Nat.zero_le _
      unfold markLabel markStart yLabel; split_ifs <;> omega
    rw [RatForm.eval_mul, RatForm.eval_const, Rat.cast_ofNat, RatForm.eval_pow, RatForm.eval_div,
      eval_aForm E, hx0, sub_zero, eval_pairVar_of_ne E hm_ne,
      abs_of_pos (mul_pos two_pos (pow_pos (div_pos (E.pos _) (E.pos _)) _))] at hlt
    exact hlt
  · have hlt := hsa.abs_eval_lt_one List.mem_cons_self
    have hmp : (markProdA d r b).eval ν =
        ((List.range (numMarks r b)).map fun k => K (x (markLabel d r k))).prod := by
      unfold markProdA
      rw [RatForm.eval_list_prod, List.map_map]
      congr 1; refine List.map_congr_left fun k _ => ?_
      have h0m : (0 : ℕ) ≠ markLabel d r k := by unfold markLabel markStart; omega
      dsimp only [Function.comp_apply, ν]
      rw [eval_pairVar_of_ne E h0m, hx0, sub_zero]
    rw [scaleTest, RatForm.eval_div, RatForm.eval_mul, RatForm.eval_const, Rat.cast_natCast,
      hmp] at hlt
    exact hlt
  · have hlt := hsa.abs_eval_lt_one (List.mem_cons_of_mem _ List.mem_cons_self)
    have hdef := hsa.defined (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [arithTest, RatForm.defined_mul, RatForm.defined_const, true_and] at hdef
    have hslot_def := PolyList.defined_comp.1 hdef
    rw [arithTest, RatForm.eval_mul, RatForm.eval_const, Rat.cast_ofNat,
      PolyList.eval_comp hP hgP hslot_def, abs_mul, abs_of_pos two_pos] at hlt
    linarith

/-- Extract the rigidity prefix `group1 ++ group2 ++ if r < d then take 2 group3 else []`
from `Accepts (packedTests ...)`. -/
theorem accepts_rigidity_prefix_of_packed {param : PackedParam} {d r b g : ℕ}
    {P : PolyList ℕ} {ν : ℕ × ℕ → ℝ}
    (hacc : Accepts (packedTests param d r b g P) ν) :
    Accepts (group1Tests param r ++ group2Tests param r ++
      (if r < d then (group3Tests param d r).take 2 else [])) ν := by
  by_cases hlt : r < d
  · simp only [hlt, ↓reduceIte]
    have h123 : Accepts (group1Tests param r ++ group2Tests param r ++ group3Tests param d r) ν :=
      hacc.left.left
    have heq : group1Tests param r ++ group2Tests param r ++ group3Tests param d r =
        (group1Tests param r ++ group2Tests param r ++ (group3Tests param d r).take 2) ++
          (group3Tests param d r).drop 2 := by
      rw [List.append_assoc (group1Tests param r ++ group2Tests param r), List.take_append_drop]
    rw [heq] at h123
    exact h123.left
  · simp only [hlt, ↓reduceIte, List.append_nil]
    exact hacc.left.left.left

/-- A lower bound of order `1 / t` on a kernel value confines the site to a logarithmic box. -/
private lemma mark_distance_le (E : KernelExpansion d K) (i : Fin d) {t c : ℝ}
    (ht : 1 ≤ t) (hc : 0 < c) {X : Site d} (hX : c / (2 * t) ≤ K X) :
    (supNorm X : ℝ) ≤
      (|Real.log (2 * E.decayConst / c)| + 1) / E.norm (Pi.single i 1) * (1 + Real.log t) := by
  have hd := E.decayConst_pos
  have ht' := zero_lt_one.trans_le ht
  have h₁ := Real.log_le_log (by positivity) (hX.trans (E.le_exp_neg_norm X))
  rw [Real.log_div hc.ne' (by positivity), Real.log_mul two_ne_zero ht'.ne',
    Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp] at h₁
  have h₂ := E.mul_norm_le_norm i (siteVec X)
  rw [norm_siteVec] at h₂
  have h₃ : E.norm (Pi.single i 1) * supNorm X ≤ Real.log (2 * E.decayConst / c) + Real.log t := by
    rw [Real.log_div (by positivity) hc.ne', Real.log_mul two_ne_zero hd.ne']
    apply h₂.trans
    change E.norm (fun j => (X j : ℝ)) ≤ _
    linarith only [h₁]
  rw [div_mul_eq_mul_div, le_div_iff₀ (E.norm_single_pos i), mul_comm (supNorm X : ℝ)]
  refine h₃.trans ?_
  have h := le_abs_self (Real.log (2 * E.decayConst / c))
  linarith only [h, mul_nonneg (abs_nonneg (Real.log (2 * E.decayConst / c))) (Real.log_nonneg ht)]

/-- Taking the sixteenth root of the height inequality. -/
private lemma height_le {H c t : ℝ} (hH : 1 ≤ H) (hc : 0 < c) (ht : 0 < t)
    (h : H ^ 16 * (c / (2 * t)) ≤ 1) :
    H ≤ (2 / c) ^ (1 / 16 : ℝ) * t ^ (1 / 16 : ℝ) := by
  have h16 : H ^ 16 ≤ (2 / c) * t := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    simpa only [one_mul] using h
  have hpos := zero_lt_one.trans_le hH
  have hrp := Real.rpow_le_rpow (by positivity) h16 (by norm_num : (0 : ℝ) ≤ 1 / 16)
  rw [← Real.rpow_natCast H 16, ← Real.rpow_mul hpos.le,
    Real.mul_rpow (by positivity) ht.le] at hrp
  norm_num at hrp
  exact hrp

/-- Extract the polynomial height bound
`1 + (P n).coeffSum ≤ (2 / c_0) ^ (1 / 16) * (t n) ^ (1 / 16)` and the logarithmic mark-norm
bound `supNorm (X_{k, n}) ≤ C_X * (1 + log (t n))`. -/
theorem bounds_of_scale_test (hd : 2 ≤ d) (E : KernelExpansion d K)
    {r b : ℕ} {param : ℕ → PackedParam} {P : ℕ → PolyList ℕ} {x' : ℕ → ℕ → Site d}
    (ht_top : Tendsto (fun n => -Real.log (K (x' n (yLabel 0))) /
      E.norm (Pi.single (axis₀ hd) 1)) atTop atTop)
    (hs_lim : Tendsto (fun n =>
      (-Real.log (K (x' n (yLabel 0))) / E.norm (Pi.single (axis₀ hd) 1)) *
        (sForm r).eval (pairReadingK K (x' n))) atTop
      (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
        ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1])))
    (hprec1 : ∀ n, 1 ≤ (param n).prec)
    (hsc_lt : ∀ n, |(((param n).prec * (1 + (P n).coeffSum) ^ 16 : ℕ) : ℝ) *
      (sForm r).eval (pairReadingK K (x' n)) /
      ((List.range (numMarks r b)).map fun k => K (x' n (markLabel d r k))).prod| < 1) :
    let lam : ℝ := E.norm (Pi.single (axis₀ hd) 1)
    let t : ℕ → ℝ := fun n => -Real.log (K (x' n (yLabel 0))) / lam
    let c0 : ℝ := iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
      ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]
    let CX : ℝ := (|Real.log (2 * E.decayConst / c0)| + 1) / lam
    ∀ᶠ n in atTop,
      (1 + ((P n).coeffSum : ℝ)) ≤ (2 / c0) ^ (1 / 16 : ℝ) * (t n) ^ (1 / 16 : ℝ) ∧
      ∀ k < numMarks r b, (supNorm (x' n (markLabel d r k)) : ℝ) ≤ CX * (1 + Real.log (t n)) := by
  dsimp only
  let lam : ℝ := E.norm (Pi.single (axis₀ hd) 1)
  let t : ℕ → ℝ := fun n => -Real.log (K (x' n (yLabel 0))) / lam
  set c0 : ℝ := iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
    ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]
  set CX : ℝ := (|Real.log (2 * E.decayConst / c0)| + 1) / lam
  have ⟨hlam_pos, _, _, _, hc0_pos⟩ := calibration_bounds hd E
  filter_upwards [ht_top.eventually_ge_atTop 1,
    hs_lim.eventually (lt_mem_nhds (half_lt_self hc0_pos))] with n ht1 hsn
  have htp : 0 < t n := by linarith
  have hs_ge : c0 / (2 * t n) < (sForm r).eval (pairReadingK K (x' n)) := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * t n)]; linarith
  have hs_pos : 0 < (sForm r).eval (pairReadingK K (x' n)) := lt_trans (by positivity) hs_ge
  set prodK : ℝ := ((List.range (numMarks r b)).map fun k => K (x' n (markLabel d r k))).prod
  have hprod_pos : 0 < prodK :=
    List.prod_pos fun v hv => by obtain ⟨k, _, rfl⟩ := List.mem_map.1 hv; exact E.pos _
  have hprod_le1 : prodK ≤ 1 :=
    list_prod_le_one (fun v hv => by obtain ⟨k, _, rfl⟩ := List.mem_map.1 hv; exact (E.pos _).le)
      (fun v hv => by obtain ⟨k, _, rfl⟩ := List.mem_map.1 hv; exact E.le_one _)
  have hprec_pos : 0 < (param n).prec := by have := hprec1 n; omega
  have hsc := hsc_lt n
  rw [abs_of_pos (div_pos (mul_pos (by positivity) hs_pos) hprod_pos), div_lt_one hprod_pos] at hsc
  have hprec1R : (1 : ℝ) ≤ ((param n).prec : ℝ) := by exact_mod_cast hprec1 n
  set H : ℝ := 1 + ((P n).coeffSum : ℝ)
  have hH1 : 1 ≤ H := by dsimp only [H]; linarith [Nat.cast_nonneg (α := ℝ) (P n).coeffSum]
  have hH16_s : H ^ 16 * (c0 / (2 * t n)) ≤ prodK := by
    have hcast : (((param n).prec * (1 + (P n).coeffSum) ^ 16 : ℕ) : ℝ) =
        ((param n).prec : ℝ) * H ^ 16 := by push_cast [H]; rfl
    rw [hcast] at hsc
    calc H ^ 16 * (c0 / (2 * t n)) ≤ (1 * H ^ 16) * (sForm r).eval (pairReadingK K (x' n)) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hs_ge.le (by positivity)
      _ ≤ ((param n).prec : ℝ) * H ^ 16 * (sForm r).eval (pairReadingK K (x' n)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprec1R (by positivity)) hs_pos.le
      _ ≤ prodK := hsc.le
  constructor
  · exact height_le hH1 hc0_pos htp (hH16_s.trans hprod_le1)
  · intro k hk
    have hKk_ge : c0 / (2 * t n) ≤ K (x' n (markLabel d r k)) := by
      have h1 : prodK ≤ K (x' n (markLabel d r k)) :=
        list_prod_le_mem_of_le_one
          (fun v hv => by obtain ⟨j, _, rfl⟩ := List.mem_map.1 hv; exact (E.pos _).le)
          (fun v hv => by obtain ⟨j, _, rfl⟩ := List.mem_map.1 hv; exact E.le_one _)
          (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
      have h2 : c0 / (2 * t n) ≤ H ^ 16 * (c0 / (2 * t n)) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ hH1)
      exact (h2.trans hH16_s).trans h1
    exact mark_distance_le E (axis₀ hd) ht1 hc0_pos hKk_ge

/-- Apply box-site rigidity and the extra squared tests to
obtain `O(t ^ (-1 / 4))` axial alignment of `Y_0` and `Y_1`. -/
theorem alignment_of_box_tests (hd : 2 ≤ d) (E : KernelExpansion d K) (h2d : 2 < d)
    {L : ℕ} (hL1 : 1 ≤ L)
    (hmono : 640 * E.scale ^ 3 * (d + 20 * E.scale) ≤ (L : ℝ))
    {param : ℕ → PackedParam} {x' : ℕ → ℕ → Site d}
    (hprec : Tendsto (fun n => ((param n).prec : ℝ)) atTop atTop)
    (hL_eq : ∀ n, (param n).boxL = L)
    (hbox : Tendsto (fun n => ((param n).boxApprox : ℝ)) atTop
      (𝓝 (K (L • step (axis₀ hd) + L • step (axis₁ hd)))))
    (hx'0 : ∀ n, x' n 0 = 0)
    (hacc3 : ∀ n, Accepts (group3Tests (param n) d 2) (pairReadingK K (x' n)))
    (hstep' : ∀ n (i : Fin 2), x' n (zLabel 2 i.val) - x' n (yLabel (basePerm 2 i.val)) =
      step (i.castLE hd))
    (ht_top : Tendsto (fun n => -Real.log (K (x' n (yLabel 0))) /
      E.norm (Pi.single (axis₀ hd) 1)) atTop atTop)
    (hy_lim : ∀ i : Fin 2, Tendsto (fun n =>
      (-Real.log (K (x' n (yLabel 0))) / E.norm (Pi.single (axis₀ hd) 1))⁻¹ •
      (fun j => (x' n (yLabel i.val) j : ℝ))) atTop (𝓝 (Pi.single (i.castLE hd) 1)))
    (hs_lim : Tendsto (fun n =>
      (-Real.log (K (x' n (yLabel 0))) / E.norm (Pi.single (axis₀ hd) 1)) *
        (sForm 2).eval (pairReadingK K (x' n))) atTop
      (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
        ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1])))
    (hzero_all : ∀ᶠ n in atTop, ∀ i : Fin 2,
      x' n (yLabel (basePerm 2 i.val)) (i.castLE hd) = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, ∀ j : Fin 2,
      0 < x' n (yLabel j.val) (j.castLE hd) ∧
      ‖((x' n (yLabel j.val) (j.castLE hd) : ℝ))⁻¹ •
          (fun a => (x' n (yLabel j.val) a : ℝ)) - Pi.single (j.castLE hd) 1‖ ≤
        M * (-Real.log (K (x' n (yLabel 0))) / E.norm (Pi.single (axis₀ hd) 1)) ^
          (-(1 / 4 : ℝ)) := by
  let lam : ℝ := E.norm (Pi.single (axis₀ hd) 1)
  let t : ℕ → ℝ := fun n => -Real.log (K (x' n (yLabel 0))) / lam
  have hg3 := fun n => accepts_group3_full_extract E h2d (hx'0 n) (hacc3 n)
  have hY0_1 : ∀ᶠ n in atTop, x' n (yLabel 0) (axis₁ hd) = 0 :=
    hzero_all.mono fun _ hn => hn 1
  have hY1_0 : ∀ᶠ n in atTop, x' n (yLabel 1) (axis₀ hd) = 0 :=
    hzero_all.mono fun _ hn => hn 0
  have hz_eq : ∀ (u : ℕ) (i : Fin 2), u ≠ yLabel (basePerm 2 i.val) → u ≠ zLabel 2 i.val →
      ∀ᶠ n in atTop,
        (zForm 2 i.val u).eval (pairReadingK K (x' n)) =
        (1 / 2 : ℝ) * (1 -
          (1 - K (x' n (yLabel (basePerm 2 i.val)) - x' n u + step (i.castLE hd)) /
            K (x' n (yLabel (basePerm 2 i.val)) - x' n u)) /
          (1 - K (x' n (yLabel (basePerm 2 i.val)) + step (i.castLE hd)) /
            K (x' n (yLabel (basePerm 2 i.val))))) := by
    intro u i huy huz
    let piI : Fin 2 := ⟨basePerm 2 i.val, basePerm_lt le_rfl i.isLt⟩
    filter_upwards [hzero_all, ht_top.eventually_ge_atTop (160 * E.scale ^ 3),
      (hy_lim piI).eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 8))]
      with n hzero htn hb
    rw [dist_eq_norm] at hb
    have hq0_pos : 0 < 1 - K (x' n (yLabel piI.val) + step (i.castLE hd)) /
        K (x' n (yLabel piI.val)) :=
      lt_of_lt_of_le (by
        have hsc := E.scale_pos
        have htp : 0 < t n := lt_of_lt_of_le (by positivity) htn
        positivity)
        (reading_accuracy_bound E (X := 0) (j := piI.castLE hd)
          (hzero i) htn hb.le (by
            have hsc := E.scale_pos
            have hsc1 := E.one_le_scale
            have hsc2 : E.scale ≤ E.scale ^ 2 := by nlinarith [hsc1]
            have hsc3 : E.scale ^ 2 ≤ E.scale ^ 3 := by nlinarith [hsc1, hsc2]
            have : 160 * E.scale ^ 3 ≤ t n := htn
            simp only [supNorm_zero, Nat.cast_zero, add_zero]
            rw [le_div_iff₀ (by positivity)]; linarith)).1
    have hq0_eval : (qForm 2 i.val 0).eval (pairReadingK K (x' n)) =
        1 - K (x' n (yLabel piI.val) + step (i.castLE hd)) / K (x' n (yLabel piI.val)) := by
      rw [eval_qForm E _ (by unfold zLabel; omega) (by unfold yLabel; omega), hx'0 n, sub_zero,
        sub_zero, eq_add_of_sub_eq' (hstep' n i)]
    have hqu_eval : (qForm 2 i.val u).eval (pairReadingK K (x' n)) =
        1 - K (x' n (yLabel piI.val) - x' n u + step (i.castLE hd)) /
          K (x' n (yLabel piI.val) - x' n u) := by
      rw [eval_qForm E _ huz huy, eq_add_of_sub_eq' (hstep' n i)]
      congr 2; congr 1; abel
    rw [eval_zForm E _ huy (by rw [hq0_eval]; exact hq0_pos.ne'), hqu_eval, hq0_eval]
  have hB_rig : ∀ (u : ℕ) (s : ℤ), (s = 1 ∨ s = -1) →
      u ≠ yLabel (basePerm 2 0) → u ≠ zLabel 2 0 → u ≠ yLabel (basePerm 2 1) → u ≠ zLabel 2 1 →
      (∀ n, |((param n).prec : ℝ) * (K (x' n u) - ((param n).boxApprox : ℝ))| < 1) →
      (∀ n, |((param n).prec : ℝ) *
        ((zForm 2 0 u).eval (pairReadingK K (x' n)) - ((s * L : ℤ) : ℝ))| < 1) →
      (∀ n, |((param n).prec : ℝ) *
        ((zForm 2 1 u).eval (pairReadingK K (x' n)) - ((s * L : ℤ) : ℝ))| < 1) →
      ∀ᶠ n in atTop, x' n u = s • (L • step (axis₀ hd) + L • step (axis₁ hd)) := by
    intro u s hs huy1 huz0 huy0 huz1 hK h0 h1
    have hKB := tendsto_of_prec_mul_lt_one hprec hbox (Eventually.of_forall hK)
    have hz0' := (tendsto_of_prec_mul_lt_one hprec tendsto_const_nhds
      (Eventually.of_forall h0)).congr'
      (hz_eq u 0 huy1 huz0)
    have hz1' := (tendsto_of_prec_mul_lt_one hprec tendsto_const_nhds
      (Eventually.of_forall h1)).congr'
      (hz_eq u 1 huy0 huz1)
    exact box_site_rigidity hd E hmono hs ht_top
      (hy_lim 0) (hy_lim 1) hY1_0 hY0_1 hKB hz0' hz1'
  have hbp_lim : ∀ᶠ n in atTop, x' n (bPosLabel 2) =
      L • step (axis₀ hd) + L • step (axis₁ hd) := by
    filter_upwards [hB_rig (bPosLabel 2) 1 (Or.inl rfl) (by decide) (by decide) (by decide)
      (by decide) (fun n => (hg3 n).1)
      (fun n => by simpa only [hL_eq n, one_mul, Int.cast_natCast] using (hg3 n).2.2.1)
      (fun n => by simpa only [hL_eq n, one_mul, Int.cast_natCast] using (hg3 n).2.2.2.1)]
      with n hn
    simpa only [one_zsmul] using hn
  have hbm_lim : ∀ᶠ n in atTop, x' n (bNegLabel 2) =
      -(L • step (axis₀ hd) + L • step (axis₁ hd)) := by
    filter_upwards [hB_rig (bNegLabel 2) (-1) (Or.inr rfl) (by decide) (by decide) (by decide)
      (by decide) (fun n => (hg3 n).2.1)
      (fun n => by
        simpa only [hL_eq n, neg_one_mul, Int.cast_neg, Int.cast_natCast] using (hg3 n).2.2.2.2.1)
      (fun n => by
        simpa only [hL_eq n, neg_one_mul, Int.cast_neg, Int.cast_natCast] using
          (hg3 n).2.2.2.2.2.1)]
      with n hn
    simpa only [neg_smul, one_zsmul] using hn
  have hsq : ∀ i : Fin 2, ∀ᶠ n in atTop,
      let B : Site d := L • step (axis₀ hd) + L • step (axis₁ hd)
      |(K (x' n (yLabel i.val) + B) * K (x' n (yLabel i.val) - B) /
          K (x' n (yLabel i.val)) ^ 2 -
        (K (x' n (yLabel (basePerm 2 i.val)) + step (i.castLE hd)) /
          K (x' n (yLabel (basePerm 2 i.val)))) ^ (2 * L ^ 2)) ^ 2 /
          ((sForm 2).eval (pairReadingK K (x' n))) ^ 3| < 1 := fun i => by
    filter_upwards [hbp_lim, hbm_lim] with n hbp hbm
    have hi := (hg3 n).2.2.2.2.2.2 i.val i.isLt
    rw [hbp, hbm, hL_eq n,
      eval_qForm E _ (by unfold zLabel; omega) (by unfold yLabel; omega),
      hx'0 n, sub_zero, sub_zero, sub_sub_cancel, eq_add_of_sub_eq' (hstep' n i)] at hi
    have hK1 : K ((L • step (axis₀ hd) + L • step (axis₁ hd)) - x' n (yLabel i.val)) =
        K (x' n (yLabel i.val) - (L • step (axis₀ hd) + L • step (axis₁ hd))) := by
      rw [← E.kernel_neg, neg_sub]
    have hK2 : K (-(L • step (axis₀ hd) + L • step (axis₁ hd)) - x' n (yLabel i.val)) =
        K (x' n (yLabel i.val) + (L • step (axis₀ hd) + L • step (axis₁ hd))) := by
      rw [← E.kernel_neg]; congr 1; abel
    rw [hK1, hK2, mul_comm] at hi; exact hi
  have hsq0 := (hsq 0).mono fun n hn => by
    have hbp0 : basePerm 2 0 = 1 := basePerm_zero 2
    simpa only [hbp0] using hn
  have hsq1 := (hsq 1).mono fun n hn => by
    have hbp1 : basePerm 2 1 = 0 := by unfold basePerm; simp
    simpa only [hbp1] using hn
  obtain ⟨M, hM, hal⟩ := eventually_rank_two_alignment hd E hL1 ht_top (hy_lim 0)
    (hy_lim 1) hs_lim hY0_1 hY1_0 hsq0 hsq1
  refine ⟨M, hM, hal.mono fun n ⟨hp0, hp1, ha0, ha1⟩ j => ?_⟩
  fin_cases j
  · exact ⟨hp0, ha0⟩
  · exact ⟨hp1, ha1⟩

end Percolation.Lattice.Packed
