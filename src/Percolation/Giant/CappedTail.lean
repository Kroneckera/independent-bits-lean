/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.VarianceTail
public import Percolation.Giant.CappedMerger
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tails from capped variance

See `GUIDE.md` §8.3. The variance at every product law permits a restart at a fixed level.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E] {G : Network V E} {p : E → ℝ}
  {w : V → ℝ} {a : ℝ} {F : Setoid V → ℝ}

omit [Fintype E] in
/-- One edge changes a function with mergers capped by `a ≥ 0` by at most `a`. -/
theorem HasCappedMergers.abs_sub_le (ha : 0 ≤ a) (hF : HasCappedMergers G w a F) (ω : E → Bool)
    (e : E) :
    |F (G.conn (Function.update ω e true)) - F (G.conn (Function.update ω e false))| ≤ a := by
  by_cases hbad : ∃ x ∈ G.members e, ∃ y ∈ G.members e,
      ¬G.conn (Function.update ω e false) x y
  · obtain ⟨x, hx, y, hy, hxy⟩ := hbad
    have h := hF (Function.update ω e false) e x hx y hy hxy
    rw [Function.update_idem] at h
    exact h.trans (min_le_right _ _)
  · push Not at hbad
    have hc := G.conn_update_true_of_conn hbad
    rw [Function.update_idem] at hc
    rw [hc, sub_self, abs_zero]
    exact ha

omit [Fintype E] in
/-- The masses are at most the total weight, so the cap may be lowered to it. -/
theorem HasCappedMergers.min_sum (hw : ∀ v, 0 ≤ w v) (hF : HasCappedMergers G w a F) :
    HasCappedMergers G w (min a (∑ v, w v)) F := by
  intro ω e x hx y hy hxy
  have hmx : (G.conn ω).mass w {x} ≤ ∑ v, w v := Setoid.mass_le_sum hw _
  have hW : min ((G.conn ω).mass w {x}) ((G.conn ω).mass w {y}) ≤ ∑ v, w v :=
    (min_le_left _ _).trans hmx
  refine (hF ω e x hx y hy hxy).trans ?_
  exact le_min (min_le_left _ _) (le_min (min_le_right _ _) ((min_le_left _ _).trans hW))

/-- The geometric factor `(1/4)^⌊x⌋₊` is dominated by `4 exp (-13x/10)`. -/
private theorem one_div_four_pow_floor_le (x : ℝ) :
    (1 / 4 : ℝ) ^ ⌊x⌋₊ ≤ 4 * Real.exp (-(13 / 10 * x)) := by
  have hl : (13 / 10 : ℝ) ≤ Real.log 4 := by
    have h2 := Real.log_two_gt_d9
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hf : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have h1 : (1 / 4 : ℝ) ^ ⌊x⌋₊ = Real.exp (-(⌊x⌋₊ * Real.log 4)) := by
    rw [Real.exp_neg, mul_comm, ← Real.rpow_natCast, one_div, Real.inv_rpow (by norm_num),
      Real.rpow_def_of_pos (by norm_num)]
  have h4 : (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
  have hn : (13 / 10 : ℝ) * ((⌊x⌋₊ : ℝ) + 1) ≤ Real.log 4 * ((⌊x⌋₊ : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hl (by positivity)
  have hx : 13 / 10 * x ≤ 13 / 10 * ((⌊x⌋₊ : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hf.le (by norm_num)
  rw [h1]
  conv_rhs => rw [h4]
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

/-- Exponential tail at the level `a ≤ 1`, for a nonnegative threshold. -/
private theorem bernProb_le_of_cap_le_one (hG : G.IsBond) (hp : IsBias p) (hw : IsProbWeight w)
    (ha₀ : 0 < a) (ha₁ : a ≤ 1) (hF : HasCappedMergers G w a F) {u : ℝ} (hu : 0 ≤ u) :
    bernProb p {ω | u ≤ |F (G.conn ω) - bernExp p fun ω => F (G.conn ω)|} ≤
      4 * Real.exp (-(u / (6 * √a))) := by
  have hsa : 0 < √a := Real.sqrt_pos.2 ha₀
  have hc : ∀ ω e, |F (G.conn (Function.update ω e true)) -
      F (G.conn (Function.update ω e false))| ≤ a := hF.abs_sub_le ha₀.le
  have hvar : ∀ q : E → ℝ, IsBias q →
      bernCov q (fun ω => F (G.conn ω)) (fun ω => F (G.conn ω)) ≤ 1 / 4 * (34 / 5 * √a) ^ 2 :=
    fun q hq => by
      calc _ ≤ 11 * a := hF.bernCov_le hG hq hw ha₀.le
        _ ≤ 289 / 25 * a := mul_le_mul_of_nonneg_right (by norm_num) ha₀.le
        _ = 1 / 4 * (34 / 5 * √a) ^ 2 := by rw [mul_pow, Real.sq_sqrt ha₀.le]; ring
  have hsa' : a ≤ √a := by
    calc a = √a * √a := (Real.mul_self_sqrt ha₀.le).symm
      _ ≤ 1 * √a := by gcongr; exact Real.sqrt_le_one.2 ha₁
      _ = √a := one_mul _
  have hcoef : 34 / 5 * √a + a ≤ 39 / 5 * √a :=
    calc 34 / 5 * √a + a ≤ 34 / 5 * √a + √a := by gcongr
      _ = 39 / 5 * √a := by ring
  set x := u / (39 / 5 * √a) with hx_def
  have hx : 0 ≤ x := by positivity
  have h := bernProb_le_pow_of_bernCov_le ha₀.le (by positivity : 0 < 34 / 5 * √a) hc hvar ⌊x⌋₊ hp
  refine (bernProb_mono hp fun ω hω => ?_).trans
    (h.trans ((one_div_four_pow_floor_le x).trans_eq ?_))
  · simp only [Set.mem_ofPred_eq] at hω ⊢
    refine le_trans ?_ hω
    calc (⌊x⌋₊ : ℝ) * (34 / 5 * √a + a) ≤ x * (39 / 5 * √a) :=
          mul_le_mul (Nat.floor_le hx) hcoef
            (add_nonneg (mul_nonneg (by norm_num) hsa.le) ha₀.le) hx
      _ = u := by rw [hx_def, div_mul_cancel₀ u (by positivity)]
  · rw [hx_def]
    congr 2
    field_simp
    ring

/-- Two-sided concentration for capped mergers at every real threshold. -/
theorem HasCappedMergers.bernProb_le (hG : G.IsBond) (hp : IsBias p) (hw : IsProbWeight w)
    (ha : 0 ≤ a) (hF : HasCappedMergers G w a F) (u : ℝ) :
    bernProb p {ω | u ≤ |F (G.conn ω) - bernExp p fun ω => F (G.conn ω)|} ≤
      4 * Real.exp (-(u / (6 * √a))) := by
  rcases le_or_gt u 0 with hu | hu
  · have h0 : 0 ≤ -(u / (6 * √a)) :=
      neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg hu (by positivity))
    exact (bernProb_le_one hp _).trans
      ((Real.one_le_exp h0).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)))
  rcases ha.eq_or_lt with rfl | ha₀
  · simp only [Real.sqrt_zero, mul_zero, div_zero, neg_zero, Real.exp_zero, mul_one]
    exact (bernProb_le_one hp _).trans (by norm_num)
  rcases le_or_gt a 1 with ha₁ | ha₁
  · exact bernProb_le_of_cap_le_one hG hp hw ha₀ ha₁ hF hu.le
  have hF₁ : HasCappedMergers G w 1 F := by
    have := hF.min_sum hw.nonneg
    rwa [hw.sum_eq_one, min_eq_right ha₁.le] at this
  refine (bernProb_le_of_cap_le_one hG hp hw one_pos le_rfl hF₁ hu.le).trans ?_
  rw [Real.sqrt_one, mul_one]
  have h₁ : 1 ≤ √a := Real.one_le_sqrt.2 ha₁.le
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
  exact div_le_div_of_nonneg_left hu.le (by norm_num) (by linarith)

end Percolation
