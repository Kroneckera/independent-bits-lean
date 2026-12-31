/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.Equation
public import Percolation.Undecidability.Pair.SiteMain.Compiler.Degree
public import Percolation.Undecidability.Pair.SiteMain.RowBounds.Exact

/-!
# Arithmetic row evaluation and integer rounding

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Exact arithmetic row evaluation and Diophantine rounding -/

/-- Exact evaluation of `arithRow g P` on `exactScalarEnv g H (pairConn μ)`. -/
theorem eval_arithRow_exact {n b g : ℕ} (hn : b + siteMainOverhead ≤ n)
    {H : ℤ} {P : PolyList ℕ} (huse : P.UsesOnly {i | i < b}) (hdeg : P.degree ≤ g)
    {μ : Setoid (Fin n) → ℝ} (hsum : ∑ π, μ π = 1)
    {a s : ℝ} (hs : s = pairConn μ (scalarVar idxS))
    (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (ha_pos : 0 < a) (hs_pos : 0 < s) :
    let y := exactScalarEnv g H (pairConn μ)
    (arithRow g P).eval y =
      a ^ (siteMainM - 1) * (a ^ 2 * s) ^ g *
        P.eval (fun i =>
          1 + pairConn μ (pairVar (coreB outPortX0) (outLabel i)) / (a ^ 2 * s)) := by
  dsimp only
  set y := exactScalarEnv g H (pairConn μ)
  set hstar : ℝ := a ^ 2 * s
  have hh_pos : 0 < hstar := mul_pos (sq_pos_of_pos ha_pos) hs_pos
  have hy_h : y (scalarVar idxHstar) = hstar := by
    dsimp only [y, hstar]
    rw [exactScalarEnv_scalarVar g H (pairConn μ) (by unfold idxHstar siteMainUsedScalars; omega),
      exactScalarVal_idxHstar, ← ha, ← hs]
  have hy_am : y (scalarVar idxAMMinus1) = a ^ (siteMainM - 1) := by
    dsimp only [y]
    rw [exactScalarEnv_scalarVar g H (pairConn μ)
      (by unfold idxAMMinus1 idxAExp idxAExpStep siteMainUsedScalars; omega),
      exactScalarVal_idxAMMinus1, ← ha]
  have hconn_out : ∀ i < b,
      (connPoly (coreB outPortX0) (outLabel i)).eval y =
        pairConn μ (pairVar (coreB outPortX0) (outLabel i)) := fun i hi => by
    have hlt1 : coreB outPortX0 < n := (coreB_lt _).trans (by unfold siteMainOverhead at hn; omega)
    have hlt2 : outLabel i < n := outLabel_lt hi hn
    have hne1 : coreB outPortX0 ≠ scalarRoot := by
      have := scalarBase_ge_coreCount
      have := coreB_lt outPortX0
      unfold scalarRoot siteMainCoreCount at *; omega
    have hne2 : outLabel i ≠ scalarRoot := by
      have := scalarBase_add_leaves_lt_overhead
      unfold outLabel scalarRoot siteMainScalarLeaves at *; omega
    rw [eval_connPoly_exactScalarEnv hsum hlt1 hlt2 hne1 hne2]
    exact (pairConn_pairVar μ hlt1 hlt2).symm
  have hh : y (scalarVar idxHstar) ≠ 0 := hy_h.trans_ne hh_pos.ne'
  rw [arithRow, PolyList.eval_mul, eval_sVar, hy_am, eval_clearedDPoly hdeg y hh,
    hy_h, ← mul_assoc]
  refine congrArg (_ * ·) (huse.eval_congr fun i hi => ?_)
  rw [hconn_out i hi]

private lemma exactA_rpow_inv_2048_le {g : ℕ} (_hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H)
    {s x : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (exactA g H s x) ^ ((1 : ℝ) / 2048) ≤ (s / (2 * (H : ℝ))) ^ (2048 * g) := by
  have hH' : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hu_nn : 0 ≤ s * x / (2 * (H : ℝ)) := by positivity [hs.1, hx.1]
  have ha_eq : exactA g H s x = ((s * x / (2 * (H : ℝ))) ^ (2048 * g)) ^ (2048 : ℕ) := by
    unfold exactA
    rw [← pow_mul, ← pow_mul]
    exact congrArg ((s * x / (2 * (H : ℝ))) ^ ·) (by
      rw [show (2 : ℕ) ^ 22 = 2048 * 2048 by norm_num]; ring)
  rw [ha_eq, ← Real.rpow_natCast _ 2048, ← Real.rpow_mul (pow_nonneg hu_nn _)]
  have hcancel : ((2048 : ℕ) : ℝ) * ((1 : ℝ) / 2048) = 1 := by norm_num
  rw [hcancel, Real.rpow_one]
  refine pow_le_pow_left₀ hu_nn ?_ _
  have hmul : s * x ≤ s := (mul_le_mul_of_nonneg_left hx.2 hs.1).trans (by linarith)
  exact div_le_div_of_nonneg_right hmul (by linarith)

private lemma exactA_le_s_pow {H : ℤ} (hH : 1 ≤ H) {s x : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) (g : ℕ) :
    exactA g H s x ≤ s ^ g := by
  have hH' : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hu : s * x / (2 * (H : ℝ)) ≤ s :=
    (div_le_self (mul_nonneg hs.1 hx.1) (one_le_mul_of_one_le_of_one_le one_le_two hH')).trans
      (mul_le_of_le_one_right hs.1 hx.2)
  have hu0 : 0 ≤ s * x / (2 * (H : ℝ)) := by positivity [hs.1, hx.1]
  have hug := pow_le_pow_left₀ hu0 hu g
  have hug1 := hug.trans (pow_le_one₀ hs.1 hs.2)
  exact (pow_le_pow_of_le_one (pow_nonneg hu0 g) hug1 (Nat.one_le_pow 22 2 (by omega))).trans
    (by rwa [pow_one])

private lemma abs_le_of_weighted_arith_bound {m g : ℕ} (hm : 1 ≤ m) {a s v : ℝ}
    (ha : 0 < a) (hs : 0 < s) (has : a ≤ s ^ g)
    (h : |a ^ (m - 1) * (a ^ 2 * s) ^ g * v| ≤ ((a ^ 2) ^ g * a ^ m) / 500) :
    |v| ≤ 1 / 500 := by
  have hpos : 0 < a ^ (m - 1) * (a ^ 2 * s) ^ g := by positivity
  rw [abs_mul, abs_of_pos hpos] at h
  refine le_of_mul_le_mul_left (h.trans ?_) hpos
  rw [mul_div_assoc', mul_one]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have ham : a ^ (m - 1) * a = a ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [← ham, mul_pow, ← mul_assoc, ← mul_assoc, mul_comm ((a ^ 2) ^ g)]
  exact mul_le_mul_of_nonneg_left has (by positivity)

private lemma rounding_box_bounds {a s p v ε : ℝ} (ha : 0 < a) (hs : 0 < s) (hs1 : s ≤ 1)
    (hp : 0 ≤ p ∧ p ≤ 2 * a ^ 2) (hε : ε ≤ 1) (hv : |1 + p / (a ^ 2 * s) - v| ≤ ε) :
    |1 + p / (a ^ 2 * s)| ≤ 4 / s ∧ |v| ≤ 4 / s := by
  have hdiv : p / (a ^ 2 * s) ≤ 2 / s := by
    rw [div_le_div_iff₀ (by positivity) hs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hp.2 hs.le
  have h1 : 1 ≤ 1 / s := (one_le_div hs).2 hs1
  have hq : |1 + p / (a ^ 2 * s)| ≤ 3 / s := by
    rw [abs_of_nonneg (by positivity [hp.1]), show (3 : ℝ) = 1 + 2 by norm_num, add_div]
    exact add_le_add h1 hdiv
  refine ⟨hq.trans (div_le_div_of_nonneg_right (by norm_num) hs.le), ?_⟩
  have htri := abs_sub_le v (1 + p / (a ^ 2 * s)) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at htri
  refine htri.trans ((add_le_add (hv.trans (hε.trans h1)) hq).trans_eq ?_)
  rw [← add_div, show (1 : ℝ) + 3 = 4 by norm_num]

private lemma coeff_mul_radius_pow_le {g : ℕ} (hg : 1 ≤ g) {s H C : ℝ}
    (hs : 0 < s) (hH : 1 ≤ H) (hC : C ≤ H) :
    C * ((4 / s) ^ g * (s / (2 * H)) ^ g) ≤ 2 ^ g := by
  have hHpow : H ≤ H ^ g := by simpa only [pow_one] using pow_le_pow_right₀ hH hg
  have hprod : 4 / s * (s / (2 * H)) = 2 / H := by
    rw [div_mul_div_comm, mul_comm (4 : ℝ) s, mul_div_mul_left _ _ hs.ne',
      show (4 : ℝ) = 2 * 2 by norm_num, mul_div_mul_left _ _ two_ne_zero]
  rw [← mul_pow, hprod, div_pow, mul_div_assoc', div_le_iff₀ (by positivity), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC.trans hHpow) (by positivity)

private lemma rounding_geometric_decay {g : ℕ} (hg : 1 ≤ g) :
    2 * (g : ℝ) * 2 ^ g * (1 / 2 : ℝ) ^ (2047 * g) ≤ 1 / 2 := by
  have hg_le : (g : ℝ) ≤ 2 ^ g := by
    have h : g < 2 ^ g := Nat.lt_two_pow_self
    exact_mod_cast h.le
  have hmul : 2 * (g : ℝ) * 2 ^ g ≤ 2 ^ (2 * g + 1) := by
    calc
      _ ≤ 2 * (2 : ℝ) ^ g * 2 ^ g := by gcongr
      _ = _ := by rw [mul_assoc, ← pow_add, ← two_mul, pow_succ']
  rw [one_div (2 : ℝ), inv_pow, ← div_eq_mul_inv, ← one_div (2 : ℝ),
    div_le_div_iff₀ (by positivity) zero_lt_two, one_mul]
  refine (mul_le_mul_of_nonneg_right hmul zero_le_two).trans ?_
  rw [← pow_succ]
  exact pow_le_pow_right₀ one_le_two (by omega)

private lemma rounding_lipschitz_bound {g : ℕ} (hg : 1 ≤ g) {s H C t : ℝ}
    (hs : 0 < s) (hM : 1 ≤ 4 / s) (hH : 1 ≤ H) (hC : 0 ≤ C) (hCH : C ≤ H)
    (hhalf : s / (2 * H) ≤ 1 / 2) (ht : 0 ≤ t) (ht_le : t ≤ (s / (2 * H)) ^ (2048 * g)) :
    C * g * (4 / s) ^ (g - 1) * (2 * t) ≤ 1 / 2 := by
  have hsplit : (s / (2 * H)) ^ (2048 * g) =
      (s / (2 * H)) ^ g * (s / (2 * H)) ^ (2047 * g) := by
    rw [← pow_add, show 2048 * g = g + 2047 * g by omega]
  have hcoeff := coeff_mul_radius_pow_le hg hs hH hCH
  have hsmall := pow_le_pow_left₀ (by positivity) hhalf (2047 * g)
  calc
    _ ≤ C * g * (4 / s) ^ g * (2 * (s / (2 * H)) ^ (2048 * g)) := by
      gcongr
      exact Nat.sub_le _ _
    _ = 2 * (g : ℝ) * (C * ((4 / s) ^ g * (s / (2 * H)) ^ g)) *
          (s / (2 * H)) ^ (2047 * g) := by rw [hsplit]; ac_rfl
    _ ≤ 2 * (g : ℝ) * 2 ^ g * (1 / 2 : ℝ) ^ (2047 * g) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hcoeff (by positivity)) hsmall
        (by positivity) (by positivity)
    _ ≤ 1 / 2 := rounding_geometric_decay hg

private lemma abs_eval_sub_le_of_rounding {b g : ℕ} (hg : 1 ≤ g) {P : PolyList ℕ}
    (huse : P.UsesOnly {i | i < b}) (hdeg : P.degree ≤ g) {a s H t : ℝ}
    (hp : RulerParams a s) (hH : 1 ≤ H) (hCH : (P.coeffSum : ℝ) ≤ H)
    (ht : 0 ≤ t) (ht_le : t ≤ (s / (2 * H)) ^ (2048 * g))
    {p v : ℕ → ℝ} (hp_mem : ∀ i < b, 0 ≤ p i ∧ p i ≤ 2 * a ^ 2)
    (hclose : ∀ i < b, |1 + p i / (a ^ 2 * s) - v i| ≤ 2 * t) :
    |P.eval (fun i => 1 + p i / (a ^ 2 * s)) - P.eval v| ≤ 1 / 2 := by
  have hs := hp.s_pos
  have hM : 1 ≤ 4 / s := (one_le_div hs).2 (hp.s_le_one.trans (by norm_num))
  have hhalf : s / (2 * H) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two, one_mul, mul_comm s]
    exact mul_le_mul_of_nonneg_left (hp.s_le_one.trans hH) zero_le_two
  have hε : 2 * t ≤ 1 := by
    have hpow := pow_le_pow_of_le_one (by positivity) (hhalf.trans (by norm_num))
      (by omega : 1 ≤ 2048 * g)
    rw [pow_one] at hpow
    exact (le_div_iff₀' zero_lt_two).1 (ht_le.trans (hpow.trans hhalf))
  have hbox := fun i (hi : i < b) =>
    rounding_box_bounds hp.a_pos hs hp.s_le_one (hp_mem i hi) hε (hclose i hi)
  have hlip := huse.abs_eval_sub_le hdeg hM (mul_nonneg zero_le_two ht)
    (fun i hi => (hbox i hi).1) (fun i hi => (hbox i hi).2) hclose
  exact hlip.trans (rounding_lipschitz_bound hg hs hM hH (Nat.cast_nonneg _) hCH hhalf ht ht_le)

private lemma hasPosRoot_of_eval_close {P : PolyList ℕ} {k : ℕ → ℕ} (hk : ∀ i, 0 < k i)
    {u : ℕ → ℝ} (hu : |P.eval u| ≤ 1 / 500)
    (hclose : |P.eval u - P.eval (fun i => (k i : ℝ))| ≤ 1 / 2) : P.HasPosRoot := by
  have htri := abs_sub_le (P.eval fun i => (k i : ℝ)) (P.eval u) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at htri
  have hlt := (htri.trans (add_le_add hclose hu)).trans_lt
    (by norm_num : (1 : ℝ) / 2 + 1 / 500 < 1)
  rw [PolyList.eval_natCast] at hlt
  refine ⟨k, hk, Int.abs_lt_one_iff.1 ?_⟩
  exact_mod_cast hlt

/-- **Diophantine rounding lemma**:
if `1 + p_i / (a^2 s)` lies within `2 * a ^ (1 / 2048)` of a positive integer `k_i` for every
`i < b`, and the weighted arithmetic row residual is at most `y(idxW) / 500`, then `P` vanishes at
`k` and hence `P.HasPosRoot`. -/
theorem hasPosRoot_of_arithRow_and_rounding {b g : ℕ} (hg : 1 ≤ g)
    {P : PolyList ℕ} (huse : P.UsesOnly {i | i < b}) (hdeg : P.degree ≤ g)
    {s x : ℝ} (hp : RulerParams (exactA g (1 + (P.coeffSum : ℤ)) s x) s)
    (hx0 : 0 < x) (hx1 : x ≤ 1)
    {p : ℕ → ℝ} (hp_mem : ∀ i < b, 0 ≤ p i ∧ p i ≤ 2 * (exactA g (1 + (P.coeffSum : ℤ)) s x) ^ 2)
    {k : ℕ → ℕ} (hk_pos : ∀ i, 0 < k i)
    (hk_close : ∀ i < b,
      |1 + p i / ((exactA g (1 + (P.coeffSum : ℤ)) s x) ^ 2 * s) - (k i : ℝ)| ≤
        2 * (exactA g (1 + (P.coeffSum : ℤ)) s x) ^ ((1 : ℝ) / 2048))
    (harith : |(exactA g (1 + (P.coeffSum : ℤ)) s x) ^ (siteMainM - 1) *
        ((exactA g (1 + (P.coeffSum : ℤ)) s x) ^ 2 * s) ^ g *
        P.eval (fun i => 1 + p i / ((exactA g (1 + (P.coeffSum : ℤ)) s x) ^ 2 * s))| ≤
      (((exactA g (1 + (P.coeffSum : ℤ)) s x) ^ 2) ^ g *
        (exactA g (1 + (P.coeffSum : ℤ)) s x) ^ siteMainM) / 500) :
    P.HasPosRoot := by
  let H : ℤ := 1 + (P.coeffSum : ℤ)
  have hH : 1 ≤ H := le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hH' : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hcs : (P.coeffSum : ℝ) ≤ (H : ℝ) := by
    unfold H
    push_cast
    exact le_add_of_nonneg_left zero_le_one
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.s_pos.le, hp.s_le_one⟩
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, hx1⟩
  have hM : 1 ≤ siteMainM := (by omega : 1 ≤ 48000000).trans siteMainM_ge_48M
  have heval := abs_le_of_weighted_arith_bound hM hp.a_pos hp.s_pos (exactA_le_s_pow hH hs hx g)
    harith
  have hdiff := abs_eval_sub_le_of_rounding hg huse hdeg hp hH' hcs
    (Real.rpow_nonneg hp.a_pos.le _) (exactA_rpow_inv_2048_le hg hH hs hx) hp_mem hk_close
  exact hasPosRoot_of_eval_close hk_pos heval hdiff

/-- **Completeness upper bound for `arithRow g P`**: if `k` is a positive integer zero of `P`
with `k i ≤ K` (`1 ≤ K`) and `|1 + p i / (a^2 s) - k i| ≤ η` (`η ≤ 1`) for all `i < b`, then
`|(arithRow g P).eval y| ≤ (P.coeffSum * g * (2 * K) ^ g * (η / a)) * y (scalarVar idxW)`. -/
theorem abs_arithRow_le_of_root_approx {n b g : ℕ} (hn : b + siteMainOverhead ≤ n)
    {H : ℤ} {P : PolyList ℕ} (huse : P.UsesOnly {i | i < b}) (hdeg : P.degree ≤ g)
    {μ : Setoid (Fin n) → ℝ} (hsum : ∑ π, μ π = 1)
    {a s η : ℝ} (hs : s = pairConn μ (scalarVar idxS))
    (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (ha_pos : 0 < a) (hs_pos : 0 < s) (hs_le : s ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) {k : ℕ → ℕ} (hk_root : P.eval (fun i => (k i : ℤ)) = 0)
    (hk_le : ∀ i < b, k i ≤ K)
    (hk_close : ∀ i < b,
      |1 + pairConn μ (pairVar (coreB outPortX0) (outLabel i)) / (a ^ 2 * s) - (k i : ℝ)| ≤ η) :
    |(arithRow g P).eval (exactScalarEnv g H (pairConn μ))| ≤
      ((P.coeffSum : ℝ) * (g : ℝ) * (2 * (K : ℝ)) ^ g * (η / a)) *
        exactScalarEnv g H (pairConn μ) (scalarVar idxW) := by
  have hM : 1 ≤ siteMainM := (by omega : 1 ≤ 48000000).trans siteMainM_ge_48M
  have hK' : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hyW : exactScalarEnv g H (pairConn μ) (scalarVar idxW) = (a ^ 2) ^ g * a ^ siteMainM := by
    rw [exactScalarEnv_scalarVar g H (pairConn μ) (by unfold idxW siteMainUsedScalars; omega),
      exactScalarVal_idxW, ← ha]
  rw [eval_arithRow_exact hn huse hdeg hsum hs ha ha_pos hs_pos, hyW]
  have hPk0 : P.eval (fun i => (k i : ℝ)) = 0 := by
    rw [PolyList.eval_natCast, hk_root, Int.cast_zero]
  have h2K : (1 : ℝ) ≤ 2 * (K : ℝ) := by linarith
  have hk_bd : ∀ i < b, |(k i : ℝ)| ≤ 2 * (K : ℝ) := fun i hi => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hki : (k i : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_le i hi
    linarith
  have hq_bd : ∀ i < b,
      |1 + pairConn μ (pairVar (coreB outPortX0) (outLabel i)) / (a ^ 2 * s)| ≤ 2 * (K : ℝ) :=
    fun i hi => by
      have h1 := hk_close i hi
      have h2 := hk_bd i hi
      have htri := abs_sub_le (1 + pairConn μ (pairVar (coreB outPortX0) (outLabel i)) /
          (a ^ 2 * s)) (k i : ℝ) 0
      rw [sub_zero, sub_zero] at htri
      have hki : (k i : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_le i hi
      have hki_abs : |(k i : ℝ)| = (k i : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [hki_abs] at htri
      linarith
  have hdiff := huse.abs_eval_sub_le hdeg h2K hη0 hq_bd hk_bd hk_close
  rw [hPk0, sub_zero] at hdiff
  have hsg_le : s ^ g ≤ 1 := pow_le_one₀ hs_pos.le hs_le
  have hpre_nn : 0 ≤ a ^ (siteMainM - 1) * (a ^ 2 * s) ^ g :=
    mul_nonneg (pow_nonneg ha_pos.le _) (pow_nonneg (mul_nonneg (sq_nonneg a) hs_pos.le) g)
  rw [abs_mul, abs_of_nonneg hpre_nn]
  have hpre_le : a ^ (siteMainM - 1) * (a ^ 2 * s) ^ g ≤ a ^ (siteMainM - 1) * (a ^ 2) ^ g := by
    rw [mul_pow, ← mul_assoc]
    exact mul_le_of_le_one_right
      (mul_nonneg (pow_nonneg ha_pos.le _) (pow_nonneg (sq_nonneg a) g)) hsg_le
  calc a ^ (siteMainM - 1) * (a ^ 2 * s) ^ g *
        |P.eval fun i => 1 + pairConn μ (pairVar (coreB outPortX0) (outLabel i)) / (a ^ 2 * s)|
      ≤ (a ^ (siteMainM - 1) * (a ^ 2) ^ g) *
          ((P.coeffSum : ℝ) * (g : ℝ) * (2 * (K : ℝ)) ^ g * η) :=
        mul_le_mul hpre_le (hdiff.trans (by gcongr; exact Nat.sub_le _ _)) (abs_nonneg _)
          (mul_nonneg (pow_nonneg ha_pos.le _) (pow_nonneg (sq_nonneg a) g))
    _ = ((P.coeffSum : ℝ) * (g : ℝ) * (2 * (K : ℝ)) ^ g * (η / a)) *
          ((a ^ 2) ^ g * (a ^ (siteMainM - 1) * a)) := by
        field_simp [ha_pos.ne']
    _ = ((P.coeffSum : ℝ) * (g : ℝ) * (2 * (K : ℝ)) ^ g * (η / a)) *
          ((a ^ 2) ^ g * a ^ siteMainM) := by
        rw [← pow_succ, Nat.sub_add_cancel hM]

end Percolation.SiteMain
