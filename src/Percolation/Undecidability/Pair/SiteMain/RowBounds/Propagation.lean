/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.GateSystem
public import Percolation.Undecidability.Pair.SiteMain.Compiler.CutRowBounds
public import Percolation.Undecidability.Pair.SiteMain.Compiler.GateBounds
public import Percolation.Undecidability.Pair.SiteMain.Scalars.Gates

/-!
# From a strict violation to bounds on every row

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

private lemma list_sum_nonneg_of_mem {l : List ℝ} (hl : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.sum_cons]
    exact add_nonneg (hl a (.head _)) (ih fun x hx => hl x (.tail _ hx))

private lemma le_list_sum_of_mem {l : List ℝ} (hl : ∀ x ∈ l, 0 ≤ x) {a : ℝ} (ha : a ∈ l) :
    a ≤ l.sum := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | hxs
    · linarith [list_sum_nonneg_of_mem fun y hy => hl y (.tail _ hy)]
    · linarith [hl x (.head _), ih (fun y hy => hl y (.tail _ hy)) hxs]

private lemma pairConn_mem_Icc {n : ℕ} {μ : Setoid (Fin n) → ℝ}
    (hnn : ∀ π, 0 ≤ μ π) (hsum : ∑ π, μ π = 1) (e : ℕ × ℕ) :
    pairConn μ e ∈ Set.Icc (0 : ℝ) 1 := by
  unfold pairConn
  split_ifs
  · exact ⟨lawProb_nonneg hnn _, lawProb_le_one hnn hsum _⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Dividing a nonnegative tolerance by 500 only decreases it. -/
lemma div_500_le {E : ℝ} (hE : 0 ≤ E) : E / 500 ≤ E := by linarith

private lemma sq_mul_le_of_sum_lt {B gSum x rSum W : ℝ}
    (h1 : B ^ 2 * gSum + (2 : ℝ) ^ 20 * rSum - W ^ 2 < 0) (hr : 0 ≤ rSum)
    (hx : x ^ 2 ≤ gSum) : B ^ 2 * x ^ 2 ≤ W ^ 2 := by
  have h2 : 0 ≤ (2 : ℝ) ^ 20 * rSum := mul_nonneg (by positivity) hr
  have h3 : B ^ 2 * x ^ 2 ≤ B ^ 2 * gSum := mul_le_mul_of_nonneg_left hx (sq_nonneg B)
  linarith

private lemma row_sq_le_of_sum_lt {B gSum x rSum W : ℝ}
    (h1 : B ^ 2 * gSum + (2 : ℝ) ^ 20 * rSum - W ^ 2 < 0) (hg : 0 ≤ gSum)
    (hx : x ^ 2 ≤ rSum) : (1024 : ℝ) ^ 2 * x ^ 2 ≤ W ^ 2 := by
  have h2 : 0 ≤ B ^ 2 * gSum := mul_nonneg (sq_nonneg B) hg
  have h3 : (2 : ℝ) ^ 20 * x ^ 2 ≤ (2 : ℝ) ^ 20 * rSum :=
    mul_le_mul_of_nonneg_left hx (by positivity)
  have h1024 : (1024 : ℝ) ^ 2 = (2 : ℝ) ^ 20 := by norm_num
  linarith

private lemma mul_abs_le_of_sq_mul_le {C v W : ℝ} (_hC : 0 < C) (hW : 0 ≤ W)
    (h : C ^ 2 * v ^ 2 ≤ W ^ 2) : C * |v| ≤ W := by
  have hsq : (C * |v|) ^ 2 ≤ W ^ 2 := by rw [mul_pow, sq_abs]; exact h
  nlinarith [sq_nonneg (W - C * |v|), mul_nonneg _hC.le (abs_nonneg v)]

/-! ### Main gate-propagation & row-bounds theorem -/

private lemma residuals_of_sum_neg {α : Type*} {N : ℕ} (gate : Fin N → ℝ)
    (rows : List α) (r : α → ℝ) {B W : ℝ} (hB : 0 < B) (hW : 0 ≤ W)
    (hneg : B ^ 2 * (∑ k, gate k ^ 2) + (2 : ℝ) ^ 20 *
      (rows.map fun R => r R ^ 2).sum - W ^ 2 < 0) :
    0 < W ∧ (∀ k, |gate k| ≤ W / B) ∧ ∀ R ∈ rows, |r R| ≤ W / 1024 := by
  have hg : 0 ≤ ∑ k, gate k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hsq : ∀ v ∈ rows.map (fun R => r R ^ 2), 0 ≤ v := by
    intro v hv
    obtain ⟨R, _, rfl⟩ := List.mem_map.1 hv
    exact sq_nonneg _
  have hr := list_sum_nonneg_of_mem hsq
  refine ⟨?_, fun k => ?_, fun R hR => ?_⟩
  · have hw2 := (add_nonneg (mul_nonneg (sq_nonneg B) hg)
      (mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ 20) hr)).trans_lt (sub_neg.mp hneg)
    refine hW.lt_of_ne fun heq => ?_
    rw [← heq, sq, zero_mul] at hw2
    exact lt_irrefl _ hw2
  · have hk : gate k ^ 2 ≤ ∑ j, gate j ^ 2 :=
      single_le_sum (f := fun j => gate j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)
    exact (le_div_iff₀' hB).2 (mul_abs_le_of_sq_mul_le hB hW (sq_mul_le_of_sum_lt hneg hr hk))
  · have hle : r R ^ 2 ≤ (rows.map fun U => r U ^ 2).sum :=
      le_list_sum_of_mem hsq (List.mem_map.2 ⟨R, hR, rfl⟩)
    have hc : (0 : ℝ) < 1024 := by norm_num
    exact (le_div_iff₀' hc).2 (mul_abs_le_of_sq_mul_le hc hW (row_sq_le_of_sum_lt hneg hg hle))

private lemma scaled_gate_error_le {N : ℕ} (k : Fin N) {L W : ℝ} (hL : 0 ≤ L) (hW : 0 ≤ W) :
    (2 + 2 * L) ^ (k.val + 1) * (W / (10000 * (2 + 2 * L) ^ (N + 1))) ≤
      W / (10000 * (2 + 2 * L)) := by
  have hbase : 1 ≤ 2 + 2 * L := one_le_two.trans (le_add_of_nonneg_right (by positivity))
  have hpow : (2 + 2 * L) ^ (k.val + 1) * (2 + 2 * L) ≤ (2 + 2 * L) ^ (N + 1) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hbase (Nat.succ_le_succ k.isLt)
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = W * 10000 * ((2 + 2 * L) ^ (k.val + 1) * (2 + 2 * L)) := by ac_rfl
    _ ≤ W * 10000 * (2 + 2 * L) ^ (N + 1) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := mul_assoc _ _ _

private lemma abs_sub_exactScalarEnv_le {g : ℕ} (hg : 1 ≤ g) (P : PolyList ℕ)
    {z : ℕ × ℕ → ℝ} (hz : ∀ e, z e ∈ Set.Icc (0 : ℝ) 1) {W : ℝ} (hW : 0 ≤ W)
    (hy : ∀ e, exactScalarEnv g (1 + (P.coeffSum : ℤ)) z e ∈ Set.Icc (0 : ℝ) 1)
    (hgate : ∀ k, |(gatePoly g (1 + (P.coeffSum : ℤ)) k).eval z| ≤
      W / (10000 * (2 + 2 * (siteMainLip g P : ℝ)) ^ (siteMainNumGates + 1))) :
    ∀ e, |z e - exactScalarEnv g (1 + (P.coeffSum : ℤ)) z e| ≤
      W / (10000 * (2 + 2 * (siteMainLip g P : ℝ))) := by
  let H : ℤ := 1 + (P.coeffSum : ℤ)
  let L : ℝ := siteMainLip g P
  have hH : 1 ≤ H := le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hs := hz (scalarVar idxS)
  have hx := hz (scalarVar idxX)
  have hprop := scaled_gate_propagation_le
    (g := fun k : Fin siteMainNumGates => scalarVar (k.val + 2))
    (lhs := fun k => (gateSpec g H k).1) (rhs := fun k => (gateSpec g H k).2)
    (x := z) (y := exactScalarEnv g H z) (L₀ := L)
    (η := W / (10000 * (2 + 2 * L) ^ (siteMainNumGates + 1)))
    (by positivity) hL hz hy (fun e hne => (exactScalarEnv_of_ne_gate g H z e hne).symm)
    (fun k => (gateSpec_order g P k).1) (fun k => (gateSpec_order g P k).2)
    (fun k => by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add]
      exact (Nat.cast_le (α := ℝ)).2 (gateSpec_props g P k).2.2.2.2)
    (fun k => exactScalarEnv_gate_lhs_ge hg hH hs hx k)
    (fun k => by simpa only [gatePoly, PolyList.eval_sub, PolyList.eval_mul, eval_sVar]
      using hgate k)
    (fun k => exactScalarEnv_gate_eq hg hH hs hx k)
  intro e
  by_cases he : ∃ k : Fin siteMainNumGates, e = scalarVar (k.val + 2)
  · obtain ⟨k, rfl⟩ := he
    exact (hprop k).trans (scaled_gate_error_le k hL hW)
  · push Not at he
    rw [exactScalarEnv_of_ne_gate g H z e he, sub_self, abs_zero]
    positivity

private lemma rulerParams_of_weight_pos {g : ℕ} (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H)
    {s x : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hw : 0 < ((exactA g H s x) ^ 2) ^ g * (exactA g H s x) ^ siteMainM) :
    0 < x ∧ RulerParams (exactA g H s x) s := by
  have ha : 0 < exactA g H s x := by
    refine (exactA_nonneg hH hs.1 hx.1).lt_of_ne fun heq => ?_
    rw [← heq, sq, zero_mul, zero_pow (Nat.ne_of_gt hg), zero_mul] at hw
    exact lt_irrefl _ hw
  have hsx : s * x ≠ 0 := by
    intro heq
    apply ha.ne'
    unfold exactA
    rw [heq, zero_div, zero_pow (Nat.ne_of_gt hg), zero_pow (by positivity)]
  have hs' := hs.1.lt_of_ne (mul_ne_zero_iff.mp hsx).1.symm
  have hx' := hx.1.lt_of_ne (mul_ne_zero_iff.mp hsx).2.symm
  refine ⟨hx', ha, exactA_mul_rulerScale_le_one hg hH hs hx, hs', hs.2, ?_⟩
  have hH' : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hu : s * x / (2 * (H : ℝ)) ≤ s :=
    (div_le_self (mul_nonneg hs.1 hx.1) (one_le_mul_of_one_le_of_one_le one_le_two hH')).trans
      (mul_le_of_le_one_right hs.1 hx.2)
  have hug : (s * x / (2 * (H : ℝ))) ^ g ≤ s :=
    (pow_le_pow_of_le_one (by positivity) (hu.trans hs.2) hg).trans (by rwa [pow_one])
  have hexp : rulerScaleExp ≤ 2 ^ 22 := by
    unfold rulerScaleExp; exact Nat.pow_le_pow_right (by omega) (by omega)
  exact (pow_le_pow_left₀ (by positivity) hug (2 ^ 22)).trans
    (pow_le_pow_of_le_one hs.1 hs.2 hexp)

private lemma gate_error_budget {W L : ℝ} (hW : 0 ≤ W) (hL : 0 ≤ L) :
    let δ := W / (10000 * (2 + 2 * L))
    δ ≤ W / 20000 ∧ L * δ ≤ W / 20000 := by
  intro δ
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hsum : δ + L * δ = W / 20000 := by
    unfold δ
    rw [← one_add_mul, mul_div_assoc', show 10000 * (2 + 2 * L) = (1 + L) * 20000 by ring,
      mul_div_mul_left _ _ (by positivity : 1 + L ≠ 0)]
  exact ⟨(le_add_of_nonneg_right (mul_nonneg hL hδ)).trans_eq hsum,
    (le_add_of_nonneg_left hδ).trans_eq hsum⟩

private lemma exact_weight_and_row_bounds {b g : ℕ} {P : PolyList ℕ} (hdeg : P.degree ≤ g)
    {z y : ℕ × ℕ → ℝ} (hz : ∀ e, z e ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ e, y e ∈ Set.Icc (0 : ℝ) 1) (hW : 0 < z (scalarVar idxW))
    (hdiff : ∀ e, |z e - y e| ≤ z (scalarVar idxW) / (10000 * (2 + 2 * (siteMainLip g P : ℝ))))
    (hraw : ∀ R ∈ allRows b g P, |R.eval z| ≤ z (scalarVar idxW) / 1024) :
    0 < y (scalarVar idxW) ∧ ∀ R ∈ allRows b g P, |R.eval y| ≤ y (scalarVar idxW) / 500 := by
  let W := z (scalarVar idxW)
  let L : ℝ := siteMainLip g P
  let δ := W / (10000 * (2 + 2 * L))
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hδ : 0 ≤ δ := div_nonneg hW.le (by positivity)
  obtain ⟨hδ_le, hLδ_le⟩ := gate_error_budget hW.le hL
  have hw := (abs_sub_le_iff.1 ((hdiff (scalarVar idxW)).trans hδ_le)).1
  refine ⟨by linarith only [hw, hW], fun R hR => ?_⟩
  have hlip : (R.degree : ℝ) * (R.coeffSum : ℝ) ≤ L := by
    simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).2 (allRows_lip hdeg R hR)
  have hpert := abs_eval_sub_eval_le_of_Icc R hδ (fun _ _ e _ => hz e)
    (fun _ _ e _ => hy e) (fun _ _ e _ => hdiff e)
  have hle := hpert.trans ((mul_le_mul_of_nonneg_right hlip hδ).trans hLδ_le)
  have htri := abs_sub_le (R.eval y) (R.eval z) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at htri
  linarith only [htri, hle, hraw R hR, hw, hW]

/-- **Gate propagation and exact-scalar row bounds**:
if `sitePairEquationPoly (b, g, P)` (`1 ≤ g`, `b + 276000 ≤ n`) is strictly negative at
`pairConn μ`, then for `H = 1 + P.coeffSum`, `s = pairConn μ (scalarVar idxS)`,
`x = pairConn μ (scalarVar idxX)`, `a = exactA g H s x`, and `y = exactScalarEnv g H (pairConn μ)`:
`0 < a`, `0 < x`, `RulerParams a s`, and every row `R ∈ allRows b g P` satisfies
`|R.eval y| ≤ y (scalarVar idxW) / 500`. -/
theorem row_bounds_of_sitePairEquationPoly_neg {n b g : ℕ}
    (hg : 1 ≤ g) (_hn : b + siteMainOverhead ≤ n) {P : PolyList ℕ} (hdeg : P.degree ≤ g)
    {μ : Setoid (Fin n) → ℝ} (hnn : ∀ π, 0 ≤ μ π) (hsum : ∑ π, μ π = 1)
    (hneg : (sitePairEquationPoly (b, g, P)).eval (pairConn μ) < 0) :
    let H : ℤ := 1 + (P.coeffSum : ℤ)
    let s := pairConn μ (scalarVar idxS)
    let x := pairConn μ (scalarVar idxX)
    let a := exactA g H s x
    let y := exactScalarEnv g H (pairConn μ)
    0 < a ∧ 0 < x ∧ x ≤ 1 ∧ RulerParams a s ∧
      ∀ R ∈ allRows b g P, |R.eval y| ≤ y (scalarVar idxW) / 500 := by
  intro H s x a y
  have hH : 1 ≤ H := le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hz := pairConn_mem_Icc hnn hsum
  have hs := hz (scalarVar idxS)
  have hx := hz (scalarVar idxX)
  have hy : ∀ e, y e ∈ Set.Icc (0 : ℝ) 1 := by
    intro e
    unfold y exactScalarEnv
    split_ifs
    · exact exactScalarVal_mem_Icc hg hH hs hx _
    · exact hz e
  have hB : (siteMainB g P : ℝ) =
      10000 * (2 + 2 * (siteMainLip g P : ℝ)) ^ (siteMainNumGates + 1) := by
    unfold siteMainB; push_cast; rfl
  rw [eval_sitePairEquationPoly hg P (pairConn μ), hB] at hneg
  obtain ⟨hW, hgate, hraw⟩ := residuals_of_sum_neg
    (fun k => (gatePoly g H k).eval (pairConn μ)) (allRows b g P) (fun R => R.eval (pairConn μ))
    (W := pairConn μ (scalarVar idxW)) (B := 10000 *
      (2 + 2 * (siteMainLip g P : ℝ)) ^ (siteMainNumGates + 1)) (by positivity) (hz _).1 hneg
  have hdiff := abs_sub_exactScalarEnv_le hg P hz hW.le hy hgate
  obtain ⟨hyW, hrows⟩ := exact_weight_and_row_bounds hdeg hz hy hW hdiff hraw
  unfold y at hyW
  rw [exactScalarEnv_scalarVar g H (pairConn μ) (by unfold idxW siteMainUsedScalars; omega),
    exactScalarVal_idxW] at hyW
  obtain ⟨hx_pos, hp⟩ := rulerParams_of_weight_pos hg hH hs hx hyW
  exact ⟨hp.a_pos, hx_pos, hx.2, hp, hrows⟩

end Percolation.SiteMain
