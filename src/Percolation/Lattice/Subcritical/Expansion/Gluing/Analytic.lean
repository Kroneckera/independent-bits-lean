/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.Strict
public import Percolation.Lattice.SignedPermReal
public import Percolation.Lattice.Subcritical.Expansion.Gluing.Norm
public import Percolation.Lattice.Subcritical.Expansion.Gluing.Uniqueness

/-!
# Analyticity of the decay norm and strict convexity of its unit ball

Outline: `GUIDE.md` §12.14a. The analytic rates on local patches give an analytic norm away
from the origin. A supporting functional keeps the affine line through a hypothetical
flat segment away from the origin. Analytic continuation would put the whole line on the sphere.
-/

@[expose] public section

open Filter Set Topology

namespace Seminorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (N : Seminorm ℝ E)

private theorem exists_support_pair {x y : E} (hx : N x ≤ 1) (hy : N y ≤ 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hz : 1 ≤ N (a • x + b • y)) :
    ∃ f : Module.Dual ℝ E, (∀ z, |f z| ≤ N z) ∧ f x = 1 ∧ f y = 1 := by
  have hle : N (a • x + b • y) ≤ 1 := by
    calc N (a • x + b • y) ≤ N (a • x) + N (b • y) := map_add_le_add N _ _
      _ = a * N x + b * N y := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha.le,
          Real.norm_of_nonneg hb.le]
      _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha.le) (mul_le_mul_of_nonneg_left hy hb.le)
      _ = 1 := by rw [mul_one, mul_one, hab]
  obtain ⟨f, hf, hfv⟩ := N.exists_dual_le_and_apply_eq (a • x + b • y)
  rw [le_antisymm hle hz] at hfv
  have hsum : a * f x + b * f y = 1 := by
    rw [← hfv]
    simp only [map_add, map_smul, smul_eq_mul]
  have hfx : f x ≤ 1 := (le_abs_self _).trans ((hf x).trans hx)
  have hfy : f y ≤ 1 := (le_abs_self _).trans ((hf y).trans hy)
  have e : a * (1 - f x) + b * (1 - f y) = 0 := by linear_combination hab - hsum
  have h1 : 0 ≤ a * (1 - f x) := mul_nonneg ha.le (sub_nonneg.2 hfx)
  have h2 : 0 ≤ b * (1 - f y) := mul_nonneg hb.le (sub_nonneg.2 hfy)
  have h3 : a * (1 - f x) = 0 := by linarith
  have h4 : b * (1 - f y) = 0 := by linarith
  refine ⟨f, hf, ?_, ?_⟩
  · have := (mul_eq_zero.mp h3).resolve_left ha.ne'
    linarith
  · have := (mul_eq_zero.mp h4).resolve_left hb.ne'
    linarith

private theorem eventual_norm_line_eq_one {x y : E} (hx : N x ≤ 1) (hy : N y ≤ 1)
    (h : ∀ t : ℝ, 1 ≤ N (x + t • (y - x))) :
    (fun t : ℝ => N (x + t • (y - x))) =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ => (1 : ℝ) := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
  obtain ⟨h0, h1⟩ := ht
  show N (x + t • (y - x)) = 1
  have e : x + t • (y - x) = (1 - t) • x + t • y := by module
  have hup : N (x + t • (y - x)) ≤ 1 := by
    rw [e]
    calc N ((1 - t) • x + t • y) ≤ N ((1 - t) • x) + N (t • y) := map_add_le_add N _ _
      _ = (1 - t) * N x + t * N y := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.2 h1.le),
          Real.norm_of_nonneg h0.le]
      _ ≤ (1 - t) * 1 + t * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.2 h1.le))
          (mul_le_mul_of_nonneg_left hy h0.le)
      _ = 1 := by ring
  exact le_antisymm hup (h t)

private theorem eq_of_norm_line_eq_one (hpos : ∀ z ≠ 0, 0 < N z) {x y : E}
    (h : ∀ t : ℝ, N (x + t • (y - x)) = 1) : x = y := by
  by_contra hxy
  have hd : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hcpos : 0 < N (y - x) := hpos _ hd
  have hx1 : N x = 1 := by simpa using h 0
  have ht := h (3 / N (y - x))
  have e : (3 / N (y - x)) • (y - x) = (x + (3 / N (y - x)) • (y - x)) + -x := by abel
  have key : N ((3 / N (y - x)) • (y - x)) ≤ N (x + (3 / N (y - x)) • (y - x)) + N (-x) := by
    calc N ((3 / N (y - x)) • (y - x))
        = N ((x + (3 / N (y - x)) • (y - x)) + -x) := congrArg N e
      _ ≤ _ := map_add_le_add N _ _
  rw [map_neg_eq_map, ht, hx1, map_smul_eq_mul,
    Real.norm_of_nonneg (div_nonneg (by norm_num) hcpos.le), div_mul_cancel₀ _ hcpos.ne'] at key
  norm_num at key

/-- A continuous, positive definite seminorm analytic away from zero has strictly convex
closed unit ball. No quantitative lower estimate for its Hessian is needed. -/
theorem strictConvex_unitBall_of_analyticOnNhd (hc : Continuous N)
    (hpos : ∀ z ≠ 0, 0 < N z) (han : AnalyticOnNhd ℝ N {z | z ≠ 0}) :
    StrictConvex ℝ {z | N z ≤ 1} := by
  intro x hx y hy hxy a b ha hb hab
  change N x ≤ 1 at hx
  change N y ≤ 1 at hy
  refine mem_interior_iff_mem_nhds.mpr ?_
  suffices hz : N (a • x + b • y) < 1 from
    mem_of_superset (hc.continuousAt.eventually (gt_mem_nhds hz)) fun _ h => le_of_lt h
  by_contra! h
  obtain ⟨f, hf, hfx, hfy⟩ := N.exists_support_pair hx hy ha hb hab h
  have hline (t : ℝ) : 1 ≤ N (x + t • (y - x)) := by
    simpa only [map_add, map_smul, map_sub, hfx, hfy, sub_self, smul_zero, add_zero, abs_one]
      using hf (x + t • (y - x))
  have hA : AnalyticOnNhd ℝ (fun t : ℝ => N (x + t • (y - x))) univ := by
    intro t _
    have hn : x + t • (y - x) ≠ 0 := fun he => by
      have h₁ := hline t
      rw [he, map_zero] at h₁
      exact one_pos.not_ge h₁
    have hl : AnalyticAt ℝ (fun r : ℝ => x + r • (y - x)) t :=
      (analyticAt_const (v := x)).add (analyticAt_id.smul (analyticAt_const (v := y - x)))
    exact AnalyticAt.comp (f := fun r : ℝ => x + r • (y - x)) (han _ hn) hl
  have hconst := hA.eq_of_eventuallyEq (fun _ _ => analyticAt_const)
    (N.eventual_norm_line_eq_one hx hy hline)
  exact hxy (N.eq_of_norm_line_eq_one hpos (congrFun hconst))

end Seminorm

namespace Percolation.Lattice

open Percolation.Expansion Filter Metric Topology
open scoped ContDiff

/-- In suitable signed coordinates the first coordinate attains the sup norm. -/
theorem exists_signedPermLIE_first {m : ℕ} (v : Fin (m + 1) → ℝ) :
    ∃ (σ : Equiv.Perm (Fin (m + 1))) (ε : Fin (m + 1) → ℤˣ),
      signedPermLIE σ ε v 0 = ‖v‖ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|) Finset.univ_nonempty
  have hvi : |v i| = ‖v‖ := le_antisymm (norm_le_pi_norm v i)
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => hi j (Finset.mem_univ j))
  refine ⟨Equiv.swap 0 i, fun _ => if 0 ≤ v i then 1 else -1, ?_⟩
  rw [signedPermLIE_apply, Equiv.symm_swap, Equiv.swap_apply_left, ← hvi]
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (not_le.1 h)]

/-- Every nonzero direction can use the analytic rate of a patch centered at its slope. -/
theorem analyticOnNhd_decayNorm_of_localPatches {d : ℕ} {p : unitInterval}
    (patch : ∀ m, d = m + 1 → ∀ u : Fin m → ℝ, ‖u‖ ≤ 3 → Nonempty (LocalPatch m p u)) :
    AnalyticOnNhd ℝ (decayNorm p) {v : Fin d → ℝ | v ≠ 0} := by
  intro v hv
  obtain _ | m := d
  · exact (hv (Subsingleton.elim _ _)).elim
  obtain ⟨σ, ε, hL0⟩ := exists_signedPermLIE_first v
  let L := signedPermLIE σ ε
  let q : (Fin (m + 1) → ℝ) → Fin m → ℝ := fun w j => w j.succ / w 0
  have hpos : 0 < L v 0 := hL0.symm ▸ norm_pos_iff.2 hv
  have hs : ‖q (L v)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    rw [Real.norm_eq_abs, show q (L v) j = L v j.succ / L v 0 from rfl,
      abs_div, abs_of_pos hpos, div_le_one hpos]
    exact (norm_le_pi_norm (L v) j.succ).trans_eq (L.norm_map v |>.trans hL0.symm)
  obtain ⟨P⟩ := patch m rfl (q (L v)) (hs.trans (by norm_num))
  have hLc : ContDiffAt ℝ ω L v := L.contDiff.contDiffAt
  have hq : ContDiffAt ℝ ω (fun x => q (L x)) v := contDiffAt_pi.2 fun j =>
    (contDiffAt_pi.1 hLc j.succ).div (contDiffAt_pi.1 hLc 0) hpos.ne'
  have hrate := P.rate_contDiffOn.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self P.hr))
  have hcomp := (contDiffAt_pi.1 hLc 0).mul (hrate.comp v hq)
  refine ContDiffAt.analyticAt (hcomp.congr_of_eventuallyEq ?_)
  have h1 := (contDiffAt_pi.1 hLc 0).continuousAt.eventually (lt_mem_nhds hpos)
  have h2 := hq.continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self P.hr))
  filter_upwards [h1, h2] with x hx hxP
  have hvec : L x = L x 0 • (Fin.cons (1 : ℝ) (q (L x)) : Fin (m + 1) → ℝ) := by
    ext k
    refine Fin.cases (by simp) (fun j => ?_) k
    simp [q, mul_div_cancel₀ _ (ne_of_gt hx)]
  calc decayNorm p x = decayNorm p (L x) := (decayNorm_signedPermLIE σ ε p x).symm
    _ = L x 0 * decayNorm p (Fin.cons 1 (q (L x))) := by
      conv_lhs => rw [hvec, map_smul_eq_mul, Real.norm_of_nonneg (le_of_lt hx)]
    _ = _ := by rw [← P.rate_eq_decayNorm hxP]; rfl

/-- Analyticity and positive inverse correlation length imply strict convexity of the Wulff
support function's unit ball. -/
theorem strictConvex_wulffDecayNorm_of_analyticOnNhd {d : ℕ} {p : unitInterval}
    (hl : 0 < invCorrLength d p)
    (han : AnalyticOnNhd ℝ (decayNorm p) {v : Fin d → ℝ | v ≠ 0}) :
    StrictConvex ℝ {v : Fin d → ℝ | wulffDecayNorm p v ≤ 1} := by
  rw [wulffDecayNorm_eq_decayNorm]
  exact (decayNorm p).strictConvex_unitBall_of_analyticOnNhd (continuous_decayNorm p)
    (fun _ => decayNorm_pos hl) han

end Percolation.Lattice
