/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.Calculus.CompositionBounds
public import Percolation.Lattice.SignedPermReal
public import Percolation.Lattice.Subcritical.Expansion.Gluing.Uniqueness

/-!
# Homogeneous logarithmic amplitudes

Outline: `GUIDE.md` §12.14a. Replacing the axial distance by the decay norm removes the
coordinate dependence of the logarithmic term. The two remaining coefficients agree on
intersections of open cones, by taking dilations of integer rays and then using continuity.
-/

@[expose] public section

open Filter Metric Set Topology Percolation.Expansion

namespace Percolation.Lattice.KernelExpansion

variable {d : ℕ} {K : Site d → ℝ} (E : KernelExpansion d K)

/-- The open cone in which the axial coordinate dominates half the sup norm. -/
def axisCone (i : Fin d) : Set (Fin d → ℝ) := {v | ‖v‖ < 2 * |v i|}

/-- The strict inequality defining a coordinate cone. -/
theorem mem_axisCone {i : Fin d} {v : Fin d → ℝ} : v ∈ axisCone i ↔ ‖v‖ < 2 * |v i| := Iff.rfl

/-- The leading coefficient in the chart of `i`, after logarithmic normalization. -/
noncomputable def axisLead (i : Fin d) (v : Fin d → ℝ) : ℝ :=
  E.b₀ i (fun j => v j / v i) + ((d - 1 : ℝ) / 2) * Real.log (E.norm v / v i)

/-- The correction term in the chart of `i`, homogeneous of degree negative one. -/
noncomputable def axisSublead (i : Fin d) (v : Fin d → ℝ) : ℝ :=
  E.b₁ i (fun j => v j / v i) / |v i|

/-- The leading coefficient with the logarithm written using absolute axial distance. -/
theorem axisLead_apply (i : Fin d) (v : Fin d → ℝ) :
    E.axisLead i v = E.b₀ i (fun j => v j / v i) +
      ((d - 1 : ℝ) / 2) * Real.log (E.norm v / |v i|) := by
  rw [axisLead, ← abs_of_nonneg (apply_nonneg E.norm v), ← abs_div, Real.log_abs,
    abs_of_nonneg (apply_nonneg E.norm v)]

/-- The subleading coefficient includes the inverse axial distance. -/
theorem axisSublead_apply (i : Fin d) (v : Fin d → ℝ) :
    E.axisSublead i v = E.b₁ i (fun j => v j / v i) / |v i| := rfl

/-- The coordinate cone is open. -/
theorem isOpen_axisCone (i : Fin d) : IsOpen (axisCone i) :=
  isOpen_lt continuous_norm (continuous_const.mul (continuous_apply i).abs)

/-- The axial coordinate does not vanish inside the cone. -/
theorem ne_zero_of_mem_axisCone {i : Fin d} {v : Fin d → ℝ} (hv : v ∈ axisCone i) : v i ≠ 0 := by
  intro h
  rw [mem_axisCone, h, abs_zero, mul_zero] at hv
  exact (norm_nonneg _).not_gt hv

/-- Coordinate cones are invariant under positive dilations. -/
theorem smul_mem_axisCone {i : Fin d} {v : Fin d → ℝ} {r : ℝ} (hr : 0 < r) :
    r • v ∈ axisCone i ↔ v ∈ axisCone i := by
  rw [mem_axisCone, mem_axisCone, norm_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
    Real.norm_of_nonneg hr.le, abs_of_pos hr, mul_left_comm, mul_lt_mul_iff_right₀ hr]

/-- Both coefficient homogeneities hold even at the origin. -/
theorem axis_smul (i : Fin d) {r : ℝ} (hr : 0 < r) (v : Fin d → ℝ) :
    E.axisLead i (r • v) = E.axisLead i v ∧
    E.axisSublead i (r • v) = r⁻¹ * E.axisSublead i v := by
  simp only [axisLead, axisSublead, Pi.smul_apply, smul_eq_mul, map_smul_eq_mul,
    Real.norm_of_nonneg hr.le, mul_div_mul_left _ _ hr.ne', abs_mul, abs_of_pos hr, true_and]
  ring

/-- The amplitudes are twice continuously differentiable on their coordinate cone. -/
theorem contDiffAt_axis {i : Fin d} {v : Fin d → ℝ} (hv : v ∈ axisCone i) (hp : 0 < E.norm v) :
    ContDiffAt ℝ 2 (E.axisLead i) v ∧ ContDiffAt ℝ 2 (E.axisSublead i) v := by
  have hvi : v i ≠ 0 := ne_zero_of_mem_axisCone hv
  have hv0 : v ≠ 0 := fun h => hvi (by rw [h]; rfl)
  have habs : 0 < |v i| := abs_pos.2 hvi
  have hw : ‖(fun j => v j / v i)‖ < 5 / 2 := by
    refine (pi_norm_lt_iff (by norm_num)).2 fun j => ?_
    change ‖v j / v i‖ < 5 / 2
    have h1 : ‖v j‖ ≤ ‖v‖ := norm_le_pi_norm v j
    have h2 := mem_axisCone.1 hv
    rw [Real.norm_eq_abs] at h1 ⊢
    rw [abs_div, div_lt_iff₀ habs]
    linarith
  have hN : ContDiffAt ℝ 2 E.norm v :=
    (E.norm_contDiffOn.contDiffAt (isOpen_ne.mem_nhds hv0)).of_le (by norm_num)
  have hW : ContDiffAt ℝ 2 (fun u : Fin d → ℝ => fun j => u j / u i) v := by
    rw [contDiffAt_pi]
    intro j
    exact (contDiffAt_apply ℝ (fun _ : Fin d => ℝ) j v).fun_div
      (contDiffAt_apply ℝ (fun _ : Fin d => ℝ) i v) hvi
  have hmem : {u : Fin d → ℝ | ‖u‖ < 5 / 2} ∈ 𝓝 (fun j => v j / v i) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hw
  have hB₀ : ContDiffAt ℝ 2 (fun u : Fin d → ℝ => E.b₀ i (fun j => u j / u i)) v :=
    ((E.b₀_contDiffOn i).contDiffAt hmem).comp v hW
  have hB₁ : ContDiffAt ℝ 2 (fun u : Fin d → ℝ => E.b₁ i (fun j => u j / u i)) v :=
    ((E.b₁_contDiffOn i).contDiffAt hmem).comp v hW
  have hL : ContDiffAt ℝ 2 (fun u : Fin d → ℝ => Real.log (E.norm u / u i)) v :=
    (hN.fun_div (contDiffAt_apply ℝ (fun _ : Fin d => ℝ) i v) hvi).log (div_ne_zero hp.ne' hvi)
  have hc : ContDiffAt ℝ 2 (fun u : Fin d → ℝ => u i) v :=
    contDiffAt_apply ℝ (fun _ : Fin d => ℝ) i v
  have hA : ContDiffAt ℝ 2 (fun u : Fin d → ℝ => |u i|) v := by
    rcases hvi.lt_or_gt with hneg | hpos
    · have hev : (fun u : Fin d → ℝ => |u i|) =ᶠ[𝓝 v] fun u => -u i :=
        Filter.eventually_of_mem ((isOpen_lt (continuous_apply i) continuous_const).mem_nhds hneg)
          fun u hu => abs_of_neg hu
      exact hc.neg.congr_of_eventuallyEq hev
    · have hev : (fun u : Fin d → ℝ => |u i|) =ᶠ[𝓝 v] fun u => u i :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_apply i)).mem_nhds hpos)
          fun u hu => abs_of_pos hu
      exact hc.congr_of_eventuallyEq hev
  exact ⟨hB₀.add (contDiffAt_const.mul hL), hB₁.fun_div hA habs.ne'⟩

private theorem abs_log_sub_axis_pos (i : Fin d) (x : Site d)
    (hn : E.scale ≤ (x i : ℝ)) (hx : siteVec x ∈ axisCone i) (hp : 0 < E.norm (siteVec x)) :
    |Real.log (K x) + E.norm (siteVec x) + ((d - 1 : ℝ) / 2) * Real.log (E.norm (siteVec x)) -
      E.axisLead i (siteVec x) - E.axisSublead i (siteVec x)| ≤ E.scale / (x i : ℝ) ^ 2 := by
  have hxi : (0 : ℝ) < x i := E.scale_pos.trans_le hn
  have hxi0 : (x i : ℝ) ≠ 0 := hxi.ne'
  let m : ℕ := (x i).toNat
  have hmz : (m : ℤ) = x i := Int.toNat_of_nonneg (by exact_mod_cast hxi.le)
  have hmR : (m : ℝ) = (x i : ℝ) := by exact_mod_cast hmz
  have hmscale : E.scale ≤ (m : ℝ) := by rw [hmR]; exact hn
  set y : Site d := x - m • step i with hy_def
  have hy_i : y i = 0 := by
    change x i - m • step i i = 0
    rw [step_self, nsmul_eq_mul, mul_one, hmz, sub_self]
  have hyj : ∀ j, j ≠ i → y j = x j := fun j hj => by
    change x j - m • step i j = x j
    rw [step_of_ne hj, smul_zero, sub_zero]
  have hsup : supNorm y ≤ 2 * m := by
    refine Finset.sup_le fun j _ => ?_
    by_cases hj : j = i
    · rw [hj, hy_i]; simp
    · rw [hyj j hj]
      have h1 : |(x j : ℝ)| ≤ ‖siteVec x‖ := by
        have := norm_le_pi_norm (siteVec x) j
        rwa [Real.norm_eq_abs] at this
      have h2 := mem_axisCone.1 hx
      rw [siteVec_apply, abs_of_pos hxi, ← hmR] at h2
      have h3 : |(x j : ℝ)| < ((2 * m : ℤ) : ℝ) := by push_cast; linarith
      have h4 : |x j| < 2 * (m : ℤ) := by exact_mod_cast h3
      rw [Int.abs_eq_natAbs] at h4
      omega
  have hexp := E.log_expansion i m hmscale y hy_i hsup
  have hsum : (m • step i + y) = x := by
    simp only [hy_def]; abel
  rw [hsum, hmR] at hexp
  have hfun : (fun j => (y j : ℝ) / (x i : ℝ)) =
      Function.update (fun j => (x j : ℝ) / (x i : ℝ)) i 0 := by
    funext j
    by_cases hj : j = i
    · rw [hj, Function.update_self, hy_i]; simp
    · rw [Function.update_of_ne hj, hyj j hj]
  rw [hfun, E.b₀_update, E.b₁_update] at hexp
  have hnorm : E.norm (siteVec x) ≠ 0 := hp.ne'
  have e : Real.log (K x) + E.norm (siteVec x) + ((d - 1 : ℝ) / 2) * Real.log (E.norm (siteVec x)) -
      E.axisLead i (siteVec x) - E.axisSublead i (siteVec x) =
      Real.log (K x) + E.norm (siteVec x) + ((d - 1 : ℝ) / 2) * Real.log (x i : ℝ) -
        E.b₀ i (fun j => (x j : ℝ) / (x i : ℝ)) -
        E.b₁ i (fun j => (x j : ℝ) / (x i : ℝ)) / (x i : ℝ) := by
    simp only [axisLead, axisSublead, siteVec_apply]
    rw [Real.log_div hnorm hxi0, abs_of_pos hxi]
    ring
  rw [e]
  exact hexp

/-- The normalized expansion on an arbitrary signed coordinate cone. -/
theorem abs_log_sub_axis (i : Fin d) (x : Site d)
    (hn : E.scale ≤ |(x i : ℝ)|) (hx : siteVec x ∈ axisCone i) (hp : 0 < E.norm (siteVec x)) :
    |Real.log (K x) + E.norm (siteVec x) + ((d - 1 : ℝ) / 2) * Real.log (E.norm (siteVec x)) -
      E.axisLead i (siteVec x) - E.axisSublead i (siteVec x)| ≤ E.scale / (x i : ℝ) ^ 2 := by
  rcases le_or_gt (0 : ℝ) (x i) with h | h
  · rw [abs_of_nonneg h] at hn
    exact E.abs_log_sub_axis_pos i x hn hx hp
  rw [abs_of_neg h] at hn
  have hneg : K (-x) = K x := by
    have he : Lattice.signedPerm (Equiv.refl _) (fun _ => -1) x = -x := by ext; simp
    exact he ▸ E.signedPerm (Equiv.refl _) (fun _ => -1) x
  have H := E.abs_log_sub_axis_pos i (-x) (by simpa using hn)
    (by simpa only [mem_axisCone, siteVec_neg, norm_neg, Pi.neg_apply, abs_neg] using hx)
    (by simpa only [siteVec_neg, map_neg_eq_map] using hp)
  simpa only [hneg, siteVec_neg, axisLead, axisSublead, map_neg_eq_map, Pi.neg_apply, neg_div,
    neg_neg, div_neg, Real.log_neg_eq_log, abs_neg, Int.cast_neg, neg_sq] using H

/-- At a dilate `N • x` of a site in the cone of axis `k`, the normalized expansion holds with
the amplitudes of `x` and error `scale / N ^ 2`. -/
private theorem axis_scaled_bound (k : Fin d) {x : Site d} {N : ℕ} (hN : E.scale ≤ N)
    (hN1 : 1 ≤ N) (hk : siteVec x ∈ axisCone k) (hp : 0 < E.norm (siteVec x)) :
    |Real.log (K (N • x)) + E.norm (siteVec (N • x)) +
        ((d - 1 : ℝ) / 2) * Real.log (E.norm (siteVec (N • x))) -
      E.axisLead k (siteVec x) - E.axisSublead k (siteVec x) / N| ≤ E.scale / (N : ℝ) ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN1)
  have hxk0 : (x k : ℝ) ≠ 0 := ne_zero_of_mem_axisCone hk
  have hxk : (1 : ℝ) ≤ |(x k : ℝ)| := by
    have h : (1 : ℤ) ≤ |x k| := Int.one_le_abs (fun h => hxk0 (by simp [h]))
    exact_mod_cast h
  have hsmul : siteVec (N • x) = (N : ℝ) • siteVec x := by
    ext l; simp [siteVec]
  have hcast : (((N • x) k : ℤ) : ℝ) = N * (x k : ℝ) := by simp
  have hn : E.scale ≤ |(((N • x) k : ℤ) : ℝ)| := by
    rw [hcast, abs_mul, Nat.abs_cast]
    exact hN.trans (le_mul_of_one_le_right hN0.le hxk)
  have hxN : siteVec (N • x) ∈ axisCone k := by
    rw [hsmul]; exact (smul_mem_axisCone hN0).2 hk
  have hpN : 0 < E.norm (siteVec (N • x)) := by
    rw [hsmul, map_smul_eq_mul, Real.norm_of_nonneg hN0.le]; exact mul_pos hN0 hp
  have H := E.abs_log_sub_axis k (N • x) hn hxN hpN
  have hbd : E.scale / (((N • x) k : ℤ) : ℝ) ^ 2 ≤ E.scale / (N : ℝ) ^ 2 := by
    rw [hcast]
    refine div_le_div_of_nonneg_left E.scale_pos.le (by positivity) ?_
    rw [mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg _) ((one_le_sq_iff_one_le_abs _).2 hxk)
  rw [hsmul, (E.axis_smul k hN0 (siteVec x)).1, (E.axis_smul k hN0 (siteVec x)).2,
    inv_mul_eq_div] at H
  rw [hsmul]
  exact H.trans hbd

private theorem axis_eq_site {i j : Fin d} {x : Site d} (hi : siteVec x ∈ axisCone i)
    (hj : siteVec x ∈ axisCone j) (hp : 0 < E.norm (siteVec x)) :
    E.axisLead i (siteVec x) = E.axisLead j (siteVec x) ∧
    E.axisSublead i (siteVec x) = E.axisSublead j (siteVec x) := by
  have hev : ∀ᶠ N : ℕ in atTop,
      |(E.axisLead i (siteVec x) - E.axisLead j (siteVec x)) +
        (E.axisSublead i (siteVec x) - E.axisSublead j (siteVec x)) / ((N * 1 : ℕ) : ℝ)| ≤
        (E.scale + E.scale) / ((N * 1 : ℕ) : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop ⌈E.scale⌉₊] with N hN
    have hsN : E.scale ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ N := E.one_le_scale.trans hsN
      exact_mod_cast this
    rw [mul_one]
    exact abs_coefficients_sub_le (E.axis_scaled_bound i hsN hN1 hi hp)
      (E.axis_scaled_bound j hsN hN1 hj hp)
  obtain ⟨h0, h1⟩ := eq_of_eventually_div_sq (n := 1) le_rfl hev
  exact ⟨sub_eq_zero.1 h0, sub_eq_zero.1 h1⟩

/-- On the intersection of two cones, the logarithmically normalized coefficients agree. -/
theorem axis_eq_of_mem_inter (hpos : ∀ v ≠ 0, 0 < E.norm v) {i j : Fin d} {v : Fin d → ℝ}
    (hi : v ∈ axisCone i) (hj : v ∈ axisCone j) :
    E.axisLead i v = E.axisLead j v ∧ E.axisSublead i v = E.axisSublead j v := by
  let U := axisCone i ∩ axisCone j
  have hop : IsOpen U := (isOpen_axisCone i).inter (isOpen_axisCone j)
  have hne {u : Fin d → ℝ} (hu : u ∈ U) : u ≠ 0 := fun he =>
    ne_zero_of_mem_axisCone hu.1 (by rw [he]; rfl)
  have hrat (n : ℕ) (hn : 1 ≤ n) (x : Site d) (hx : (fun l => (x l : ℝ) / n) ∈ U) :
      E.axisLead i (fun l => (x l : ℝ) / n) = E.axisLead j (fun l => (x l : ℝ) / n) ∧
      E.axisSublead i (fun l => (x l : ℝ) / n) = E.axisSublead j (fun l => (x l : ℝ) / n) := by
    have hr : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hn)
    have he : (fun l => (x l : ℝ) / n) = (n : ℝ)⁻¹ • siteVec x := by
      ext; simp [div_eq_mul_inv, mul_comm]
    rw [he] at hx ⊢
    have hx' : siteVec x ∈ U :=
      ⟨(smul_mem_axisCone hr).mp hx.1, (smul_mem_axisCone hr).mp hx.2⟩
    obtain ⟨h₀, h₁⟩ := E.axis_eq_site hx'.1 hx'.2 (hpos _ (hne hx'))
    rw [(E.axis_smul i hr _).1, (E.axis_smul j hr _).1, (E.axis_smul i hr _).2,
      (E.axis_smul j hr _).2, h₀, h₁]
    exact ⟨rfl, rfl⟩
  have hi' (u) (hu : u ∈ U) := E.contDiffAt_axis hu.1 (hpos u (hne hu))
  have hj' (u) (hu : u ∈ U) := E.contDiffAt_axis hu.2 (hpos u (hne hu))
  exact ⟨eq_of_continuousOn_of_rat hop (fun u hu => (hi' u hu).1.continuousAt.continuousWithinAt)
      (fun u hu => (hj' u hu).1.continuousAt.continuousWithinAt)
      (fun n hn x hx => (hrat n hn x hx).1) ⟨hi, hj⟩,
    eq_of_continuousOn_of_rat hop (fun u hu => (hi' u hu).2.continuousAt.continuousWithinAt)
      (fun u hu => (hj' u hu).2.continuousAt.continuousWithinAt)
      (fun n hn x hx => (hrat n hn x hx).2) ⟨hi, hj⟩⟩


private theorem jet_inv_coordinate {v : Fin d → ℝ} (hv : ‖v‖ = 1) (i : Fin d)
    (hi : |v i| = 1) : HasJetBound (fun u : Fin d → ℝ => (u i)⁻¹) v 3 := by
  have hc : HasJetBound (fun u : Fin d → ℝ => u i) v 1 :=
    HasJetBound.of_opNorm_le_one (ContinuousLinearMap.proj i)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        simpa using norm_le_pi_norm x i) hv.le
  rcases le_or_gt 0 (v i) with h | h
  · rw [abs_of_nonneg h] at hi
    exact hc.inv_of_eq_one hi
  · rw [abs_of_neg h] at hi
    have hn := (hc.neg.inv_of_eq_one hi).neg
    simpa only [inv_neg, neg_neg] using hn

/-- Bounds on both normalized coefficients in a chart centered at a dominant coordinate. -/
theorem jet_axis (hd : (d : ℝ) ≤ E.scale) {v : Fin d → ℝ} (hv : ‖v‖ = 1) (i : Fin d)
    (hi : |v i| = 1) (hp : 0 < E.norm v) (hl : (E.norm v)⁻¹ ≤ E.scale) :
    HasJetBound (E.axisLead i) v (4000 * E.scale ^ 5) ∧
    HasJetBound (E.axisSublead i) v (4000 * E.scale ^ 5) := by
  have hE := E.one_le_scale
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (hv.symm ▸ one_ne_zero)
  have hvi : v i ≠ 0 := abs_ne_zero.mp (hi.symm ▸ one_ne_zero)
  have hN : HasJetBound E.norm v E.scale :=
    ⟨(E.norm_contDiffOn.contDiffAt (isOpen_ne.mem_nhds hv0)).of_le (by norm_num),
      fun k hk => E.norm_iteratedFDeriv_le v (by rw [hv]; norm_num) (by rw [hv]; norm_num)
        k (hk.trans (by decide))⟩
  have hcoord : HasJetBound (fun u : Fin d → ℝ => u i) v 1 :=
    HasJetBound.of_opNorm_le_one (ContinuousLinearMap.proj i)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        simpa using norm_le_pi_norm x i) hv.le
  have ha := hcoord.abs hvi
  let q := fun w : Fin d → ℝ => fun j => w j / w i
  have hid : HasJetBound (fun w : Fin d → ℝ => w) v 1 :=
    HasJetBound.of_opNorm_le_one (ContinuousLinearMap.id ℝ _)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp) hv.le
  have hq : HasJetBound q v 12 := by
    have h := (jet_inv_coordinate hv i hi).smul hid
    have he : q = fun w : Fin d → ℝ => (w i)⁻¹ • w := by
      ext; simp [q, div_eq_mul_inv, mul_comm]
    rw [he]
    exact h.mono (by norm_num)
  have hqv : ‖q v‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    simp only [q, Real.norm_eq_abs, abs_div, hi, div_one]
    exact (norm_le_pi_norm v j).trans_eq hv
  have hc : (q v) ∈ {u : Fin d → ℝ | ‖u‖ < 5 / 2} := hqv.trans_lt (by norm_num)
  have hQ := (isOpen_lt continuous_norm continuous_const).mem_nhds hc
  have hb₀ : HasJetBound (E.b₀ i) (q v) E.scale :=
    ⟨(E.b₀_contDiffOn i).contDiffAt hQ, E.b₀_iteratedFDeriv_le i _ (hqv.trans (by norm_num))⟩
  have hb₁ : HasJetBound (E.b₁ i) (q v) E.scale :=
    ⟨(E.b₁_contDiffOn i).contDiffAt hQ, E.b₁_iteratedFDeriv_le i _ (hqv.trans (by norm_num))⟩
  have h₀ := hb₀.comp hq (by norm_num)
  have h₁ := hb₁.comp hq (by norm_num)
  have hlog := (hN.log hE hp hl).add
    (ha.log le_rfl (by simpa only [hi] using one_pos) (by simp [hi])).neg
  have hcst : HasJetBound (fun _ : Fin d → ℝ => (d - 1 : ℝ) / 2) v E.scale := by
    refine (HasJetBound.const _ _).mono ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) d]
  have hS : E.scale ≤ E.scale ^ 5 := le_self_pow₀ hE (by decide)
  constructor
  · refine ((h₀.add (hcst.smul hlog)).mono ?_).congr ?_
    · have hB : E.scale * E.scale ^ 4 = E.scale ^ 5 := by ring
      linarith only [hB, hS, E.scale_pos]
    · have hp' := hN.smooth.continuousAt.eventually (lt_mem_nhds hp)
      have hi' := hcoord.smooth.continuousAt.eventually (isOpen_ne.mem_nhds hvi)
      filter_upwards [hp', hi'] with w hw hwi
      change 0 < E.norm w at hw
      change w i ≠ 0 at hwi
      simp only [axisLead, Real.log_div hw.ne' hwi, Real.log_abs, sub_eq_add_neg,
        Function.comp_apply, smul_eq_mul, q]
  · refine (((ha.inv_of_eq_one hi).smul h₁).mono ?_).congr ?_
    · linarith only [hS, E.scale_pos]
    · exact Filter.Eventually.of_forall fun w => by
        simp only [axisSublead, Function.comp_apply, smul_eq_mul, q, div_eq_mul_inv, mul_comm]


private theorem exists_dominant [NeZero d] (v : Fin d → ℝ) : ∃ i, |v i| = ‖v‖ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|) Finset.univ_nonempty
  exact ⟨i, le_antisymm (norm_le_pi_norm v i)
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => hi j (Finset.mem_univ j))⟩

private theorem dominant_mem_axisCone {v : Fin d → ℝ} (hv : v ≠ 0) {i : Fin d}
    (hi : |v i| = ‖v‖) : v ∈ axisCone i := by
  rw [mem_axisCone, hi, two_mul]
  exact lt_add_of_pos_right _ (norm_pos_iff.mpr hv)

/-- The two coefficients in homogeneous coordinates. The normalization is independent of
which dominant coordinate represents a nonzero vector. -/
theorem exists_homogeneous_amplitudes [NeZero d] (hd : (d : ℝ) ≤ E.scale)
    (hpos : ∀ v ≠ 0, 0 < E.norm v) (hl : ∀ v, ‖v‖ = 1 → (E.norm v)⁻¹ ≤ E.scale) :
    ∃ a₀ a₁ : (Fin d → ℝ) → ℝ,
      (∀ r : ℝ, 0 < r → ∀ v, a₀ (r • v) = a₀ v ∧ a₁ (r • v) = r⁻¹ * a₁ v) ∧
      ContDiffOn ℝ 2 a₀ {v | v ≠ 0} ∧ ContDiffOn ℝ 2 a₁ {v | v ≠ 0} ∧
      (∀ v, ‖v‖ = 1 → ∀ k ≤ 2, ‖iteratedFDeriv ℝ k a₀ v‖ ≤ 4000 * E.scale ^ 5 ∧
        ‖iteratedFDeriv ℝ k a₁ v‖ ≤ 4000 * E.scale ^ 5) ∧
      ∀ x : Site d, E.scale ≤ (supNorm x : ℝ) →
        |Real.log (K x) + E.norm (siteVec x) + ((d - 1 : ℝ) / 2) * Real.log (E.norm (siteVec x)) -
          a₀ (siteVec x) - a₁ (siteVec x)| ≤ E.scale / (supNorm x : ℝ) ^ 2 := by
  choose i hi using exists_dominant (d := d)
  let a₀ (v : Fin d → ℝ) := E.axisLead (i v) v
  let a₁ (v : Fin d → ℝ) := E.axisSublead (i v) v
  have he (v : Fin d → ℝ) (hv : v ≠ 0) :
      (a₀ =ᶠ[𝓝 v] E.axisLead (i v)) ∧ (a₁ =ᶠ[𝓝 v] E.axisSublead (i v)) := by
    have hu := (isOpen_axisCone (i v)).mem_nhds (dominant_mem_axisCone hv (hi v))
    have h : ∀ᶠ w in 𝓝 v, a₀ w = E.axisLead (i v) w ∧ a₁ w = E.axisSublead (i v) w := by
      filter_upwards [hu, isOpen_ne.mem_nhds hv] with w hw hw0
      exact E.axis_eq_of_mem_inter hpos (dominant_mem_axisCone hw0 (hi w)) hw
    exact ⟨h.mono fun _ h => h.1, h.mono fun _ h => h.2⟩
  have hc (v : Fin d → ℝ) (hv : v ≠ 0) : ContDiffAt ℝ 2 a₀ v ∧ ContDiffAt ℝ 2 a₁ v := by
    obtain ⟨h₀, h₁⟩ := E.contDiffAt_axis (dominant_mem_axisCone hv (hi v)) (hpos v hv)
    exact ⟨h₀.congr_of_eventuallyEq (he v hv).1, h₁.congr_of_eventuallyEq (he v hv).2⟩
  refine ⟨a₀, a₁, ?_, fun v hv => (hc v hv).1.contDiffWithinAt,
    fun v hv => (hc v hv).2.contDiffWithinAt, ?_, ?_⟩
  · intro r hr v
    by_cases hv : v = 0
    · subst v
      simp [a₀, a₁, axisSublead]
    have hrv := smul_ne_zero hr.ne' hv
    obtain ⟨h₀, h₁⟩ := E.axis_eq_of_mem_inter hpos (dominant_mem_axisCone hrv (hi _))
      ((smul_mem_axisCone hr).mpr (dominant_mem_axisCone hv (hi v)))
    exact ⟨h₀.trans (E.axis_smul _ hr v).1, h₁.trans (E.axis_smul _ hr v).2⟩
  · intro v hv k hk
    have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (hv.symm ▸ one_ne_zero)
    obtain ⟨h₀, h₁⟩ := E.jet_axis hd hv (i v) ((hi v).trans hv) (hpos _ hv0) (hl v hv)
    exact ⟨(h₀.congr (he v hv0).1).bound k hk, (h₁.congr (he v hv0).2).bound k hk⟩
  · intro x hx
    have hv : siteVec x ≠ 0 := norm_pos_iff.mp ((norm_siteVec x).symm ▸ E.scale_pos.trans_le hx)
    have heq : |(x (i (siteVec x)) : ℝ)| = supNorm x := (hi _).trans (norm_siteVec x)
    have h := E.abs_log_sub_axis (i (siteVec x)) x (hx.trans_eq heq.symm)
      (dominant_mem_axisCone hv (hi _)) (hpos _ hv)
    rwa [← sq_abs (x (i (siteVec x)) : ℝ), heq] at h

end Percolation.Lattice.KernelExpansion
