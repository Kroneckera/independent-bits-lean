/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.GroupTheory.Perm.Fin
public import Percolation.Lattice.Subcritical.CorrelationLength
public import Percolation.Lattice.Subcritical.DecayNorm
public import Percolation.Lattice.Subcritical.Renewal.Mass
public import Percolation.Lattice.Subcritical.Renewal.TiltedDirect
public import Percolation.Tools.Renewal.Transform

/-!
# The renewal equations on a coordinate axis

Outline: `GUIDE.md` §12.14.

Take the tilt `t = λ e₀` on `ℤ^(m+1)`, where `λ` is the inverse correlation length. The height of a
site `(n, y)` with `n ∈ ℤ` and `y ∈ ℤ^m` is its first coordinate `n`, so all heights are integers.
The kernels of `Percolation.Lattice.Subcritical.Renewal.Height` vanish for `n ≤ 0`. This file
restricts them to `ℕ × ℤ^m`, the form in which the abstract renewal theorem is stated.

* `Lattice.axisProfile p`: the function `e^{λ n} τ(0, (n, y))` for `n ≥ 1`, and `0` for `n = 0`.
* `Height.direct_map`, `Height.segment_map`: a symmetry of the lattice that preserves the height
  preserves the kernels. On the axis these are the signed permutations of the transverse
  coordinates (`Lattice.cons_signedPerm`).
* `Lattice.addRingConvolution_cons`: the convolution of kernels that vanish at negative heights.
* `Lattice.summable_momentWeight_cons`: exponential decay gives the moments.
* `Lattice.not_bddAbove_pow_mul_axisProfile`: the profile does not decay exponentially along the
  axis. So the step kernel has mass one (`Lattice.tsum_renewalStep_axis`).
* `Lattice.exists_axis_renewal`: **the renewal equations on the axis**. The moments come from the
  exponential decay of the kernel of the clusters without a cut, `Lattice.tilted_direct_le`.
-/

@[expose] public section

open DiscreteConvolution Filter MeasureTheory Percolation.Renewal
open scoped ENNReal Topology

namespace Percolation.Lattice

variable {d m : ℕ} {p : unitInterval}

/-! ### Symmetries that preserve the height -/

section Symmetry

variable {φ : Site d ≃+ Site d} {ψ : Bond d ≃ Bond d}
  (h : ∀ e v, φ v ∈ (network d).members (ψ e) ↔ v ∈ (network d).members e)

include h

/-- A symmetry of the lattice that fixes `0` preserves the total weights of clusters. -/
theorem clusterMass_map {P Q : Finset (Bond d) → Prop}
    (hPQ : ∀ A, Q (A.map ψ.toEmbedding) ↔ P A) : clusterMass p Q = clusterMass p P := by
  have h' : ∀ e v, φ.toEquiv v ∈ (network d).members (ψ e) ↔ v ∈ (network d).members e := h
  have h0 : φ.toEquiv 0 = 0 := map_zero φ
  refine ((Equiv.subtypeEquiv (Equiv.finsetCongr ψ) fun A => ?_).tsum_eq
    fun A => clusterWeight p 0 A.val).symm.trans (tsum_congr fun A => ?_)
  · have hc := isCluster_map h' (x := 0) (A := A)
    rw [h0] at hc
    exact and_congr hc.symm (hPQ A).symm
  · have hw := clusterWeight_map h' p 0 A.val
    rwa [h0] at hw

/-- The sites of the image of a cluster of `0`. -/
private theorem map_mem_clusterSites_iff (A : Finset (Bond d)) (x : Site d) :
    φ x ∈ clusterSites 0 (A.map ψ.toEmbedding) ↔ x ∈ clusterSites 0 A := by
  have h' := clusterSites_map (φ := φ.toEquiv) h 0 A
  rw [show φ.toEquiv 0 = 0 from map_zero φ] at h'
  rw [h']
  exact Finset.mem_map' φ.toEquiv.toEmbedding

omit h

variable {r : Height d} (hr : ∀ v, r (φ v) = r v) {S T : Finset (Site d)}
  (hT : ∀ x, φ x ∈ T ↔ x ∈ S) {v : Site d}

include hr hT

/-- Rooted sets of sites are carried to rooted sets. -/
private theorem rooted_map_iff : r.Rooted T ↔ r.Rooted S := by
  rw [Height.Rooted, φ.surjective.forall]
  simp only [hT, hr, ne_eq, EmbeddingLike.map_eq_zero_iff, Height.Rooted]

/-- Clean sites are carried to clean sites. -/
private theorem noCut_map_iff : r.NoCut T (φ v) ↔ r.NoCut S v := by
  have hclean : ∀ z, r.IsClean T (φ z) ↔ r.IsClean S z := fun z => by
    rw [Height.IsClean, φ.surjective.forall]
    simp only [hT, hr, φ.injective.eq_iff, Height.IsClean]
  rw [Height.NoCut, φ.surjective.forall]
  simp only [hclean, hr, Height.NoCut]

/-- The highest site is carried to the highest site. -/
private theorem topped_map_iff : r.Topped T (φ v) ↔ r.Topped S v := by
  rw [Height.Topped, φ.surjective.forall]
  simp only [hT, hr, ne_eq, φ.injective.eq_iff, Height.Topped]

omit hT
include h

/-- The kernel of the clusters without a cut is invariant. -/
theorem Height.direct_map (c : Bool) : r.direct p c (φ v) = r.direct p c v :=
  clusterMass_map h fun A => by
    have hT := map_mem_clusterSites_iff h A
    simp only [hT, hr, rooted_map_iff hr hT, noCut_map_iff hr hT]

/-- The kernel of the segments is invariant. -/
theorem Height.segment_map (c : Bool) : r.segment p c (φ v) = r.segment p c v :=
  clusterMass_map h fun A => by
    have hT := map_mem_clusterSites_iff h A
    simp only [hT, hr, rooted_map_iff hr hT, noCut_map_iff hr hT, topped_map_iff hr hT]

end Symmetry

/-- A signed permutation of the transverse coordinates is a signed permutation of all
coordinates. -/
theorem cons_signedPerm (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤˣ) (n : ℤ) (y : Site m) :
    (Fin.cons n (signedPerm σ ε y) : Site (m + 1)) =
      signedPerm (Equiv.Perm.decomposeFin.symm (0, σ)) (Fin.cons 1 ε) (Fin.cons n y) := by
  have h0 : (Equiv.Perm.decomposeFin.symm (0, σ)).symm 0 = 0 := by
    rw [Equiv.symm_apply_eq, Equiv.Perm.decomposeFin_symm_apply_zero]
  have hs : ∀ i : Fin m, (Equiv.Perm.decomposeFin.symm (0, σ)).symm i.succ = (σ.symm i).succ :=
    fun i => by
      rw [Equiv.symm_apply_eq, Equiv.Perm.decomposeFin_symm_apply_succ]
      simp
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [h0]
  · simp [hs]

/-! ### Kernels on `ℕ × ℤ^m` -/

/-- The site with the height `n` and the transverse displacement `y`. -/
theorem cons_injective : Function.Injective fun v : ℕ × (Fin m → ℤ) =>
    (Fin.cons (v.1 : ℤ) v.2 : Site (m + 1)) := fun a b h => by
  obtain ⟨h1, h2⟩ := Fin.cons_injective2 h
  exact Prod.ext (Nat.cast_injective h1) h2

/-- The sum over `ℤ^(m+1)` of a function that vanishes at negative heights is the sum of its
restriction to `ℕ × ℤ^m`. -/
theorem tsum_cons_eq {g : Site (m + 1) → ℝ} (hg : ∀ v, v 0 < 0 → g v = 0) :
    ∑' v : ℕ × (Fin m → ℤ), g (Fin.cons (v.1 : ℤ) v.2) = ∑' v, g v := by
  refine cons_injective.tsum_eq fun a ha => ?_
  have h0 : 0 ≤ a 0 := by
    by_contra hlt
    exact ha (hg a (not_le.1 hlt))
  exact ⟨((a 0).toNat, Fin.tail a), by simp [Int.toNat_of_nonneg h0]⟩

/-- The convolution of two kernels that vanish at negative heights is the convolution of their
restrictions to `ℕ × ℤ^m`. -/
theorem addRingConvolution_cons {f g : Site (m + 1) → ℝ} (hf : ∀ v, v 0 < 0 → f v = 0)
    (hg : ∀ v, v 0 < 0 → g v = 0) (v : ℕ × (Fin m → ℤ)) :
    (f ⋆ᵣ₊ g) (Fin.cons (v.1 : ℤ) v.2) =
      ((fun v : ℕ × (Fin m → ℤ) => f (Fin.cons (v.1 : ℤ) v.2)) ⋆ᵣ₊
        fun v : ℕ × (Fin m → ℤ) => g (Fin.cons (v.1 : ℤ) v.2)) v := by
  obtain ⟨n, y⟩ := v
  rw [addRingConvolution_eq_tsum_sub, addRingConvolution_nat_prod,
    ← tsum_cons_eq fun a ha => by rw [hf a ha, zero_mul]]
  refine tsum_congr fun ⟨k, z⟩ => ?_
  have hsub : (Fin.cons (n : ℤ) y : Site (m + 1)) - Fin.cons (k : ℤ) z =
      Fin.cons ((n : ℤ) - k) (y - z) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  simp only [hsub]
  split_ifs with hk
  · rw [Nat.cast_sub hk]
  · rw [hg _ (by simpa using hk), mul_zero]

/-- **Moments from exponential decay.** If a kernel is at most `C exp (-‖v‖ / M)` in the sup norm,
it is summable against the moment weight with the rate `exp (1 / (4 M))`. -/
theorem summable_momentWeight_cons {g : Site (m + 1) → ℝ} {C M : ℝ} (hM : 0 < M)
    (hg : ∀ v, ‖g v‖ ≤ C * Real.exp (-(supNorm v / M))) :
    Summable fun v : ℕ × (Fin m → ℤ) => momentWeight (Real.exp (1 / (4 * M))) v *
      ‖g (Fin.cons (v.1 : ℤ) v.2)‖ := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hg 0)) (Real.exp_pos _)
  set K : ℝ := (m + 1) ^ 2 * (24 * (4 * M) ^ 4 * Real.exp (1 / (4 * M))) with hK
  have hsum : Summable fun v : Site (m + 1) => Real.exp (-(1 / (2 * M) * supNorm v)) :=
    (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (tsum_exp_neg_mul_supNorm_le (m + 1) (by positivity)))).congr
        fun v => ENNReal.toReal_ofReal (Real.exp_nonneg _)
  refine ((hsum.comp_injective cons_injective).mul_left (K * C)).of_nonneg_of_le
    (fun v => mul_nonneg (momentWeight_nonneg (Real.exp_nonneg _) v) (norm_nonneg _)) ?_
  rintro ⟨n, y⟩
  set v : Site (m + 1) := Fin.cons (n : ℤ) y with hv
  set s : ℝ := (supNorm v : ℝ) with hs
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hcoord : ∀ i, |(v i : ℝ)| ≤ s := fun i => by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact Nat.cast_le.2 (natAbs_le_supNorm v i)
  have hn : (n : ℝ) ≤ s := by simpa [hv] using hcoord 0
  have hy : ∑ i, (y i : ℝ) ^ 2 ≤ m * s ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ (s ^ 2) fun i _ => ?_).trans_eq (by simp)
    exact sq_le_sq' (abs_le.1 (by simpa [hv] using hcoord i.succ)).1
      (abs_le.1 (by simpa [hv] using hcoord i.succ)).2
  have h1 : Real.exp (1 / (4 * M)) ^ n ≤ Real.exp (s / (4 * M)) := by
    rw [← Real.exp_natCast_mul, mul_one_div]
    gcongr
  have h2 : (1 + ∑ i, (y i : ℝ) ^ 2) ^ 2 ≤ K * Real.exp (s / (4 * M)) := by
    have h3 : (1 + s) ^ 4 ≤ 24 * (4 * M) ^ 4 * Real.exp (1 / (4 * M)) * Real.exp (s / (4 * M)) := by
      have h := Real.pow_div_factorial_le_exp (x := (1 + s) / (4 * M)) (by positivity) 4
      rw [div_pow, div_div, div_le_iff₀ (by positivity), add_div, Real.exp_add] at h
      refine h.trans_eq ?_
      norm_num [Nat.factorial]
      ring
    have h4 : 1 + ∑ i, (y i : ℝ) ^ 2 ≤ (m + 1) * (1 + s) ^ 2 := by
      nlinarith [m.cast_nonneg (α := ℝ), mul_nonneg (m.cast_nonneg (α := ℝ)) hs0]
    calc (1 + ∑ i, (y i : ℝ) ^ 2) ^ 2 ≤ ((m + 1) * (1 + s) ^ 2) ^ 2 := by gcongr
      _ = (m + 1) ^ 2 * (1 + s) ^ 4 := by ring
      _ ≤ (m + 1) ^ 2 * (24 * (4 * M) ^ 4 * Real.exp (1 / (4 * M)) * Real.exp (s / (4 * M))) := by
          gcongr
      _ = K * Real.exp (s / (4 * M)) := by rw [hK]; ring
  calc momentWeight (Real.exp (1 / (4 * M))) (n, y) * ‖g v‖
      ≤ Real.exp (s / (4 * M)) * (K * Real.exp (s / (4 * M))) * (C * Real.exp (-(s / M))) := by
        rw [momentWeight]
        gcongr
        exact hg v
    _ = K * C * (Real.exp (s / (4 * M)) * Real.exp (s / (4 * M)) * Real.exp (-(s / M))) := by ring
    _ = K * C * Real.exp (-(1 / (2 * M) * s)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2
        field_simp
        ring

/-! ### The tilt along the axis -/

/-- The tilt `λ e₀`. -/
noncomputable def axisTilt (m : ℕ) (p : unitInterval) : Fin (m + 1) → ℝ :=
  Pi.single 0 (invCorrLength (m + 1) p)

/-- The linear form of the tilt `λ e₀`. -/
theorem sum_axisTilt (p : unitInterval) (v : Site (m + 1)) :
    ∑ i, axisTilt m p i * v i = invCorrLength (m + 1) p * v 0 := by
  simp [axisTilt, Pi.single_apply]

/-- The height of the tilt `λ e₀` is the first coordinate. -/
theorem tiltHeight_axisTilt (hl : 0 < invCorrLength (m + 1) p) (v : Site (m + 1)) :
    tiltHeight (axisTilt m p) v = v 0 := by
  rw [tiltHeight_apply, sum_axisTilt, axisTilt, Pi.norm_single, Real.norm_of_nonneg hl.le,
    mul_div_cancel_left₀ _ hl.ne']

/-- The tilt `λ e₀` supports the decay rate at the site `e₀`. -/
theorem isSupportingTilt_axisTilt (m : ℕ) (p : unitInterval) :
    IsSupportingTilt p (step 0) (axisTilt m p) where
  le_decayRate y := by
    have h : (y 0 : ℝ) ≤ supNorm y := (le_abs_self _).trans <| by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact Nat.cast_le.2 (natAbs_le_supNorm y 0)
    rw [sum_axisTilt]
    exact (mul_le_mul_of_nonneg_left h (invCorrLength_nonneg _ p)).trans
      (invCorrLength_mul_supNorm_le p y)
  eq_decayRate := by simp [sum_axisTilt, decayRate_step]

/-- The two-point function near the first axis without its exponential decay: the function
`e^{λ n} τ(0, (n, y))` of the height `n ≥ 1` and the transverse displacement `y`. At the height `0`
the value is `0`. -/
noncomputable def axisProfile (p : unitInterval) (v : ℕ × (Fin m → ℤ)) : ℝ :=
  if v.1 = 0 then 0 else
    Real.exp (invCorrLength (m + 1) p * v.1) * twoPoint p 0 (Fin.cons (v.1 : ℤ) v.2)

/-- The values of the profile at positive heights. -/
theorem axisProfile_of_pos {n : ℕ} (hn : 0 < n) (y : Fin m → ℤ) :
    axisProfile p (n, y) =
      Real.exp (invCorrLength (m + 1) p * n) * twoPoint p 0 (Fin.cons (n : ℤ) y) :=
  ite_eq_right hn.ne'

/-- The profile does not decay exponentially along the axis: this is the definition of the inverse
correlation length as a rate. -/
theorem not_bddAbove_pow_mul_axisProfile (hp : 0 < p) {x : ℝ} (hx : 1 < x) :
    ¬BddAbove (Set.range fun v : ℕ × (Fin m → ℤ) => x ^ v.1 * axisProfile p v) := by
  rintro ⟨C, hC⟩
  set l := invCorrLength (m + 1) p
  have hC' : ∀ n : ℕ, 0 < n →
      Real.log x + l - Real.log C / n ≤ -Real.log (twoPoint p 0 (n • step (0 : Fin (m + 1)))) / n :=
    fun n hn => by
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hτ := twoPoint_pos hp 0 (n • step (0 : Fin (m + 1)))
      have hsite : (Fin.cons (n : ℤ) (0 : Fin m → ℤ) : Site (m + 1)) = n • step 0 := by
        ext j
        refine Fin.cases ?_ (fun j => ?_) j <;> simp [step_apply]
      have h := hC ⟨(n, 0), rfl⟩
      simp only [axisProfile_of_pos hn, hsite] at h
      have h' := Real.log_le_log (by positivity) h
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hτ.ne',
        Real.log_pow, Real.log_exp] at h'
      rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
      linarith
  have h1 : Tendsto (fun n : ℕ => Real.log x + l - Real.log C / n) atTop
      (𝓝 (Real.log x + l - 0)) := tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
  have h2 := tendsto_decayRate p (step (0 : Fin (m + 1)))
  rw [decayRate_step] at h2
  have := le_of_tendsto_of_tendsto h1 h2 ((eventually_gt_atTop 0).mono hC')
  linarith [Real.log_pos hx]

/-! ### The kernels on the axis -/

section Axis

variable (hl : 0 < invCorrLength (m + 1) p)

include hl

/-- At a height `n ≤ 0` there are no clusters without a cut. -/
theorem direct_axis_eq_zero (c : Bool) {v : Site (m + 1)} (hv : v 0 ≤ 0) :
    (tiltHeight (axisTilt m p)).direct p c v = 0 := by
  have h := Height.reach_eq_zero (tiltHeight (axisTilt m p)) p c (v := v)
    (by rw [tiltHeight_axisTilt hl]; exact_mod_cast hv)
  exact nonpos_iff_eq_zero.1 ((Height.direct_le_reach _ p c v).trans_eq h)

/-- At a height `n ≤ 0` there are no segments. -/
theorem renewalStep_axis_eq_zero (c : Bool) {v : Site (m + 1)} (hv : v 0 ≤ 0) :
    renewalStep p (axisTilt m p) c v = 0 := by
  have h := nonpos_iff_eq_zero.1 ((Height.segment_le_direct _ p c v).trans_eq
    (direct_axis_eq_zero hl c hv))
  simp [renewalStep, tilted, h]

/-- At a height `n ≤ 0` there are no clusters in the kernel `reach`. -/
theorem tilted_reach_axis_eq_zero (c : Bool) {v : Site (m + 1)} (hv : v 0 ≤ 0) :
    tilted (axisTilt m p) ((tiltHeight (axisTilt m p)).reach p c) v = 0 := by
  have h := Height.reach_eq_zero (tiltHeight (axisTilt m p)) p c (v := v)
    (by rw [tiltHeight_axisTilt hl]; exact_mod_cast hv)
  simp [tilted, h]

/-- Signed permutations of the transverse coordinates preserve the kernel of the clusters without a
cut. -/
theorem tilted_direct_axis_signedPerm (c : Bool) (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤˣ) (n : ℤ)
    (y : Site m) :
    tilted (axisTilt m p) ((tiltHeight (axisTilt m p)).direct p c)
        (Fin.cons n (signedPerm σ ε y)) =
      tilted (axisTilt m p) ((tiltHeight (axisTilt m p)).direct p c) (Fin.cons n y) := by
  have h0 : ∀ v : Site (m + 1), signedPerm (Equiv.Perm.decomposeFin.symm (0, σ))
      (Fin.cons 1 ε) v 0 = v 0 := fun v => by
    rw [← Fin.cons_self_tail v, ← cons_signedPerm, Fin.cons_zero, Fin.cons_zero]
  rw [cons_signedPerm, tilted, tilted, sum_axisTilt, sum_axisTilt, h0,
    Height.direct_map (signedPerm_mem_members _ _) fun v => by
      simp only [tiltHeight_axisTilt hl, h0]]

/-- Signed permutations of the transverse coordinates preserve the step kernels. -/
theorem renewalStep_axis_signedPerm (c : Bool) (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤˣ) (n : ℤ)
    (y : Site m) : renewalStep p (axisTilt m p) c (Fin.cons n (signedPerm σ ε y)) =
      renewalStep p (axisTilt m p) c (Fin.cons n y) := by
  have h0 : ∀ v : Site (m + 1), signedPerm (Equiv.Perm.decomposeFin.symm (0, σ))
      (Fin.cons 1 ε) v 0 = v 0 := fun v => by
    rw [← Fin.cons_self_tail v, ← cons_signedPerm, Fin.cons_zero, Fin.cons_zero]
  rw [cons_signedPerm, renewalStep, renewalStep, tilted, tilted, sum_axisTilt, sum_axisTilt, h0,
    Height.segment_map (signedPerm_mem_members _ _) fun v => by
      simp only [tiltHeight_axisTilt hl, h0]]

/-- The renewal equations of the kernels on `ℕ × ℤ^m`. -/
theorem tilted_reach_axis_eq (hp1 : p < 1) (c : Bool) (v : ℕ × (Fin m → ℤ)) :
    tilted (axisTilt m p) ((tiltHeight (axisTilt m p)).reach p c) (Fin.cons (v.1 : ℤ) v.2) =
      tilted (axisTilt m p) ((tiltHeight (axisTilt m p)).direct p c) (Fin.cons (v.1 : ℤ) v.2) +
        ((fun v : ℕ × (Fin m → ℤ) => renewalStep p (axisTilt m p) c (Fin.cons (v.1 : ℤ) v.2)) ⋆ᵣ₊
          fun v : ℕ × (Fin m → ℤ) => tilted (axisTilt m p)
            ((tiltHeight (axisTilt m p)).reach p true) (Fin.cons (v.1 : ℤ) v.2)) v := by
  rw [tilted_reach_eq hp1, addRingConvolution_cons
    (fun v hv => renewalStep_axis_eq_zero hl c hv.le)
    fun v hv => tilted_reach_axis_eq_zero hl true hv.le]

/-- The signed step `e₀` has height one. -/
theorem hasAxis_axisTilt : (tiltHeight (axisTilt m p)).HasAxis 0 1 := by
  simp [Height.HasAxis, tiltHeight_axisTilt hl]

/-- The step kernels charge the site `(1, 0)`, by a single bond. -/
theorem renewalStep_axis_pos (hp1 : p < 1) (c : Bool) :
    0 < renewalStep p (axisTilt m p) c (Fin.cons ((1 : ℕ) : ℤ) (0 : Site m)) := by
  have hv : (Fin.cons ((1 : ℕ) : ℤ) (0 : Site m) : Site (m + 1)) = ((1 : ℤˣ) : ℤ) • step 0 := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [step_apply]
  rw [hv]
  exact (mul_pos (show (0 : ℝ) < p from pos_of_invCorrLength_pos hl)
    (pow_pos (sub_pos.2 (show (p : ℝ) < 1 from hp1)) _)).trans_le
      (le_renewalStep_step hp1 (hasAxis_axisTilt hl) c)

/-- The step kernels charge the sites `(2, eᵢ)`, by the path `e₀, eᵢ, e₀`. -/
theorem renewalStep_axis_detour_pos (hp1 : p < 1) (c : Bool) (i : Fin m) :
    0 < renewalStep p (axisTilt m p) c (Fin.cons ((2 : ℕ) : ℤ) (Pi.single i 1 : Site m)) := by
  have h0 : tiltHeight (axisTilt m p) (((1 : ℤˣ) : ℤ) • step i.succ) = 0 := by
    simp [tiltHeight_axisTilt hl, step_apply, (Fin.succ_ne_zero i).symm]
  have hv : (Fin.cons ((2 : ℕ) : ℤ) (Pi.single i 1 : Site m) : Site (m + 1)) =
      (2 * ((1 : ℤˣ) : ℤ)) • step 0 + ((1 : ℤˣ) : ℤ) • step i.succ := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [step_apply, (Fin.succ_ne_zero i).symm]
    · simp [step_apply, Pi.single_apply]
  rw [hv]
  exact (mul_pos (pow_pos (show (0 : ℝ) < p from pos_of_invCorrLength_pos hl) _)
    (pow_pos (sub_pos.2 (show (p : ℝ) < 1 from hp1)) _)).trans_le
      (le_renewalStep_detour hp1 (hasAxis_axisTilt hl) h0.ge (h0.trans_lt one_pos) c)

/-- The kernels of the clusters without a cut have exponential moments on the axis. -/
theorem summable_momentWeight_direct (c : Bool) :
    Summable fun v : ℕ × (Fin m → ℤ) =>
      momentWeight (Real.exp (1 / (4 * cutLength (m + 1) p))) v *
        ‖tilted (axisTilt m p) ((tiltHeight (axisTilt m p)).direct p c)
          (Fin.cons (v.1 : ℤ) v.2)‖ :=
  summable_momentWeight_cons (cutLength_pos (m + 1) p) fun v =>
    (Real.norm_of_nonneg (tilted_nonneg _ _ v)).trans_le
      (tilted_direct_le hl (step_ne_zero 0) (isSupportingTilt_axisTilt m p) c v)

/-- The step kernels have exponential moments on the axis. -/
theorem summable_momentWeight_renewalStep (c : Bool) :
    Summable fun v : ℕ × (Fin m → ℤ) =>
      momentWeight (Real.exp (1 / (4 * cutLength (m + 1) p))) v *
        ‖renewalStep p (axisTilt m p) c (Fin.cons (v.1 : ℤ) v.2)‖ := by
  refine ((summable_momentWeight_direct hl c).mul_left
    ((1 - p : ℝ) ^ (2 * (m + 1)))⁻¹).of_nonneg_of_le
      (fun v => mul_nonneg (momentWeight_nonneg (Real.exp_nonneg _) v) (norm_nonneg _)) fun v => ?_
  rw [mul_left_comm, Real.norm_of_nonneg (renewalStep_nonneg p _ c _),
    Real.norm_of_nonneg (tilted_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left (renewalStep_le_mul_tilted_direct p _ c _)
    (momentWeight_nonneg (Real.exp_nonneg _) v)

end Axis

/-- Below the critical bias the profile on the axis is the tilted kernel of all clusters. -/
theorem axisProfile_eq (hp : 0 < p) (hpc : p < criticalBias (m + 1)) (v : ℕ × (Fin m → ℤ)) :
    axisProfile p v = tilted (axisTilt m p) ((tiltHeight (axisTilt m p)).reach p false)
      (Fin.cons (v.1 : ℤ) v.2) := by
  have hl := invCorrLength_pos m.succ_pos hp hpc
  rcases v.1.eq_zero_or_pos with hv | hv
  · rw [axisProfile, ite_eq_left hv, tilted_reach_axis_eq_zero hl false (by simp [hv])]
  have hfin : law (m + 1) p {ω | (cluster ω (0 : Site (m + 1))).Infinite} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (percProb_eq_zero_of_lt hpc)
  have hreach : (tiltHeight (axisTilt m p)).reach p false (Fin.cons (v.1 : ℤ) v.2) =
      ENNReal.ofReal (twoPoint p 0 (Fin.cons (v.1 : ℤ) v.2)) := by
    rw [← clusterMass_mem_clusterSites hfin, Height.reach]
    congr! 2 with A
    simp [tiltHeight_axisTilt hl, hv]
  rw [axisProfile, ite_eq_right hv.ne', tilted, hreach, sum_axisTilt,
    ENNReal.toReal_ofReal (twoPoint_nonneg _ _ _)]
  simp

/-- **The step kernel has mass one on the axis.** The mass is at most one for every supporting tilt.
If it were smaller, the two-point function would decay faster along the axis than at the rate
`λ`. -/
theorem tsum_renewalStep_axis (hp : 0 < p) (hpc : p < criticalBias (m + 1)) :
    ∑' v : ℕ × (Fin m → ℤ), renewalStep p (axisTilt m p) true (Fin.cons (v.1 : ℤ) v.2) = 1 := by
  have hl := invCorrLength_pos m.succ_pos hp hpc
  have hp1 : p < 1 := hpc.trans_le unitInterval.le_one'
  have ht := isSupportingTilt_axisTilt m p
  have hr : 1 < Real.exp (1 / (4 * cutLength (m + 1) p)) :=
    Real.one_lt_exp_iff.2 (one_div_pos.2 (mul_pos four_pos (cutLength_pos (m + 1) p)))
  have hr0 := zero_le_one.trans hr.le
  refine le_antisymm ?_ (one_le_tsum_of_eq_add_conv (fun v => renewalStep_nonneg p _ true _)
    (fun y => renewalStep_axis_eq_zero hl true (by simp)) hr ?_
    (summable_pow_mul_norm_of_moment hr0 le_rfl (summable_momentWeight_direct hl true))
    (summable_pow_mul_norm_of_moment hr0 le_rfl (summable_momentWeight_renewalStep hl false))
    (summable_pow_mul_norm_of_moment hr0 le_rfl (summable_momentWeight_direct hl false))
    (funext fun v => tilted_reach_axis_eq hl hp1 true v)
    (funext fun v => (axisProfile_eq hp hpc v).trans (tilted_reach_axis_eq hl hp1 false v))
    fun x hx => not_bddAbove_pow_mul_axisProfile hp hx)
  · rw [tsum_cons_eq fun v hv => renewalStep_axis_eq_zero hl true hv.le]
    exact tsum_renewalStep_le_one hp hp1 (ht.ne_zero hl (step_ne_zero 0)) hl
      ht.exp_sum_mul_twoPoint_le_one (twoPoint_le_exp_neg_mul_supNorm p)
  · simpa only [Real.norm_of_nonneg (renewalStep_nonneg p _ true _)] using
      summable_pow_mul_norm_of_moment hr0 le_rfl (summable_momentWeight_renewalStep hl true)

/-- **The renewal equations on the first axis**, at the tilt `λ e₀`. Below the critical bias the
profile `F = axisProfile p` satisfies `F = D + E ⋆ H` and `H = P + f ⋆ H` on `ℕ × ℤ^m`. The kernels
`D`, `E`, `P`, `f` have moments of an exponential weight in the height, are invariant under the
symmetries of the transverse coordinates, and `f ≥ 0` has total mass `1`. -/
theorem exists_axis_renewal (hp : 0 < p) (hpc : p < criticalBias (m + 1)) :
    ∃ (r : ℝ) (D E P H f : ℕ × (Fin m → ℤ) → ℝ), 1 < r ∧
      -- nonnegative kernels with moments
      (∀ v, 0 ≤ E v) ∧ (∀ v, 0 ≤ P v) ∧ (∀ v, 0 ≤ f v) ∧ ∑' v, f v = 1 ∧
      (Summable fun v => momentWeight r v * ‖D v‖) ∧ (Summable fun v => momentWeight r v * ‖E v‖) ∧
      (Summable fun v => momentWeight r v * ‖P v‖) ∧ (Summable fun v => momentWeight r v * ‖f v‖) ∧
      (∀ y, f (0, y) = 0) ∧
      -- symmetries of the transverse coordinates
      (∀ n y, D (n, -y) = D (n, y)) ∧ (∀ n y, E (n, -y) = E (n, y)) ∧
      (∀ n y, P (n, -y) = P (n, y)) ∧
      (∀ i n y, f (n, Function.update y i (-y i)) = f (n, y)) ∧
      (∀ i j n (y : Fin m → ℤ), f (n, y ∘ Equiv.swap i j) = f (n, y)) ∧
      -- positive atoms
      0 < E (1, 0) ∧ 0 < P (1, 0) ∧ f (1, 0) ≠ 0 ∧ (∀ i, ∃ n, f (n, Pi.single i 1) ≠ 0) ∧
      -- the equations
      axisProfile p = D + E ⋆ᵣ₊ H ∧ H = P + f ⋆ᵣ₊ H := by
  have hl := invCorrLength_pos m.succ_pos hp hpc
  have hp1 : p < 1 := hpc.trans_le unitInterval.le_one'
  have hq : (0 : ℝ) ≤ ((1 - p : ℝ) ^ (2 * (m + 1)))⁻¹ :=
    inv_nonneg.2 (pow_nonneg (sub_nonneg.2 p.property.2) _)
  -- the symmetries
  have hneg : ∀ y : Site m, -y = signedPerm 1 (fun _ => -1) y := fun y => funext fun i => by
    simp [Equiv.Perm.one_def]
  have hupd : ∀ i (y : Site m), Function.update y i (-y i) =
      signedPerm 1 (Function.update 1 i (-1)) y := fun i y => funext fun j => by
    rcases eq_or_ne j i with rfl | hj <;> simp [Equiv.Perm.one_def, *]
  have hswap : ∀ i j (y : Site m), y ∘ Equiv.swap i j = signedPerm (Equiv.swap i j) 1 y :=
    fun i j y => funext fun k => by simp
  refine ⟨Real.exp (1 / (4 * cutLength (m + 1) p)),
    fun v => tilted (axisTilt m p) ((tiltHeight (axisTilt m p)).direct p false)
      (Fin.cons (v.1 : ℤ) v.2),
    fun v => renewalStep p (axisTilt m p) false (Fin.cons (v.1 : ℤ) v.2),
    fun v => tilted (axisTilt m p) ((tiltHeight (axisTilt m p)).direct p true)
      (Fin.cons (v.1 : ℤ) v.2),
    fun v => tilted (axisTilt m p) ((tiltHeight (axisTilt m p)).reach p true)
      (Fin.cons (v.1 : ℤ) v.2),
    fun v => renewalStep p (axisTilt m p) true (Fin.cons (v.1 : ℤ) v.2),
    Real.one_lt_exp_iff.2 (one_div_pos.2 (mul_pos four_pos (cutLength_pos (m + 1) p))),
    fun v => renewalStep_nonneg p _ false _, fun v => tilted_nonneg _ _ _,
    fun v => renewalStep_nonneg p _ true _, tsum_renewalStep_axis hp hpc,
    summable_momentWeight_direct hl false, summable_momentWeight_renewalStep hl false,
    summable_momentWeight_direct hl true, summable_momentWeight_renewalStep hl true,
    fun y => renewalStep_axis_eq_zero hl true (by simp),
    fun n y => ?_, fun n y => ?_, fun n y => ?_, fun i n y => ?_, fun i j n y => ?_,
    renewalStep_axis_pos hl hp1 false, ?_, (renewalStep_axis_pos hl hp1 true).ne',
    fun i => ⟨2, (renewalStep_axis_detour_pos hl hp1 true i).ne'⟩, funext fun v => ?_,
    funext fun v => tilted_reach_axis_eq hl hp1 true v⟩
  · simp only [hneg, tilted_direct_axis_signedPerm hl]
  · simp only [hneg, renewalStep_axis_signedPerm hl]
  · simp only [hneg, tilted_direct_axis_signedPerm hl]
  · simp only [hupd, renewalStep_axis_signedPerm hl]
  · simp only [hswap, renewalStep_axis_signedPerm hl]
  · exact pos_of_mul_pos_right ((renewalStep_axis_pos hl hp1 true).trans_le
      (renewalStep_le_mul_tilted_direct p _ true _)) hq
  · exact (axisProfile_eq hp hpc v).trans (tilted_reach_axis_eq hl hp1 false v)

end Percolation.Lattice
