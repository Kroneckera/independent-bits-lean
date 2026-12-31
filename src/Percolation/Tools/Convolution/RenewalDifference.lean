/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Convolution.BinomialSmoothing
public import Percolation.Tools.Convolution.BoundedRenewal
public import Percolation.Tools.Interpolation.FiniteDifference

/-!
# Differences of the solution of a renewal equation

Outline: `GUIDE.md` §1.16.

Let `g` be a bounded function on an abelian group with `g = w + f ⋆ g`, where `f ≥ 0` has total mass
at most `1`. With the *lazy kernel* `ψ = (δ₀ + f) / 2` the equation reads `g = w / 2 + ψ ⋆ g`, so

`g = T ^ J g + (1 / 2) ∑_{j < J} T ^ j w`, `T` the convolution with `ψ`, for every `J`.

The first term is smooth when the lazy walk can take two steps that differ by `e`
(`norm_one_sub_mul_pow_le`), and the second is small far from `0` when `f` and `w` have exponential
tails. No infinite series of convolution powers appears.

* `Percolation.lazyKernel f`: the kernel `(δ₀ + f) / 2`; `hasSum_lazyKernel` (its total mass),
  `lazyKernel_conv_apply` (convolution with it), and lower bounds for two steps of the lazy walk
  (`mul_div_four_le_lazyKernel_conv`, `div_four_le_lazyKernel_conv`,
  `one_div_four_le_lazyKernel_conv_zero`).
* `Percolation.exists_convOp_eq_add`: a kernel with mass at least `c` at `u` and at `u + e` gives an
  operator `c (S_u + S_{u + e}) + r` with a small remainder `r`.
* `Percolation.abs_fwdDiff_iter_le_of_renewal`: the resulting bound for `Δ_e ^ k g`.
-/

@[expose] public section

open DiscreteConvolution BoundedContinuousFunction fwdDiff

namespace Percolation

variable {G : Type*} [AddCommGroup G]

/-! ### The lazy kernel -/

open Classical in
/-- The lazy version `(δ₀ + f) / 2` of a kernel `f`. -/
noncomputable def lazyKernel (f : G → ℝ) (v : G) : ℝ :=
  (Pi.single (M := fun _ => ℝ) 0 1 v + f v) / 2

/-- The lazy kernel is nonnegative when `f` is. -/
theorem lazyKernel_nonneg {f : G → ℝ} (hf0 : ∀ v, 0 ≤ f v) (v : G) :
    0 ≤ lazyKernel f v := by
  classical
  unfold lazyKernel
  have := hf0 v
  refine div_nonneg ?_ two_pos.le
  rw [Pi.single_apply]
  split_ifs <;> linarith

/-- The weighted total mass of the lazy kernel. -/
theorem hasSum_lazyKernel_mul {f ω : G → ℝ} (hfω : Summable fun v => f v * ω v) :
    HasSum (fun v => lazyKernel f v * ω v) ((ω 0 + ∑' v, f v * ω v) / 2) := by
  classical
  have h0 : HasSum (fun v => Pi.single (M := fun _ => ℝ) (0 : G) (1 : ℝ) v * ω v) (ω 0) := by
    have := hasSum_single (0 : G)
      (f := fun v => Pi.single (M := fun _ => ℝ) (0 : G) (1 : ℝ) v * ω v)
      (fun b hb => by simp [hb])
    simpa using this
  convert (h0.add hfω.hasSum).div_const 2 using 1
  funext v
  unfold lazyKernel
  ring

/-- The total mass of the lazy kernel is `(1 + ∑ f) / 2`. -/
theorem hasSum_lazyKernel {f : G → ℝ} (hf : Summable f) :
    HasSum (lazyKernel f) ((1 + ∑' v, f v) / 2) := by
  have h := hasSum_lazyKernel_mul (ω := fun _ => (1 : ℝ)) (by simpa using hf)
  simpa using h

/-- Convolution with the lazy kernel averages the identity and the convolution with `f`. -/
theorem lazyKernel_conv_apply {f h : G → ℝ} (hf0 : ∀ v, 0 ≤ f v) (hf : Summable f)
    (hh : ∀ v, |h v| ≤ 1) (v : G) :
    (lazyKernel f ⋆ᵣ₊ h) v = (h v + (f ⋆ᵣ₊ h) v) / 2 := by
  classical
  have hP : HasSum (fun a => Pi.single (M := fun _ => ℝ) (0 : G) (1 : ℝ) a * h (v - a)) (h v) := by
    have := hasSum_single (0 : G)
      (f := fun a => Pi.single (M := fun _ => ℝ) (0 : G) (1 : ℝ) a * h (v - a))
      (fun b hb => by simp [hb])
    simpa using this
  have hfh : Summable fun a => f a * h (v - a) := by
    refine Summable.of_norm_bounded hf fun a => ?_
    rw [norm_mul, Real.norm_of_nonneg (hf0 a), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (hf0 a) (hh _)
  have e : (fun a => lazyKernel f a * h (v - a)) =
      fun a => (Pi.single (M := fun _ => ℝ) (0 : G) (1 : ℝ) a * h (v - a) +
        f a * h (v - a)) / 2 := by
    funext a
    unfold lazyKernel
    ring
  rw [addRingConvolution_eq_tsum_sub, addRingConvolution_eq_tsum_sub, e,
    ((hP.add hfh.hasSum).div_const 2).tsum_eq]

/-- A step of the lazy walk is a step of the kernel with probability `1 / 2`. -/
theorem div_two_le_lazyKernel (f : G → ℝ) (v : G) : f v / 2 ≤ lazyKernel f v := by
  classical
  refine div_le_div_of_nonneg_right (le_add_of_nonneg_left ?_) zero_le_two
  rw [Pi.single_apply]
  split_ifs <;> norm_num

/-- The lazy walk stays with probability at least `1 / 2`. -/
theorem one_half_le_lazyKernel_zero {f : G → ℝ} (hf0 : ∀ v, 0 ≤ f v) : 1 / 2 ≤ lazyKernel f 0 := by
  classical
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  rw [Pi.single_eq_same]
  exact le_add_of_nonneg_right (hf0 0)

/-- Two steps of the lazy walk, the first to `a` and the second by `b`. -/
theorem lazyKernel_mul_le_conv {f : G → ℝ} (hf0 : ∀ v, 0 ≤ f v) (hf : Summable f) (a b : G) :
    lazyKernel f a * lazyKernel f b ≤ (lazyKernel f ⋆ᵣ₊ lazyKernel f) (a + b) := by
  have h0 := lazyKernel_nonneg hf0
  have hs : Summable fun v => ‖lazyKernel f v‖ :=
    (hasSum_lazyKernel hf).summable.congr fun v => (Real.norm_of_nonneg (h0 v)).symm
  rw [addRingConvolution_apply]
  exact (summable_norm_addFiber hs hs (a + b)).of_norm.le_tsum ⟨(a, b), mem_addFiber.2 rfl⟩
    fun ab _ => mul_nonneg (h0 _) (h0 _)

/-- Two steps of the lazy walk are two steps of the kernel with probability `1 / 4`. -/
theorem mul_div_four_le_lazyKernel_conv {f : G → ℝ} (hf0 : ∀ v, 0 ≤ f v) (hf : Summable f)
    (a b : G) : f a * f b / 4 ≤ (lazyKernel f ⋆ᵣ₊ lazyKernel f) (a + b) :=
  calc f a * f b / 4 = f a / 2 * (f b / 2) := by ring
    _ ≤ lazyKernel f a * lazyKernel f b :=
      mul_le_mul (div_two_le_lazyKernel f a) (div_two_le_lazyKernel f b)
        (div_nonneg (hf0 b) zero_le_two) (lazyKernel_nonneg hf0 a)
    _ ≤ _ := lazyKernel_mul_le_conv hf0 hf a b

/-- Two steps of the lazy walk are a stay and a step of the kernel with probability at least
`1 / 4`. -/
theorem div_four_le_lazyKernel_conv {f : G → ℝ} (hf0 : ∀ v, 0 ≤ f v) (hf : Summable f) (v : G) :
    f v / 4 ≤ (lazyKernel f ⋆ᵣ₊ lazyKernel f) v :=
  calc f v / 4 = 1 / 2 * (f v / 2) := by ring
    _ ≤ lazyKernel f 0 * lazyKernel f v :=
      mul_le_mul (one_half_le_lazyKernel_zero hf0) (div_two_le_lazyKernel f v)
        (div_nonneg (hf0 v) zero_le_two) (lazyKernel_nonneg hf0 0)
    _ ≤ _ := (lazyKernel_mul_le_conv hf0 hf 0 v).trans_eq (by rw [zero_add])

/-- The lazy walk stays twice with probability at least `1 / 4`. -/
theorem one_div_four_le_lazyKernel_conv_zero {f : G → ℝ} (hf0 : ∀ v, 0 ≤ f v) (hf : Summable f) :
    1 / 4 ≤ (lazyKernel f ⋆ᵣ₊ lazyKernel f) 0 := by
  have h := one_half_le_lazyKernel_zero hf0
  calc (1 / 4 : ℝ) = 1 / 2 * (1 / 2) := by norm_num
    _ ≤ lazyKernel f 0 * lazyKernel f 0 :=
      mul_le_mul h h one_half_pos.le (lazyKernel_nonneg hf0 0)
    _ ≤ _ := (lazyKernel_mul_le_conv hf0 hf 0 0).trans_eq (by rw [zero_add])

/-! ### Smoothing by the powers of an operator -/

/-- A block argument in a normed ring: if `S` and `T` commute, `‖T‖ ≤ 1`, and the block
`(T ^ 2) ^ m` satisfies `‖(1 - S) (T ^ 2) ^ m‖ ≤ κ`, then `J ≥ 2 m k` factors `T` contain `k`
blocks. -/
private theorem norm_sub_one_pow_mul_pow_le {R : Type*} [NormedRing R] [NormOneClass R] {S T : R}
    (hST : Commute S T) (hT : ‖T‖ ≤ 1) {κ : ℝ} {k m J : ℕ} (hJ : 2 * m * k ≤ J)
    (h : ‖(1 - S) * (T ^ 2) ^ m‖ ≤ κ) : ‖(S - 1) ^ k * T ^ J‖ ≤ κ ^ k := by
  have hcomm : Commute (S - 1) ((T ^ 2) ^ m) :=
    ((hST.sub_left (Commute.one_left T)).pow_right 2).pow_right m
  have hsplit : (S - 1) ^ k * T ^ J = ((S - 1) * (T ^ 2) ^ m) ^ k * T ^ (J - 2 * m * k) := by
    rw [hcomm.mul_pow, mul_assoc, ← pow_mul, ← pow_mul, ← pow_add, ← mul_assoc,
      Nat.add_sub_of_le hJ]
  have hκ : 0 ≤ κ := (norm_nonneg _).trans h
  have hneg : ‖(S - 1) * (T ^ 2) ^ m‖ ≤ κ := by
    rwa [← neg_sub, neg_mul, norm_neg]
  calc ‖(S - 1) ^ k * T ^ J‖
      ≤ ‖((S - 1) * (T ^ 2) ^ m) ^ k‖ * ‖T ^ (J - 2 * m * k)‖ := hsplit ▸ norm_mul_le _ _
    _ ≤ κ ^ k * 1 := mul_le_mul
        ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hneg k))
        ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hT)) (norm_nonneg _)
        (pow_nonneg hκ k)
    _ = κ ^ k := mul_one _

variable [TopologicalSpace G] [DiscreteTopology G]

omit [DiscreteTopology G] in
/-- Bounded operators on the bounded functions of a nonempty space: the identity has norm one. -/
private theorem normOneClass_op :
    NormOneClass ((G →ᵇ ℝ) →L[ℝ] (G →ᵇ ℝ)) := by
  have : Nonempty G := ⟨0⟩
  have : NontrivialTopology (G →ᵇ ℝ) := nontrivialTopology_iff_exists_nnNorm_ne_zero.2
    ⟨BoundedContinuousFunction.const G (1 : ℝ), by
      rw [BoundedContinuousFunction.nnNorm_const_eq]
      simp⟩
  infer_instance

/-- Let `φ ≥ 0` be a kernel of total mass at most `1` with mass at least `c` at the two sites `u`
and `u + e`. Then its convolution operator is `c S_{u + e} (1 + S_{-e}) + r` with a convolution
operator `r` of norm at most `1 - 2 c`. -/
theorem exists_convOp_eq_add {φ : G → ℝ} (hφ0 : ∀ v, 0 ≤ φ v) (hφ : Summable φ)
    (hφ1 : ∑' v, φ v ≤ 1) {u e : G} (he : e ≠ 0) {c : ℝ} (hu : c ≤ φ u) (hue : c ≤ φ (u + e)) :
    ∃ r : G → ℝ, (Summable fun v => ‖r v‖) ∧ ‖convOp r‖ ≤ 1 - 2 * c ∧
      convOp φ = c • (translationOp (u + e) * (1 + translationOp (-e))) + convOp r := by
  classical
  have hne : u ≠ u + e := fun h => he (by simpa using h.symm)
  let P : G → G → ℝ := fun z => Pi.single (M := fun _ => ℝ) z c
  have hP : ∀ z, HasSum (P z) c := fun z => hasSum_pi_single z c
  let r : G → ℝ := fun v => φ v - (P u v + P (u + e) v)
  have hr0 : ∀ v, 0 ≤ r v := fun v => by
    rcases eq_or_ne v u with rfl | h1
    · simpa [r, P, Pi.single_eq_of_ne hne] using hu
    rcases eq_or_ne v (u + e) with rfl | h2
    · simpa [r, P, Pi.single_eq_of_ne hne.symm] using hue
    · simpa [r, P, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2] using hφ0 v
  have hrs : HasSum r (∑' v, φ v - (c + c)) := hφ.hasSum.sub ((hP u).add (hP (u + e)))
  have hrn : Summable fun v => ‖r v‖ := hrs.summable.abs
  have hPn : ∀ z, Summable fun v => ‖P z v‖ := fun z => (hP z).summable.abs
  refine ⟨r, hrn, (norm_convOp_le hrn).trans ?_, ?_⟩
  · rw [tsum_congr fun v => Real.norm_of_nonneg (hr0 v), hrs.tsum_eq]
    linarith
  · have hdec : φ = (P u + P (u + e)) + r := funext fun v => by
      simp only [r, Pi.add_apply, add_sub_cancel]
    have hS : translationOp (u + e) * translationOp (-e) = translationOp u := by
      rw [← translationOp_add, add_neg_cancel_right]
    conv_lhs => rw [hdec]
    have hPP : Summable fun v => ‖(P u + P (u + e)) v‖ := ((hP u).add (hP (u + e))).summable.abs
    rw [convOp_add hPP hrn, convOp_add (hPn _) (hPn _),
      convOp_single, convOp_single, mul_add, mul_one, hS, smul_add, add_comm (c • translationOp u)]

/-- **Smoothing by the lazy walk.** If `ψ ≥ 0` has total mass at most `1` and two steps lead to `u`
and to `u + e` with weight at least `c` each, then
`‖(S_{-e} - 1) ^ k T ^ J‖ ≤ √(2 / (c (⌊J / 2 k⌋ + 1))) ^ k` for the convolution operator `T` of
`ψ`. -/
theorem norm_sub_one_pow_mul_convOp_pow_le {ψ : G → ℝ} (hψ0 : ∀ v, 0 ≤ ψ v) (hψ : Summable ψ)
    (hψ1 : ∑' v, ψ v ≤ 1) {u e : G} (he : e ≠ 0) {c : ℝ} (hc : 0 < c) (hu : c ≤ (ψ ⋆ᵣ₊ ψ) u)
    (hue : c ≤ (ψ ⋆ᵣ₊ ψ) (u + e)) (k J : ℕ) :
    ‖(translationOp (-e) - 1) ^ k * convOp ψ ^ J‖ ≤
      √(2 / (c * ((J / (2 * k) : ℕ) + 1))) ^ k := by
  have := normOneClass_op (G := G)
  have hψn : Summable fun v => ‖ψ v‖ := hψ.abs
  have hφ := hasSum_addRingConvolution hψn hψn
  obtain ⟨r, hr, hr1, hφr⟩ := exists_convOp_eq_add (φ := ψ ⋆ᵣ₊ ψ)
    (fun v => by
      rw [addRingConvolution_eq_tsum_sub]
      exact tsum_nonneg fun a => mul_nonneg (hψ0 a) (hψ0 _))
    hφ.summable (hφ.tsum_eq.trans_le ((mul_le_mul hψ1 hψ1 (tsum_nonneg hψ0)
      zero_le_one).trans_eq (one_mul 1))) he hu hue
  have hT1 : ‖convOp ψ‖ ≤ 1 := (norm_convOp_le hψn).trans
    ((tsum_congr fun v => Real.norm_of_nonneg (hψ0 v)).trans_le hψ1)
  refine norm_sub_one_pow_mul_pow_le (R := (G →ᵇ ℝ) →L[ℝ] (G →ᵇ ℝ)) (m := J / (2 * k))
    (commute_convOp_translationOp hψn (-e)).symm hT1 ?_ ?_
  · rw [mul_right_comm, mul_comm]
    exact Nat.div_mul_le_self J (2 * k)
  · have h := norm_one_sub_mul_pow_le (R := (G →ᵇ ℝ) →L[ℝ] (G →ᵇ ℝ)) hc
      (norm_translationOp_le (-e)) (norm_translationOp_le (u + e)) hr1
      (commute_translationOp (-e) (u + e)) (commute_convOp_translationOp hr (-e)).symm
      (commute_convOp_translationOp hr (u + e)).symm (J / (2 * k))
    rwa [← hφr, ← convOp_mul hψn hψn, ← pow_two] at h

/-- Powers of a convolution operator preserve weighted bounds: `|T ^ j h| ω ≤ A ^ j V`. -/
private theorem abs_convOp_pow_mul_weight_le {ψ ω : G → ℝ} (hψ0 : ∀ v, 0 ≤ ψ v) (hψ : Summable ψ)
    (hωpos : ∀ v, 0 < ω v) (hω : ∀ a b, ω (a + b) ≤ ω a * ω b) {A V : ℝ}
    (hs : Summable fun v => ψ v * ω v) (hA : ∑' v, ψ v * ω v ≤ A) (h : G →ᵇ ℝ)
    (hV : ∀ v, |h v| * ω v ≤ V) (j : ℕ) (v : G) :
    |(convOp ψ ^ j) h v| * ω v ≤ A ^ j * V := by
  have habs : ∀ v, |ψ v| = ψ v := fun v => abs_of_nonneg (hψ0 v)
  induction j generalizing v with
  | zero => simpa using hV v
  | succ j ih =>
    rw [pow_succ' (convOp ψ), pow_succ', mul_assoc]
    change |convOp ψ ((convOp ψ ^ j) h) v| * ω v ≤ _
    rw [convOp_apply_eq hψ.abs]
    exact abs_addRingConvolution_mul_weight_le hωpos hω (by simpa only [habs] using hs)
      (by simpa only [habs] using hA) ih v

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- **Differences of the solution of a renewal equation.** Let `g = w + f ⋆ g` with `|g| ≤ 1`,
`f ≥ 0` and `∑ f ≤ 1`. Let `ω` be a submultiplicative weight with `∑ f ω ≤ A` and `|w| ω ≤ W`.
If two steps of the lazy walk of `f` lead to `u` and to `u + e` with probability at least `c` each,
then for all `k` and `J` the difference `Δ_e ^ k g y` is at most
`√(2 / (c (⌊J / 2 k⌋ + 1))) ^ k`, up to a term that is small where the weight is large. -/
theorem abs_fwdDiff_iter_le_of_renewal {f g w ω : G → ℝ} (hf0 : ∀ v, 0 ≤ f v) (hf : Summable f)
    (hf1 : ∑' v, f v ≤ 1) (hg : ∀ v, |g v| ≤ 1) (hgw : ∀ v, g v = w v + (f ⋆ᵣ₊ g) v)
    (hω0 : ω 0 = 1) (hωpos : ∀ v, 0 < ω v) (hω : ∀ a b, ω (a + b) ≤ ω a * ω b) {A W : ℝ}
    (hA : 1 ≤ A) (hfω : Summable fun v => f v * ω v) (hfA : ∑' v, f v * ω v ≤ A)
    (hW : ∀ v, |w v| * ω v ≤ W) {u e : G} (he : e ≠ 0) {c : ℝ} (hc : 0 < c)
    (hu : c ≤ (lazyKernel f ⋆ᵣ₊ lazyKernel f) u) (hue : c ≤ (lazyKernel f ⋆ᵣ₊ lazyKernel f) (u + e))
    (k J : ℕ) (y : G) {δ : ℝ} (hδ : 0 < δ) (hy : ∀ i ≤ k, δ ≤ ω (y + i • e)) :
    |Δ_[e]^[k] g y| ≤
      √(2 / (c * ((J / (2 * k) : ℕ) + 1))) ^ k + J * 2 ^ k * A ^ J * W / (2 * δ) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  set ψ := lazyKernel f
  have hψ0 : ∀ v, 0 ≤ ψ v := lazyKernel_nonneg hf0
  have hψ := hasSum_lazyKernel hf
  have hψω := hasSum_lazyKernel_mul (ω := ω) hfω
  have hW0 : 0 ≤ W := (mul_nonneg (abs_nonneg _) (hωpos 0).le).trans (hW 0)
  let g' : G →ᵇ ℝ := .ofNormedAddCommGroupDiscrete g 1 hg
  have hg' : ‖g'‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).2 hg
  -- `h = g - ψ ⋆ g = w / 2`
  let h : G →ᵇ ℝ := g' - convOp ψ g'
  have hh : ∀ v, |h v| * ω v ≤ W / 2 := fun v => by
    have h1 : h v = w v / 2 := by
      change g v - convOp ψ g' v = w v / 2
      rw [convOp_apply_eq hψ.summable.abs]
      have h2 : (ψ ⋆ᵣ₊ (g' : G → ℝ)) v = (g v + (f ⋆ᵣ₊ g) v) / 2 :=
        lazyKernel_conv_apply hf0 hf hg v
      rw [h2]
      linarith [hgw v]
    rw [h1, abs_div, abs_two]
    linarith [hW v]
  have hdecomp : g' = (convOp ψ ^ J) g' + ∑ j ∈ Finset.range J, (convOp ψ ^ j) h := by
    have hterm : ∀ j : ℕ, (convOp ψ ^ j) h = (convOp ψ ^ j) g' - (convOp ψ ^ (j + 1)) g' :=
      fun j => by
        rw [pow_succ (convOp ψ) j]
        exact map_sub (convOp ψ ^ j) g' (convOp ψ g')
    rw [Finset.sum_congr rfl fun j _ => hterm j,
      Finset.sum_range_sub' (fun j : ℕ => (convOp ψ ^ j) g') J]
    simp
  have hdiff : Δ_[e]^[k] g y = Δ_[e]^[k] ((convOp ψ ^ J) g' : G → ℝ) y +
      ∑ j ∈ Finset.range J, Δ_[e]^[k] ((convOp ψ ^ j) h : G → ℝ) y := by
    have h1 : Δ_[e]^[k] g y = ((translationOp (-e) - 1) ^ k) g' y :=
      fwdDiff_iter_eq_translationOp e g' k y
    rw [h1]
    conv_lhs => rw [hdecomp, map_add, map_sum]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, fwdDiff_iter_eq_translationOp]
  rw [hdiff]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the smooth part
    have hop := norm_sub_one_pow_mul_convOp_pow_le hψ0 hψ.summable
      (hψ.tsum_eq.trans_le (by linarith)) he hc hu hue k J
    rw [fwdDiff_iter_eq_translationOp]
    refine le_trans ?_ hop
    change |((translationOp (-e) - 1) ^ k * convOp ψ ^ J) g' y| ≤ _
    refine (((translationOp (-e) - 1) ^ k * convOp ψ ^ J) g').norm_coe_le_norm y |>.trans ?_
    exact (ContinuousLinearMap.le_opNorm _ g').trans
      (mul_le_of_le_one_right (norm_nonneg _) hg')
  · -- the part that is small where the weight is large
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ =>
      2 ^ k * (A ^ J * (W / 2) / δ)) fun j hj => (Real.norm_eq_abs _).symm.trans_le
        (norm_fwdDiff_iter_le _ fun i hi => ?_)).trans_eq ?_)
    · rw [Real.norm_eq_abs, le_div_iff₀ hδ]
      calc |(convOp ψ ^ j) h (y + i • e)| * δ
          ≤ |(convOp ψ ^ j) h (y + i • e)| * ω (y + i • e) :=
            mul_le_mul_of_nonneg_left (hy i hi) (abs_nonneg _)
        _ ≤ A ^ j * (W / 2) := abs_convOp_pow_mul_weight_le hψ0 hψ.summable hωpos hω
            hψω.summable (by rw [hψω.tsum_eq, hω0]; linarith) h hh j _
        _ ≤ A ^ J * (W / 2) := by
            gcongr
            exact (Finset.mem_range.1 hj).le
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp

end Percolation
