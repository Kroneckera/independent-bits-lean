/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Operator.Mul
public import Percolation.Tools.Convolution.Basic

/-!
# Convolution operators on bounded functions

Outline: `GUIDE.md` §1.16.

For a discrete abelian group `G` the bounded functions `G →ᵇ ℝ` carry the translations
`(S_z g) y = g (y - z)`, commuting contractions. An absolutely summable kernel `f` gives the
operator `T_f = ∑' z, f z • S_z`, a norm convergent series in the algebra of bounded operators.

* `Percolation.translationOp z`: the translation `S_z`; `translationOp_add`,
  `commute_translationOp`.
* `Percolation.convOp f`: the operator `T_f`; `convOp_apply_eq` (it is convolution with `f`),
  `norm_convOp_le` (its norm is at most the total mass), `convOp_mul` (`T_f T_g = T_{f ⋆ g}`),
  `commute_convOp_translationOp`.
* `Percolation.fwdDiff_iter_eq_translationOp`: the iterated difference `Δ_e ^ k` is
  `(S_{-e} - 1) ^ k`.
-/

@[expose] public section

open DiscreteConvolution BoundedContinuousFunction fwdDiff

namespace Percolation

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]

/-- The translation `(S_z g) y = g (y - z)` of bounded functions. -/
noncomputable def translationOp (z : G) : (G →ᵇ ℝ) →L[ℝ] (G →ᵇ ℝ) :=
  compContinuousCLM ℝ ℝ ⟨fun y => y - z, continuous_of_discreteTopology⟩

/-- The values of a translate. -/
@[simp]
theorem translationOp_apply (z : G) (g : G →ᵇ ℝ) (y : G) : translationOp z g y = g (y - z) :=
  rfl

/-- Translations are contractions. -/
theorem norm_translationOp_le (z : G) : ‖translationOp z‖ ≤ 1 :=
  (translationOp z).opNorm_le_bound zero_le_one fun g => by
    rw [one_mul]
    exact g.norm_compContinuous_le _

/-- The translation by `0` is the identity. -/
@[simp]
theorem translationOp_zero : translationOp (0 : G) = 1 := by
  ext g y
  simp

/-- Translations form a group of operators. -/
theorem translationOp_add (z z' : G) :
    translationOp (z + z') = translationOp z * translationOp z' := by
  ext g y
  simp [sub_sub]

/-- Translations commute. -/
theorem commute_translationOp (z z' : G) : Commute (translationOp z) (translationOp z') := by
  rw [commute_iff_eq, ← translationOp_add, ← translationOp_add, add_comm]

/-- The convolution operator `T_f = ∑' z, f z • S_z` of an absolutely summable kernel `f`. -/
noncomputable def convOp (f : G → ℝ) : (G →ᵇ ℝ) →L[ℝ] (G →ᵇ ℝ) :=
  ∑' z, f z • translationOp z

variable {f g : G → ℝ}

/-- The series that defines `convOp f` is absolutely convergent. -/
theorem summable_norm_smul_translationOp (hf : Summable fun v => ‖f v‖) :
    Summable fun z => ‖f z • translationOp z‖ := by
  refine Summable.of_nonneg_of_le (fun z => norm_nonneg (f z • translationOp z))
    (fun z => ?_) hf
  exact (ContinuousLinearMap.opNorm_smul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_translationOp_le z))

/-- The norm of a convolution operator is at most the total mass of the kernel. -/
theorem norm_convOp_le (hf : Summable fun v => ‖f v‖) : ‖convOp f‖ ≤ ∑' v, ‖f v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (tsum_nonneg fun v => norm_nonneg _)
    fun h => ?_
  refine (BoundedContinuousFunction.norm_le
    (mul_nonneg (tsum_nonneg fun v => norm_nonneg _) (norm_nonneg _))).2 fun y => ?_
  have hev : convOp f h y = ∑' a, f a * h (y - a) := by
    have hs : Summable fun z => f z • translationOp z :=
      Summable.of_norm (E := (G →ᵇ ℝ) →L[ℝ] (G →ᵇ ℝ)) (summable_norm_smul_translationOp hf)
    let φ : ((G →ᵇ ℝ) →L[ℝ] (G →ᵇ ℝ)) →L[ℝ] ℝ :=
      (BoundedContinuousFunction.evalCLM ℝ y).comp (ContinuousLinearMap.apply ℝ (G →ᵇ ℝ) h)
    calc convOp f h y = φ (∑' z, f z • translationOp z) := rfl
      _ = ∑' z, φ (f z • translationOp z) := ContinuousLinearMap.map_tsum φ hs
      _ = ∑' z, f z * h (y - z) := tsum_congr fun z => by simp [φ]
  have hb : ∀ a, ‖f a * h (y - a)‖ ≤ ‖f a‖ * ‖h‖ := fun a => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h.norm_coe_le_norm (y - a)) (norm_nonneg _)
  have hsum : Summable fun a => ‖f a * h (y - a)‖ :=
    Summable.of_nonneg_of_le (fun a => norm_nonneg _) hb (hf.mul_right ‖h‖)
  rw [hev, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hsum).trans (Summable.tsum_le_tsum hb hsum (hf.mul_right _))

/-- The operator `convOp f` is convolution with the kernel `f`. -/
theorem convOp_apply_eq (hf : Summable fun v => ‖f v‖) (h : G →ᵇ ℝ) (y : G) :
    convOp f h y = (f ⋆ᵣ₊ (h : G → ℝ)) y := by
  have hs : Summable fun z => f z • translationOp z :=
    Summable.of_norm (E := (G →ᵇ ℝ) →L[ℝ] (G →ᵇ ℝ)) (summable_norm_smul_translationOp hf)
  let φ : ((G →ᵇ ℝ) →L[ℝ] (G →ᵇ ℝ)) →L[ℝ] ℝ :=
    (BoundedContinuousFunction.evalCLM ℝ y).comp (ContinuousLinearMap.apply ℝ (G →ᵇ ℝ) h)
  calc convOp f h y = φ (∑' z, f z • translationOp z) := rfl
    _ = ∑' z, φ (f z • translationOp z) := ContinuousLinearMap.map_tsum φ hs
    _ = ∑' z, f z * h (y - z) := tsum_congr fun z => by simp [φ]
    _ = (f ⋆ᵣ₊ (h : G → ℝ)) y := (addRingConvolution_eq_tsum_sub f h y).symm

/-- Convolution operators depend linearly on the kernel. -/
theorem convOp_add (hf : Summable fun v => ‖f v‖) (hg : Summable fun v => ‖g v‖) :
    convOp (f + g) = convOp f + convOp g := by
  refine ContinuousLinearMap.ext fun h => BoundedContinuousFunction.ext fun y => ?_
  have hfg : Summable fun v => ‖(f + g) v‖ :=
    Summable.of_nonneg_of_le (fun v => norm_nonneg _) (fun v => norm_add_le (f v) (g v))
      (hf.add hg)
  have hb : ∀ k : G → ℝ, Summable (fun v => ‖k v‖) → Summable fun a => k a * h (y - a) := by
    intro k hk
    refine Summable.of_norm_bounded (hk.mul_right ‖h‖) fun a => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h.norm_coe_le_norm (y - a)) (norm_nonneg _)
  change convOp (f + g) h y = convOp f h y + convOp g h y
  rw [convOp_apply_eq hfg h y, convOp_apply_eq hf h y, convOp_apply_eq hg h y,
    addRingConvolution_eq_tsum_sub, addRingConvolution_eq_tsum_sub,
    addRingConvolution_eq_tsum_sub, ← Summable.tsum_add (hb f hf) (hb g hg)]
  exact tsum_congr fun a => by simp only [Pi.add_apply, add_mul]

open Classical in
/-- The convolution operator of a point mass is a multiple of a translation. -/
theorem convOp_single (z : G) (c : ℝ) : convOp (Pi.single z c) = c • translationOp z := by
  unfold convOp
  rw [tsum_eq_single z]
  · simp
  · intro w hw
    simp [Pi.single_eq_of_ne hw]

/-- The product of two convolution operators is the operator of the convolution. -/
theorem convOp_mul (hf : Summable fun v => ‖f v‖) (hg : Summable fun v => ‖g v‖) :
    convOp f * convOp g = convOp (f ⋆ᵣ₊ g) := by
  have hprod : Summable fun p : G × G => ‖f p.1 * g p.2‖ := Summable.mul_norm hf hg
  refine ContinuousLinearMap.ext fun h => BoundedContinuousFunction.ext fun y => ?_
  have hF : Summable fun p : G × G => f p.1 * (g p.2 * h (y - (p.1 + p.2))) := by
    refine Summable.of_norm_bounded (hprod.mul_right ‖h‖) fun p => ?_
    have hh := h.norm_coe_le_norm (y - (p.1 + p.2))
    calc ‖f p.1 * (g p.2 * h (y - (p.1 + p.2)))‖
        = ‖f p.1‖ * (‖g p.2‖ * ‖h (y - (p.1 + p.2))‖) := by simp only [norm_mul]
      _ ≤ ‖f p.1‖ * (‖g p.2‖ * ‖h‖) := by gcongr
      _ = ‖f p.1 * g p.2‖ * ‖h‖ := by rw [norm_mul]; ring
  have hL : (convOp f * convOp g) h y = ∑' p : G × G, f p.1 * (g p.2 * h (y - (p.1 + p.2))) := by
    calc (convOp f * convOp g) h y = ∑' a, f a * ∑' b, g b * h (y - (a + b)) := by
          change convOp f (convOp g h) y = _
          rw [convOp_apply_eq hf, addRingConvolution_eq_tsum_sub]
          refine tsum_congr fun a => ?_
          rw [convOp_apply_eq hg h (y - a), addRingConvolution_eq_tsum_sub]
          simp only [sub_sub]
      _ = ∑' a, ∑' b, f a * (g b * h (y - (a + b))) := tsum_congr fun a => tsum_mul_left.symm
      _ = ∑' p : G × G, f p.1 * (g p.2 * h (y - (p.1 + p.2))) :=
          (hF.tsum_prod' fun a => hF.prod_factor a).symm
  rw [convOp_apply_eq (summable_norm_addRingConvolution hf hg) h y,
    addRingConvolution_eq_tsum_sub, hL,
    ← (hF.hasSum.tsum_fiberwise (fun p : G × G => p.1 + p.2)).tsum_eq]
  refine tsum_congr fun (c : G) => ?_
  let e : G ≃ ((fun p : G × G => p.1 + p.2) ⁻¹' ({c} : Set G) : Set (G × G)) :=
    { toFun := fun a => ⟨(a, c - a), show a + (c - a) = c from add_sub_cancel a c⟩
      invFun := fun p => p.val.1
      left_inv := fun a => rfl
      right_inv := by
        rintro ⟨⟨a, b⟩, hab⟩
        have hab' : a + b = c := hab
        apply Subtype.ext
        change (a, c - a) = (a, b)
        rw [← hab']
        simp }
  rw [← e.tsum_eq, addRingConvolution_eq_tsum_sub, ← tsum_mul_right]
  refine tsum_congr fun a => ?_
  change f a * (g (c - a) * h (y - (a + (c - a)))) = f a * g (c - a) * h (y - c)
  rw [add_sub_cancel, mul_assoc]

/-- Convolution operators commute with translations. -/
theorem commute_convOp_translationOp (hf : Summable fun v => ‖f v‖) (z : G) :
    Commute (convOp f) (translationOp z) := by
  unfold Commute SemiconjBy
  refine ContinuousLinearMap.ext fun h => BoundedContinuousFunction.ext fun y => ?_
  change convOp f (translationOp z h) y = translationOp z (convOp f h) y
  rw [convOp_apply_eq hf, addRingConvolution_eq_tsum_sub, translationOp_apply,
    convOp_apply_eq hf h (y - z), addRingConvolution_eq_tsum_sub]
  refine tsum_congr fun a => ?_
  rw [translationOp_apply, sub_right_comm]

/-- The iterated difference in the direction `e` is a power of `S_{-e} - 1`. -/
theorem fwdDiff_iter_eq_translationOp (e : G) (h : G →ᵇ ℝ) (k : ℕ) (y : G) :
    Δ_[e]^[k] (h : G → ℝ) y = ((translationOp (-e) - 1) ^ k) h y := by
  have hD : ∀ h : G →ᵇ ℝ, fwdDiff e (h : G → ℝ) = ⇑((translationOp (-e) - 1) h) := by
    intro h
    funext y
    simp [fwdDiff, sub_neg_eq_add]
  have key : ∀ (k : ℕ) (h : G →ᵇ ℝ),
      Δ_[e]^[k] (h : G → ℝ) = ⇑(((translationOp (-e) - 1) ^ k) h) := by
    intro k
    induction k with
    | zero => intro h; simp
    | succ k ih =>
      intro h
      change Δ_[e]^[k] (Δ_[e] (h : G → ℝ)) = _
      rw [hD, ih, pow_succ]
      rfl
  exact congrFun (key k h) y

end Percolation
