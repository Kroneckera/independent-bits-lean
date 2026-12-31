/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Summable kernels and their convolution

Outline: `GUIDE.md` §1.15.

A *kernel* is a function `f : M → 𝕜` on an additive monoid. Convolution is Mathlib's
`f ⋆ᵣ₊ g = DiscreteConvolution.addRingConvolution f g`, the sum of `f a * g b` over the pairs with
`a + b = v`. This file adds what is needed for absolutely summable kernels.

* `Percolation.hasSum_addRingConvolution`, `Percolation.summable_norm_addRingConvolution`: the
  convolution of absolutely summable kernels is absolutely summable, with total mass the product.
* `Percolation.addRingConvolution_assoc`: associativity for absolutely summable kernels.
* `Percolation.mul_addRingConvolution`: *tilting*. If `φ (a + b) = φ a * φ b`, then
  `φ * (f ⋆ᵣ₊ g) = (φ * f) ⋆ᵣ₊ (φ * g)`; together with the first item, transforms of kernels are
  multiplicative.
* `Percolation.summable_weight_addRingConvolution`: the same for submultiplicative weights.
* `Percolation.addRingConvolution_eq_tsum_sub`: on a group, `(f ⋆ᵣ₊ g) v = ∑' a, f a * g (v - a)`.
* `Percolation.addRingConvolution_comp_addEquiv`: compatibility with automorphisms of `M`.
* `Percolation.convPow`: convolution powers.
-/

@[expose] public section

open DiscreteConvolution

namespace Percolation

variable {M 𝕜 : Type*}

section Summable

variable [AddMonoid M] [NormedRing 𝕜] {f g : M → 𝕜}

/-- The family of all products, grouped by the sum of the two arguments, is absolutely summable. -/
private theorem summable_norm_sigma (hf : Summable fun v => ‖f v‖) (hg : Summable fun v => ‖g v‖) :
    Summable fun p : (Σ v : M, addFiber v) => ‖f p.2.val.1 * g p.2.val.2‖ := by
  let e : (Σ v : M, addFiber v) → M × M := fun p => p.2.val
  have he : Function.Injective e := by
    rintro ⟨v, a, ha⟩ ⟨w, b, hb⟩ (h : a = b)
    subst h
    obtain rfl : v = w := (mem_addFiber.1 ha).symm.trans (mem_addFiber.1 hb)
    rfl
  exact (Summable.mul_norm hf hg).comp_injective he

/-- The products `f a * g b` with `a + b = v` are absolutely summable. -/
theorem summable_norm_addFiber (hf : Summable fun v => ‖f v‖) (hg : Summable fun v => ‖g v‖)
    (v : M) : Summable fun ab : addFiber v => ‖f ab.val.1 * g ab.val.2‖ :=
  (summable_norm_sigma hf hg).sigma_factor v

/-- The convolution of absolutely summable kernels is absolutely summable. -/
theorem summable_norm_addRingConvolution (hf : Summable fun v => ‖f v‖)
    (hg : Summable fun v => ‖g v‖) : Summable fun v => ‖(f ⋆ᵣ₊ g) v‖ := by
  refine (summable_norm_sigma hf hg).sigma.of_nonneg_of_le (fun v => norm_nonneg _) fun v => ?_
  rw [addRingConvolution_apply]
  exact norm_tsum_le_tsum_norm (summable_norm_addFiber hf hg v)

/-- The total mass of a convolution of absolutely summable kernels is the product of the masses. -/
theorem hasSum_addRingConvolution [CompleteSpace 𝕜] (hf : Summable fun v => ‖f v‖)
    (hg : Summable fun v => ‖g v‖) :
    HasSum (f ⋆ᵣ₊ g) ((∑' v, f v) * ∑' v, g v) := by
  have hprod : HasSum (fun p : M × M => f p.1 * g p.2) ((∑' v, f v) * ∑' v, g v) := by
    rw [tsum_mul_tsum_of_summable_norm hf hg]
    exact (summable_mul_of_summable_norm hf hg).hasSum
  let e : (Σ v : M, addFiber v) ≃ M × M :=
    { toFun := fun p => p.2.val
      invFun := fun p => ⟨p.1 + p.2, p, mem_addFiber.2 rfl⟩
      left_inv := by
        rintro ⟨v, a, ha⟩
        obtain rfl := mem_addFiber.1 ha
        rfl
      right_inv := fun p => rfl }
  exact ((e.hasSum_iff (f := fun p : M × M => f p.1 * g p.2)).2 hprod).sigma fun v =>
    (summable_norm_addFiber hf hg v).of_norm.hasSum

end Summable

section Weight

variable [AddMonoid M] [NormedField 𝕜]

/-- **Tilting**: multiplication by a multiplicative function distributes over convolution. -/
theorem mul_addRingConvolution {φ : M → 𝕜} (hφ : ∀ a b, φ (a + b) = φ a * φ b) (f g : M → 𝕜) :
    φ * (f ⋆ᵣ₊ g) = (φ * f) ⋆ᵣ₊ (φ * g) := by
  ext v
  simp only [Pi.mul_apply, addRingConvolution_apply]
  rw [← tsum_mul_left]
  refine tsum_congr fun ab => ?_
  have h := hφ ab.val.1 ab.val.2
  rw [mem_addFiber.1 ab.property] at h
  rw [h]
  ring

/-- Convolution preserves summability against a weight that is submultiplicative up to a
constant. -/
theorem summable_weight_addRingConvolution {f g : M → 𝕜} {ω : M → ℝ} {K : ℝ} (hω : ∀ v, 0 ≤ ω v)
    (hmul : ∀ a b, ω (a + b) ≤ K * (ω a * ω b)) (hf : Summable fun v => ω v * ‖f v‖)
    (hg : Summable fun v => ω v * ‖g v‖) (hf' : Summable fun v => ‖f v‖)
    (hg' : Summable fun v => ‖g v‖) : Summable fun v => ω v * ‖(f ⋆ᵣ₊ g) v‖ := by
  have hnorm : ∀ {h : M → 𝕜}, (Summable fun v => ω v * ‖h v‖) →
      Summable fun v => ‖ω v * ‖h v‖‖ := fun {h} hh =>
    hh.congr fun v => (Real.norm_of_nonneg (mul_nonneg (hω v) (norm_nonneg _))).symm
  refine ((hasSum_addRingConvolution (hnorm hf) (hnorm hg)).summable.mul_left K).of_nonneg_of_le
    (fun v => mul_nonneg (hω v) (norm_nonneg _)) fun v => ?_
  have hsum := summable_norm_addFiber hf' hg' v
  have hsum' : Summable fun ab : addFiber v =>
      ω ab.val.1 * ‖f ab.val.1‖ * (ω ab.val.2 * ‖g ab.val.2‖) :=
    (summable_norm_addFiber (hnorm hf) (hnorm hg) v).of_norm
  rw [addRingConvolution_apply, addRingConvolution_apply, ← tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum) (hω v)).trans ?_
  rw [← tsum_mul_left]
  refine (hsum.mul_left _).tsum_le_tsum (fun ab => ?_) (hsum'.mul_left K)
  have h := hmul ab.val.1 ab.val.2
  rw [mem_addFiber.1 ab.property] at h
  rw [norm_mul]
  calc ω v * (‖f ab.val.1‖ * ‖g ab.val.2‖)
      ≤ K * (ω ab.val.1 * ω ab.val.2) * (‖f ab.val.1‖ * ‖g ab.val.2‖) := by
        gcongr
    _ = K * (ω ab.val.1 * ‖f ab.val.1‖ * (ω ab.val.2 * ‖g ab.val.2‖)) := by ring

end Weight

section Group

/-- Convolution commutes with automorphisms of the index monoid. -/
theorem addRingConvolution_comp_addEquiv [AddMonoid M] [NonUnitalNonAssocSemiring 𝕜]
    [TopologicalSpace 𝕜] (σ : M ≃+ M) (f g : M → 𝕜) (v : M) :
    (f ⋆ᵣ₊ g) (σ v) = ((f ∘ σ) ⋆ᵣ₊ (g ∘ σ)) v := by
  let e : addFiber v ≃ addFiber (σ v) :=
    (σ.toEquiv.prodCongr σ.toEquiv).subtypeEquiv fun ab => by
      rw [mem_addFiber, mem_addFiber]
      exact ((σ.injective.eq_iff).symm.trans (by rw [map_add]; rfl))
  rw [addRingConvolution_apply, addRingConvolution_apply, ← e.tsum_eq]
  rfl

/-- On a group, a convolution is a sum over the first argument. -/
theorem addRingConvolution_eq_tsum_sub [AddCommGroup M] [NonUnitalNonAssocSemiring 𝕜]
    [TopologicalSpace 𝕜] (f g : M → 𝕜) (v : M) :
    (f ⋆ᵣ₊ g) v = ∑' a, f a * g (v - a) := by
  let e : M ≃ addFiber v :=
    { toFun := fun a => ⟨(a, v - a), mem_addFiber.2 (add_sub_cancel a v)⟩
      invFun := fun ab => ab.val.1
      left_inv := fun a => rfl
      right_inv := by
        rintro ⟨⟨a, b⟩, hab⟩
        obtain rfl : a + b = v := mem_addFiber.1 hab
        simp }
  rw [addRingConvolution_apply, ← e.tsum_eq]
  rfl

/-- On `ℕ × G`, a convolution is a sum over the first argument, restricted by the height. -/
theorem addRingConvolution_nat_prod {G : Type*} [AddCommGroup G] [NonUnitalNonAssocSemiring 𝕜]
    [TopologicalSpace 𝕜] (f g : ℕ × G → 𝕜) (n : ℕ) (y : G) :
    (f ⋆ᵣ₊ g) (n, y) = ∑' a : ℕ × G, if a.1 ≤ n then f a * g (n - a.1, y - a.2) else 0 := by
  let i : addFiber (n, y) → ℕ × G := fun ab => ab.val.1
  have hi : Function.Injective i := by
    rintro ⟨⟨⟨k, z⟩, l, z'⟩, h⟩ ⟨⟨⟨k', t⟩, l', t'⟩, h'⟩ hab
    obtain ⟨rfl, rfl⟩ : k = k' ∧ z = t := Prod.ext_iff.1 hab
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (mem_addFiber.1 h)
    obtain ⟨h1', h2'⟩ := Prod.ext_iff.1 (mem_addFiber.1 h')
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2 h1' h2'
    obtain rfl : l = l' := by omega
    obtain rfl : z' = t' := add_left_cancel (h2.trans h2'.symm)
    rfl
  rw [addRingConvolution_apply, ← hi.tsum_eq (f := fun a : ℕ × G =>
    if a.1 ≤ n then f a * g (n - a.1, y - a.2) else 0)]
  · refine tsum_congr fun ⟨⟨⟨k, z⟩, l, z'⟩, h⟩ => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (mem_addFiber.1 h)
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    subst h1 h2
    simp [i]
  · intro a ha
    have hle : a.1 ≤ n := by
      by_contra hlt
      exact ha (ite_eq_right hlt)
    exact ⟨⟨(a, (n - a.1, y - a.2)), mem_addFiber.2
      (Prod.ext (Nat.add_sub_cancel' hle) (add_sub_cancel a.2 y))⟩, rfl⟩

end Group

section Assoc

variable [AddMonoid M] [NormedRing 𝕜] [CompleteSpace 𝕜] {f g h : M → 𝕜}

/-- Convolution of absolutely summable kernels is associative. -/
theorem addRingConvolution_assoc (hf : Summable fun v => ‖f v‖) (hg : Summable fun v => ‖g v‖)
    (hh : Summable fun v => ‖h v‖) : (f ⋆ᵣ₊ g) ⋆ᵣ₊ h = f ⋆ᵣ₊ (g ⋆ᵣ₊ h) := by
  have hgh : Summable fun t : M × M => ‖g t.1 * h t.2‖ := Summable.mul_norm hg hh
  have habs := Summable.mul_norm (g := fun t : M × M => g t.1 * h t.2) hf hgh
  ext v
  -- both sides sum `f a * (g b * h c)` over the triples with `a + b + c = v`
  let l : (Σ p : addFiber v, addFiber p.val.1) → M × M × M := fun q =>
    (q.2.val.1, q.2.val.2, q.1.val.2)
  let r : (Σ p : addFiber v, addFiber p.val.2) → M × M × M := fun q =>
    (q.1.val.1, q.2.val.1, q.2.val.2)
  let e : (Σ p : addFiber v, addFiber p.val.1) ≃ (Σ p : addFiber v, addFiber p.val.2) :=
    { toFun := fun q => ⟨⟨(q.2.val.1, q.2.val.2 + q.1.val.2), mem_addFiber.2 (by
          rw [← add_assoc, mem_addFiber.1 q.2.property, mem_addFiber.1 q.1.property])⟩,
        ⟨(q.2.val.2, q.1.val.2), mem_addFiber.2 rfl⟩⟩
      invFun := fun q => ⟨⟨(q.1.val.1 + q.2.val.1, q.2.val.2), mem_addFiber.2 (by
          rw [add_assoc, mem_addFiber.1 q.2.property, mem_addFiber.1 q.1.property])⟩,
        ⟨(q.1.val.1, q.2.val.1), mem_addFiber.2 rfl⟩⟩
      left_inv := by
        rintro ⟨⟨⟨p, c⟩, hp⟩, ⟨a, b⟩, hab⟩
        obtain rfl : a + b = p := mem_addFiber.1 hab
        rfl
      right_inv := by
        rintro ⟨⟨⟨a, p⟩, hp⟩, ⟨b, c⟩, hbc⟩
        obtain rfl : b + c = p := mem_addFiber.1 hbc
        rfl }
  have hl : Function.Injective l := by
    rintro ⟨⟨⟨p, c⟩, hp⟩, ⟨a, b⟩, hab⟩ ⟨⟨⟨p', c'⟩, hp'⟩, ⟨a', b'⟩, hab'⟩ hq
    obtain rfl : a + b = p := mem_addFiber.1 hab
    obtain rfl : a' + b' = p' := mem_addFiber.1 hab'
    simp only [l, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl, rfl⟩ := hq
    rfl
  have hsl : Summable fun q => ‖f (l q).1 * (g (l q).2.1 * h (l q).2.2)‖ := habs.comp_injective hl
  have hsr : Summable fun q => ‖f (r q).1 * (g (r q).2.1 * h (r q).2.2)‖ := by
    rw [← e.summable_iff]
    exact hsl
  calc ((f ⋆ᵣ₊ g) ⋆ᵣ₊ h) v
      = ∑' p : addFiber v, ∑' ab : addFiber p.val.1, f ab.val.1 * (g ab.val.2 * h p.val.2) := by
        rw [addRingConvolution_apply]
        refine tsum_congr fun p => ?_
        rw [addRingConvolution_apply,
          ← (summable_norm_addFiber hf hg p.val.1).of_norm.tsum_mul_right]
        exact tsum_congr fun ab => mul_assoc _ _ _
    _ = ∑' q, f (l q).1 * (g (l q).2.1 * h (l q).2.2) := (hsl.of_norm.tsum_sigma).symm
    _ = ∑' q, f (r q).1 * (g (r q).2.1 * h (r q).2.2) :=
        e.tsum_eq fun q => f (r q).1 * (g (r q).2.1 * h (r q).2.2)
    _ = ∑' p : addFiber v, ∑' bc : addFiber p.val.2, f p.val.1 * (g bc.val.1 * h bc.val.2) :=
        hsr.of_norm.tsum_sigma
    _ = (f ⋆ᵣ₊ (g ⋆ᵣ₊ h)) v := by
        rw [addRingConvolution_apply]
        refine tsum_congr fun p => ?_
        rw [addRingConvolution_apply,
          ← (summable_norm_addFiber hg hh p.val.2).of_norm.tsum_mul_left]

end Assoc

section Pow

variable [AddMonoid M] [DecidableEq M]

/-- The convolution powers of a kernel; the zeroth power is the unit mass at zero. -/
noncomputable def convPow [Semiring 𝕜] [TopologicalSpace 𝕜] (f : M → 𝕜) : ℕ → M → 𝕜
  | 0 => Pi.single 0 1
  | j + 1 => f ⋆ᵣ₊ convPow f j

@[simp]
theorem convPow_zero [Semiring 𝕜] [TopologicalSpace 𝕜] (f : M → 𝕜) :
    convPow f 0 = Pi.single 0 1 := rfl

theorem convPow_succ [Semiring 𝕜] [TopologicalSpace 𝕜] (f : M → 𝕜) (j : ℕ) :
    convPow f (j + 1) = f ⋆ᵣ₊ convPow f j := rfl

variable [NormedRing 𝕜] {f : M → 𝕜}

/-- Convolution powers of an absolutely summable kernel are absolutely summable. -/
theorem summable_norm_convPow (hf : Summable fun v => ‖f v‖) (j : ℕ) :
    Summable fun v => ‖convPow f j v‖ := by
  induction j with
  | zero =>
    refine summable_of_ne_finset_zero (s := {0}) fun v hv => ?_
    simp [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hv)]
  | succ j ih => exact summable_norm_addRingConvolution hf ih

end Pow

end Percolation
