/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Renewal.GeneratingFunction

/-!
# Constructing renewal kernels and renewal equations

Outline: `GUIDE.md` §1.15.

* `Percolation.Renewal.IsRenewalKernel.of_symmetric`: a probability kernel with moments that is
  invariant under signed permutations of the displacement coordinates and charges `(1, 0)` and some
  `(n, e_i)` for every `i` is a renewal kernel.
* `Percolation.Renewal.IsRenewalKernel.exists_eq_add_conv`: the pair of equations
  `F = D + E ⋆ᵣ₊ H`, `H = P + f ⋆ᵣ₊ H` with even kernels gives one renewal equation
  `F = w + f ⋆ᵣ₊ F` with an even `w` of total mass `(∑ E) (∑ P)`.
-/

@[expose] public section

open DiscreteConvolution Finset

namespace Percolation.Renewal

variable {ι : Type*} [Fintype ι]

section Moments

variable {g : ℕ × (ι → ℤ) → ℝ} {r : ℝ}

/-- A kernel with moments is absolutely summable. -/
theorem summable_norm_of_moment (hr : 1 ≤ r) (hg : Summable fun v => momentWeight r v * ‖g v‖) :
    Summable fun v => ‖g v‖ := by
  simpa using summable_pow_mul_norm_of_moment zero_le_one hr hg

/-- Products of two coordinates of the displacement are summable against a kernel with moments. -/
theorem summable_mul_coord_mul_coord (hr : 1 ≤ r)
    (hg : Summable fun v => momentWeight r v * ‖g v‖) (i j : ι) :
    Summable fun v => g v * ((v.2 i : ℝ) * v.2 j) := by
  refine .of_norm (hg.of_nonneg_of_le (fun v => norm_nonneg _) fun v => ?_)
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hi := single_le_sum (f := fun k => (v.2 k : ℝ) ^ 2) (fun k _ => sq_nonneg _) (mem_univ i)
  have hj := single_le_sum (f := fun k => (v.2 k : ℝ) ^ 2) (fun k _ => sq_nonneg _) (mem_univ j)
  have h1 : |(v.2 i : ℝ) * v.2 j| ≤ ∑ k, (v.2 k : ℝ) ^ 2 := by
    have h := two_mul_le_add_sq |(v.2 i : ℝ)| |(v.2 j : ℝ)|
    rw [sq_abs, sq_abs] at h
    rw [abs_mul]
    linarith
  calc ‖(v.2 i : ℝ) * v.2 j‖ ≤ 1 * (1 + ∑ k, (v.2 k : ℝ) ^ 2) ^ 2 := by
        rw [one_mul]
        exact h1.trans (sq_norm_le_transverse _)
    _ ≤ momentWeight r v := mul_le_mul_of_nonneg_right (one_le_pow₀ hr) (sq_nonneg _)

omit [Fintype ι] in
/-- Convolution preserves evenness in the displacement. -/
theorem addRingConvolution_neg_snd {g h : ℕ × (ι → ℤ) → ℝ} (hg : ∀ n y, g (n, -y) = g (n, y))
    (hh : ∀ n y, h (n, -y) = h (n, y)) (n : ℕ) (y : ι → ℤ) :
    (g ⋆ᵣ₊ h) (n, -y) = (g ⋆ᵣ₊ h) (n, y) := by
  let σ : ℕ × (ι → ℤ) ≃+ ℕ × (ι → ℤ) := (AddEquiv.refl ℕ).prodCongr (AddEquiv.neg _)
  have h1 := addRingConvolution_comp_addEquiv σ g h (n, y)
  rwa [show g ∘ σ = g from funext fun v => hg v.1 v.2,
    show h ∘ σ = h from funext fun v => hh v.1 v.2] at h1

end Moments

section Symmetric

variable {f : ℕ × (ι → ℤ) → ℝ}

omit [Fintype ι] in
/-- A kernel that is invariant under sign changes of the coordinates is even. -/
private theorem neg_snd_of_update_neg [Finite ι] [DecidableEq ι]
    (hneg : ∀ i n y, f (n, Function.update y i (-y i)) = f (n, y)) (n : ℕ) (y : ι → ℤ) :
    f (n, -y) = f (n, y) := by
  cases nonempty_fintype ι
  have h : ∀ s : Finset ι, f (n, fun i => if i ∈ s then -y i else y i) = f (n, y) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [← ih, ← hneg j n fun i => if i ∈ s then -y i else y i]
      congr 2
      ext i
      rcases eq_or_ne i j with rfl | hij
      · simp [hj]
      · simp [hij]
  simpa using! h univ

omit [Fintype ι] in
/-- Invariance under a sign change of the coordinate `i` makes the covariances with the other
coordinates vanish. -/
private theorem tsum_mul_coord_mul_coord_eq_zero [DecidableEq ι] {i j : ι}
    (hneg : ∀ n y, f (n, Function.update y i (-y i)) = f (n, y)) (hij : i ≠ j) :
    ∑' v, f v * ((v.2 i : ℝ) * v.2 j) = 0 := by
  let e : ℕ × (ι → ℤ) ≃ ℕ × (ι → ℤ) := (Equiv.refl ℕ).prodCongr
    (Function.Involutive.toPerm (fun y : ι → ℤ => Function.update y i (-y i)) fun y => by simp)
  have h := e.tsum_eq fun v => f v * ((v.2 i : ℝ) * v.2 j)
  have h' : ∀ v, f (e v) * (((e v).2 i : ℝ) * (e v).2 j) = -(f v * ((v.2 i : ℝ) * v.2 j)) := by
    rintro ⟨n, y⟩
    change f (n, Function.update y i (-y i)) * ((Function.update y i (-y i) i : ℝ) *
      Function.update y i (-y i) j) = _
    rw [hneg, Function.update_self, Function.update_of_ne hij.symm]
    push_cast
    ring
  simp_rw [h', tsum_neg] at h
  exact neg_eq_self.1 h

omit [Fintype ι] in
/-- Invariance under a transposition of the coordinates makes their variances equal. -/
private theorem tsum_mul_sq_coord_eq [DecidableEq ι] {i j : ι}
    (hswap : ∀ n (y : ι → ℤ), f (n, y ∘ Equiv.swap i j) = f (n, y)) :
    ∑' v, f v * (v.2 i : ℝ) ^ 2 = ∑' v, f v * (v.2 j : ℝ) ^ 2 := by
  let e : ℕ × (ι → ℤ) ≃ ℕ × (ι → ℤ) := (Equiv.refl ℕ).prodCongr
    (Function.Involutive.toPerm (fun y : ι → ℤ => y ∘ Equiv.swap i j) fun y => by ext; simp)
  rw [← e.tsum_eq]
  refine tsum_congr fun ⟨n, y⟩ => ?_
  change f (n, y ∘ Equiv.swap i j) * (y (Equiv.swap i j i) : ℝ) ^ 2 = _
  rw [hswap, Equiv.swap_apply_left]

/-- Isotropy: the variance of `θ · y` for a kernel with uncorrelated coordinates of variance
`κ`. -/
private theorem hasSum_mul_sq_phase [DecidableEq ι] {κ : ℝ}
    (h : ∀ i j, HasSum (fun v => f v * ((v.2 i : ℝ) * v.2 j)) (if i = j then κ else 0))
    (θ : ι → ℝ) : HasSum (fun v => f v * phase θ v.2 ^ 2) (κ * ∑ i, θ i ^ 2) := by
  convert hasSum_sum (s := univ) fun i _ => hasSum_sum (s := univ) fun j _ =>
    (h i j).mul_left (θ i * θ j) using 1
  · ext v
    rw [phase, sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  · simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring

omit [Fintype ι] in
/-- A kernel that charges `(1, 0)` and some `(n, e_i)` for every `i` is aperiodic. -/
private theorem closure_support_eq_top [Finite ι] [DecidableEq ι] (h₁ : f (1, 0) ≠ 0)
    (h₂ : ∀ i, ∃ n, f (n, Pi.single i 1) ≠ 0) :
    AddSubgroup.closure
      ((fun v : ℕ × (ι → ℤ) => ((v.1 : ℤ), v.2)) '' Function.support f) = ⊤ := by
  cases nonempty_fintype ι
  set S := AddSubgroup.closure
    ((fun v : ℕ × (ι → ℤ) => ((v.1 : ℤ), v.2)) '' Function.support f)
  have hmem : ∀ v : ℕ × (ι → ℤ), f v ≠ 0 → ((v.1 : ℤ), v.2) ∈ S := fun v hv =>
    AddSubgroup.subset_closure ⟨v, hv, rfl⟩
  have hheight : ∀ n : ℤ, (n, (0 : ι → ℤ)) ∈ S := fun n => by
    simpa using S.zsmul_mem (hmem (1, 0) h₁) n
  have hunit : ∀ i, ((0 : ℤ), (Pi.single i 1 : ι → ℤ)) ∈ S := fun i => by
    obtain ⟨n, hn⟩ := h₂ i
    simpa using S.sub_mem (hmem _ hn) (hheight n)
  refine (AddSubgroup.eq_top_iff' S).2 fun ⟨n, y⟩ => ?_
  have hy : ((0 : ℤ), y) ∈ S := by
    convert S.sum_mem (t := univ) fun i _ => S.zsmul_mem (hunit i) (y i) using 1
    ext i
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Pi.single_apply]
  simpa using S.add_mem (hheight n) hy

end Symmetric

namespace IsRenewalKernel

variable {f D E P H F : ℕ × (ι → ℤ) → ℝ} {r κ : ℝ}

/-- **Reduction of a two-step renewal equation**: if `F = D + E ⋆ᵣ₊ H` and `H = P + f ⋆ᵣ₊ H` with a
renewal kernel `f` and even kernels `D`, `E`, `P` with moments, then `F = w + f ⋆ᵣ₊ F` for an even
kernel `w` with moments and total mass `(∑ E) (∑ P)`. -/
theorem exists_eq_add_conv (hf : IsRenewalKernel f r κ)
    (hD : Summable fun v => momentWeight r v * ‖D v‖)
    (hE : Summable fun v => momentWeight r v * ‖E v‖)
    (hP : Summable fun v => momentWeight r v * ‖P v‖) (hDeven : ∀ n y, D (n, -y) = D (n, y))
    (hEeven : ∀ n y, E (n, -y) = E (n, y)) (hPeven : ∀ n y, P (n, -y) = P (n, y))
    (hR : H = P + f ⋆ᵣ₊ H) (hF : F = D + E ⋆ᵣ₊ H) :
    ∃ w : ℕ × (ι → ℤ) → ℝ, (Summable fun v => momentWeight r v * ‖w v‖) ∧
      (∀ n y, w (n, -y) = w (n, y)) ∧ ∑' v, w v = (∑' v, E v) * ∑' v, P v ∧
      F = w + f ⋆ᵣ₊ F := by
  have hr1 := hf.one_lt.le
  have hr := hf.r_nonneg
  have hf' := summable_norm_of_moment hr1 hf.summable_moment
  have hD' := summable_norm_of_moment hr1 hD
  have hE' := summable_norm_of_moment hr1 hE
  have hP' := summable_norm_of_moment hr1 hP
  have hfD := summable_weight_addRingConvolution (momentWeight_nonneg hr) (momentWeight_add_le hr)
    hf.summable_moment hD hf' hD'
  have hEP := summable_weight_addRingConvolution (momentWeight_nonneg hr) (momentWeight_add_le hr)
    hE hP hE' hP'
  refine ⟨D - f ⋆ᵣ₊ D + E ⋆ᵣ₊ P, ?_, fun n y => ?_, ?_,
    eq_add_conv_of_two_step hf.nonneg hf.height_zero hf.hasSum_one.summable hf.hasSum_one.tsum_eq.le
      hP' hE' hD' hR hF⟩
  · refine ((hD.add hfD).add hEP).of_nonneg_of_le
      (fun v => mul_nonneg (momentWeight_nonneg hr v) (norm_nonneg _)) fun v => ?_
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (momentWeight_nonneg hr v)
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  · rw [Pi.add_apply, Pi.sub_apply, Pi.add_apply, Pi.sub_apply, hDeven,
      addRingConvolution_neg_snd hf.even hDeven, addRingConvolution_neg_snd hEeven hPeven]
  · have h1 := hasSum_addRingConvolution hf' hD'
    have h2 := hasSum_addRingConvolution hE' hP'
    rw [hf.hasSum_one.tsum_eq, one_mul] at h1
    have h3 := (hD'.of_norm.hasSum.sub h1).add h2
    rw [sub_self, zero_add] at h3
    exact h3.tsum_eq

/-- **Renewal kernels from the symmetries of the lattice.** A probability kernel with moments that
is invariant under sign changes and transpositions of the displacement coordinates, and that charges
`(1, 0)` and, for every `i`, some `(n, e_i)`, is a renewal kernel. The variance is that of any
coordinate `i₀`. -/
theorem of_symmetric [DecidableEq ι] (i₀ : ι) (hf0 : ∀ v, 0 ≤ f v) (hf1 : ∀ y, f (0, y) = 0)
    (hsum : HasSum f 1) (hr : 1 < r) (hmom : Summable fun v => momentWeight r v * ‖f v‖)
    (hneg : ∀ i n y, f (n, Function.update y i (-y i)) = f (n, y))
    (hswap : ∀ i j n (y : ι → ℤ), f (n, y ∘ Equiv.swap i j) = f (n, y)) (h₁ : f (1, 0) ≠ 0)
    (h₂ : ∀ i, ∃ n, f (n, Pi.single i 1) ≠ 0) :
    IsRenewalKernel f r (∑' v, f v * (v.2 i₀ : ℝ) ^ 2) where
  nonneg := hf0
  height_zero := hf1
  hasSum_one := hsum
  one_lt := hr
  summable_moment := hmom
  even := neg_snd_of_update_neg hneg
  hasSum_sq_phase := hasSum_mul_sq_phase fun i j => by
    convert (summable_mul_coord_mul_coord hr.le hmom i j).hasSum using 1
    split_ifs with hij
    · subst hij
      simp_rw [← sq]
      exact tsum_mul_sq_coord_eq (hswap i₀ i)
    · exact (tsum_mul_coord_mul_coord_eq_zero (hneg i) hij).symm
  closure_support := closure_support_eq_top h₁ h₂

end IsRenewalKernel

end Percolation.Renewal
