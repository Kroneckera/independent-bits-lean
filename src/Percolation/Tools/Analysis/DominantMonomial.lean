/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# A dominant monomial of a polynomial in two variables

Outline: `GUIDE.md` §10.8, the bond laws of three terminals are not semialgebraic.

`MvPolynomial.eventually_eval_ne_zero_of_tendsto`: a nonzero polynomial `P` in two variables does
not vanish at `(δ, δ ℓ)` along a filter on which `δ ≠ 0`, `ℓ → ∞` and `δ ℓ ^ d → 0` for every `d`.
Among the monomials `δ ^ i τ ^ j` of `P` of least total degree `k` the one with the largest
`j = j₀` dominates: divided by `δ ^ k ℓ ^ j₀` every other monomial tends to `0`.
-/

@[expose] public section

open MvPolynomial Filter Topology Asymptotics

/-- Evaluation at `(x, x y)`: the monomial `s` contributes
`P.coeff s * (x ^ (s 0 + s 1) * y ^ s 1)`. -/
private theorem eval_pair_eq_sum (P : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    eval ![x, x * y] P = ∑ s ∈ P.support, P.coeff s * (x ^ (s 0 + s 1) * y ^ s 1) := by
  rw [eval_eq']
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  ring

/-- A term with the same power `δ ^ k` and a smaller power `ℓ ^ p < ℓ ^ j` is `o` of
`δ ^ k ℓ ^ j`. -/
private theorem isLittleO_pair_of_lt {ι : Type*} {l : Filter ι} {δ ℓ : ι → ℝ}
    (hℓ : Tendsto ℓ l atTop) (c : ℝ) {k p j : ℕ} (hpj : p < j) :
    (fun i => c * (δ i ^ k * ℓ i ^ p)) =o[l] (fun i => δ i ^ k * ℓ i ^ j) :=
  ((isBigO_refl (fun i => δ i ^ k) l).mul_isLittleO
    ((isLittleO_pow_pow_atTop_of_lt hpj).comp_tendsto hℓ)).const_mul_left c

/-- A term of total degree `k + (r + 1)` is `o` of `δ ^ k ℓ ^ j`, since `δ ^ r * (δ ℓ ^ p) → 0`
and `1 ≤ ℓ ^ j` eventually. -/
private theorem isLittleO_pair_of_succ {ι : Type*} {l : Filter ι} {δ ℓ : ι → ℝ} (c : ℝ)
    (k r p j : ℕ) (hδ : Tendsto δ l (𝓝 0)) (hℓ : Tendsto ℓ l atTop)
    (hδℓ : Tendsto (fun i => δ i * ℓ i ^ p) l (𝓝 0)) :
    (fun i => c * (δ i ^ (k + (r + 1)) * ℓ i ^ p)) =o[l] (fun i => δ i ^ k * ℓ i ^ j) := by
  have hbr : Tendsto (fun i => δ i ^ r * (δ i * ℓ i ^ p)) l (𝓝 0) := by
    have h := (hδ.pow r).mul hδℓ
    rwa [mul_zero] at h
  have hbig : (fun _ : ι => (1 : ℝ)) =O[l] (fun i => ℓ i ^ j) :=
    IsBigO.of_bound 1 <| (hℓ.eventually_ge_atTop 1).mono fun i hi => by
      have h1 : (1 : ℝ) ≤ ℓ i ^ j := one_le_pow₀ hi
      rw [norm_one, one_mul, Real.norm_of_nonneg (zero_le_one.trans h1)]
      exact h1
  have hstep := ((isLittleO_one_iff ℝ).mpr hbr).trans_isBigO hbig
  have hfin := ((isBigO_refl (fun i => δ i ^ k) l).mul_isLittleO hstep).const_mul_left c
  have heq : (fun i => c * (δ i ^ (k + (r + 1)) * ℓ i ^ p)) =
      fun i => c * (δ i ^ k * (δ i ^ r * (δ i * ℓ i ^ p))) := by
    funext i; ring
  rw [heq]
  exact hfin

/-- **Dominant monomial**: a nonzero real polynomial `P` in two variables does not vanish at
`(δ, δ ℓ)` eventually along a filter on which `δ ≠ 0`, `ℓ → ∞` and `δ ℓ ^ d → 0` for every `d`.
Among the monomials of least total degree `k` the one with the largest power `j₀` of the second
variable dominates the others after division by `δ ^ k ℓ ^ j₀`. -/
theorem MvPolynomial.eventually_eval_ne_zero_of_tendsto {ι : Type*} {l : Filter ι}
    {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0) {δ ℓ : ι → ℝ} (hδ : ∀ᶠ i in l, δ i ≠ 0)
    (hℓ : Tendsto ℓ l atTop) (hδℓ : ∀ d : ℕ, Tendsto (fun i => δ i * ℓ i ^ d) l (𝓝 0)) :
    ∀ᶠ i in l, eval ![δ i, δ i * ℓ i] P ≠ 0 := by
  have hδ0 : Tendsto δ l (𝓝 0) := (hδℓ 0).congr fun i => by simp
  have hne : P.support.Nonempty :=
    Finset.ne_empty_iff_nonempty.mp fun h => hP (MvPolynomial.support_eq_empty.mp h)
  -- a monomial of least total degree, then the one with the largest `ℓ`-power among those
  obtain ⟨s₁, hs₁, hmin⟩ := P.support.exists_min_image (fun s => s 0 + s 1) hne
  obtain ⟨s₀, hs₀, hmax⟩ := (P.support.filter fun s => s 0 + s 1 = s₁ 0 + s₁ 1).exists_max_image
    (fun s => s 1) ⟨s₁, Finset.mem_filter.mpr ⟨hs₁, rfl⟩⟩
  obtain ⟨hs₀P, hdeg₀⟩ : s₀ ∈ P.support ∧ s₀ 0 + s₀ 1 = s₁ 0 + s₁ 1 := Finset.mem_filter.mp hs₀
  have hcase : ∀ s ∈ P.support.erase s₀, (s 0 + s 1 = s₀ 0 + s₀ 1 ∧ s 1 < s₀ 1) ∨
      ∃ r : ℕ, s 0 + s 1 = s₀ 0 + s₀ 1 + (r + 1) := by
    intro s hs
    obtain ⟨hne', hsP⟩ := Finset.mem_erase.mp hs
    have hk : s₁ 0 + s₁ 1 ≤ s 0 + s 1 := hmin s hsP
    rcases hk.eq_or_lt with heq | hlt
    · left
      have hdeg : s 0 + s 1 = s₁ 0 + s₁ 1 := by omega
      have hm : s 1 ≤ s₀ 1 := hmax s (Finset.mem_filter.mpr ⟨hsP, hdeg⟩)
      refine ⟨by omega, lt_of_le_of_ne hm fun h1 => hne' ?_⟩
      have h0 : s 0 = s₀ 0 := by omega
      exact Finsupp.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
    · right
      exact ⟨s 0 + s 1 - (s₀ 0 + s₀ 1) - 1, by omega⟩
  have hterm : ∀ s ∈ P.support.erase s₀,
      (fun i => P.coeff s * (δ i ^ (s 0 + s 1) * ℓ i ^ s 1)) =o[l]
        (fun i => δ i ^ (s₀ 0 + s₀ 1) * ℓ i ^ s₀ 1) := by
    intro s hs
    rcases hcase s hs with ⟨hdeg, hlt⟩ | ⟨r, hr⟩
    · rw [hdeg]
      exact isLittleO_pair_of_lt hℓ _ hlt
    · rw [hr]
      exact isLittleO_pair_of_succ _ _ _ _ _ hδ0 hℓ (hδℓ (s 1))
  have hsum : (fun i => ∑ s ∈ P.support.erase s₀, P.coeff s * (δ i ^ (s 0 + s 1) * ℓ i ^ s 1)) =o[l]
      (fun i => δ i ^ (s₀ 0 + s₀ 1) * ℓ i ^ s₀ 1) :=
    IsLittleO.fun_sum hterm
  have heval : ∀ i, eval ![δ i, δ i * ℓ i] P = P.coeff s₀ * (δ i ^ (s₀ 0 + s₀ 1) * ℓ i ^ s₀ 1) +
      ∑ s ∈ P.support.erase s₀, P.coeff s * (δ i ^ (s 0 + s 1) * ℓ i ^ s 1) := fun i => by
    rw [eval_pair_eq_sum, ← Finset.add_sum_erase P.support _ hs₀P]
  have hg : ∀ᶠ i in l, δ i ^ (s₀ 0 + s₀ 1) * ℓ i ^ s₀ 1 ≠ 0 :=
    (hδ.and (hℓ.eventually_gt_atTop 0)).mono fun i hi =>
      mul_ne_zero (pow_ne_zero _ hi.1) (pow_ne_zero _ hi.2.ne')
  have ha : 0 < ‖P.coeff s₀‖ := norm_pos_iff.mpr (MvPolynomial.mem_support_iff.mp hs₀P)
  filter_upwards [hsum.def (half_pos ha), hg] with i hb hgi h0
  rw [heval i, add_comm, ← eq_neg_iff_add_eq_zero] at h0
  rw [h0, norm_neg, norm_mul] at hb
  linarith [mul_pos ha (norm_pos_iff.mpr hgi)]
