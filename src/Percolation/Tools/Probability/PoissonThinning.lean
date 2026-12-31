/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.PoissonPalm

/-!
# Superposition and restriction of Poisson counts

The sum of two independent count vectors has the sum of their intensities. We also
compute the first two score derivatives of count expectations.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology

namespace ProbabilityTheory

variable {E : Type*} [Fintype E]

/-- Box sum of products of Poisson weights: `∑_{k ≤ N} w_a(k) w_b(N - k) = w_{a+b}(N)`. -/
private theorem poissonWeight_conv_box [DecidableEq E] (a b : ℝ) (r : E → ℝ) (N : E → ℕ) :
    ∑ k ∈ Fintype.piFinset (fun e => Finset.range (N e + 1)),
      poissonWeight a r k * poissonWeight b r (N - k) = poissonWeight (a + b) r N := by
  unfold poissonWeight
  calc ∑ k ∈ Fintype.piFinset (fun e => Finset.range (N e + 1)),
        (∏ e, Real.exp (-(a * r e)) * (a * r e) ^ (k e) / ((k e).factorial : ℝ)) *
          ∏ e, Real.exp (-(b * r e)) * (b * r e) ^ ((N - k) e) / (((N - k) e).factorial : ℝ)
      = ∑ k ∈ Fintype.piFinset (fun e => Finset.range (N e + 1)), ∏ e,
          ((Real.exp (-(a * r e)) * (a * r e) ^ (k e) / ((k e).factorial : ℝ)) *
            (Real.exp (-(b * r e)) * (b * r e) ^ (N e - k e) / ((N e - k e).factorial : ℝ))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.prod_mul_distrib]
        rfl
    _ = ∏ e, ∑ j ∈ Finset.range (N e + 1),
          (Real.exp (-(a * r e)) * (a * r e) ^ j / (j.factorial : ℝ)) *
            (Real.exp (-(b * r e)) * (b * r e) ^ (N e - j) / ((N e - j).factorial : ℝ)) :=
        (Finset.prod_univ_sum (fun e => Finset.range (N e + 1)) (fun e j =>
          (Real.exp (-(a * r e)) * (a * r e) ^ j / (j.factorial : ℝ)) *
            (Real.exp (-(b * r e)) * (b * r e) ^ (N e - j) / ((N e - j).factorial : ℝ)))).symm
    _ = ∏ e, Real.exp (-((a + b) * r e)) * ((a + b) * r e) ^ (N e) / ((N e).factorial : ℝ) := by
        refine Finset.prod_congr rfl fun e _ => ?_
        rw [sum_range_poisson_conv, add_mul]

/-- **Poisson thinning / superposition**: summing two independent Poisson count vectors of levels
`a` and `b` yields a Poisson count vector of level `a + b`. -/
theorem poissonExp_thinning {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {f : (E → ℕ) → ℝ} (hf : PolyGrowth f) :
    poissonExp a r (fun k₁ => poissonExp b r fun k₂ => f (k₁ + k₂)) =
      poissonExp (a + b) r f := by
  classical
  obtain ⟨C, d, hC, hfb⟩ := hf
  -- reindex the inner sum by `N = k₁ + k₂`
  have hre : ∀ k₁ : E → ℕ, poissonExp b r (fun k₂ => f (k₁ + k₂)) =
      ∑' N, (if k₁ ≤ N then poissonWeight b r (N - k₁) * f N else 0) := by
    intro k₁
    unfold poissonExp
    have hg : Function.Injective fun k₂ : E → ℕ => k₁ + k₂ := add_right_injective k₁
    have hsupp : Function.support
        (fun N : E → ℕ => if k₁ ≤ N then poissonWeight b r (N - k₁) * f N else 0) ⊆
        Set.range fun k₂ : E → ℕ => k₁ + k₂ := by
      intro N hN
      rw [Function.mem_support] at hN
      have hle : k₁ ≤ N := by
        by_contra h
        exact hN (by simp [h])
      exact ⟨N - k₁, funext fun e => by
        simp only [Pi.add_apply, Pi.sub_apply]
        exact Nat.add_sub_of_le (hle e)⟩
    rw [← hg.tsum_eq hsupp]
    refine tsum_congr fun k₂ => ?_
    have hle : k₁ ≤ k₁ + k₂ := Pi.le_def.mpr fun e => Nat.le_add_right _ _
    have hsub : k₁ + k₂ - k₁ = k₂ := funext fun e => by
      simp only [Pi.add_apply, Pi.sub_apply, Nat.add_sub_cancel_left]
    simp only [hle, hsub, ↓reduceIte]
  -- summability of the pair family
  have hg1 : Summable fun k : E → ℕ => poissonWeight a r k * (1 + ∑ e, (k e : ℝ)) ^ d :=
    summable_poissonWeight_mul_of_polyGrowth ha hr (polyGrowth_one_add_sum_pow d)
  have hg2 : Summable fun k : E → ℕ => poissonWeight b r k * (1 + ∑ e, (k e : ℝ)) ^ d :=
    summable_poissonWeight_mul_of_polyGrowth hb hr (polyGrowth_one_add_sum_pow d)
  have hprod := summable_mul_of_summable_norm (f := fun k : E → ℕ =>
      poissonWeight a r k * (1 + ∑ e, (k e : ℝ)) ^ d)
    (g := fun k : E → ℕ => poissonWeight b r k * (1 + ∑ e, (k e : ℝ)) ^ d)
    (by simpa [Real.norm_eq_abs] using hg1.abs) (by simpa [Real.norm_eq_abs] using hg2.abs)
  have hbd : ∀ p : (E → ℕ) × (E → ℕ),
      ‖poissonWeight a r p.1 * poissonWeight b r p.2 * f (p.1 + p.2)‖ ≤
        C * ((poissonWeight a r p.1 * (1 + ∑ e, (p.1 e : ℝ)) ^ d) *
          (poissonWeight b r p.2 * (1 + ∑ e, (p.2 e : ℝ)) ^ d)) := by
    intro p
    have hA : 0 ≤ ∑ e, (p.1 e : ℝ) := Finset.sum_nonneg fun e _ => Nat.cast_nonneg _
    have hB : 0 ≤ ∑ e, (p.2 e : ℝ) := Finset.sum_nonneg fun e _ => Nat.cast_nonneg _
    have hsumadd : ∑ e, (((p.1 + p.2) e : ℕ) : ℝ) = ∑ e, (p.1 e : ℝ) + ∑ e, (p.2 e : ℝ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by simp
    have hpow : (1 + ∑ e, (((p.1 + p.2) e : ℕ) : ℝ)) ^ d ≤
        (1 + ∑ e, (p.1 e : ℝ)) ^ d * (1 + ∑ e, (p.2 e : ℝ)) ^ d := by
      rw [← mul_pow, hsumadd]
      exact pow_le_pow_left₀ (by linarith) (by nlinarith) d
    have hf' : |f (p.1 + p.2)| ≤ C * (1 + ∑ e, (p.1 e : ℝ)) ^ d * (1 + ∑ e, (p.2 e : ℝ)) ^ d := by
      have h1 := hfb (p.1 + p.2)
      have h2 : C * (1 + ∑ e, (((p.1 + p.2) e : ℕ) : ℝ)) ^ d ≤
          C * ((1 + ∑ e, (p.1 e : ℝ)) ^ d * (1 + ∑ e, (p.2 e : ℝ)) ^ d) :=
        mul_le_mul_of_nonneg_left hpow hC
      exact h1.trans (h2.trans (le_of_eq (mul_assoc _ _ _).symm))
    have hPa := poissonWeight_nonneg ha hr p.1
    have hPb := poissonWeight_nonneg hb hr p.2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hPa, abs_of_nonneg hPb]
    calc poissonWeight a r p.1 * poissonWeight b r p.2 * |f (p.1 + p.2)|
        ≤ poissonWeight a r p.1 * poissonWeight b r p.2 *
            (C * (1 + ∑ e, (p.1 e : ℝ)) ^ d * (1 + ∑ e, (p.2 e : ℝ)) ^ d) :=
          mul_le_mul_of_nonneg_left hf' (mul_nonneg hPa hPb)
      _ = C * ((poissonWeight a r p.1 * (1 + ∑ e, (p.1 e : ℝ)) ^ d) *
          (poissonWeight b r p.2 * (1 + ∑ e, (p.2 e : ℝ)) ^ d)) := by ring
  have hsum : Summable fun p : (E → ℕ) × (E → ℕ) =>
      poissonWeight a r p.1 * poissonWeight b r p.2 * f (p.1 + p.2) :=
    Summable.of_norm_bounded (hprod.mul_left C) hbd
  -- the pair family, after the change of variables `(k₁, k₂) ↦ (k₁, k₁ + k₂)`
  set F : (E → ℕ) → (E → ℕ) → ℝ := fun k₁ N =>
    poissonWeight a r k₁ * (if k₁ ≤ N then poissonWeight b r (N - k₁) * f N else 0) with hF
  have hφ : Function.Injective fun p : (E → ℕ) × (E → ℕ) => (p.1, p.1 + p.2) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact Prod.ext h1 (add_left_cancel h2)
  have hzero : ∀ x ∉ Set.range fun p : (E → ℕ) × (E → ℕ) => (p.1, p.1 + p.2),
      Function.uncurry F x = 0 := by
    rintro ⟨k₁, N⟩ hx
    have hle : ¬ k₁ ≤ N := fun h => hx ⟨(k₁, N - k₁), Prod.ext rfl (funext fun e => by
      simp only [Pi.add_apply, Pi.sub_apply]
      exact Nat.add_sub_of_le (h e))⟩
    simp [Function.uncurry_apply_pair, hF, hle]
  have hU : Summable (Function.uncurry F) := by
    refine (hφ.summable_iff hzero).mp ?_
    refine hsum.congr fun p => ?_
    have hle : p.1 ≤ p.1 + p.2 := Pi.le_def.mpr fun e => Nat.le_add_right _ _
    have hsub : p.1 + p.2 - p.1 = p.2 := funext fun e => by
      simp only [Pi.add_apply, Pi.sub_apply, Nat.add_sub_cancel_left]
    simp only [Function.comp_apply, Function.uncurry_apply_pair, hF, hle, hsub, ↓reduceIte]
    ring
  have hbox : ∀ N : E → ℕ, ∑' k₁, (if k₁ ≤ N then poissonWeight a r k₁ *
      poissonWeight b r (N - k₁) else 0) = poissonWeight (a + b) r N := by
    intro N
    rw [tsum_eq_sum (s := Fintype.piFinset fun e => Finset.range (N e + 1))]
    · rw [← poissonWeight_conv_box a b r N]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : k ≤ N := Pi.le_def.mpr fun e => by
        have := (Fintype.mem_piFinset.mp hk) e
        rw [Finset.mem_range] at this
        omega
      simp only [hkN, ↓reduceIte]
    · intro k hk
      have hkN : ¬ k ≤ N := by
        intro hle
        apply hk
        rw [Fintype.mem_piFinset]
        intro e
        rw [Finset.mem_range]
        have := Pi.le_def.mp hle e
        omega
      simp only [hkN, ↓reduceIte]
  have hfin : ∀ N : E → ℕ, ∑' k₁, F k₁ N = f N * poissonWeight (a + b) r N := by
    intro N
    have hterm : ∀ k₁, F k₁ N = f N * (if k₁ ≤ N then poissonWeight a r k₁ *
        poissonWeight b r (N - k₁) else 0) := by
      intro k₁
      simp only [hF]
      split_ifs <;> ring
    simp_rw [hterm]
    rw [tsum_mul_left, hbox N]
  have hcomm : ∑' k₁, ∑' N, F k₁ N = ∑' N, ∑' k₁, F k₁ N := hU.tsum_comm.symm
  calc poissonExp a r (fun k₁ => poissonExp b r fun k₂ => f (k₁ + k₂))
      = ∑' k₁, poissonWeight a r k₁ * poissonExp b r (fun k₂ => f (k₁ + k₂)) := rfl
    _ = ∑' k₁, poissonWeight a r k₁ * ∑' N,
          (if k₁ ≤ N then poissonWeight b r (N - k₁) * f N else 0) :=
        tsum_congr fun k₁ => by rw [hre k₁]
    _ = ∑' k₁, ∑' N, F k₁ N := tsum_congr fun k₁ => tsum_mul_left.symm
    _ = ∑' N, ∑' k₁, F k₁ N := hcomm
    _ = ∑' N, f N * poissonWeight (a + b) r N := tsum_congr hfin
    _ = poissonExp (a + b) r f := tsum_congr fun N => mul_comm _ _

/-- The Poisson weight splits into the weights of the edges in `s` and of the edges outside `s`. -/
theorem poissonWeight_split [DecidableEq E] (s : Finset E) (v : ℝ) (r : E → ℝ)
    (k : E → ℕ) :
    poissonWeight v r k = poissonWeight v (fun e : s => r e) (fun e : s => k e) *
      poissonWeight v (fun e : {e : E // e ∉ s} => r e) (fun e : {e : E // e ∉ s} => k e) := by
  unfold poissonWeight
  rw [← Finset.prod_mul_prod_compl s]
  congr 1
  · exact Finset.prod_subtype s (fun x => Iff.rfl)
      (fun e => Real.exp (-(v * r e)) * (v * r e) ^ (k e) / ((k e).factorial : ℝ))
  · exact Finset.prod_subtype (p := fun x => x ∉ s) sᶜ (fun x => Finset.mem_compl)
      (fun e => Real.exp (-(v * r e)) * (v * r e) ^ (k e) / ((k e).factorial : ℝ))

/-- Restricting the counts to the edges of `s` keeps polynomial growth. -/
theorem polyGrowth_restrict (s : Finset E) {Ψ : (s → ℕ) → ℝ} (hΨ : PolyGrowth Ψ) :
    PolyGrowth fun k : E → ℕ => Ψ fun e : s => k e := by
  obtain ⟨C, d, hC, hb⟩ := hΨ
  refine ⟨C, d, hC, fun k => (hb fun e : s => k e).trans ?_⟩
  have h1 : ∑ e : s, ((k e : ℕ) : ℝ) ≤ ∑ e, ((k e : ℕ) : ℝ) := by
    rw [Finset.sum_coe_sort s (fun x => ((k x : ℕ) : ℝ))]
    exact Finset.sum_le_univ_sum_of_nonneg fun e => Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ ∑ e : s, ((k e : ℕ) : ℝ) := Finset.sum_nonneg fun e _ => Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) d) hC

/-- **Marginal of a Poisson expectation.** A function of the counts on the edges of `s` has the
Poisson expectation of the restricted law: the counts outside `s` sum to one. -/
theorem poissonExp_restrict (s : Finset E) {v : ℝ} (hv : 0 ≤ v)
    {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) {Ψ : (s → ℕ) → ℝ} (hΨ : PolyGrowth Ψ) :
    poissonExp v r (fun k => Ψ fun e : s => k e) = poissonExp v (fun e : s => r e) Ψ := by
  classical
  set σ := Equiv.piEquivPiSubtypeProd (fun e => e ∈ s) (fun _ : E => ℕ) with hσ
  have hsum : Summable fun k : E → ℕ => poissonWeight v r k * Ψ fun e : s => k e :=
    summable_poissonWeight_mul_of_polyGrowth hv hr (polyGrowth_restrict s hΨ)
  have hfib : ∀ (a : s → ℕ) (b : {e : E // e ∉ s} → ℕ),
      poissonWeight v r (σ.symm (a, b)) * Ψ (fun e : s => σ.symm (a, b) e) =
        poissonWeight v (fun e : s => r e) a * Ψ a *
          poissonWeight v (fun e : {e : E // e ∉ s} => r e) b := by
    intro a b
    have ha : (fun e : s => σ.symm (a, b) e) = a := by
      funext e
      simp [hσ, e.property]
    have hb : (fun e : {e : E // e ∉ s} => σ.symm (a, b) e) = b := by
      funext e
      simp [hσ, e.property]
    rw [poissonWeight_split s v r (σ.symm (a, b)), ha, hb]
    ring
  have hG : Summable fun x : (s → ℕ) × ({e : E // e ∉ s} → ℕ) =>
      poissonWeight v r (σ.symm x) * Ψ (fun e : s => σ.symm x e) :=
    (σ.symm.summable_iff).2 hsum
  unfold poissonExp
  calc ∑' k : E → ℕ, poissonWeight v r k * Ψ (fun e : s => k e)
      = ∑' x : (s → ℕ) × ({e : E // e ∉ s} → ℕ),
          poissonWeight v r (σ.symm x) * Ψ (fun e : s => σ.symm x e) :=
        (σ.symm.tsum_eq (fun k => poissonWeight v r k * Ψ (fun e : s => k e))).symm
    _ = ∑' a : s → ℕ, ∑' b : {e : E // e ∉ s} → ℕ,
          poissonWeight v r (σ.symm (a, b)) * Ψ (fun e : s => σ.symm (a, b) e) :=
        hG.tsum_prod
    _ = ∑' a : s → ℕ, poissonWeight v (fun e : s => r e) a * Ψ a := by
        refine tsum_congr fun a => ?_
        simp_rw [hfib a]
        rw [tsum_mul_left, (hasSum_poissonWeight v (fun e : {e : E // e ∉ s} => r e)).tsum_eq,
          mul_one]

/-- Re-levelling the Poisson weight from level `1` to level `1 - t`: the factor
`exp (t ∑ r) (1 - t) ^ (∑ a)` is the density of the lowered level. -/
theorem poissonWeight_one_sub {ι : Type*} [Fintype ι] (t : ℝ) (r : ι → ℝ) (a : ι → ℕ) :
    poissonWeight (1 - t) r a =
      Real.exp (t * ∑ e, r e) * (1 - t) ^ (∑ e, a e) * poissonWeight 1 r a := by
  unfold poissonWeight
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [show -((1 - t) * r e) = t * r e + -(1 * r e) by ring, Real.exp_add, mul_pow, one_mul]
  ring

/-- The total count is polynomially bounded (of degree one). -/
theorem polyGrowth_sum_natCast : PolyGrowth fun k : E → ℕ => ∑ e, (k e : ℝ) :=
  ⟨1, 1, zero_le_one, fun k => by
    have hS : (0 : ℝ) ≤ ∑ e, (k e : ℝ) := Finset.sum_nonneg fun e _ => Nat.cast_nonneg _
    rw [one_mul, pow_one, abs_of_nonneg hS]
    linarith⟩

/-- **Score form of the level derivative**: `∂_v E_v[f] = E_v[f (∑ k / v - ∑ r)]`. -/
theorem hasDerivAt_poissonExp_score {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {f : (E → ℕ) → ℝ} (hf : PolyGrowth f) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun u => poissonExp u r f)
      (poissonExp v r (fun k => f k * ((∑ e, (k e : ℝ)) / v - ∑ e, r e))) v := by
  classical
  convert hasDerivAt_poissonExp hr hf hv using 1
  rw [← poissonExp_deriv_value hr hf hv]
  unfold poissonExp
  exact tsum_congr fun k => by ring

/-- The score expectation splits: `E_v[f (N/v - M)] = (1/v) E_v[N f] - M E_v[f]`. -/
theorem poissonExp_score_eq {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {f : (E → ℕ) → ℝ} (hf : PolyGrowth f) {v : ℝ} (hv : 0 ≤ v) :
    poissonExp v r (fun k => f k * ((∑ e, (k e : ℝ)) / v - ∑ e, r e)) =
      (1 / v) * poissonExp v r (fun k => (∑ e, (k e : ℝ)) * f k) -
        (∑ e, r e) * poissonExp v r f := by
  classical
  rw [show (fun k => f k * ((∑ e, (k e : ℝ)) / v - ∑ e, r e)) =
      fun k => (1 / v) * ((∑ e, (k e : ℝ)) * f k) + (-∑ e, r e) * f k from
    funext fun k => by ring]
  rw [poissonExp_add hv hr ((polyGrowth_sum_natCast.mul hf).const_mul (1 / v))
      (hf.const_mul (-∑ e, r e)), poissonExp_const_mul, poissonExp_const_mul]
  ring

/-- Linear combinations of three Poisson expectations of polynomially bounded functions. -/
theorem poissonExp_lin3 {v : ℝ} (hv : 0 ≤ v) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {f g h : (E → ℕ) → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) (hh : PolyGrowth h) (a b c : ℝ) :
    poissonExp v r (fun k => a * f k + b * g k + c * h k) =
      a * poissonExp v r f + b * poissonExp v r g + c * poissonExp v r h := by
  rw [poissonExp_add hv hr ((hf.const_mul a).add (hg.const_mul b)) (hh.const_mul c),
    poissonExp_add hv hr (hf.const_mul a) (hg.const_mul b), poissonExp_const_mul,
    poissonExp_const_mul, poissonExp_const_mul]

/-- **Second derivative in score form.** The derivative at `u = 1` of
`u ↦ (1/u) E_u[N f] - M E_u[f]` is `E_1[f ((N - M)^2 - N)]`. -/
theorem hasDerivAt_poissonExp_score_sq {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) {f : (E → ℕ) → ℝ} (hf : PolyGrowth f) :
    HasDerivAt (fun u : ℝ => (1 / u) * poissonExp u r (fun k => (∑ e, (k e : ℝ)) * f k) -
        (∑ e, r e) * poissonExp u r f)
      (poissonExp 1 r (fun k => f k * (((∑ e, (k e : ℝ)) - ∑ e, r e) ^ 2 - ∑ e, (k e : ℝ))))
      1 := by
  classical
  have hNf : PolyGrowth fun k : E → ℕ => (∑ e, (k e : ℝ)) * f k :=
    polyGrowth_sum_natCast.mul hf
  have hNM : PolyGrowth fun k : E → ℕ => (∑ e, (k e : ℝ)) - ∑ e, r e := by
    have h := polyGrowth_sum_natCast.add
      (polyGrowth_of_bdd (C := |∑ e, r e|) (abs_nonneg _)
        (f := fun _ : E → ℕ => -∑ e, r e) fun k => by simp)
    simpa [sub_eq_add_neg] using h
  have hNfN : PolyGrowth fun k : E → ℕ => (∑ e, (k e : ℝ)) * f k * ((∑ e, (k e : ℝ)) - ∑ e, r e) :=
    hNf.mul hNM
  have hfN : PolyGrowth fun k : E → ℕ => f k * ((∑ e, (k e : ℝ)) - ∑ e, r e) := hf.mul hNM
  have hG1 := hasDerivAt_poissonExp_score hr hNf one_pos
  have hG0 := hasDerivAt_poissonExp_score hr hf one_pos
  have hinv : HasDerivAt (fun u : ℝ => 1 / u) (-1) 1 := by
    simpa [one_div] using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
  have h := (hinv.mul hG1).sub (hG0.const_mul (∑ e, r e))
  simp only [div_one] at h
  have key : poissonExp 1 r (fun k => f k * (((∑ e, (k e : ℝ)) - ∑ e, r e) ^ 2 - ∑ e, (k e : ℝ))) =
      (-1) * poissonExp 1 r (fun k => (∑ e, (k e : ℝ)) * f k) +
        1 * poissonExp 1 r (fun k => (∑ e, (k e : ℝ)) * f k * ((∑ e, (k e : ℝ)) - ∑ e, r e)) +
        (-∑ e, r e) * poissonExp 1 r (fun k => f k * ((∑ e, (k e : ℝ)) - ∑ e, r e)) := by
    rw [← poissonExp_lin3 zero_le_one hr hNf hNfN hfN]
    congr 1
    funext k
    ring
  exact h.congr_deriv (by rw [key]; ring)

/-- The total count minus a constant is polynomially bounded. -/
theorem polyGrowth_sum_sub (M : ℝ) : PolyGrowth fun k : E → ℕ => (∑ e, (k e : ℝ)) - M := by
  have h := polyGrowth_sum_natCast.add
    (polyGrowth_of_bdd (C := |M|) (abs_nonneg M) (f := fun _ : E → ℕ => -M) fun k => by simp)
  simpa [sub_eq_add_neg] using h

/-- **Second derivative of a score expectation at `1`**: the level derivative of
`u ↦ E_u[f (N/u - M)]` at `u = 1` is `E_1[f ((N - M)^2 - N)]`. -/
theorem hasDerivAt_score_second {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {X : (E → ℕ) → ℝ} (hX : PolyGrowth X) :
    HasDerivAt (fun u => poissonExp u r (fun k => X k * ((∑ e, (k e : ℝ)) / u - ∑ e, r e)))
      (poissonExp 1 r (fun k => X k * (((∑ e, (k e : ℝ)) - ∑ e, r e) ^ 2 - ∑ e, (k e : ℝ))))
      1 := by
  classical
  refine (hasDerivAt_poissonExp_score_sq hr hX).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds one_pos] with u hu
  exact poissonExp_score_eq hr hX (le_of_lt hu)

end ProbabilityTheory
