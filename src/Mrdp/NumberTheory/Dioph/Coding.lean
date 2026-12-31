/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mrdp.Data.Nat.Bitwise.NoCarry

/-!
# Coding solutions as digits: coefficient extraction

J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47 (1982), 549–571, §3–§5
(following Matiyasevich and Robinson) codes a candidate solution `z₀, …, z_ν` of a polynomial
equation `P(z) = 0` of degree `≤ δ` as the base-`B` numeral `c = 1 + ∑ z_k B ^ (δ + 1) ^ k`
(3.7). By the multinomial theorem (3.10), `c ^ δ` has base-`B` "digits" `c_α z ^ α` at the
distinct places `e(α) = i₀ + i₁ (δ + 1) + ⋯ + i_ν (δ + 1) ^ ν`, so multiplying by the polynomial
`D₀ = ∑ P_α B ^ (K - e(α))` of (M5) puts `∑ c_α P_α z ^ α = δ! P(z)` (3.5) at the place `K`.
If all coefficients are small, the digit at `K` can then be tested by a no-carry condition
(Lemma 2.8, (3.11)–(3.12), (4.9)–(4.11)).

This file proves these steps at their natural generality, for a power of any sum of monomials
`∑_{i ∈ s} z_i X ^ (w i)` whose exponent map `α ↦ ∑ α_i w_i` is injective on the multi-indices of
total degree `n` (`Finset.piAntidiag s n`), and then for Jones's weights `w = (0, 1, δ + 1, …)`.

Equation (M5) is clipped in the scan of Jones's paper used here; it is reconstructed from (3.10)
and (4.6) as `D₀ = ∑* P_α B ^ ((δ + 1) ^ (ν + 1) - e(α))`, which is what the extraction lemma
`Polynomial.coeff_sum_C_mul_X_pow_pow_mul_sum` needs.

## Main statements

* `Polynomial.sum_C_mul_X_pow_pow`: the multinomial expansion of `(∑ z_i X ^ w_i) ^ n`.
* `Polynomial.coeff_sum_C_mul_X_pow_pow_mul_sum`: coefficient extraction, (3.10), (M5), (4.6).
* `Polynomial.coeff_sum_C_mul_X_pow_pow_mul_geom`: the coefficient of `X ^ K` in
  `c ^ n (1 + X + ⋯ + X ^ K)` is `c(1) ^ n`.
* `Polynomial.abs_coeff_sum_C_mul_X_pow_pow_mul_le`: the coefficient bound before (M6).
* `Nat.injOn_sum_mul_succ_pow`: Jones's exponents `e(α)` are distinct.
* `MvPolynomial.eval_eq_sum_piAntidiag`: (3.5), a polynomial of degree `≤ δ` as a sum over
  homogeneous multi-indices.
* `Polynomial.land_eq_zero_iff_coeff_eq_zero`: the digit lemma, (M6) with Lemma 2.8.
-/

@[expose] public section

open Finset

/-! ### Multinomial expansion and coefficient extraction -/

namespace Polynomial

variable {R : Type*} [CommSemiring R] {ι : Type*} [DecidableEq ι]

/-- The **multinomial expansion** of a power of a sum of monomials:
`(∑_{i ∈ s} z_i X ^ w_i) ^ n = ∑_{|α| = n} multinomial(α) z ^ α X ^ (∑ α_i w_i)`. -/
theorem sum_C_mul_X_pow_pow (s : Finset ι) (z : ι → R) (w : ι → ℕ) (n : ℕ) :
    (∑ i ∈ s, C (z i) * X ^ w i) ^ n =
      ∑ α ∈ s.piAntidiag n,
        C ((Nat.multinomial s α : R) * ∏ i ∈ s, z i ^ α i) * X ^ (∑ i ∈ s, α i * w i) := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hterm : ∀ i, (C (z i) * X ^ w i) ^ α i = C (z i ^ α i) * X ^ (α i * w i) := by
    intro i
    rw [mul_pow, ← C_pow, ← pow_mul, mul_comm (w i)]
  rw [Finset.prod_congr rfl (fun i _ => hterm i), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← map_prod C, C_mul, ← map_natCast C, mul_assoc]

/-- **Coefficient extraction** (Jones (1982), (3.10), (M5), (4.6), (D12)). If the exponent map
`e(α) = ∑ α_i w_i` is injective on the multi-indices of total degree `n` and bounded by `K`, then
the coefficient of `X ^ K` in `(∑_{i ∈ s} z_i X ^ w_i) ^ n ∑_α a_α X ^ (K - e(α))` is
`∑_α multinomial(α) z ^ α a_α`. -/
theorem coeff_sum_C_mul_X_pow_pow_mul_sum (s : Finset ι) (z : ι → R) (w : ι → ℕ) (n : ℕ)
    (hw : Set.InjOn (fun α : ι → ℕ => ∑ i ∈ s, α i * w i) (s.piAntidiag n)) {K : ℕ}
    (hK : ∀ α ∈ s.piAntidiag n, ∑ i ∈ s, α i * w i ≤ K) (a : (ι → ℕ) → R) :
    ((∑ i ∈ s, C (z i) * X ^ w i) ^ n *
        ∑ α ∈ s.piAntidiag n, C (a α) * X ^ (K - ∑ i ∈ s, α i * w i)).coeff K =
      ∑ α ∈ s.piAntidiag n, Nat.multinomial s α * (∏ i ∈ s, z i ^ α i) * a α := by
  have key : ∀ (c d : R) (e f : ℕ), C c * X ^ e * (C d * X ^ f) = C (c * d) * X ^ (e + f) := by
    intro c d e f
    rw [C_mul, pow_add]
    ring
  rw [sum_C_mul_X_pow_pow, Finset.sum_mul, finsetSum_coeff]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [Finset.mul_sum, finsetSum_coeff, Finset.sum_eq_single β]
  · have hβK := hK β hβ
    rw [key, Nat.add_sub_cancel' hβK, coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro γ hγ hne
    have hγK := hK γ hγ
    rw [key, coeff_C_mul_X_pow, ite_eq_right]
    intro h
    have he : ∑ i ∈ s, β i * w i = ∑ i ∈ s, γ i * w i := by omega
    exact hne (hw (Finset.mem_coe.2 hγ) (Finset.mem_coe.2 hβ) he.symm)
  · intro h
    exact absurd hβ h

/-- If every exponent `∑ α_i w_i` of total degree `n` is at most `K`, the coefficient of `X ^ K`
in `(∑_{i ∈ s} z_i X ^ w_i) ^ n (1 + X + ⋯ + X ^ K)` is `(∑_{i ∈ s} z_i) ^ n`, written as the
multinomial sum `∑_α multinomial(α) z ^ α`. -/
theorem coeff_sum_C_mul_X_pow_pow_mul_geom (s : Finset ι) (z : ι → R) (w : ι → ℕ) (n : ℕ)
    {K : ℕ} (hK : ∀ α ∈ s.piAntidiag n, ∑ i ∈ s, α i * w i ≤ K) :
    ((∑ i ∈ s, C (z i) * X ^ w i) ^ n * ∑ j ∈ range (K + 1), X ^ j).coeff K =
      ∑ α ∈ s.piAntidiag n, Nat.multinomial s α * ∏ i ∈ s, z i ^ α i := by
  rw [sum_C_mul_X_pow_pow, Finset.sum_mul, finsetSum_coeff]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle := hK α hα
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left hle, finsetSum_coeff]
  simp only [coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  rw [ite_eq_left (by omega), mul_one]

omit [DecidableEq ι] in
/-- **Coefficient bound** (Jones (1982), before (M6) and before (4.9)): if every `z_i ≥ 0` and
every coefficient of `D` is at most `M` in absolute value, every coefficient of
`(∑_{i ∈ s} z_i X ^ w_i) ^ n D` is at most `(∑_{i ∈ s} z_i) ^ n M` in absolute value. -/
theorem abs_coeff_sum_C_mul_X_pow_pow_mul_le {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (s : Finset ι) {z : ι → R} (hz : ∀ i ∈ s, 0 ≤ z i) (w : ι → ℕ)
    (n : ℕ) {D : R[X]} {M : R} (hD : ∀ j, |D.coeff j| ≤ M) (j : ℕ) :
    |((∑ i ∈ s, C (z i) * X ^ w i) ^ n * D).coeff j| ≤ (∑ i ∈ s, z i) ^ n * M := by
  have step : ∀ (E : R[X]) (N : R), 0 ≤ N → (∀ k, |E.coeff k| ≤ N) →
      ∀ k, |((∑ i ∈ s, C (z i) * X ^ w i) * E).coeff k| ≤ (∑ i ∈ s, z i) * N := by
    intro E N hN hE k
    rw [Finset.sum_mul, finsetSum_coeff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', abs_mul, abs_of_nonneg (hz i hi)]
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (hE _) (hz i hi)
    · simp only [abs_zero, mul_zero]
      exact mul_nonneg (hz i hi) hN
  have key : ∀ (m : ℕ) (E : R[X]) (N : R), (∀ k, |E.coeff k| ≤ N) →
      ∀ k, |((∑ i ∈ s, C (z i) * X ^ w i) ^ m * E).coeff k| ≤ (∑ i ∈ s, z i) ^ m * N := by
    intro m
    induction m with
    | zero =>
      intro E N hE k
      simpa using hE k
    | succ m ih =>
      intro E N hE k
      have hN : 0 ≤ N := le_trans (abs_nonneg _) (hE 0)
      have hS : 0 ≤ ∑ i ∈ s, z i := Finset.sum_nonneg hz
      have hM' : 0 ≤ (∑ i ∈ s, z i) ^ m * N := mul_nonneg (pow_nonneg hS m) hN
      rw [pow_succ', mul_assoc]
      refine (step _ _ hM' (ih E N hE) k).trans (le_of_eq ?_)
      ring
  exact key n D M hD j

end Polynomial

/-! ### Jones's exponents -/

namespace Nat

/-- **Distinct exponents** (Jones (1982), (3.10)): on the multi-indices `α : Fin (ν + 2) → ℕ` of
total degree `δ`, the exponent `∑_k α_{k+1} (δ + 1) ^ k` determines `α`. -/
theorem injOn_sum_mul_succ_pow (ν δ : ℕ) :
    Set.InjOn (fun α : Fin (ν + 2) → ℕ => ∑ k : Fin (ν + 1), α k.succ * (δ + 1) ^ (k : ℕ))
      (univ.piAntidiag δ : Finset (Fin (ν + 2) → ℕ)) := by
  -- every coordinate of a multi-index of total degree `δ` is at most `δ`
  have hle : ∀ {α : Fin (ν + 2) → ℕ}, α ∈ univ.piAntidiag δ → ∀ i, α i ≤ δ := by
    intro α hα i
    have hsum := (Finset.mem_piAntidiag.1 hα).1
    rw [← hsum]
    exact Finset.single_le_sum (f := α) (fun j _ => Nat.zero_le _) (mem_univ i)
  -- the digit sequence of α along the successor coordinates
  let g : (Fin (ν + 2) → ℕ) → ℕ → ℕ := fun α k =>
    if h : k < ν + 1 then α (Fin.succ ⟨k, h⟩) else 0
  have hsplit : ∀ α : Fin (ν + 2) → ℕ,
      ∑ k : Fin (ν + 1), α k.succ * (δ + 1) ^ (k : ℕ) =
        ∑ k ∈ range (ν + 1), g α k * (δ + 1) ^ k := by
    intro α
    rw [← Fin.sum_univ_eq_sum_range (fun k => g α k * (δ + 1) ^ k) (ν + 1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [g, dite_eq_left k.isLt]
  have hg : ∀ {α : Fin (ν + 2) → ℕ}, α ∈ univ.piAntidiag δ →
      ∀ j < ν + 1, g α j < δ + 1 := by
    intro α hα j hj
    simp only [g, dite_eq_left hj]
    have := hle hα (Fin.succ ⟨j, hj⟩)
    omega
  intro α hα β hβ he
  have he' : ∑ k ∈ range (ν + 1), g α k * (δ + 1) ^ k =
      ∑ k ∈ range (ν + 1), g β k * (δ + 1) ^ k := by
    rw [← hsplit α, ← hsplit β]
    exact he
  have hdig : ∀ i : Fin (ν + 1), α i.succ = β i.succ := by
    intro i
    have h1 := Nat.eq_of_sum_range_mul_pow_eq (hg hα) (hg hβ) he' i.isLt
    simp only [g, dite_eq_left i.isLt, Fin.eta] at h1
    exact h1
  have hsα := (Finset.mem_piAntidiag.1 hα).1
  have hsβ := (Finset.mem_piAntidiag.1 hβ).1
  rw [Fin.sum_univ_succ] at hsα hsβ
  have htail : ∑ i : Fin (ν + 1), α i.succ = ∑ i : Fin (ν + 1), β i.succ :=
    Finset.sum_congr rfl fun i _ => hdig i
  have h0 : α 0 = β 0 := by
    omega
  funext i
  refine Fin.cases h0 (fun j => hdig j) i

/-- On the multi-indices of total degree `δ`, Jones's exponent `∑_k α_{k+1} (δ + 1) ^ k` is at
most `δ (δ + 1) ^ ν`. -/
theorem sum_mul_succ_pow_le {ν δ : ℕ} {α : Fin (ν + 2) → ℕ} (hα : α ∈ univ.piAntidiag δ) :
    ∑ k : Fin (ν + 1), α k.succ * (δ + 1) ^ (k : ℕ) ≤ δ * (δ + 1) ^ ν := by
  have hsα := (Finset.mem_piAntidiag.1 hα).1
  rw [Fin.sum_univ_succ] at hsα
  have htail : ∑ k : Fin (ν + 1), α k.succ ≤ δ := by omega
  calc ∑ k : Fin (ν + 1), α k.succ * (δ + 1) ^ (k : ℕ)
      ≤ ∑ k : Fin (ν + 1), α k.succ * (δ + 1) ^ ν :=
        Finset.sum_le_sum fun k _ =>
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Fin.is_le k))
    _ = (∑ k : Fin (ν + 1), α k.succ) * (δ + 1) ^ ν := by rw [Finset.sum_mul]
    _ ≤ δ * (δ + 1) ^ ν := Nat.mul_le_mul_right _ htail

end Nat

/-! ### Polynomials of bounded degree as sums over homogeneous multi-indices -/

namespace MvPolynomial

variable {R : Type*} [CommSemiring R]

/-- **Jones (1982), (3.3)–(3.5)**, without the factor `δ!`: a polynomial `P(z₁, …, z_n)` of total
degree at most `δ` is the sum, over the multi-indices `α : Fin (n + 1) → ℕ` of total degree `δ`,
of its coefficient at `(α₁, …, α_n)` times `z ^ (α₁, …, α_n)` (`α₀ = δ - α₁ - ⋯ - α_n` is the
exponent of the homogenizing variable). -/
theorem eval_eq_sum_piAntidiag {n δ : ℕ} {P : MvPolynomial (Fin n) R} (hP : P.totalDegree ≤ δ)
    (z : Fin n → R) :
    eval z P =
      ∑ α ∈ univ.piAntidiag δ,
        P.coeff (Finsupp.equivFunOnFinite.symm (Fin.tail α)) * ∏ k : Fin n, z k ^ α k.succ := by
  have hdeg : ∀ d ∈ P.support, ∑ i, d i ≤ δ := by
    intro d hd
    have h1 := MvPolynomial.le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    exact h1.trans hP
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_bij_ne_zero
    (fun d _ _ => (Fin.cons (δ - ∑ i, d i) ⇑d : Fin (n + 1) → ℕ)) ?_ ?_ ?_ ?_
  · intro d hd _
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun i _ => Finset.mem_univ _⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    have := hdeg d hd
    omega
  · intro a₁ _ _ a₂ _ _ h
    have h' := congrArg Fin.tail h
    simp only [Fin.tail_cons] at h'
    exact DFunLike.coe_injective h'
  · intro α hα hg
    have hsum := (Finset.mem_piAntidiag.mp hα).1
    rw [Fin.sum_univ_succ] at hsum
    have hmem : Finsupp.equivFunOnFinite.symm (Fin.tail α) ∈ P.support :=
      MvPolynomial.mem_support_iff.mpr (fun h => hg (by simp [h]))
    refine ⟨Finsupp.equivFunOnFinite.symm (Fin.tail α), hmem, ?_, ?_⟩
    · simpa [Fin.tail] using hg
    · simp only [Finsupp.coe_equivFunOnFinite_symm]
      have hz : δ - ∑ i : Fin n, Fin.tail α i = α 0 := by
        simp only [Fin.tail]
        omega
      rw [hz]
      exact Fin.cons_self_tail α
  · intro d hd _
    simp

/-- **Jones (1982), (3.4)–(3.5)**: `δ! P(z) = ∑_α c_α P_α z ^ α` with `c_α` the multinomial
coefficient and the integers (here: ring elements) `P_α = coeff(P) ∏ α_i!`. -/
theorem factorial_mul_eval_eq_sum_piAntidiag {n δ : ℕ} {P : MvPolynomial (Fin n) R}
    (hP : P.totalDegree ≤ δ) (z : Fin n → R) :
    (δ.factorial : R) * eval z P =
      ∑ α ∈ univ.piAntidiag δ,
        (Nat.multinomial univ α : R) *
            (P.coeff (Finsupp.equivFunOnFinite.symm (Fin.tail α)) *
              ∏ i, ((α i).factorial : R)) *
          ∏ k : Fin n, z k ^ α k.succ := by
  rw [eval_eq_sum_piAntidiag hP z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hm := Nat.multinomial_spec (s := univ) (f := α)
  rw [(Finset.mem_piAntidiag.mp hα).1] at hm
  have hm' : ((∏ i, (α i).factorial : ℕ) : R) * (Nat.multinomial univ α : R) =
      (δ.factorial : R) := by
    exact_mod_cast congrArg (Nat.cast (R := R)) hm
  rw [← hm', Nat.cast_prod]
  ring

end MvPolynomial

/-! ### The digit lemma -/

namespace Polynomial

variable {k L : ℕ} {f : ℤ[X]}

/-- If `B = 2 ^ k` (`k ≥ 1`) and the coefficients of `f` satisfy `2 |f_i| < B`, then
`2 f(B) + B ∑_{i < L} B ^ i = 2 ∑_{i < L} (f_i + B / 2) B ^ i` for `deg f < L`, and the
`f_i + B / 2` are base-`B` digits. -/
theorem two_mul_eval_add_eq_sum (hk : 0 < k) (hL : f.natDegree < L) :
    2 * f.eval (2 ^ k) + 2 ^ k * ∑ i ∈ range L, (2 ^ k : ℤ) ^ i =
      2 * ∑ i ∈ range L, (f.coeff i + 2 ^ (k - 1)) * (2 ^ k) ^ i := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hx : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
  have heval : ∀ x : ℤ, f.eval x = ∑ i ∈ range L, f.coeff i * x ^ i := by
    intro x
    rw [eval_eq_sum, Polynomial.sum_def]
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      rw [Finset.mem_range]
      have := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.1 hn)
      omega
    · intro n _ hn
      rw [Polynomial.mem_support_iff, not_not] at hn
      simp [hn]
  rw [heval, hx]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The digit lemma** (Jones (1982), Lemma 2.8 with (M6), (3.11)–(3.12) and (4.9)–(4.11)).
Let `B = 2 ^ k` (`k ≥ 1`) and let `f` be an integer polynomial of degree `< L` with `2 |f_i| < B`.
If `E = 2 f(B) + B ∑_{i < L} B ^ i`, then `τ₂(E, (B - 2) B ^ K) = 0` if and only if `f_K = 0`. -/
theorem land_eq_zero_iff_coeff_eq_zero (hk : 0 < k) (hf : ∀ i, 2 * |f.coeff i| < 2 ^ k)
    (hL : f.natDegree < L) {E : ℕ}
    (hE : (E : ℤ) = 2 * f.eval (2 ^ k) + 2 ^ k * ∑ i ∈ range L, (2 ^ k : ℤ) ^ i) (K : ℕ) :
    E &&& ((2 ^ k - 2) * (2 ^ k) ^ K) = 0 ↔ f.coeff K = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hcoef : ∀ i, |f.coeff i| < 2 ^ k := fun i => by
    have := hf i
    rw [pow_succ] at this
    linarith
  set h : ℕ → ℕ := fun i => (f.coeff i + 2 ^ k).toNat with hh
  have hh_cast : ∀ i, (h i : ℤ) = f.coeff i + 2 ^ k := fun i =>
    Int.toNat_of_nonneg (by linarith [(abs_lt.mp (hcoef i)).1])
  have hh0 : ∀ i, 0 < h i := fun i => by
    have := hh_cast i
    have := (abs_lt.mp (hcoef i)).1
    omega
  have hhlt : ∀ i, h i < 2 ^ (k + 1) := fun i => by
    have h1 := hh_cast i
    have h2 := (abs_lt.mp (hcoef i)).2
    have h3 : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * 2 ^ k := by push_cast; ring
    omega
  have hE' : E = 2 ^ 1 * ∑ i ∈ range L, h i * (2 ^ (k + 1)) ^ i := by
    have h1 := two_mul_eval_add_eq_sum (k := k + 1) (f := f) (by omega) hL
    simp only [Nat.add_sub_cancel] at h1
    have h2 : (E : ℤ) = ((2 ^ 1 * ∑ i ∈ range L, h i * (2 ^ (k + 1)) ^ i : ℕ) : ℤ) := by
      rw [hE, h1]
      push_cast
      simp only [hh_cast]
    exact_mod_cast h2
  have hmask : (2 ^ (k + 1) - 2) * (2 ^ (k + 1)) ^ K =
      2 ^ 1 * ((2 ^ k - 1) * (2 ^ (k + 1)) ^ K) := by
    have : 2 ^ (k + 1) - 2 = 2 * (2 ^ k - 1) := by
      have := Nat.two_pow_pos k
      rw [pow_succ]
      omega
    rw [this]
    ring
  rw [hE', hmask, Nat.two_pow_mul_land_two_pow_mul, Nat.mul_eq_zero,
    or_iff_right (by positivity),
    Nat.sum_range_mul_pow_land_eq_zero_iff (fun j _ => hh0 j) (fun j _ => hhlt j) K]
  constructor
  · intro H
    by_cases hKL : K < L
    · have := hh_cast K
      rw [H hKL] at this
      push_cast at this
      linarith
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · intro H _
    have := hh_cast K
    rw [H, zero_add] at this
    exact_mod_cast this

/-- Under the hypotheses of the digit lemma, `0 ≤ 2 f(B) + B ∑_{i < L} B ^ i < 2 B ^ L`. -/
theorem two_mul_eval_add_mem_Ico (hk : 0 < k) (hf : ∀ i, 2 * |f.coeff i| < 2 ^ k)
    (hL : f.natDegree < L) :
    0 ≤ 2 * f.eval (2 ^ k) + 2 ^ k * ∑ i ∈ range L, (2 ^ k : ℤ) ^ i ∧
      2 * f.eval (2 ^ k) + 2 ^ k * ∑ i ∈ range L, (2 ^ k : ℤ) ^ i < 2 * (2 ^ k) ^ L := by
  rw [two_mul_eval_add_eq_sum hk hL]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  -- geometric sum: `∑_{i < L} (B - 1) B ^ i = B ^ L - 1`
  have hgeom : ∀ (B : ℤ) (n : ℕ), ∑ i ∈ range n, (B - 1) * B ^ i = B ^ n - 1 := by
    intro B n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hB : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := by ring
  have hd : ∀ i, 0 < f.coeff i + 2 ^ m ∧ f.coeff i + 2 ^ m ≤ (2 : ℤ) ^ (m + 1) - 1 := by
    intro i
    have h := hf i
    have h2 : |f.coeff i| < 2 ^ m := by
      rw [pow_succ] at h
      linarith
    have h3 := abs_lt.mp h2
    rw [hB]
    constructor <;> linarith [h3.1, h3.2]
  have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ (m + 1) := by positivity
  have hS0 : 0 ≤ ∑ i ∈ range L, (f.coeff i + 2 ^ m) * ((2 : ℤ) ^ (m + 1)) ^ i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hd i).1.le (pow_nonneg hpos i)
  have hSup : ∑ i ∈ range L, (f.coeff i + 2 ^ m) * ((2 : ℤ) ^ (m + 1)) ^ i ≤
      ∑ i ∈ range L, ((2 : ℤ) ^ (m + 1) - 1) * ((2 : ℤ) ^ (m + 1)) ^ i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i).2 (pow_nonneg hpos i)
  rw [hgeom] at hSup
  constructor
  · linarith
  · linarith

end Polynomial
