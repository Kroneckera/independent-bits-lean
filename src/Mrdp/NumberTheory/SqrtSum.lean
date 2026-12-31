/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.FieldTheory.Multiquadratic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Analysis.RCLike.Basic

/-!
# Rational weighted sums of square roots

Let `A₀, …, A_{q−1}` be integers, `s i` a square root of `A i` in `ℂ` (or any `RCLike` field), and
`W` an integer larger than every `|A i|`. If `∑ ±s i W ^ i` is a rational number, then every
`A i` is a perfect square. This is the heart of Theorem 1 of Yu. Matijasevič and J. Robinson,
*Reduction of an arbitrary diophantine equation to one in 13 unknowns*, Acta Arith. 27 (1975),
§1, p. 525: the polynomial `J_q(A, X) = ∏ (X ± √A₁ ± √A₂ W ± ⋯ ± √A_q W^{q−1})` has an integer
zero only if all `A_i` are squares.

The proof: if some `A k` is not a square, a homomorphism `χ : ℚˣ →* ℤˣ` (the sign, or the parity
of a `p`-adic valuation) sends it to `-1`. By `IntermediateField.sum_mul_eq_zero_of_sum_mem_bot`
the part of the sum over the indices with `χ (A i) = -1` vanishes; its top term dominates, since
`W` is large, so it cannot vanish.

## Main statements

* `Rat.exists_monoidHom_eq_neg_one_of_not_isSquare`: a nonzero rational number that is not a
  square is sent to `-1` by some homomorphism `ℚˣ →* ℤˣ`.
* `RCLike.sum_mul_pow_ne_zero`: a sum `∑ f i W ^ i` with `‖f i‖ ≤ W - 1` and a top term
  with `‖f k‖ ≥ 1` does not vanish.
* `Int.isSquare_of_sum_mul_pow_eq_ratCast`: the statement above.
-/

@[expose] public section

namespace Rat

/-- The sign of a nonzero rational number, as a homomorphism `ℚˣ →* ℤˣ`. -/
noncomputable def unitsSignHom : ℚˣ →* ℤˣ where
  toFun u := if 0 < (u : ℚ) then 1 else -1
  map_one' := by simp
  map_mul' u v := by
    rw [Units.val_mul]
    rcases (Units.ne_zero u).lt_or_gt with hu | hu <;>
      rcases (Units.ne_zero v).lt_or_gt with hv | hv
    · rw [ite_eq_left (mul_pos_of_neg_of_neg hu hv), ite_eq_right hu.not_gt,
        ite_eq_right hv.not_gt]
      decide
    · rw [ite_eq_right (mul_neg_of_neg_of_pos hu hv).not_gt, ite_eq_right hu.not_gt,
        ite_eq_left hv]
      decide
    · rw [ite_eq_right (mul_neg_of_pos_of_neg hu hv).not_gt, ite_eq_left hu,
        ite_eq_right hv.not_gt]
      decide
    · rw [ite_eq_left (mul_pos hu hv), ite_eq_left hu, ite_eq_left hv]; decide

/-- `unitsSignHom u` is `1` if `u > 0` and `-1` otherwise. -/
theorem unitsSignHom_apply (u : ℚˣ) : unitsSignHom u = if 0 < (u : ℚ) then 1 else -1 := rfl

/-- The parity of the `p`-adic valuation of a nonzero rational number, as a homomorphism
`ℚˣ →* ℤˣ`: `u ↦ (-1) ^ v_p(u)`. -/
noncomputable def unitsPadicValParityHom (p : ℕ) [Fact p.Prime] : ℚˣ →* ℤˣ where
  toFun u := (-1) ^ padicValRat p u
  map_one' := by simp
  map_mul' u v := by
    rw [Units.val_mul, padicValRat.mul u.ne_zero v.ne_zero, zpow_add]

/-- `unitsPadicValParityHom p u` is `(-1) ^ v_p(u)`. -/
theorem unitsPadicValParityHom_apply (p : ℕ) [Fact p.Prime] (u : ℚˣ) :
    unitsPadicValParityHom p u = (-1) ^ padicValRat p u := rfl

/-- A nonzero rational number that is not a square is sent to `-1` by some homomorphism
`ℚˣ →* ℤˣ`: the sign if it is negative, otherwise the parity of its `p`-adic valuation for a
prime `p` at which this valuation is odd. -/
theorem exists_monoidHom_eq_neg_one_of_not_isSquare {c : ℚˣ} (hc : ¬IsSquare (c : ℚ)) :
    ∃ χ : ℚˣ →* ℤˣ, χ c = -1 := by
  by_cases hc0 : 0 < (c : ℚ)
  · have h : ¬∀ p : ℕ, p.Prime → Even (padicValRat p c) :=
      fun h => hc (isSquare_iff_even_factorization.mpr ⟨hc0.le, h⟩)
    obtain ⟨p, hp, hodd⟩ : ∃ p : ℕ, p.Prime ∧ Odd (padicValRat p c) := by
      simpa [Int.not_even_iff_odd] using h
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨unitsPadicValParityHom p, by rw [unitsPadicValParityHom_apply, hodd.neg_one_zpow]⟩
  · exact ⟨unitsSignHom, by rw [unitsSignHom_apply, ite_eq_right hc0]⟩

end Rat

namespace RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The lower-order part of a geometric-type sum: if `‖g i‖ ≤ W - 1` for all `i`, then
`‖∑_{i < k} g i W ^ i‖ ≤ W ^ k - 1`. -/
theorem norm_sum_range_mul_pow_le (g : ℕ → 𝕜) {W : ℝ} (hW : 1 ≤ W) (hg : ∀ i, ‖g i‖ ≤ W - 1)
    (k : ℕ) : ‖∑ i ∈ Finset.range k, g i * (W : 𝕜) ^ i‖ ≤ W ^ k - 1 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hWn : 0 ≤ W ^ n := pow_nonneg (by linarith) n
    have h1 : ‖g n * (W : 𝕜) ^ n‖ ≤ (W - 1) * W ^ n := by
      rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_right (hg n) hWn
    have h2 : (W - 1) * W ^ n + (W ^ n - 1) = W ^ (n + 1) - 1 := by ring
    linarith [norm_add_le (∑ i ∈ Finset.range n, g i * (W : 𝕜) ^ i) (g n * (W : 𝕜) ^ n)]

/-- A sum `∑_{i < q} f i W ^ i` does not vanish if `‖f i‖ + 1 ≤ W` for every `i`, and its top
nonzero term `f k` has `1 ≤ ‖f k‖`. -/
theorem sum_mul_pow_ne_zero {q : ℕ} (f : Fin q → 𝕜) {W : ℝ} (hf : ∀ i, ‖f i‖ + 1 ≤ W) {k : Fin q}
    (hfk : 1 ≤ ‖f k‖) (hzero : ∀ i, k < i → f i = 0) :
    ∑ i, f i * (W : 𝕜) ^ (i : ℕ) ≠ 0 := by
  have hW2 : (2 : ℝ) ≤ W := by linarith [hf k]
  have hW1 : (1 : ℝ) ≤ W := by linarith
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ → 𝕜, ∀ i, g i = if h : i < q then f ⟨i, h⟩ else 0 :=
    ⟨fun i => if h : i < q then f ⟨i, h⟩ else 0, fun i => rfl⟩
  have hg : ∀ i, ‖g i‖ ≤ W - 1 := by
    intro i
    by_cases h : i < q
    · have := hf ⟨i, h⟩
      rw [hgdef i, dite_eq_left h]
      linarith
    · rw [hgdef i, dite_eq_right h, norm_zero]
      linarith
  have hgk : g k = f k := by
    rw [hgdef k, dite_eq_left k.isLt]
  have hgz : ∀ i, k.val < i → g i = 0 := by
    intro i hi
    by_cases h : i < q
    · rw [hgdef i, dite_eq_left h]
      exact hzero ⟨i, h⟩ (by rw [Fin.lt_def]; exact hi)
    · rw [hgdef i, dite_eq_right h]
  have hsum : ∑ i : Fin q, f i * (W : 𝕜) ^ (i : ℕ) = ∑ i ∈ Finset.range q, g i * (W : 𝕜) ^ i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => g i * (W : 𝕜) ^ i) q]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hgdef i, dite_eq_left i.isLt]
  rw [hsum]
  have hkq : k.val + 1 ≤ q := k.isLt
  have hsub : ∑ i ∈ Finset.range (k.val + 1), g i * (W : 𝕜) ^ i
      = ∑ i ∈ Finset.range q, g i * (W : 𝕜) ^ i := by
    apply Finset.sum_subset (Finset.range_mono hkq)
    intro i _ hi'
    simp only [Finset.mem_range, not_lt] at hi'
    rw [hgz i (by omega), zero_mul]
  rw [← hsub, Finset.sum_range_succ, hgk]
  intro h0
  have hS := norm_sum_range_mul_pow_le g hW1 hg k.val
  have hT : ‖f k * (W : 𝕜) ^ k.val‖ = ‖f k‖ * W ^ k.val := by
    rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (by linarith)]
  have hnorm : ‖f k * (W : 𝕜) ^ k.val‖ = ‖∑ i ∈ Finset.range k.val, g i * (W : 𝕜) ^ i‖ := by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
  have hWk : 0 ≤ W ^ k.val := pow_nonneg (by linarith) _
  have h3 := mul_le_mul_of_nonneg_right hfk hWk
  linarith

end RCLike

namespace Int

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The square of the norm of a square root of an integer `a` is `|a|`. -/
theorem norm_sq_eq_abs_of_sq_eq {a : ℤ} {s : 𝕜} (hs : s ^ 2 = a) :
    ‖s‖ ^ 2 = ((|a| : ℤ) : ℝ) := by
  rw [← norm_pow, hs, ← RCLike.ofReal_intCast, RCLike.norm_ofReal, Int.cast_abs]

/-- The norm of a square root of an integer `a` is at most `|a|`. -/
theorem norm_le_abs_of_sq_eq {a : ℤ} {s : 𝕜} (hs : s ^ 2 = a) : ‖s‖ ≤ |a| := by
  have h2 := norm_sq_eq_abs_of_sq_eq hs
  have hx : 0 ≤ ‖s‖ := norm_nonneg s
  rcases eq_or_ne a 0 with ha | ha
  · subst ha
    have hs0 : s = 0 := by simpa using hs
    simp [hs0]
  · have ht : (1 : ℝ) ≤ ((|a| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs ha
    rcases le_total ‖s‖ 1 with h | h
    · linarith
    · nlinarith

/-- A square root of a nonzero integer has norm at least `1`. -/
theorem one_le_norm_of_sq_eq {a : ℤ} (ha : a ≠ 0) {s : 𝕜} (hs : s ^ 2 = a) : 1 ≤ ‖s‖ := by
  have h2 := norm_sq_eq_abs_of_sq_eq hs
  have ht : (1 : ℝ) ≤ ((|a| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs ha
  have hx : 0 ≤ ‖s‖ := norm_nonneg s
  nlinarith

/-- **Matijasevič–Robinson (1975), Theorem 1, key step.** Let `s i` be a square root of the
integer `A i` in an `RCLike` field, for `i < q`, and let `W` be an integer with `|A i| < W` for
every `i`. If `∑ ε_i s_i W ^ i` is rational for some signs `ε_i = ±1`, then every `A i` is a
square. -/
theorem isSquare_of_sum_mul_pow_eq_ratCast {q : ℕ} {A : Fin q → ℤ} {s : Fin q → 𝕜}
    (hs : ∀ i, s i ^ 2 = A i) {W : ℤ} (hW : ∀ i, |A i| < W) (ε : Fin q → ℤˣ) {r : ℚ}
    (hr : ∑ i, ((ε i : ℤ) : 𝕜) * s i * (W : 𝕜) ^ (i : ℕ) = r) (i : Fin q) :
    IsSquare (A i) := by
  by_contra hAi
  have hAi0 : (A i : ℚ) ≠ 0 := by
    rintro h
    exact hAi (by rw [Int.cast_eq_zero.mp h]; exact ⟨0, rfl⟩)
  obtain ⟨χ, hχ⟩ := Rat.exists_monoidHom_eq_neg_one_of_not_isSquare
    (c := Units.mk0 (A i : ℚ) hAi0) (by rwa [Units.val_mk0, Rat.isSquare_intCast_iff])
  have hs' : ∀ l, s l ^ 2 = algebraMap ℚ 𝕜 (A l : ℚ) := fun l => by
    rw [hs, eq_ratCast (algebraMap ℚ 𝕜), Rat.cast_intCast]
  have hsum := IntermediateField.sum_mul_eq_zero_of_sum_mem_bot two_ne_zero χ
    (fun l => (A l : ℚ)) s hs' (fun l => ((ε l : ℤ) : ℚ) * (W : ℚ) ^ (l : ℕ)) (by
      have : ∑ l, algebraMap ℚ 𝕜 (((ε l : ℤ) : ℚ) * (W : ℚ) ^ (l : ℕ)) * s l =
          algebraMap ℚ 𝕜 r := by
        rw [eq_ratCast (algebraMap ℚ 𝕜) r, ← hr]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [eq_ratCast (algebraMap ℚ 𝕜)]
        push_cast
        ring
      rw [this]
      exact IntermediateField.algebraMap_mem _ r)
  set O := Finset.univ.filter fun l => ∃ h : (A l : ℚ) ≠ 0, χ (Units.mk0 (A l : ℚ) h) = -1
    with hO
  have hiO : i ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAi0, hχ⟩
  have hOne : O.Nonempty := ⟨i, hiO⟩
  have hkO : O.max' hOne ∈ O := O.max'_mem hOne
  have hε : ∀ l, ‖((ε l : ℤ) : 𝕜)‖ = 1 := fun l => by
    rcases Int.units_eq_one_or (ε l) with h | h <;> simp [h]
  have hW1 : ∀ l, ‖s l‖ + 1 ≤ ((W : ℤ) : ℝ) := fun l => by
    have h1 := norm_le_abs_of_sq_eq (hs l)
    have h3 : ((|A l| : ℤ) : ℝ) + 1 ≤ (W : ℝ) := by exact_mod_cast Int.add_one_le_of_lt (hW l)
    push_cast at h1 h3 ⊢
    linarith
  refine RCLike.sum_mul_pow_ne_zero (fun l => if l ∈ O then ((ε l : ℤ) : 𝕜) * s l else 0)
    (W := (W : ℝ)) (k := O.max' hOne) (fun l => ?_) ?_ (fun l hl => ?_) ?_
  · split_ifs
    · rw [norm_mul, hε, one_mul]
      exact hW1 l
    · rw [norm_zero]
      linarith [hW1 l, norm_nonneg (s l)]
  · obtain ⟨hAk, -⟩ := (Finset.mem_filter.mp hkO).2
    rw [ite_eq_left hkO, norm_mul, hε, one_mul]
    exact one_le_norm_of_sq_eq (fun h => hAk (by rw [h, Int.cast_zero])) (hs _)
  · rw [ite_eq_right]
    intro hlO
    exact absurd (O.le_max' l hlO) (not_le.mpr hl)
  · refine Eq.trans ?_ hsum
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    refine Finset.sum_congr (by ext l; simp [hO]) fun l _ => ?_
    rw [eq_ratCast (algebraMap ℚ 𝕜), RCLike.ofReal_intCast]
    push_cast
    ring

end Int
