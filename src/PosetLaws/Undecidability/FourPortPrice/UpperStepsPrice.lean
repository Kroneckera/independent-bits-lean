/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.FourPortPrice.Defs

/-!
# The relative upper bound: Steps 6–8 on readings

Steps 6–8 of the relative upper bound of the four-port price, as inequalities between real
numbers: the scaled label `ℓ_V` is near the reading of the label (`abs_sub_label_le`); each
output mass has relative error of the size of the other, so `b₁ b₂ ≤ x^(N+1) ℓ_V (1 + K₇ x)`
(`mul_le_pow_mul_one_add`); hence `Q ≤ x^M P̂² (1 + K₆ x)² (1 + K₇ x)²` for `M = 2 (N + 1)`
(`le_pow_mul_sq_mul_sq`), and the comparison with the price
`Q ≤ (1 + C_p / R) P² (Γ / R)^M` (`one_add_mul_sq_mul_sq_le`,
`le_one_add_div_mul_sq_mul_div_pow`).

The exponents are general (`N`, `M`); the price program uses `N = 65536` (Step 7),
`N = 65537` (Step 8) and `M = priceExp = 131076`.

Outline: GUIDE.md §11.6, "The upper bound".
-/

@[expose] public section

namespace PosetLaws.Undecidability.FourPortPrice

/-! ### Step 6: the label -/

/-- **Step 6, the label**: from `V - p + e₄ - e₅ = 0`, the products `e₄ = θ p`, `e₅ = θ q` with
`p, q ∈ [0, 2]` and the phase `|θ - l| ≤ 2 (C + 1) η`, `V` is within `(10 C + 9) η` of `p`
(`l = 0`) or `q` (`l = 1`). -/
theorem abs_sub_label_le {V p q θ e₄ e₅ η C : ℝ} {l : Fin 2} (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hp0 : 0 ≤ p) (hp2 : p ≤ 2) (hq0 : 0 ≤ q) (hq2 : q ≤ 2) (hV : |V - p + e₄ - e₅| ≤ η)
    (he₄ : |e₄ - θ * p| ≤ C * η) (he₅ : |e₅ - θ * q| ≤ C * η)
    (hθ : |θ - (l : ℕ)| ≤ 2 * (C + 1) * η) :
    |V - ![p, q] l| ≤ (10 * C + 9) * η := by
  have hsplit : V - ![p, q] l = (V - p + e₄ - e₅) - (e₄ - θ * p) + (e₅ - θ * q)
      + (θ - (l : ℕ)) * (q - p) := by
    fin_cases l <;> simp <;> ring
  have hqp : |q - p| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hB : |(θ - (l : ℕ)) * (q - p)| ≤ 4 * (C + 1) * η := by
    rw [abs_mul]
    calc |θ - (l : ℕ)| * |q - p| ≤ (2 * (C + 1) * η) * 2 :=
          mul_le_mul hθ hqp (abs_nonneg _) (by positivity)
      _ = 4 * (C + 1) * η := by ring
  have hB' := abs_le.mp hB
  have hV' := abs_le.mp hV
  have he₄' := abs_le.mp he₄
  have he₅' := abs_le.mp he₅
  have hCη : 0 ≤ C * η := mul_nonneg hC hη
  rw [hsplit, abs_le]
  constructor <;> linarith [hB'.1, hB'.2, hV'.1, hV'.2, he₄'.1, he₄'.2, he₅'.1, he₅'.2]

/-! ### Step 7: each factor has relative error of the size of the other -/

/-- **Step 7**: if `b₁ ≤ x + η`, `b₂ ≤ x^N V + K η` (`N ≥ 1`), `h η < b₁ b₂` with `h ≥ 1`,
`η ≤ x^(N+1)` and `(3 + 2K) x ≤ 1/2`, then `b₁ b₂ ≤ x^(N+1) V (1 + (6 + 4K) x)`. -/
theorem mul_le_pow_mul_one_add {N : ℕ} (hN : N ≠ 0) {x η b₁ b₂ V K h : ℝ} (hx0 : 0 < x)
    (hx1 : x ≤ 1) (hK : 0 ≤ K) (hV0 : 0 ≤ V) (hV2 : V ≤ 2) (hb₁0 : 0 ≤ b₁) (hb₂0 : 0 ≤ b₂)
    (hb₂1 : b₂ ≤ 1) (hb₁ : b₁ ≤ x + η) (hb₂ : b₂ ≤ x ^ N * V + K * η) (hh : 1 ≤ h)
    (hβ : h * η < b₁ * b₂) (hηx : η ≤ x ^ (N + 1)) (hKx : (3 + 2 * K) * x ≤ 1 / 2) :
    b₁ * b₂ ≤ x ^ (N + 1) * V * (1 + (6 + 4 * K) * x) := by
  have hX0 : 0 ≤ x ^ N := pow_nonneg hx0.le _
  have hX1 : x ^ N ≤ 1 := pow_le_one₀ hx0.le hx1
  have hXx : x ^ N ≤ x := pow_le_of_le_one hx0.le hx1 hN
  rw [pow_succ'] at hηx ⊢
  set X := x ^ N
  have hh0 : (0 : ℝ) < h := by linarith
  have hP0 : 0 ≤ b₁ * b₂ := mul_nonneg hb₁0 hb₂0
  -- both outputs are of the size of `x`
  have hηx1 : η ≤ x := hηx.trans (mul_le_of_le_one_right hx0.le hX1)
  have hb₁2 : b₁ ≤ 2 * x := by linarith
  have hKx4 : K * x ≤ 1 / 4 := by linarith
  have hb₂3 : b₂ ≤ 3 * x := by
    have h1 : X * V ≤ X * 2 := mul_le_mul_of_nonneg_left hV2 hX0
    have h2 : K * η ≤ K * (x * X) := mul_le_mul_of_nonneg_left hηx hK
    have h3 : K * x * X ≤ 1 / 4 * X := mul_le_mul_of_nonneg_right hKx4 hX0
    linarith
  -- with `β = b₁ b₂ > h η`: `h b₁ - β ≤ h x` and `h b₂ - K β ≤ h X V`, both nonnegative
  have hA : h * b₁ - b₁ * b₂ ≤ h * x := by
    have h1 : h * b₁ ≤ h * (x + η) := mul_le_mul_of_nonneg_left hb₁ hh0.le
    linarith
  have hB : h * b₂ - K * (b₁ * b₂) ≤ h * (X * V) := by
    have h1 : h * b₂ ≤ h * (X * V + K * η) := mul_le_mul_of_nonneg_left hb₂ hh0.le
    have h2 : K * (h * η) ≤ K * (b₁ * b₂) := mul_le_mul_of_nonneg_left hβ.le hK
    linarith
  have hu : 0 ≤ h * b₁ - b₁ * b₂ := by
    have : 0 ≤ b₁ * (h - b₂) := mul_nonneg hb₁0 (by linarith)
    linarith
  have hKb₁ : K * b₁ ≤ K * (2 * x) := mul_le_mul_of_nonneg_left hb₁2 hK
  have hw : 0 ≤ h * b₂ - K * (b₁ * b₂) := by
    have : 0 ≤ b₂ * (h - K * b₁) := mul_nonneg hb₂0 (by linarith)
    linarith
  -- multiplying: `β (h - (b₂ + K b₁)) ≤ h x X V`
  have key : (h * b₁ - b₁ * b₂) * (h * b₂ - K * (b₁ * b₂)) ≤ (h * x) * (h * (X * V)) :=
    mul_le_mul hA hB hw (mul_nonneg hh0.le hx0.le)
  have hM0 : 0 ≤ x * (X * V) := mul_nonneg hx0.le (mul_nonneg hX0 hV0)
  have key2 : h * ((b₁ * b₂) * (h - (b₂ + K * b₁))) ≤ h * (h * (x * (X * V))) := by
    linarith [mul_nonneg hK (mul_nonneg hP0 hP0)]
  have key3 : (b₁ * b₂) * (h - (b₂ + K * b₁)) ≤ h * (x * (X * V)) :=
    le_of_mul_le_mul_left key2 hh0
  -- and `h ≤ (1 + m) (h - (b₂ + K b₁))` with `m = (6 + 4K) x`
  set m := (6 + 4 * K) * x with hm
  have hm0 : 0 ≤ m := mul_nonneg (by linarith) hx0.le
  have hm1 : m ≤ 1 := by linarith
  have hr : b₂ + K * b₁ ≤ m / 2 := by linarith
  have hD : 0 < h - (b₂ + K * b₁) := by linarith
  have hhD : h ≤ (1 + m) * (h - (b₂ + K * b₁)) := by
    linarith [mul_le_mul_of_nonneg_left hr hm0, mul_le_mul_of_nonneg_left hh hm0,
      mul_nonneg hm0 (sub_nonneg.2 hm1)]
  have hfin : (b₁ * b₂) * (h - (b₂ + K * b₁)) ≤
      (1 + m) * (x * (X * V)) * (h - (b₂ + K * b₁)) := by
    linarith [mul_le_mul_of_nonneg_right hhD hM0]
  linarith [le_of_mul_le_mul_right hfin hD]

/-! ### Step 8: conclusion -/

/-- **Step 8, the value on the product scale**: from `Q ≤ β²`, `β ≤ x^N V (1 + K₇ x)` and
`V ≤ x P + K₆ x^26` with `P ≥ 1`, `Q ≤ x^M P² (1 + K₆ x)² (1 + K₇ x)²` for `M = 2 (N + 1)`. -/
theorem le_pow_mul_sq_mul_sq {N M : ℕ} (hM : M = 2 * (N + 1)) {Q β x V P K₆ K₇ : ℝ}
    (hQ : Q ≤ β ^ 2) (hβ0 : 0 ≤ β) (hβ : β ≤ x ^ N * V * (1 + K₇ * x))
    (hV : V ≤ x * P + K₆ * x ^ 26) (hP : 1 ≤ P) (hx0 : 0 < x) (hx1 : x ≤ 1) (hK₆ : 0 ≤ K₆)
    (hK₇ : 0 ≤ K₇) :
    Q ≤ x ^ M * P ^ 2 * (1 + K₆ * x) ^ 2 * (1 + K₇ * x) ^ 2 := by
  have hx26 : x ^ 26 ≤ x ^ 2 * P :=
    (pow_le_pow_of_le_one hx0.le hx1 (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) hP)
  have hVle : V ≤ x * P * (1 + K₆ * x) := by
    have h1 : K₆ * x ^ 26 ≤ K₆ * (x ^ 2 * P) := mul_le_mul_of_nonneg_left hx26 hK₆
    have e : x * P * (1 + K₆ * x) = x * P + K₆ * (x ^ 2 * P) := by ring
    linarith
  have hZ0 : 0 ≤ 1 + K₇ * x := by have := mul_nonneg hK₇ hx0.le; linarith
  have hβ' : β ≤ x ^ (N + 1) * P * (1 + K₆ * x) * (1 + K₇ * x) :=
    calc β ≤ x ^ N * V * (1 + K₇ * x) := hβ
      _ ≤ x ^ N * (x * P * (1 + K₆ * x)) * (1 + K₇ * x) := by gcongr
      _ = x ^ (N + 1) * P * (1 + K₆ * x) * (1 + K₇ * x) := by ring
  calc Q ≤ β ^ 2 := hQ
    _ ≤ (x ^ (N + 1) * P * (1 + K₆ * x) * (1 + K₇ * x)) ^ 2 := pow_le_pow_left₀ hβ0 hβ' 2
    _ = x ^ M * P ^ 2 * (1 + K₆ * x) ^ 2 * (1 + K₇ * x) ^ 2 := by rw [hM, pow_mul']; ring

/-- **Step 8, the factors**: `(1 + x)(1 + a)²(1 + b)² ≤ 1 + 16 (x + 2a + 2b)` for `x, a, b` in
`[0, 1]`. -/
theorem one_add_mul_sq_mul_sq_le {x a b : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (1 + x) * (1 + a) ^ 2 * (1 + b) ^ 2 ≤ 1 + 16 * (x + 2 * a + 2 * b) := by
  have ha2 : (1 + a) ^ 2 ≤ 1 + 3 * a := by linarith [mul_le_of_le_one_left ha0 ha1]
  have hb2 : (1 + b) ^ 2 ≤ 1 + 3 * b := by linarith [mul_le_of_le_one_left hb0 hb1]
  have hab : (1 + a) ^ 2 * (1 + b) ^ 2 ≤ (1 + 3 * a) * (1 + 3 * b) :=
    mul_le_mul ha2 hb2 (by positivity) (by linarith)
  have hx : (1 + x) * ((1 + a) ^ 2 * (1 + b) ^ 2) ≤ (1 + x) * ((1 + 3 * a) * (1 + 3 * b)) :=
    mul_le_mul_of_nonneg_left hab (by linarith)
  have hab1 : a * b ≤ a := mul_le_of_le_one_right ha0 hb1
  have hxa : x * a ≤ a := mul_le_of_le_one_left ha0 hx1
  have hxb : x * b ≤ b := mul_le_of_le_one_left hb0 hx1
  have habx : a * b * x ≤ a := le_trans (mul_le_of_le_one_right (mul_nonneg ha0 hb0) hx1) hab1
  have e : (1 + x) * (1 + a) ^ 2 * (1 + b) ^ 2 = (1 + x) * ((1 + a) ^ 2 * (1 + b) ^ 2) := by
    ring
  rw [e]
  linarith [hx, hab1, hxa, hxb, habx]

/-- **Step 8, the conclusion**: from `Q ≤ x^M P² (1 + K₆ x)² (1 + K₇ x)²`,
`x R̂ ≤ Γ (1 + a)` with `(1 + a)^M ≤ 1 + x`, and `1 ≤ R ≤ R̂`,
`Q ≤ (1 + C_p / R) P² (Γ / R)^M` with `C_p = 32 (1 + 2 K₆ + 2 K₇)`. -/
theorem le_one_add_div_mul_sq_mul_div_pow {M : ℕ} {Q x P Γ Rh R a K₆ K₇ : ℝ}
    (hQ : Q ≤ x ^ M * P ^ 2 * (1 + K₆ * x) ^ 2 * (1 + K₇ * x) ^ 2) (hx0 : 0 < x)
    (hx1 : x ≤ 1) (hK₆ : 0 ≤ K₆) (hK₇ : 0 ≤ K₇) (hK₆x : K₆ * x ≤ 1) (hK₇x : K₇ * x ≤ 1)
    (hΓ0 : 0 ≤ Γ) (hΓ1 : Γ ≤ 1) (hR : 1 ≤ R) (hRR : R ≤ Rh) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hxR : x * Rh ≤ Γ * (1 + a)) (ha : (1 + a) ^ M ≤ 1 + x) :
    Q ≤ (1 + 32 * (1 + 2 * K₆ + 2 * K₇) / R) * (P ^ 2 * (Γ / R) ^ M) := by
  have hR0 : (0 : ℝ) < R := by linarith
  have hRh0 : (0 : ℝ) < Rh := by linarith
  have hΓRh : 0 ≤ Γ / Rh := div_nonneg hΓ0 hRh0.le
  have hΓR : 0 ≤ Γ / R := div_nonneg hΓ0 hR0.le
  have hΓle : Γ / Rh ≤ Γ / R := div_le_div_of_nonneg_left hΓ0 hR0 hRR
  have hxRh : x ≤ Γ / Rh * (1 + a) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hRh0]
    linarith
  have hxpow : x ^ M ≤ (Γ / R) ^ M * (1 + x) := by
    calc x ^ M ≤ (Γ / Rh * (1 + a)) ^ M := pow_le_pow_left₀ hx0.le hxRh _
      _ = (Γ / Rh) ^ M * (1 + a) ^ M := mul_pow _ _ _
      _ ≤ (Γ / Rh) ^ M * (1 + x) := mul_le_mul_of_nonneg_left ha (pow_nonneg hΓRh _)
      _ ≤ (Γ / R) ^ M * (1 + x) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΓRh hΓle _) (by linarith)
  have hxR2 : R * x ≤ 2 := by
    have hΓa : Γ * (1 + a) ≤ 1 * 2 := mul_le_mul hΓ1 (by linarith) (by linarith) zero_le_one
    have h1 : x * Rh ≤ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_right hRR hx0.le]
  have hF := one_add_mul_sq_mul_sq_le hx0.le hx1 (mul_nonneg hK₆ hx0.le) hK₆x
    (mul_nonneg hK₇ hx0.le) hK₇x
  have hd : 16 * (x + 2 * (K₆ * x) + 2 * (K₇ * x)) ≤ 32 * (1 + 2 * K₆ + 2 * K₇) / R := by
    rw [le_div_iff₀ hR0]
    linarith [mul_le_mul_of_nonneg_left hxR2 (show (0 : ℝ) ≤ 1 + 2 * K₆ + 2 * K₇ by linarith)]
  have hF' :
      (1 + x) * (1 + K₆ * x) ^ 2 * (1 + K₇ * x) ^ 2 ≤ 1 + 32 * (1 + 2 * K₆ + 2 * K₇) / R := by
    linarith [hF, hd]
  have hQ2 :
      Q ≤ (Γ / R) ^ M * (P ^ 2 * ((1 + x) * (1 + K₆ * x) ^ 2 * (1 + K₇ * x) ^ 2)) := by
    calc Q ≤ x ^ M * (P ^ 2 * (1 + K₆ * x) ^ 2 * (1 + K₇ * x) ^ 2) :=
          hQ.trans_eq (by ring)
      _ ≤ (Γ / R) ^ M * (1 + x) * (P ^ 2 * (1 + K₆ * x) ^ 2 * (1 + K₇ * x) ^ 2) :=
          mul_le_mul_of_nonneg_right hxpow (by positivity)
      _ = (Γ / R) ^ M * (P ^ 2 * ((1 + x) * (1 + K₆ * x) ^ 2 * (1 + K₇ * x) ^ 2)) := by
          ring
  refine hQ2.trans ?_
  calc (Γ / R) ^ M * (P ^ 2 * ((1 + x) * (1 + K₆ * x) ^ 2 * (1 + K₇ * x) ^ 2))
      ≤ (Γ / R) ^ M * (P ^ 2 * (1 + 32 * (1 + 2 * K₆ + 2 * K₇) / R)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF' (sq_nonneg P)) (pow_nonneg hΓR _)
    _ = (1 + 32 * (1 + 2 * K₆ + 2 * K₇) / R) * (P ^ 2 * (Γ / R) ^ M) := by ring

end PosetLaws.Undecidability.FourPortPrice
