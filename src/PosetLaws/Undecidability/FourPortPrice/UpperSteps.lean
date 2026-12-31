/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.FourPortPrice.Program

/-!
# The relative upper bound: constants and Steps 1–5 on readings

Steps 1–5 of the relative upper bound of the four-port price, as inequalities between real
numbers, and the explicit constants of the bound. The readings of the price program enter as
real numbers with explicit error bounds (products within `C η`, affine constraints within `η`);
no laws occur here.

* Constants: `chainConst C = K₂`, `Representation.coeffSum E = A_E`, `scaleConst E C` (every
  requirement on the scale follows from `scaleConst E C * x ≤ 1`, `scale_requirements`), the
  bound `upperEps E C x₀` on `ξ`, the lower bound `upperH d C ξ` on `h` and the constant
  `upperCp C` of the relative bound.
* Step 1: the label output `b₂ ≤ X ℓ_V + K₂ η` with `X ≈ x^65536` (`le_mul_add_chainConst_mul`)
  and the product scale `b₁ b₂ ≤ 4 x^(N+1)` from `b₂ ≤ x^N V + K η` (`mul_le_four_mul_pow`).
* Step 3: a form vanishes at the rounding (`eval_eq_zero_of_approx`).
* Step 4: the phase is near `l ∈ {0, 1}` (`exists_abs_sub_le_of_abs_sub_mul_self_le`) and
  `ℓ_z` is near `2^(-l) t` (`abs_sub_div_two_pow_le`).
* Step 5: the margins bound `γ` (`le_sub_add_of_margin_left`, `le_add_sub_of_margin_right`, both
  from `abs_sub_mul_mul_le_of_approx`), and
  the ramp is positive with `x R̂ ≤ γ_ĵl(t) (1 + 2 K₅ x^24)` (`tent_pos_and_mul_le`), since
  `min(u, 2 - u) ≤ 1`.

The exponent of the product scale is a general `N` (the price program uses `N = 65536`).

All constants are explicit. Outline: GUIDE.md §11.6, "The upper bound".
-/

@[expose] public section

namespace PosetLaws.Undecidability.FourPortPrice

open Finset GateMachine Slot

/-! ### Constants -/

/-- The constant `K₂ = 2 · 4^17 C + C + 1` of Step 1: the output mass `b₂` is at most
`x^65536 ℓ_V + K₂ η`. -/
noncomputable def chainConst (C : ℝ) : ℝ :=
  2 * 4 ^ 17 * C + C + 1

/-- The sum `A_E = ∑_F ∑_s |c^F_s|` of the absolute values of the coefficients of the forms of a
representation. -/
noncomputable def Representation.coeffSum (E : Representation) : ℝ :=
  (E.forms.map fun F => ∑ s ∈ E.pairs, |(F.coeff s : ℝ)|).sum

/-- The constant `K` of the requirements on the scale: every requirement of Steps 1–8 on the
scale `x` follows from `K x ≤ 1` (`scale_requirements`). -/
noncomputable def scaleConst (E : Representation) (C : ℝ) : ℝ :=
  2 + C + 2 * (6 * C * E.coeffSum + 1) + 2 * (13 * C + 13) + 4 * priceExp * (13 * C + 13) +
    2 * (3 + 2 * chainConst C) + (11 * C + 9) + (6 + 4 * chainConst C)

/-- The bound `ε = min (x₀ / 2) (1 / (2 K))` on `ξ`, with `K = scaleConst E C`. -/
noncomputable def upperEps (E : Representation) (C x₀ : ℝ) : ℝ :=
  min (x₀ / 2) (1 / (2 * scaleConst E C))

/-- The lower bound `H = 1 / ξ + 2^d + 4 K₂ + 4` on `h`. -/
noncomputable def upperH (d : ℕ) (C ξ : ℝ) : ℝ :=
  1 / ξ + 2 ^ d + 4 * chainConst C + 4

/-- The constant `C_p = 32 (1 + 2 K₆ + 2 K₇)` of the relative bound, with `K₆ = 11 C + 9` and
`K₇ = 6 + 4 K₂`. -/
noncomputable def upperCp (C : ℝ) : ℝ :=
  32 * (1 + 2 * (11 * C + 9) + 2 * (6 + 4 * chainConst C))

/-- The chain constant `K₂` is nonnegative for `C ≥ 0`. -/
theorem chainConst_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ chainConst C := by
  unfold chainConst
  positivity

/-- The coefficient sum `A_E` is nonnegative. -/
theorem Representation.coeffSum_nonneg (E : Representation) : 0 ≤ E.coeffSum :=
  List.sum_nonneg fun _ h => by
    obtain ⟨F, -, rfl⟩ := List.mem_map.1 h
    exact sum_nonneg fun _ _ => abs_nonneg _

/-- The coefficient sum of one form is at most `A_E`. -/
theorem Representation.sum_abs_coeff_le_coeffSum {E : Representation}
    {F : MvPolynomial (Fin (E.k + 1)) ℤ} (hF : F ∈ E.forms) :
    ∑ s ∈ E.pairs, |(F.coeff s : ℝ)| ≤ E.coeffSum :=
  List.single_le_sum (fun _ h => by
    obtain ⟨F, -, rfl⟩ := List.mem_map.1 h
    exact sum_nonneg fun _ _ => abs_nonneg _) _ (List.mem_map_of_mem hF)

/-- The scale constant `K` is positive for `C ≥ 0`. -/
theorem scaleConst_pos (E : Representation) {C : ℝ} (hC : 0 ≤ C) : 0 < scaleConst E C := by
  have := E.coeffSum_nonneg
  have := chainConst_nonneg hC
  unfold scaleConst
  positivity

/-- The bound `ε` on `ξ` is positive. -/
theorem upperEps_pos (E : Representation) {C x₀ : ℝ} (hC : 0 ≤ C) (hx₀ : 0 < x₀) :
    0 < upperEps E C x₀ :=
  lt_min (by positivity) (by have := scaleConst_pos E hC; positivity)

/-- The constant `C_p` of the relative bound is at least `1`. -/
theorem one_le_upperCp {C : ℝ} (hC : 0 ≤ C) : 1 ≤ upperCp C := by
  have := chainConst_nonneg hC
  unfold upperCp
  nlinarith

/-- If `h ≥ H`, then `h ≥ 1 / ξ`, `h ≥ 2^d` and `h ≥ 4 K₂ + 4`. -/
theorem le_of_upperH_le {d : ℕ} {C ξ h : ℝ} (hC : 0 ≤ C) (hξ : 0 < ξ) (hh : upperH d C ξ ≤ h) :
    1 / ξ ≤ h ∧ 2 ^ d ≤ h ∧ 4 * chainConst C + 4 ≤ h := by
  have := chainConst_nonneg hC
  have : 0 < 1 / ξ := by positivity
  have : (0 : ℝ) < 2 ^ d := by positivity
  unfold upperH at hh
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **The requirements on the scale** (the last step): all of them
follow from `K x ≤ 1`, `K = scaleConst E C`. -/
theorem scale_requirements {E : Representation} {C x : ℝ} (hC : 1 ≤ C) (hx : 0 ≤ x)
    (hK : scaleConst E C * x ≤ 1) :
    x ≤ 1 / 2 ∧ C * x ^ 26 ≤ 1 ∧ (6 * C * E.coeffSum + 1) * x ^ 24 < 1 ∧
      (13 * C + 13) * x ^ 24 ≤ 1 / 2 ∧ 4 * priceExp * (13 * C + 13) * x ^ 24 ≤ x ∧
      (3 + 2 * chainConst C) * x ≤ 1 / 2 ∧ (11 * C + 9) * x ≤ 1 ∧
      (6 + 4 * chainConst C) * x ≤ 1 := by
  have hC0 : 0 ≤ C := by linarith
  have ha := E.coeffSum_nonneg
  have hc := chainConst_nonneg hC0
  have hp : (0 : ℝ) ≤ priceExp := Nat.cast_nonneg _
  have n1 : 0 ≤ 6 * C * E.coeffSum := mul_nonneg (mul_nonneg (by norm_num) hC0) ha
  have n2 : 0 ≤ 4 * (priceExp : ℝ) * (13 * C + 13) :=
    mul_nonneg (mul_nonneg (by norm_num) hp) (by linarith)
  have key : ∀ T : ℝ, T ≤ scaleConst E C → T * x ≤ 1 := fun T hT =>
    (mul_le_mul_of_nonneg_right hT hx).trans hK
  have hK2 : (2 : ℝ) ≤ scaleConst E C := by unfold scaleConst; linarith
  have hx2 : x ≤ 1 / 2 := by
    have := key 2 hK2
    linarith
  have hx1 : x ≤ 1 := by linarith
  have hpx : ∀ n : ℕ, n ≠ 0 → x ^ n ≤ x := fun n hn => pow_le_of_le_one hx hx1 hn
  refine ⟨hx2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hCK : C ≤ scaleConst E C := by unfold scaleConst; linarith
    have h1 := key C hCK
    have h2 : C * x ^ 26 ≤ C * x := mul_le_mul_of_nonneg_left (hpx 26 (by norm_num)) hC0
    linarith
  · have hT : 0 ≤ 6 * C * E.coeffSum + 1 := by linarith
    have h1 := key (2 * (6 * C * E.coeffSum + 1)) (by unfold scaleConst; linarith)
    have h2 : (6 * C * E.coeffSum + 1) * x ^ 24 ≤ (6 * C * E.coeffSum + 1) * x :=
      mul_le_mul_of_nonneg_left (hpx 24 (by norm_num)) hT
    linarith
  · have h1 := key (2 * (13 * C + 13)) (by unfold scaleConst; linarith)
    have h2 : (13 * C + 13) * x ^ 24 ≤ (13 * C + 13) * x :=
      mul_le_mul_of_nonneg_left (hpx 24 (by norm_num)) (by linarith)
    linarith
  · have h1 := key (4 * (priceExp : ℝ) * (13 * C + 13)) (by unfold scaleConst; linarith)
    have h2 : x ^ 23 ≤ x := hpx 23 (by norm_num)
    have h3 : 0 ≤ x ^ 23 := pow_nonneg hx 23
    calc 4 * (priceExp : ℝ) * (13 * C + 13) * x ^ 24
        = (4 * (priceExp : ℝ) * (13 * C + 13) * x) * x ^ 23 := by ring
      _ ≤ 1 * x ^ 23 := mul_le_mul_of_nonneg_right h1 h3
      _ = x ^ 23 := one_mul _
      _ ≤ x := h2
  · have h1 := key (2 * (3 + 2 * chainConst C)) (by unfold scaleConst; linarith)
    linarith
  · have h1 := key (11 * C + 9) (by unfold scaleConst; linarith)
    linarith
  · have h1 := key (6 + 4 * chainConst C) (by unfold scaleConst; linarith)
    linarith

/-! ### Step 1: the scale is small and positive -/

/-- **Step 1, the label output**: from `|b - p| ≤ η` (linking residual), `|p - y V| ≤ C η`
(product `P_* = y₁₆ V`) and `|y - X| ≤ 4^17 C η` (the chain), `b ≤ X V + K₂ η`. -/
theorem le_mul_add_chainConst_mul {b p y V X C η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η) (hV0 : 0 ≤ V)
    (hV2 : V ≤ 2) (hb : |b - p| ≤ η) (hp : |p - y * V| ≤ C * η)
    (hy : |y - X| ≤ 4 ^ 17 * C * η) :
    b ≤ X * V + chainConst C * η := by
  unfold chainConst
  have h1 := (abs_le.1 hb).2
  have h2 := (abs_le.1 hp).2
  have h3 := (abs_le.1 hy).2
  have h4 : (y - X) * V ≤ 4 ^ 17 * C * η * V := mul_le_mul_of_nonneg_right h3 hV0
  have h5 : 4 ^ 17 * C * η * V ≤ 4 ^ 17 * C * η * 2 :=
    mul_le_mul_of_nonneg_left hV2 (mul_nonneg (mul_nonneg (by positivity) hC) hη)
  linarith

/-- **Step 1, the product scale**: if `b₁ ≤ x + η`, `b₂ ≤ x^N V + K η`, `V ≤ 2`,
`h ≥ 4 K + 4` and `h η < b₁ b₂ ≤ 1`, then `b₁ b₂ ≤ 4 x^(N+1)`. -/
theorem mul_le_four_mul_pow {N : ℕ} {x η b₁ b₂ V K h : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hη : 0 ≤ η) (hK : 0 ≤ K) (hV2 : V ≤ 2) (hb₂0 : 0 ≤ b₂) (hb₁1 : b₁ ≤ 1) (hb₂1 : b₂ ≤ 1)
    (hb₁ : b₁ ≤ x + η) (hb₂ : b₂ ≤ x ^ N * V + K * η) (hh : 4 * K + 4 ≤ h)
    (hβ : h * η < b₁ * b₂) :
    b₁ * b₂ ≤ 4 * x ^ (N + 1) := by
  have hKη : 0 ≤ K * η := mul_nonneg hK hη
  have hβ1 : b₁ * b₂ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hb₁1 hb₂0
    linarith
  have hη1 : η ≤ 1 := by
    have h4η : 4 * η ≤ h * η := mul_le_mul_of_nonneg_right (by linarith) hη
    linarith
  have hX0 : 0 ≤ x ^ N := pow_nonneg hx0 _
  have hX1 : x ^ N ≤ 1 := pow_le_one₀ hx0 hx1
  rw [pow_succ']
  generalize x ^ N = X at hX0 hX1 hb₂ ⊢
  -- `b₁ b₂ ≤ (x + η) (2 X + K η) ≤ 2 x X + (2 K + 1) η` and `(4 K + 4) η ≤ h η < b₁ b₂`
  have hB : b₁ * b₂ ≤ (x + η) * (X * 2 + K * η) := by
    refine mul_le_mul hb₁ (hb₂.trans ?_) hb₂0 (by linarith)
    gcongr
  have t1 : K * η * x ≤ K * η := mul_le_of_le_one_right hKη hx1
  have t2 : η * X ≤ η := mul_le_of_le_one_right hη hX1
  have t3 : K * η * η ≤ K * η := mul_le_of_le_one_right hKη hη1
  have hm : (4 * K + 4) * η ≤ h * η := mul_le_mul_of_nonneg_right hh hη
  linarith

/-! ### Steps 2–3: a genuine certificate -/

/-- **Step 3, one product**: if `p, q ∈ [0, 2]` are within `c ≤ 1` of `x m` and `x n`, then
`p q` is within `5 c` of `x² m n`. -/
theorem abs_mul_sub_sq_mul_le {p q x m n c : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) (hq0 : 0 ≤ q)
    (hq2 : q ≤ 2) (hc1 : c ≤ 1) (hp : |p - x * m| ≤ c) (hq : |q - x * n| ≤ c) :
    |p * q - x ^ 2 * (m * n)| ≤ 5 * c := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans hp
  have hq' : |q| ≤ 2 := abs_le.2 ⟨by linarith, hq2⟩
  have hxm : |x * m| ≤ 3 :=
    abs_le.2 ⟨by linarith [(abs_le.1 hp).2], by linarith [(abs_le.1 hp).1]⟩
  have h1 : p * q - x ^ 2 * (m * n) = (p - x * m) * q + (x * m) * (q - x * n) := by ring
  rw [h1]
  calc |(p - x * m) * q + (x * m) * (q - x * n)|
      ≤ |(p - x * m) * q| + |(x * m) * (q - x * n)| := abs_add_le _ _
    _ = |p - x * m| * |q| + |x * m| * |q - x * n| := by rw [abs_mul, abs_mul]
    _ ≤ c * 2 + 3 * c := add_le_add (mul_le_mul hp hq' (abs_nonneg _) hc0)
          (mul_le_mul hxm hq (abs_nonneg _) (by norm_num))
    _ = 5 * c := by ring

/-- **Step 3, a form vanishes at the rounding**: if the registers are within `C x^26` of
`x n_a`, every product slot `Π_s` is within `C η` of its product, the residual of the form `F`
is at most `η ≤ x^26`, and `(6 C A + 1) x^24 < 1` with `A ≥ ∑_s |c^F_s|`, then `F(n) = 0`. -/
theorem eval_eq_zero_of_approx {E : Representation} {F : MvPolynomial (Fin (E.k + 1)) ℤ}
    (hF : F ∈ E.forms) {ℓ : Slot E → ℝ} {n : Fin (E.k + 1) → ℕ} {x η C A : ℝ} (hx : 0 < x)
    (hηx : η ≤ x ^ 26) (hC : 1 ≤ C) (hCx : C * x ^ 26 ≤ 1)
    (hA : ∑ s ∈ E.pairs, |(F.coeff s : ℝ)| ≤ A) (hAx : (6 * C * A + 1) * x ^ 24 < 1)
    (hrange : ∀ w, 0 ≤ ℓ w ∧ ℓ w ≤ 2) (hn : ∀ a, |ℓ (v a) - x * n a| ≤ C * x ^ 26)
    (hpi : ∀ s : {s // s ∈ E.pairs},
      |ℓ (pi s) - ℓ (v (E.pairFst s.val)) * ℓ (v (E.pairSnd s.val))| ≤ C * η)
    (hres : |∑ s : {s // s ∈ E.pairs}, (F.coeff s.val : ℝ) * ℓ (pi s)| ≤ η) :
    MvPolynomial.eval (fun a => (n a : ℤ)) F = 0 := by
  -- the value of `F` as a real sum over the subtype of the occurring monomials
  have hZ : ((MvPolynomial.eval (fun a => (n a : ℤ)) F : ℤ) : ℝ) =
      ∑ s : {s // s ∈ E.pairs}, (F.coeff s.val : ℝ) *
        ((n (E.pairFst s.val) : ℝ) * (n (E.pairSnd s.val) : ℝ)) := by
    rw [Representation.eval_eq_sum_pairs hF]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    exact (Finset.sum_coe_sort E.pairs (fun s =>
      (F.coeff s : ℝ) * ((n (E.pairFst s) : ℝ) * (n (E.pairSnd s) : ℝ)))).symm
  set z := MvPolynomial.eval (fun a => (n a : ℤ)) F with hz_def
  have hx2 : 0 < x ^ 2 := pow_pos hx 2
  have hCη : C * η ≤ C * x ^ 26 := mul_le_mul_of_nonneg_left hηx (by linarith)
  -- each product slot is within `6 C x^26` of `x^2 n_a n_b`
  have hterm : ∀ s : {s // s ∈ E.pairs},
      |x ^ 2 * ((n (E.pairFst s.val) : ℝ) * (n (E.pairSnd s.val) : ℝ)) - ℓ (pi s)|
        ≤ 6 * (C * x ^ 26) := by
    intro s
    set p := ℓ (v (E.pairFst s.val))
    set q := ℓ (v (E.pairSnd s.val))
    have hpq := abs_mul_sub_sq_mul_le (hrange _).1 (hrange _).2 (hrange _).1 (hrange _).2 hCx
      (hn (E.pairFst s.val)) (hn (E.pairSnd s.val))
    calc |x ^ 2 * ((n (E.pairFst s.val) : ℝ) * (n (E.pairSnd s.val) : ℝ)) - ℓ (pi s)|
        ≤ |x ^ 2 * ((n (E.pairFst s.val) : ℝ) * (n (E.pairSnd s.val) : ℝ)) - p * q| +
          |p * q - ℓ (pi s)| := abs_sub_le _ _ _
      _ ≤ 5 * (C * x ^ 26) + C * x ^ 26 := by
          exact add_le_add (by rwa [abs_sub_comm])
            (by rw [abs_sub_comm]; exact (hpi s).trans hCη)
      _ = 6 * (C * x ^ 26) := by ring
  have hA' : ∑ s : {s // s ∈ E.pairs}, |(F.coeff s.val : ℝ)| ≤ A :=
    (Finset.sum_coe_sort E.pairs (fun s => |(F.coeff s : ℝ)|)).trans_le hA
  -- the defect of the certificate: `x^2 Z - S` is at most `A · 6 C x^26`
  have hsplit : x ^ 2 * (∑ s : {s // s ∈ E.pairs}, (F.coeff s.val : ℝ) *
        ((n (E.pairFst s.val) : ℝ) * (n (E.pairSnd s.val) : ℝ)))
      - ∑ s : {s // s ∈ E.pairs}, (F.coeff s.val : ℝ) * ℓ (pi s) =
      ∑ s : {s // s ∈ E.pairs}, (F.coeff s.val : ℝ) *
        (x ^ 2 * ((n (E.pairFst s.val) : ℝ) * (n (E.pairSnd s.val) : ℝ)) - ℓ (pi s)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hbig : |x ^ 2 * (∑ s : {s // s ∈ E.pairs}, (F.coeff s.val : ℝ) *
        ((n (E.pairFst s.val) : ℝ) * (n (E.pairSnd s.val) : ℝ)))
      - ∑ s : {s // s ∈ E.pairs}, (F.coeff s.val : ℝ) * ℓ (pi s)|
      ≤ A * (6 * (C * x ^ 26)) := by
    rw [hsplit]
    calc |∑ s : {s // s ∈ E.pairs}, (F.coeff s.val : ℝ) *
          (x ^ 2 * ((n (E.pairFst s.val) : ℝ) * (n (E.pairSnd s.val) : ℝ)) - ℓ (pi s))|
        ≤ ∑ s : {s // s ∈ E.pairs}, |(F.coeff s.val : ℝ) *
          (x ^ 2 * ((n (E.pairFst s.val) : ℝ) * (n (E.pairSnd s.val) : ℝ)) - ℓ (pi s))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : {s // s ∈ E.pairs}, |(F.coeff s.val : ℝ)| *
          |x ^ 2 * ((n (E.pairFst s.val) : ℝ) * (n (E.pairSnd s.val) : ℝ)) - ℓ (pi s)| := by
          simp only [abs_mul]
      _ ≤ ∑ s : {s // s ∈ E.pairs}, |(F.coeff s.val : ℝ)| * (6 * (C * x ^ 26)) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hterm s) (abs_nonneg _)
      _ = (∑ s : {s // s ∈ E.pairs}, |(F.coeff s.val : ℝ)|) * (6 * (C * x ^ 26)) := by
          rw [Finset.sum_mul]
      _ ≤ A * (6 * (C * x ^ 26)) :=
          mul_le_mul_of_nonneg_right hA'
            (mul_nonneg (by norm_num) (mul_nonneg (zero_le_one.trans hC) (by positivity)))
  -- so `|x^2 z| ≤ (6 C A + 1) x^26`
  have hmain : |x ^ 2 * (z : ℝ)| ≤ (6 * C * A + 1) * x ^ 26 := by
    rw [hZ]
    have h1 := abs_le.1 hbig
    have h2 := abs_le.1 hres
    have e : (6 * C * A + 1) * x ^ 26 = A * (6 * (C * x ^ 26)) + x ^ 26 := by ring
    rw [e]
    exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  rw [abs_mul, abs_of_pos hx2] at hmain
  have hzr : |(z : ℝ)| < 1 := by
    have h4 : |(z : ℝ)| * x ^ 2 < 1 * x ^ 2 := by
      calc |(z : ℝ)| * x ^ 2 = x ^ 2 * |(z : ℝ)| := mul_comm _ _
        _ ≤ (6 * C * A + 1) * x ^ 26 := hmain
        _ = ((6 * C * A + 1) * x ^ 24) * x ^ 2 := by ring
        _ < 1 * x ^ 2 := mul_lt_mul_of_pos_right hAx hx2
    exact lt_of_mul_lt_mul_right h4 hx2.le
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast hzr)

/-! ### Step 4: the phase -/

/-- **Step 4, the phase**: a number `θ ≥ 0` with `|θ - θ²| ≤ c` is within `2 c` of `0` or
`1`. -/
theorem exists_abs_sub_le_of_abs_sub_mul_self_le {θ c : ℝ} (h0 : 0 ≤ θ)
    (hc : |θ - θ * θ| ≤ c) : ∃ l : Fin 2, |θ - (l : ℕ)| ≤ 2 * c := by
  have hle := abs_le.mp hc
  have hc0 : 0 ≤ c := le_trans (abs_nonneg _) hc
  by_cases hθ : θ ≤ 1 / 2
  · refine ⟨0, ?_⟩
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
    rw [abs_of_nonneg h0]
    nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 / 2 - θ)]
  · refine ⟨1, ?_⟩
    simp only [Fin.val_one, Nat.cast_one]
    rw [abs_le]
    by_cases h1 : θ ≤ 1
    · constructor
      · have hp : (0 : ℝ) ≤ θ - 1 / 2 := by linarith
        have hq : (0 : ℝ) ≤ 1 - θ := by linarith
        nlinarith [mul_nonneg hp hq]
      · linarith
    · constructor
      · linarith
      · have hp : (0 : ℝ) ≤ θ - 1 := by linarith
        have hq : (0 : ℝ) ≤ θ - 1 / 2 := by linarith
        nlinarith [mul_nonneg hp hq]

/-- **Step 4, the halved parameter**: from the constraints `z - t' + e₁/2 = 0`, `t' - t = 0`, the
product `e₁ = t' θ` and the phase `|θ - l| ≤ 2 (C + 1) η`, `ℓ_z` is within `(4 + 2C) η` of
`2^(-l) t`. -/
theorem abs_sub_div_two_pow_le {z t' e₁ θ t η C : ℝ} {l : Fin 2} (hη : 0 ≤ η) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hz : |z - t' + e₁ / 2| ≤ η)
    (ht' : |t' - t| ≤ η) (he₁ : |e₁ - t' * θ| ≤ C * η) (hθ : |θ - (l : ℕ)| ≤ 2 * (C + 1) * η) :
    |z - t / 2 ^ (l : ℕ)| ≤ (4 + 2 * C) * η := by
  have hsplit : z - t / 2 ^ (l : ℕ) = (z - t' + e₁ / 2) + (t' - t) - (e₁ - t' * θ) / 2
      - ((t' - t) * θ + t * (θ - (l : ℕ))) / 2 := by
    fin_cases l <;> simp <;> ring
  have hA : |(t' - t) * θ| ≤ 2 * η := by
    rw [abs_mul]
    have h2 : |θ| ≤ 2 := by rw [abs_of_nonneg hθ0]; exact hθ2
    calc |t' - t| * |θ| ≤ η * 2 := mul_le_mul ht' h2 (abs_nonneg _) hη
      _ = 2 * η := by ring
  have hB : |t * (θ - (l : ℕ))| ≤ 2 * (C + 1) * η := by
    rw [abs_mul]
    have h1 : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht1
    calc |t| * |θ - (l : ℕ)| ≤ 1 * (2 * (C + 1) * η) :=
          mul_le_mul h1 hθ (abs_nonneg _) zero_le_one
      _ = 2 * (C + 1) * η := one_mul _
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  have hz' := abs_le.mp hz
  have ht'' := abs_le.mp ht'
  have he' := abs_le.mp he₁
  rw [hsplit, abs_le]
  constructor <;> linarith [hA'.1, hA'.2, hB'.1, hB'.2, hz'.1, hz'.2, ht''.1, ht''.2,
    he'.1, he'.2]

/-! ### Step 5: the tent, relative near the endpoints -/

/-- **Step 5, the height**: `x` times the height of `n` is at most `c` if every `x n_a` is. -/
theorem Representation.mul_height_le {E : Representation} {n : Fin (E.k + 1) → ℕ} {x c : ℝ}
    (h : ∀ a, x * n a ≤ c) : x * E.height n ≤ c := by
  obtain ⟨a, -, ha⟩ := exists_mem_eq_sup univ univ_nonempty n
  rw [Representation.height, ha]
  exact h a

/-- **Step 5, the product `e₂ = b z`**: if `e₂` is within `C η` of `b z`, the register `b` is
within `C x^26` of `x B` with `x B ∈ [0, 3]`, and `z ∈ [0, 2]` is within `(4 + 2 C) η` of `w`,
with `η ≤ x^26`, then `e₂` is within `(9 C + 12) x^26` of `x B w`. -/
theorem abs_sub_mul_mul_le_of_approx {x e₂ b z w B η C : ℝ} (hC : 0 ≤ C) (hηx : η ≤ x ^ 26)
    (hz0 : 0 ≤ z) (hz2 : z ≤ 2) (hB0 : 0 ≤ x * B) (hB3 : x * B ≤ 3)
    (he₂ : |e₂ - b * z| ≤ C * η) (hb : |b - x * B| ≤ C * x ^ 26)
    (hzw : |z - w| ≤ (4 + 2 * C) * η) :
    |e₂ - x * B * w| ≤ (9 * C + 12) * x ^ 26 := by
  have hCη : C * η ≤ C * x ^ 26 := mul_le_mul_of_nonneg_left hηx hC
  have hb' : |(b - x * B) * z| ≤ C * x ^ 26 * 2 := by
    rw [abs_mul, abs_of_nonneg hz0]
    exact mul_le_mul hb hz2 hz0 (by positivity)
  have hzw' : |x * B * (z - w)| ≤ 3 * ((4 + 2 * C) * x ^ 26) := by
    rw [abs_mul, abs_of_nonneg hB0]
    exact mul_le_mul hB3 (hzw.trans (by gcongr)) (abs_nonneg _) (by norm_num)
  calc |e₂ - x * B * w| = |(e₂ - b * z) + (b - x * B) * z + x * B * (z - w)| := by
        congr 1; ring
    _ ≤ |e₂ - b * z| + |(b - x * B) * z| + |x * B * (z - w)| :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ C * x ^ 26 + C * x ^ 26 * 2 + 3 * ((4 + 2 * C) * x ^ 26) := by
        gcongr
        exact he₂.trans hCη
    _ = (9 * C + 12) * x ^ 26 := by ring

/-- Dividing `x γ ≤ x D + K x^(n+1)` by `x > 0`. -/
private theorem le_add_mul_pow_of_mul_le {x γ D K : ℝ} {n : ℕ} (hx : 0 < x)
    (h : x * γ ≤ x * D + K * x ^ (n + 1)) : γ ≤ D + K * x ^ n := by
  refine le_of_mul_le_mul_left ?_ hx
  calc x * γ ≤ x * D + K * x ^ (n + 1) := h
    _ = x * (D + K * x ^ n) := by ring

/-- **Step 5, the left margin**: from `e₂ - a - e₃ - 4σ = 0` (`σ ≥ 0`), the products `e₃ = x γ`,
`e₂ = b z`, the registers `a ≈ x A`, `b ≈ x B` and `z ≈ w`, `γ ≤ B w - A + (11 C + 13) x^25`. -/
theorem le_sub_add_of_margin_left {x γ e₂ e₃ a b z σ w A B η C : ℝ} (hx : 0 < x) (hC : 0 ≤ C)
    (hηx : η ≤ x ^ 26) (hσ : 0 ≤ σ) (hz0 : 0 ≤ z) (hz2 : z ≤ 2) (hB0 : 0 ≤ x * B)
    (hB3 : x * B ≤ 3) (hm : |e₂ - a - e₃ - 4 * σ| ≤ η) (he₃ : |e₃ - x * γ| ≤ C * η)
    (he₂ : |e₂ - b * z| ≤ C * η) (ha : |a - x * A| ≤ C * x ^ 26) (hb : |b - x * B| ≤ C * x ^ 26)
    (hzw : |z - w| ≤ (4 + 2 * C) * η) :
    γ ≤ B * w - A + (11 * C + 13) * x ^ 25 := by
  have hbz := abs_le.1 (abs_sub_mul_mul_le_of_approx hC hηx hz0 hz2 hB0 hB3 he₂ hb hzw)
  have hCη : C * η ≤ C * x ^ 26 := mul_le_mul_of_nonneg_left hηx hC
  refine le_add_mul_pow_of_mul_le (n := 25) hx ?_
  simp only [Nat.reduceAdd]
  linarith [(abs_le.1 hm).1, (abs_le.1 he₃).1, (abs_le.1 ha).1, hbz.2]

/-- **Step 5, the right margin**: from `a + 2x - e₂ - e₃ - 4σ = 0` (`σ ≥ 0`) and the same
approximations as the left margin, `γ ≤ A + 2 - B w + (11 C + 13) x^25`. -/
theorem le_add_sub_of_margin_right {x γ e₂ e₃ a b z σ w A B η C : ℝ} (hx : 0 < x) (hC : 0 ≤ C)
    (hηx : η ≤ x ^ 26) (hσ : 0 ≤ σ) (hz0 : 0 ≤ z) (hz2 : z ≤ 2) (hB0 : 0 ≤ x * B)
    (hB3 : x * B ≤ 3) (hm : |a + 2 * x - e₂ - e₃ - 4 * σ| ≤ η) (he₃ : |e₃ - x * γ| ≤ C * η)
    (he₂ : |e₂ - b * z| ≤ C * η) (ha : |a - x * A| ≤ C * x ^ 26) (hb : |b - x * B| ≤ C * x ^ 26)
    (hzw : |z - w| ≤ (4 + 2 * C) * η) :
    γ ≤ A + 2 - B * w + (11 * C + 13) * x ^ 25 := by
  have hbz := abs_le.1 (abs_sub_mul_mul_le_of_approx hC hηx hz0 hz2 hB0 hB3 he₂ hb hzw)
  have hCη : C * η ≤ C * x ^ 26 := mul_le_mul_of_nonneg_left hηx hC
  refine le_add_mul_pow_of_mul_le (n := 25) hx ?_
  simp only [Nat.reduceAdd]
  linarith [(abs_le.1 hm).1, (abs_le.1 he₃).1, (abs_le.1 ha).2, hbz.1]

/-- **Step 5, the ramp**: if `x R ≤ γ + 2 C x^26` with `R ≥ 1`, and `γ` is at most `u` and
`2 - u` up to `(11 C + 13) x^25`, then the tent at `u` is positive and
`x R ≤ tent u (1 + 2 K₅ x^24)`, `K₅ = 13 C + 13`, provided `K₅ x^24 ≤ 1/2`. -/
theorem tent_pos_and_mul_le {x γ u R C : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hC : 1 ≤ C)
    (hR : 1 ≤ R) (hxR : x * R ≤ γ + 2 * C * x ^ 26) (hl : γ ≤ u + (11 * C + 13) * x ^ 25)
    (hr : γ ≤ 2 - u + (11 * C + 13) * x ^ 25) (hsmall : (13 * C + 13) * x ^ 24 ≤ 1 / 2) :
    0 < tent u ∧ x * R ≤ tent u * (1 + 2 * (13 * C + 13) * x ^ 24) := by
  have hC0 : 0 ≤ C := by linarith
  have h25 : 0 ≤ x ^ 25 := pow_nonneg hx.le _
  have hx24 : 0 ≤ x ^ 24 := pow_nonneg hx.le _
  have hx26 : x ^ 26 ≤ x ^ 25 := by
    have e : x ^ 26 = x ^ 25 * x := by ring
    rw [e]
    exact mul_le_of_le_one_right h25 hx1
  have hCx : C * x ^ 26 ≤ C * x ^ 25 := mul_le_mul_of_nonneg_left hx26 hC0
  have hγΓ : γ - (11 * C + 13) * x ^ 25 ≤ min 1 (min u (2 - u)) :=
    le_min (by linarith) (le_min (by linarith) (by linarith))
  have hxR' : x * R ≤ min 1 (min u (2 - u)) + (13 * C + 13) * x ^ 25 := by
    linarith
  have hxR1 : x ≤ x * R := le_mul_of_one_le_right hx.le hR
  have hK25 : (13 * C + 13) * x ^ 25 ≤ x / 2 := by
    have e : (13 * C + 13) * x ^ 25 = x * ((13 * C + 13) * x ^ 24) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hsmall hx.le
    linarith
  have hpos : 0 < min 1 (min u (2 - u)) := by linarith
  have hm2 : x ≤ 2 * min 1 (min u (2 - u)) := by linarith
  have hK : 0 ≤ (13 * C + 13) * x ^ 24 := mul_nonneg (by linarith) hx24
  have hK2 := mul_le_mul_of_nonneg_left hm2 hK
  refine ⟨by rw [tent_eq_of_pos hpos]; exact hpos, ?_⟩
  rw [tent_eq_of_pos hpos]
  nlinarith [hxR', hK2]

end PosetLaws.Undecidability.FourPortPrice
