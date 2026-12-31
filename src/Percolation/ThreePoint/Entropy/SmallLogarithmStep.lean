/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# The scalar step of the entropy bound with a small logarithm

Outline: `GUIDE.md` §7.6. The networks are in `ThreePoint/Entropy/SmallLogarithm`.

Let `o` be the probability that the terminals `a`, `b`, `c` of a bond network are separated, and
let `Iₐ`, `I_b`, `I_c` be the probabilities that one of them is isolated. The defect is
`δ = Iₐ - o`, and `x = I_b - o`. Along an edge at `c` these numbers are affine in the probability
of the edge.

* `smallLogBound o Iₐ I_b` is `τ (1 - 8 s log (2 (1 - √τ) / (√τ s)))` with `s = δ / Iₐ` and
  `τ = o / I_b`: a lower bound for `I_c` that lies below its value `τ` for `δ = 0` by a relative
  correction of the order `s log (1 / s)`.
* `smallLogBound_step`: along an edge the bound `smallLogBound o Iₐ I_b ≤ I_c` for a small defect
  passes from the ends to all points between. Where the bound fails most, the defect is small and
  positive, and the second derivative of `smallLogBound` is positive there; so this is no maximum.
  The second derivative is a quadratic form in the logarithmic derivatives `A ≥ 0` of `Iₐ / o` and
  `B ≥ 0` of `I_b / o`, and `-s log (1 / s)` is convex enough to make its discriminant negative.
* `le_mul_log_of_smallLogBound_le`: the bound gives `κ ≤ 8 δ log (16 x / (15 δ))` for
  `κ = o - (o + x + δ) I_c`.
-/

@[expose] public section

open Real Set Filter Topology

namespace Percolation

/-! ### Algebra -/

/-- A binary quadratic form with a negative discriminant is positive. -/
private theorem quadratic_pos {A B P Q m : ℝ} (hP : 0 < P) (hm : m ^ 2 < P * Q)
    (hAB : 0 < A ∨ 0 < B) : 0 < P * A ^ 2 + Q * B ^ 2 - 2 * m * (A * B) := by
  have key : P * (P * A ^ 2 + Q * B ^ 2 - 2 * m * (A * B)) =
      (P * A - m * B) ^ 2 + (P * Q - m ^ 2) * B ^ 2 := by ring
  refine pos_of_mul_pos_right (a := P) ?_ hP.le
  rw [key]
  rcases eq_or_ne B 0 with rfl | hB
  · have hA : 0 < A := hAB.resolve_right (lt_irrefl 0)
    simpa using pow_pos (mul_pos hP hA) 2
  · have := mul_pos (sub_pos.2 hm) (by positivity : 0 < B ^ 2)
    positivity

/-- The discriminant of the second derivative of `smallLogBound` along an edge. -/
private theorem discriminant_lt {s y L : ℝ} (hs : 0 < s) (hy : 0 < y) (hy1 : y < 1)
    (hsy : 32 * s < 7 * y + 128 * s * y) (hL : 20 ≤ L) (hsL : s * L < 1) :
    (1 - s * L + 4 / y) ^ 2 < 8 * (1 - s) ^ 2 / s * (2 * s * (1 + y) / y ^ 2) := by
  have e1 : (1 - s * L + 4 / y) ^ 2 = (y * (1 - s * L) + 4) ^ 2 / y ^ 2 := by
    field_simp
  have e2 : 8 * (1 - s) ^ 2 / s * (2 * s * (1 + y) / y ^ 2) =
      16 * (1 - s) ^ 2 * (1 + y) / y ^ 2 := by
    field_simp
    ring
  rw [e1, e2]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  have hsL' : s * 20 ≤ s * L := mul_le_mul_of_nonneg_left hL hs.le
  have h1 : y * (1 - s * L) ≤ y * (1 - s * 20) := mul_le_mul_of_nonneg_left (by linarith) hy.le
  have h2 : y * (1 - s * L) ≤ y := by nlinarith
  have h0 : 0 ≤ y * (1 - s * L) := mul_nonneg hy.le (by linarith)
  have h3 : (y * (1 - s * L)) ^ 2 ≤ y := by nlinarith
  have h4 : 16 * (1 - 2 * s) * (1 + y) ≤ 16 * (1 - s) ^ 2 * (1 + y) :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg s]) (by linarith)
  calc (y * (1 - s * L) + 4) ^ 2
      = (y * (1 - s * L)) ^ 2 + 8 * (y * (1 - s * L)) + 16 := by ring
    _ ≤ y + 8 * (y * (1 - s * 20)) + 16 := by linarith
    _ < 16 * (1 - 2 * s) * (1 + y) := by linarith
    _ ≤ _ := h4

/-! ### The bound and its derivatives along an edge -/

/-- The lower bound for the probability that the root is isolated: with `σ = o / a` and
`τ = o / b` it is `τ (1 - 8 (1 - σ) log (2 (1 - √τ) / (√τ (1 - σ))))`. Here `o` is the probability
that the three terminals are separated, and `a`, `b` are the probabilities that the two other
terminals are isolated. -/
noncomputable def smallLogBound (o a b : ℝ) : ℝ :=
  o / b * (1 - (1 - o / a) * (8 * log (2 * (1 - √(o / b)) / (√(o / b) * (1 - o / a)))))

/-- The first derivative of `smallLogBound` along an edge; `A` and `B` are the logarithmic
derivatives of `a / o` and `b / o`. -/
private noncomputable def bound₁ (s q L A B : ℝ) : ℝ :=
  -q ^ 2 * ((1 - s) * A * (L - 8) + B * (1 - s * L + 4 * s / (1 - q)))

section Deriv

variable {o a b : ℝ → ℝ} {o' a' b' r : ℝ}

private theorem hasDerivAt_ratio (ho : HasDerivAt o o' r) (ha : HasDerivAt a a' r)
    (ho0 : 0 < o r) (ha0 : 0 < a r) :
    HasDerivAt (fun r => o r / a r) (-(o r / a r) * (a' / a r - o' / o r)) r := by
  convert ho.fun_div ha ha0.ne' using 1
  field_simp
  ring

private theorem hasDerivAt_speed (ho : HasDerivAt o o' r) (ha : HasDerivAt a a' r)
    (ho0 : 0 < o r) (ha0 : 0 < a r) :
    HasDerivAt (fun r => a' / a r - o' / o r)
      ((a' / a r - o' / o r) * (a' / a r - o' / o r + 2 * (-a' / a r))) r := by
  convert ((hasDerivAt_const r a').fun_div ha ha0.ne').fun_sub
    ((hasDerivAt_const r o').fun_div ho ho0.ne') using 1
  field_simp
  ring

private theorem hasDerivAt_sqrt_ratio (ho : HasDerivAt o o' r) (hb : HasDerivAt b b' r)
    (ho0 : 0 < o r) (hb0 : 0 < b r) :
    HasDerivAt (fun r => √(o r / b r)) (-(√(o r / b r) * (b' / b r - o' / o r)) / 2) r := by
  have hτ : 0 < o r / b r := div_pos ho0 hb0
  convert (hasDerivAt_ratio ho hb ho0 hb0).sqrt hτ.ne' using 1
  have h2 := Real.mul_self_sqrt hτ.le
  have h3 := Real.sqrt_pos.2 hτ
  rw [eq_div_iff (by positivity)]
  linear_combination (-(b' / b r - o' / o r)) * h2

variable {q s A B : ℝ → ℝ} {E F : ℝ}

private theorem hasDerivAt_logTerm (hq : HasDerivAt q (-(q r * B r) / 2) r)
    (hs : HasDerivAt s ((1 - s r) * A r) r) (hq0 : 0 < q r) (hq1 : q r < 1) (hs0 : 0 < s r) :
    HasDerivAt (fun r => 8 * log (2 * (1 - q r) / (q r * s r)))
      (8 * (B r / (2 * (1 - q r)) - (1 - s r) * A r / s r)) r := by
  have h1 : 0 < 1 - q r := sub_pos.2 hq1
  have hnum : HasDerivAt (fun r => 2 * (1 - q r)) (q r * B r) r := by
    convert (hq.const_sub 1).const_mul 2 using 1
    ring
  convert ((hnum.fun_div (hq.fun_mul hs) (by positivity)).log (by positivity)).const_mul 8 using 1
  field_simp
  ring

private theorem hasDerivAt_bound (hq : HasDerivAt q (-(q r * B r) / 2) r)
    (hs : HasDerivAt s ((1 - s r) * A r) r) (hq0 : 0 < q r) (hq1 : q r < 1) (hs0 : 0 < s r) :
    HasDerivAt
      (fun r => q r ^ 2 * (1 - s r * (8 * log (2 * (1 - q r) / (q r * s r)))))
      (bound₁ (s r) (q r) (8 * log (2 * (1 - q r) / (q r * s r))) (A r) (B r)) r := by
  have h1 : 0 < 1 - q r := sub_pos.2 hq1
  have hL := hasDerivAt_logTerm hq hs hq0 hq1 hs0
  convert (hq.fun_pow 2).fun_mul ((hs.fun_mul hL).const_sub 1) using 1
  rw [bound₁]
  field_simp
  ring

private theorem hasDerivAt_bound₁ (hq : HasDerivAt q (-(q r * B r) / 2) r)
    (hs : HasDerivAt s ((1 - s r) * A r) r) (hA : HasDerivAt A (A r * (A r + 2 * E)) r)
    (hB : HasDerivAt B (B r * (B r + 2 * F)) r) (hq0 : 0 < q r) (hq1 : q r < 1)
    (hs0 : 0 < s r) {L : ℝ} (hLr : L = 8 * log (2 * (1 - q r) / (q r * s r))) :
    HasDerivAt
      (fun r => bound₁ (s r) (q r) (8 * log (2 * (1 - q r) / (q r * s r))) (A r) (B r))
      (q r ^ 2 * (8 * (1 - s r) ^ 2 / s r * A r ^ 2 +
        2 * s r * (1 + (1 - q r)) / (1 - q r) ^ 2 * B r ^ 2 +
        2 * (1 - s r) * (L - 8 - 4 / (1 - q r)) * (A r * B r) -
        2 * (1 - s r) * (L - 8) * (A r * E) -
        2 * (1 - s r * L + 4 * s r / (1 - q r)) * (B r * F))) r := by
  have h1 : 0 < 1 - q r := sub_pos.2 hq1
  have hL := hasDerivAt_logTerm hq hs hq0 hq1 hs0
  unfold bound₁
  convert (hq.fun_pow 2).fun_neg.fun_mul
    ((((hs.const_sub 1).fun_mul hA).fun_mul (hL.sub_const 8)).fun_add (hB.fun_mul
      (((hs.fun_mul hL).const_sub 1).fun_add ((hs.const_mul 4).fun_div (hq.const_sub 1) h1.ne'))))
      using 1
  rw [← hLr]
  field_simp
  ring

end Deriv

/-- The second derivative of `smallLogBound` along an edge is positive. -/
private theorem second_derivative_pos {q s L A B E F : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hq : 0 < q) (hq1 : q < 1) (hsq : 32 * s < 7 * (1 - q) + 128 * s * (1 - q)) (hL : 20 ≤ L)
    (hsL : s * L < 1) (hE : 0 ≤ E) (hEB : E ≤ B) (hF : 0 ≤ F) (hFA : F ≤ A)
    (hAB : 0 < A ∨ 0 < B) :
    0 < q ^ 2 * (8 * (1 - s) ^ 2 / s * A ^ 2 + 2 * s * (1 + (1 - q)) / (1 - q) ^ 2 * B ^ 2 +
        2 * (1 - s) * (L - 8 - 4 / (1 - q)) * (A * B) - 2 * (1 - s) * (L - 8) * (A * E) -
        2 * (1 - s * L + 4 * s / (1 - q)) * (B * F)) := by
  have hy : 0 < 1 - q := sub_pos.2 hq1
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  have hA : 0 ≤ A := hF.trans hFA
  have hB : 0 ≤ B := hE.trans hEB
  have hquad := quadratic_pos (by positivity : 0 < 8 * (1 - s) ^ 2 / s)
    (discriminant_lt hs hy (by linarith) hsq hL hsL) hAB
  have h1 : 2 * (1 - s) * (L - 8) * (A * E) ≤ 2 * (1 - s) * (L - 8) * (A * B) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEB hA)
      (mul_nonneg (by linarith) (by linarith))
  have h2 : 2 * (1 - s * L + 4 * s / (1 - q)) * (B * F) ≤
      2 * (1 - s * L + 4 * s / (1 - q)) * (A * B) := by
    rw [mul_comm A B]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFA hB)
      (mul_nonneg two_pos.le (add_nonneg (by linarith) (by positivity)))
  have h3 : 2 * (1 - s) * (L - 8 - 4 / (1 - q)) * (A * B) - 2 * (1 - s) * (L - 8) * (A * B) -
      2 * (1 - s * L + 4 * s / (1 - q)) * (A * B) =
        -(2 * (1 - s * L + 4 / (1 - q)) * (A * B)) := by
    field_simp
    ring
  refine mul_pos (pow_pos hq 2) ?_
  linarith

/-! ### Networks with a small defect -/

/-- `20 ≤ 8 log 13`. -/
private theorem twenty_le_eight_mul_log {x : ℝ} (hx : 13 ≤ x) : 20 ≤ 8 * log x := by
  have h1 : log 13 ≤ log x := log_le_log (by norm_num) hx
  have h2 : (5 : ℝ) ≤ log (13 ^ 2) := by
    rw [le_log_iff_exp_le (by norm_num), ← mul_one (5 : ℝ), ← Nat.cast_ofNat, exp_natCast_mul]
    calc rexp 1 ^ 5 ≤ 2.7182818286 ^ 5 :=
          pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 5
      _ ≤ 13 ^ 2 := by norm_num
  rw [log_pow, Nat.cast_ofNat] at h2
  linarith

section Hard

variable {o a b : ℝ}

/-- The variables of `smallLogBound` when the defect `a - o` is small compared with `o` and with
`b - o`. -/
private theorem hard_bounds (hδ : 0 < a - o) (ho : 15 * (a - o) ≤ o) (hx : 29 * (a - o) ≤ b - o) :
    0 < √(o / b) ∧ √(o / b) < 1 ∧ 0 < 1 - o / a ∧ 1 - o / a < 1 ∧
      32 * (1 - o / a) < 7 * (1 - √(o / b)) + 128 * (1 - o / a) * (1 - √(o / b)) ∧
      13 ≤ 2 * (1 - √(o / b)) / (√(o / b) * (1 - o / a)) := by
  have ho0 : 0 < o := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = √(o / b) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 1 - o / a := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ Real.sqrt_pos.2 (div_pos ho0 hb0)
  have hq2 : q ^ 2 = o / b := by rw [hq, Real.sq_sqrt (div_pos ho0 hb0).le]
  have hq2b : q ^ 2 * b = o := by rw [hq2, div_mul_cancel₀ _ hb0.ne']
  have hsa : s * a = a - o := by rw [hs]; field_simp
  have hs0 : 0 < s := pos_of_mul_pos_left (hsa ▸ hδ) ha0.le
  have hq1 : q < 1 := by
    have : q ^ 2 < 1 := by rw [hq2, div_lt_one hb0]; linarith
    nlinarith
  -- the two bounds for `s`
  have hs1 : 16 * s ≤ 1 := by
    have : 16 * s * a ≤ 1 * a := by linarith
    exact le_of_mul_le_mul_right this ha0
  have hs2 : 29 * (s * q ^ 2) ≤ 1 - q ^ 2 := by
    have h1 : s * o ≤ a - o := by nlinarith
    have : 29 * (s * q ^ 2) * b ≤ (1 - q ^ 2) * b := by
      calc 29 * (s * q ^ 2) * b = 29 * (s * o) := by rw [← hq2b]; ring
        _ ≤ (1 - q ^ 2) * b := by linarith
    exact le_of_mul_le_mul_right this hb0
  rw [← hq, ← hs]
  refine ⟨hq0, hq1, hs0, by linarith, ?_, ?_⟩
  · rcases le_or_gt q (3 / 4) with h | h
    · nlinarith
    · have h1 : 29 * (s * (9 / 16)) ≤ 29 * (s * q ^ 2) := by
        have : (9 / 16 : ℝ) ≤ q ^ 2 := by nlinarith
        gcongr
      have h2 : 1 - q ^ 2 ≤ 2 * (1 - q) := by nlinarith
      have h3 : 0 < s * (1 - q) := mul_pos hs0 (sub_pos.2 hq1)
      linarith
  · rw [le_div_iff₀ (mul_pos hq0 hs0)]
    rcases le_or_gt q (71 / 100) with h | h
    · nlinarith
    · have h1 : q * (13 * (q * s)) ≤ q * (2 * (1 - q)) := by nlinarith
      exact le_of_mul_le_mul_left h1 hq0

/-- In a network with a small defect the bound holds as soon as `κ = o - u i ≤ 15 δ`. -/
private theorem smallLogBound_le_of_le {i : ℝ} (hδ : 0 < a - o) (ho : 15 * (a - o) ≤ o)
    (hx : 29 * (a - o) ≤ b - o) (hκ : o - (a + b - o) * i ≤ 15 * (a - o)) :
    smallLogBound o a b ≤ i := by
  obtain ⟨-, -, hs0, -, -, hR⟩ := hard_bounds hδ ho hx
  have hL := twenty_le_eight_mul_log hR
  have ho0 : 0 < o := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hu0 : 0 < a + b - o := by linarith
  have hsL := mul_le_mul_of_nonneg_left hL hs0.le
  have hso : 15 * (a - o) ≤ 16 * (o * (1 - o / a)) := by
    have : o * (1 - o / a) = (a - o) * (o / a) := by field_simp
    rw [this]
    have : 15 / 16 ≤ o / a := by rw [div_le_div_iff₀ (by norm_num) ha0]; linarith
    nlinarith
  calc smallLogBound o a b ≤ o / b * (1 - (1 - o / a) * 20) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = o * (1 - (1 - o / a) * 20) / b := by ring
    _ ≤ i := by
        rw [div_le_iff₀ hb0]
        refine le_of_mul_le_mul_left ?_ hu0
        calc (a + b - o) * (o * (1 - (1 - o / a) * 20))
            = (a + b - o) * o - 20 * ((a + b - o) * (o * (1 - o / a))) := by ring
          _ ≤ (a + b - o) * o - 20 * ((a + b - o) * (15 / 16 * (a - o))) := by
              have := mul_le_mul_of_nonneg_left
                (show 15 / 16 * (a - o) ≤ o * (1 - o / a) by linarith) hu0.le
              linarith
          _ ≤ b * (o - 15 * (a - o)) := by nlinarith [mul_pos hδ hb0, mul_pos hδ hδ]
          _ ≤ b * ((a + b - o) * i) := mul_le_mul_of_nonneg_left (by linarith) hb0.le
          _ = (a + b - o) * (i * b) := by ring

/-- **What the bound says.** In a network with a small defect `δ = a - o` the bound
`smallLogBound o a b ≤ i` implies `κ ≤ 8 δ log (16 x / (15 δ))` for `κ = o - u i` and
`x = b - o`. -/
theorem le_mul_log_of_smallLogBound_le {i : ℝ} (hδ : 0 < a - o) (ho : 15 * (a - o) ≤ o)
    (hx : 29 * (a - o) ≤ b - o) (hi : 0 ≤ i) (h : smallLogBound o a b ≤ i) :
    o - (a + b - o) * i ≤ 8 * (a - o) * log (16 * (b - o) / (15 * (a - o))) := by
  obtain ⟨hq0, hq1, hs0, hs1, -, hR⟩ := hard_bounds hδ ho hx
  have hL := twenty_le_eight_mul_log hR
  have ho0 : 0 < o := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  unfold smallLogBound at h
  have hq2 : √(o / b) ^ 2 * b = o := by
    rw [Real.sq_sqrt (div_pos ho0 hb0).le, div_mul_cancel₀ _ hb0.ne']
  have hsa : (1 - o / a) * a = a - o := by field_simp
  set q := √(o / b)
  set s := 1 - o / a
  have hlog : log (2 * (1 - q) / (q * s)) ≤ log (16 * (b - o) / (15 * (a - o))) := by
    refine log_le_log (by have := sub_pos.2 hq1; positivity) ?_
    rw [div_le_div_iff₀ (mul_pos hq0 hs0) (by linarith), ← hsa]
    have h1 : 15 * a ≤ 16 * o := by linarith
    have h2 : 2 * (1 - q) * (15 * a) ≤ 16 * (b - o) * q := by
      calc 2 * (1 - q) * (15 * a) ≤ 2 * (1 - q) * (16 * o) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = 16 * b * ((1 - q) * q) * (2 * q) := by rw [← hq2]; ring
        _ ≤ 16 * b * ((1 - q) * q) * (1 + q) :=
            mul_le_mul_of_nonneg_left (by linarith)
              (mul_nonneg (by linarith) (mul_nonneg (by linarith) hq0.le))
        _ = 16 * (b - q ^ 2 * b) * q := by ring
        _ = 16 * (b - o) * q := by rw [hq2]
    calc 2 * (1 - q) * (15 * (s * a)) = 2 * (1 - q) * (15 * a) * s := by ring
      _ ≤ 16 * (b - o) * q * s := mul_le_mul_of_nonneg_right h2 hs0.le
      _ = _ := by ring
  have hos : o * s ≤ a - o := by rw [← hsa, mul_comm]; gcongr; linarith
  have hbi : b * i ≤ (a + b - o) * i := mul_le_mul_of_nonneg_right (by linarith) hi
  calc o - (a + b - o) * i ≤ o - b * i := by linarith
    _ ≤ o - b * (o / b * (1 - s * (8 * log (2 * (1 - q) / (q * s))))) := by gcongr
    _ = o * s * (8 * log (2 * (1 - q) / (q * s))) := by field_simp; ring
    _ ≤ (a - o) * (8 * log (2 * (1 - q) / (q * s))) :=
        mul_le_mul_of_nonneg_right hos (by linarith)
    _ ≤ (a - o) * (8 * log (16 * (b - o) / (15 * (a - o)))) := by gcongr
    _ = _ := by ring

end Hard

/-! ### The step -/

/-- A function with a positive second derivative at `x` has no local maximum at `x`. -/
private theorem not_isLocalMax_of_hasDerivAt {f f' : ℝ → ℝ} {f'' x : ℝ}
    (h₁ : ∀ᶠ y in 𝓝 x, HasDerivAt f (f' y) y) (h₂ : HasDerivAt f' f'' x) (h : 0 < f'') :
    ¬IsLocalMax f x := by
  intro hmax
  have hd : deriv f =ᶠ[𝓝 x] f' := h₁.mono fun y hy => hy.deriv
  have hdd : deriv (deriv f) x = f'' := hd.deriv_eq.trans h₂.deriv
  have hmin : IsLocalMin f x := isLocalMin_of_deriv_deriv_pos (hdd ▸ h) hmax.deriv_eq_zero
    h₁.self_of_nhds.continuousAt
  have hconst : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmax, hmin] with y h1 h2 using le_antisymm h1 h2
  have h0 : deriv f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hconst.eventuallyEq_nhds] with y hy
    rw [hy.deriv_eq, deriv_const]
  rw [h0.deriv_eq, deriv_const] at hdd
  exact h.ne hdd

/-- The first derivative of `smallLogBound` along an edge. -/
private theorem hasDerivAt_smallLogBound {o a b : ℝ → ℝ} {o' a' b' r : ℝ}
    (ho : HasDerivAt o o' r) (ha : HasDerivAt a a' r) (hb : HasDerivAt b b' r) (ho0 : 0 < o r)
    (hoa : o r < a r) (hob : o r < b r) :
    HasDerivAt (fun t => smallLogBound (o t) (a t) (b t))
      (bound₁ (1 - o r / a r) (√(o r / b r))
        (8 * log (2 * (1 - √(o r / b r)) / (√(o r / b r) * (1 - o r / a r))))
        (a' / a r - o' / o r) (b' / b r - o' / o r)) r := by
  have ha0 := ho0.trans hoa
  have hb0 := ho0.trans hob
  have hs : HasDerivAt (fun t => 1 - o t / a t)
      ((1 - (1 - o r / a r)) * (a' / a r - o' / o r)) r := by
    convert (hasDerivAt_ratio ho ha ho0 ha0).const_sub 1 using 1
    ring
  have hq1 : √(o r / b r) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hb0]
    exact hob
  refine (hasDerivAt_bound (q := fun t => √(o t / b t)) (s := fun t => 1 - o t / a t)
    (A := fun t => a' / a t - o' / o t) (B := fun t => b' / b t - o' / o t)
    (hasDerivAt_sqrt_ratio ho hb ho0 hb0) hs (Real.sqrt_pos.2 (div_pos ho0 hb0)) hq1
    (sub_pos.2 ((div_lt_one ha0).2 hoa))).congr_of_eventuallyEq ?_
  filter_upwards [ho.continuousAt.eventually (lt_mem_nhds ho0),
    hb.continuousAt.eventually (lt_mem_nhds hb0)] with t h1 h2
  rw [smallLogBound, Real.sq_sqrt (div_pos h1 h2).le]

/-- At a point with a small positive defect, where the bound is positive, `smallLogBound` minus an
affine function has no local maximum, if the relative losses of `a` and `b` add up to at most the
relative loss of `o`, and `o` falls. -/
private theorem not_isLocalMax_smallLogBound_sub {o a b i : ℝ → ℝ} {o' a' b' i' m : ℝ}
    (hder_o : ∀ t, HasDerivAt o o' t) (hder_a : ∀ t, HasDerivAt a a' t)
    (hder_b : ∀ t, HasDerivAt b b' t) (hder_i : ∀ t, HasDerivAt i i' t)
    (hδ : 0 < a m - o m) (h15 : 15 * (a m - o m) ≤ o m) (h29 : 29 * (a m - o m) ≤ b m - o m)
    (hpos : 0 < smallLogBound (o m) (a m) (b m)) (ho' : o' < 0) (ha' : a' ≤ 0) (hb' : b' ≤ 0)
    (hloss : -a' / a m + -b' / b m ≤ -o' / o m) :
    ¬IsLocalMax (fun t => smallLogBound (o t) (a t) (b t) - i t) m := by
  have hom : 0 < o m := by linarith
  have ham : 0 < a m := by linarith
  have hbm : 0 < b m := by linarith
  have hX0 : 0 < -o' / o m := div_pos (neg_pos.2 ho') hom
  have hE0 : 0 ≤ -a' / a m := div_nonneg (neg_nonneg.2 ha') ham.le
  have hG0 : 0 ≤ -b' / b m := div_nonneg (neg_nonneg.2 hb') hbm.le
  rw [neg_div (o m)] at hX0 hloss
  have neg_a : -a' / a m = -(a' / a m) := neg_div _ _
  have neg_b : -b' / b m = -(b' / b m) := neg_div _ _
  obtain ⟨hq0, hq1, hs0, hs1, hsq, hR⟩ := hard_bounds hδ h15 h29
  have hL := twenty_le_eight_mul_log hR
  have hsL := sub_pos.1 (pos_of_mul_pos_right hpos (div_pos hom hbm).le)
  have hs : HasDerivAt (fun t => 1 - o t / a t)
      ((1 - (1 - o m / a m)) * (a' / a m - o' / o m)) m := by
    convert (hasDerivAt_ratio (hder_o m) (hder_a m) hom ham).const_sub 1 using 1
    ring
  refine not_isLocalMax_of_hasDerivAt ?_ ((hasDerivAt_bound₁
    (q := fun t => √(o t / b t)) (s := fun t => 1 - o t / a t)
    (A := fun t => a' / a t - o' / o t) (B := fun t => b' / b t - o' / o t)
    (hasDerivAt_sqrt_ratio (hder_o m) (hder_b m) hom hbm) hs
    (hasDerivAt_speed (hder_o m) (hder_a m) hom ham)
    (hasDerivAt_speed (hder_o m) (hder_b m) hom hbm) hq0 hq1 hs0 rfl).sub_const i')
    (second_derivative_pos hs0 hs1 hq0 hq1 hsq hL hsL hE0 (by linarith) hG0 (by linarith) ?_)
  · filter_upwards [(hder_o m).continuousAt.eventually (lt_mem_nhds hom),
      (hder_o m).continuousAt.eventually_lt (hder_a m).continuousAt (by linarith),
      (hder_o m).continuousAt.eventually_lt (hder_b m).continuousAt (by linarith)] with t h1 h2 h3
    exact (hasDerivAt_smallLogBound (hder_o t) (hder_a t) (hder_b t) h1 h2 h3).sub (hder_i t)
  · by_contra! h
    linarith [h.1, h.2]

/-- The relative loss of `c` at `m`, bounded by the loss `d` of `o` that belongs to it. -/
private theorem relLoss_le {o₀ o₁ c₀ c₁ d m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (ho₀ : 0 < o₀)
    (ho₁ : 0 ≤ o₁) (hc₀ : 0 < c₀) (hom : 0 < (1 - m) * o₀ + m * o₁)
    (hcm : 0 < (1 - m) * c₀ + m * c₁) (hcd : (c₀ - c₁) * o₀ ≤ c₀ * d) (hd0 : 0 ≤ d)
    (hd : d ≤ o₀ - o₁) :
    (c₀ - c₁) / ((1 - m) * c₀ + m * c₁) ≤ d / ((1 - m) * o₀ + m * o₁) := by
  have h1 : c₀ * o₁ ≤ c₁ * o₀ := by
    have := mul_le_mul_of_nonneg_left hd hc₀.le
    linarith
  have h2 : (c₀ - c₁) * o₁ ≤ d * c₁ := by
    refine le_of_mul_le_mul_left ?_ ho₀
    calc o₀ * ((c₀ - c₁) * o₁) = (c₀ - c₁) * o₀ * o₁ := by ring
      _ ≤ c₀ * d * o₁ := mul_le_mul_of_nonneg_right hcd ho₁
      _ = d * (c₀ * o₁) := by ring
      _ ≤ d * (c₁ * o₀) := mul_le_mul_of_nonneg_left h1 hd0
      _ = o₀ * (d * c₁) := by ring
  rw [div_le_div_iff₀ hcm hom]
  have h3 := mul_le_mul_of_nonneg_left h2 hm0
  have h4 := mul_le_mul_of_nonneg_left hcd (sub_nonneg.2 hm1)
  linarith

/-- An affine function and its derivative. -/
private theorem hasDerivAt_affine (c d r : ℝ) :
    HasDerivAt (fun t => (1 - t) * c + t * d) (d - c) r := by
  convert (((hasDerivAt_id' r).const_sub 1).mul_const c).fun_add ((hasDerivAt_id' r).mul_const d)
    using 1
  ring

/-- **The scalar step.** Let `o`, `a`, `b`, `i` be affine in `r ∈ [0, 1]`, the first three
decreasing with `o ≤ a`, `o ≤ b`, and let the relative losses of `a` and `b` add up to at most the
relative loss of `o`. Write `δ = a - o`, `x = b - o`, and `κ = o - (a + b - o) i`, and suppose
that `κ ≤ (x + δ) / 2` everywhere, and `κ ≤ 0` where `δ = 0`. If the bound
`smallLogBound o a b ≤ i` holds for a small defect (`0 < δ`, `15 δ ≤ o`, `29 δ ≤ x`) at `r = 0`
and `r = 1`, it holds for a small defect at every `r`. -/
theorem smallLogBound_step {o₀ o₁ a₀ a₁ b₀ b₁ i₀ i₁ da db r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (ho₁ : 0 ≤ o₁) (ho : o₁ ≤ o₀) (hoa₀ : o₀ ≤ a₀) (hoa₁ : o₁ ≤ a₁) (ha : a₁ ≤ a₀)
    (hob₀ : o₀ ≤ b₀) (hob₁ : o₁ ≤ b₁) (hb : b₁ ≤ b₀) (hi₀ : 0 ≤ i₀) (hi₁ : 0 ≤ i₁)
    (hda : (a₀ - a₁) * o₀ ≤ a₀ * da) (hdb : (b₀ - b₁) * o₀ ≤ b₀ * db) (hds : da + db ≤ o₀ - o₁)
    {o a b i : ℝ → ℝ} (hofun : o = fun t => (1 - t) * o₀ + t * o₁)
    (hafun : a = fun t => (1 - t) * a₀ + t * a₁) (hbfun : b = fun t => (1 - t) * b₀ + t * b₁)
    (hifun : i = fun t => (1 - t) * i₀ + t * i₁)
    (hhalf : ∀ t ∈ Icc (0 : ℝ) 1,
      o t - (a t + b t - o t) * i t ≤ (b t - o t + (a t - o t)) / 2)
    (hzero : ∀ t ∈ Icc (0 : ℝ) 1, a t = o t → o t - (a t + b t - o t) * i t ≤ 0)
    (h₀ : 0 < a₀ - o₀ → 15 * (a₀ - o₀) ≤ o₀ → 29 * (a₀ - o₀) ≤ b₀ - o₀ →
      smallLogBound o₀ a₀ b₀ ≤ i₀)
    (h₁ : 0 < a₁ - o₁ → 15 * (a₁ - o₁) ≤ o₁ → 29 * (a₁ - o₁) ≤ b₁ - o₁ →
      smallLogBound o₁ a₁ b₁ ≤ i₁)
    (hδ : 0 < a r - o r) (h15 : 15 * (a r - o r) ≤ o r) (h29 : 29 * (a r - o r) ≤ b r - o r) :
    smallLogBound (o r) (a r) (b r) ≤ i r := by
  have hder_o : ∀ t, HasDerivAt o (o₁ - o₀) t := fun t => hofun ▸ hasDerivAt_affine o₀ o₁ t
  have hder_a : ∀ t, HasDerivAt a (a₁ - a₀) t := fun t => hafun ▸ hasDerivAt_affine a₀ a₁ t
  have hder_b : ∀ t, HasDerivAt b (b₁ - b₀) t := fun t => hbfun ▸ hasDerivAt_affine b₀ b₁ t
  have hder_i : ∀ t, HasDerivAt i (i₁ - i₀) t := fun t => hifun ▸ hasDerivAt_affine i₀ i₁ t
  have hco : Continuous o := continuous_iff_continuousAt.2 fun t => (hder_o t).continuousAt
  have hca : Continuous a := continuous_iff_continuousAt.2 fun t => (hder_a t).continuousAt
  have hcb : Continuous b := continuous_iff_continuousAt.2 fun t => (hder_b t).continuousAt
  have hci : Continuous i := continuous_iff_continuousAt.2 fun t => (hder_i t).continuousAt
  have hot : ∀ t, o t = (1 - t) * o₀ + t * o₁ := fun t => congrFun hofun t
  have hat : ∀ t, a t = (1 - t) * a₀ + t * a₁ := fun t => congrFun hafun t
  have hbt : ∀ t, b t = (1 - t) * b₀ + t * b₁ := fun t => congrFun hbfun t
  have hit : ∀ t, i t = (1 - t) * i₀ + t * i₁ := fun t => congrFun hifun t
  -- signs on `[0, 1]`
  have ho0 : 0 < o₀ := by
    have h1 : 0 < o r := by linarith
    rw [hot] at h1
    nlinarith
  have ha0 : 0 < a₀ := ho0.trans_le hoa₀
  have hb0 : 0 < b₀ := ho0.trans_le hob₀
  have hon : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ o t := fun t ht => by
    rw [hot]; exact add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) ho0.le) (mul_nonneg ht.1 ho₁)
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ i t := fun t ht => by
    rw [hit]; exact add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) hi₀) (mul_nonneg ht.1 hi₁)
  have hoa : ∀ t ∈ Icc (0 : ℝ) 1, o t ≤ a t := fun t ht => by
    rw [hot, hat]
    exact add_le_add (mul_le_mul_of_nonneg_left hoa₀ (sub_nonneg.2 ht.2))
      (mul_le_mul_of_nonneg_left hoa₁ ht.1)
  have hob : ∀ t ∈ Icc (0 : ℝ) 1, o t ≤ b t := fun t ht => by
    rw [hot, hbt]
    exact add_le_add (mul_le_mul_of_nonneg_left hob₀ (sub_nonneg.2 ht.2))
      (mul_le_mul_of_nonneg_left hob₁ ht.1)
  have hda0 : 0 ≤ da := nonneg_of_mul_nonneg_right
    ((mul_nonneg (sub_nonneg.2 ha) ho0.le).trans hda) ha0
  have hdb0 : 0 ≤ db := nonneg_of_mul_nonneg_right
    ((mul_nonneg (sub_nonneg.2 hb) ho0.le).trans hdb) hb0
  by_contra! hlt
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr₀, hr₁⟩
  rcases ho.eq_or_lt with heq | hlt₀
  · -- nothing changes along the edge
    have hda' : da = 0 := by linarith
    have hdb' : db = 0 := by linarith
    rw [hda', mul_zero] at hda
    rw [hdb', mul_zero] at hdb
    have ha' : a₁ = a₀ := le_antisymm ha (by nlinarith)
    have hb' : b₁ = b₀ := le_antisymm hb (by nlinarith)
    have eo : o r = o₀ := by rw [hot, heq]; ring
    have ea : a r = a₀ := by rw [hat, ha']; ring
    have eb : b r = b₀ := by rw [hbt, hb']; ring
    rw [heq, ha', hb'] at h₁
    rw [eo, ea] at hδ h15
    rw [eo, ea, eb] at h29 hlt
    have e0 := h₀ hδ h15 h29
    have e1 := h₁ hδ h15 h29
    rw [hit] at hlt
    nlinarith
  -- the compact set where the defect is small, and the function to be maximized
  let κ : ℝ → ℝ := fun t => o t - (a t + b t - o t) * i t
  have hcκ : Continuous κ := hco.sub (((hca.add hcb).sub hco).mul hci)
  let Z : Set ℝ := Icc 0 1 ∩ {t | 15 * (a t - o t) ≤ κ t}
  have hZ : IsCompact Z :=
    isCompact_Icc.inter_right (isClosed_le (continuous_const.mul (hca.sub hco)) hcκ)
  let F : ℝ → ℝ := fun t => smallLogBound (o t) (a t) (b t) - i t
  have hκo : ∀ t ∈ Icc (0 : ℝ) 1, κ t ≤ o t := fun t ht =>
    sub_le_self _ (mul_nonneg (by linarith [hoa t ht, hob t ht, hon t ht]) (hin t ht))
  -- a small defect on `Z`
  have hhard : ∀ t ∈ Z, 0 < a t - o t →
      15 * (a t - o t) ≤ o t ∧ 29 * (a t - o t) ≤ b t - o t := fun t ht _ =>
    ⟨le_trans ht.2 (hκo t ht.1), by linarith [ht.2.trans (hhalf t ht.1)]⟩
  have hrZ : r ∈ Z := by
    refine ⟨hrI, ?_⟩
    by_contra h
    exact hlt.not_ge (smallLogBound_le_of_le hδ h15 h29 (not_le.1 h).le)
  have hFr : 0 < F r := sub_pos.2 hlt
  -- the zeros of the defect
  have hzero' : ∀ t ∈ Z, a t = o t → 0 < b t ∧ o t / b t = i t := by
    intro t ht hao
    have h2 : 15 * (a t - o t) ≤ κ t := ht.2
    have h1 : κ t = 0 := le_antisymm (hzero t ht.1 hao) (by linarith)
    have h3 : o t = b t * i t := by
      have : o t - (a t + b t - o t) * i t = 0 := h1
      rw [hao] at this
      linarith
    have hbpos : 0 < b t := by
      refine ((hon t ht.1).trans (hob t ht.1)).lt_of_ne fun hb0' => ?_
      have ho0' : o t = 0 := by rw [h3, ← hb0', zero_mul]
      have ht1 : t = 1 := by
        refine le_antisymm ht.1.2 (le_of_not_gt fun h => ?_)
        rw [hot] at ho0'
        have := mul_pos (sub_pos.2 h) ho0
        have := mul_nonneg ht.1.1 ho₁
        linarith
      rw [ht1] at hao hb0' ho0'
      rw [hot] at ho0'
      rw [hbt] at hb0'
      rw [hat, hot] at hao
      have e1 : a₁ = 0 := by linarith
      have e2 : b₁ = 0 := by linarith
      rw [e1, sub_zero] at hda
      rw [e2, sub_zero] at hdb
      have := le_of_mul_le_mul_left hda ha0
      have := le_of_mul_le_mul_left hdb hb0
      linarith
    exact ⟨hbpos, by rw [h3, mul_div_cancel_left₀ _ hbpos.ne']⟩
  have hFle : ∀ t ∈ Z, F t ≤ o t / b t - i t := by
    intro t ht
    refine sub_le_sub_right ?_ _
    rcases (hon t ht.1).eq_or_lt with h | h
    · rw [smallLogBound, ← h, zero_div, zero_mul]
    rcases (hoa t ht.1).eq_or_lt with h' | h'
    · rw [smallLogBound, ← h', div_self h.ne', sub_self, zero_mul, sub_zero, mul_one]
    obtain ⟨-, -, hs0, -, -, hR⟩ := hard_bounds (sub_pos.2 h') (hhard t ht (sub_pos.2 h')).1
      (hhard t ht (sub_pos.2 h')).2
    refine mul_le_of_le_one_right (div_nonneg h.le (h.le.trans (hob t ht.1))) (sub_le_self _ ?_)
    exact mul_nonneg hs0.le (by linarith [twenty_le_eight_mul_log hR])
  have husc : UpperSemicontinuousOn F Z := by
    intro t ht
    rcases (hoa t ht.1).eq_or_lt with h | h
    · obtain ⟨hbpos, hdiv⟩ := hzero' t ht h.symm
      have hFt : F t = 0 := by
        rcases (hon t ht.1).eq_or_lt with h' | h'
        · simp only [F, smallLogBound, ← hdiv, ← h', zero_div, zero_mul, sub_zero]
        · simp only [F, smallLogBound, ← h, div_self h'.ne', sub_self, zero_mul, sub_zero, mul_one,
            hdiv]
      intro y hy
      have hc : ContinuousAt (fun t => o t / b t - i t) t :=
        (hco.continuousAt.div hcb.continuousAt hbpos.ne').sub hci.continuousAt
      have hy' : o t / b t - i t < y := by rw [hdiv, sub_self, ← hFt]; exact hy
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds hy'))] with t' h1 h2
      exact (hFle t' h1).trans_lt h2
    · have hd := sub_pos.2 h
      obtain ⟨h1, h2⟩ := hhard t ht hd
      have hc := (hasDerivAt_smallLogBound (hder_o t) (hder_a t) (hder_b t) (by linarith) h
        (by linarith)).continuousAt.sub hci.continuousAt
      exact hc.continuousWithinAt.upperSemicontinuousWithinAt
  obtain ⟨m, hmZ, hmax⟩ := husc.exists_isMaxOn ⟨r, hrZ⟩ hZ
  have hFm : 0 < F m := hFr.trans_le (hmax hrZ)
  -- at the maximum the defect is small and positive, and the bound fails
  have hdm : 0 < a m - o m := by
    refine sub_pos.2 ((hoa m hmZ.1).lt_of_ne fun h => ?_)
    have := hFle m hmZ
    rw [(hzero' m hmZ h.symm).2, sub_self] at this
    linarith
  obtain ⟨h15m, h29m⟩ := hhard m hmZ hdm
  have hκm : 15 * (a m - o m) < κ m := by
    by_contra h
    have := smallLogBound_le_of_le hdm h15m h29m (not_lt.1 h)
    exact hFm.not_ge (sub_nonpos.2 this)
  have hm0 : m ≠ 0 := by
    rintro rfl
    have eo : o 0 = o₀ := by rw [hot]; ring
    have ea : a 0 = a₀ := by rw [hat]; ring
    have eb : b 0 = b₀ := by rw [hbt]; ring
    have ei : i 0 = i₀ := by rw [hit]; ring
    simp only [F, eo, ea, eb, ei] at hdm h15m h29m hFm
    linarith [h₀ hdm h15m h29m]
  have hm1 : m ≠ 1 := by
    rintro rfl
    have eo : o 1 = o₁ := by rw [hot]; ring
    have ea : a 1 = a₁ := by rw [hat]; ring
    have eb : b 1 = b₁ := by rw [hbt]; ring
    have ei : i 1 = i₁ := by rw [hit]; ring
    simp only [F, eo, ea, eb, ei] at hdm h15m h29m hFm
    linarith [h₁ hdm h15m h29m]
  have hmI : m ∈ Ioo (0 : ℝ) 1 := ⟨hmZ.1.1.lt_of_ne hm0.symm, hmZ.1.2.lt_of_ne hm1⟩
  have hloc : IsLocalMax F m := by
    filter_upwards [Ioo_mem_nhds hmI.1 hmI.2,
      ((continuous_const.mul (hca.sub hco)).continuousAt (x := m)).eventually_lt
        hcκ.continuousAt hκm] with t h1 h2
    exact hmax ⟨Ioo_subset_Icc_self h1, le_of_lt h2⟩
  -- there the second derivative is positive
  have hom : 0 < o m := by linarith
  have ham : 0 < a m := by linarith
  have hbm : 0 < b m := by linarith
  have hE := relLoss_le hmZ.1.1 hmZ.1.2 ho0 ho₁ ha0 (hot m ▸ hom) (hat m ▸ ham) hda hda0
    (by linarith)
  have hG := relLoss_le hmZ.1.1 hmZ.1.2 ho0 ho₁ hb0 (hot m ▸ hom) (hbt m ▸ hbm) hdb hdb0
    (by linarith)
  rw [← hat, ← hot] at hE
  rw [← hbt, ← hot] at hG
  have hX : (da + db) / o m ≤ (o₀ - o₁) / o m := div_le_div_of_nonneg_right hds hom.le
  rw [add_div] at hX
  refine not_isLocalMax_smallLogBound_sub hder_o hder_a hder_b hder_i hdm h15m h29m
    (by linarith [hin m hmZ.1]) (sub_neg.2 hlt₀) (sub_nonpos.2 ha) (sub_nonpos.2 hb) ?_ hloc
  rw [neg_sub, neg_sub, neg_sub]
  linarith

end Percolation
