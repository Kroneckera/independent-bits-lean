/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.FourPortPrice.UpperSteps
public import PosetLaws.Undecidability.FourPortPrice.UpperStepsPrice
public import PosetLaws.Tools.Analysis.PowEstimates

/-!
# The relative upper bound: Steps 1–8 on the price program

Steps 1–8 of the relative upper bound of the four-port price, assembled on the readings
`ℓ : Slot E → ℝ` of the price program: a bound `η ≥ 0` on every residual (products within `C η`,
affine constraints within `η`), the two output masses `b₁, b₂` within `η` of `ℓ_x` and
`ℓ_{P_*}`, Step 0's `h η < b₁ b₂`, and the rounding of the machine (statement 2) as a
hypothesis. No laws occur here; `FourPortPrice/Upper` derives these hypotheses from a law.

* Step 1: the chain `y₁, …, y₁₆` (`abs_chain_sub_pow_le`, from `Tools.abs_sub_pow_two_pow_le_add`),
  and the scale is positive and small (`scale_bounds_of_approx`).
* Steps 2–3: the rounding `(1, n̂)` is a certificate (`exists_isCertificate_of_approx`).
* The main result, `exists_charge_of_approx`: if `ξ ≤ ε` and `h ≥ H` for the explicit constants
  `ε = upperEps E C x₀`, `H = upperH d C ξ`, then every value `Q ≤ (b₁ b₂)²` is charged to an
  active record: some `j ∈ W` and phase `l` have `γ_jl(t) > 0` and
  `Q ≤ (1 + C_p / R_j) π_jl(t)` with `C_p = upperCp C`.

Outline: GUIDE.md §11.6, "The upper bound".
-/

@[expose] public section

namespace PosetLaws.Undecidability.FourPortPrice

open Finset GateMachine Slot

/-! ### Steps 1–3 on the price program -/

/-- **Step 1, the chain**: if the chain slots `y₁, …, y₁₆` lie in `[0, 2]` and square up to `c`,
starting from `x²` with `x ∈ [0, 1]`, then `y₁₆` is within `4^17 c` of `x^65536`. -/
theorem abs_chain_sub_pow_le {E : Representation} {ℓ : Slot E → ℝ} {x c : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hrange : ∀ w, 0 ≤ ℓ w ∧ ℓ w ≤ 2) (hy₀ : |ℓ (y 0) - x * x| ≤ c)
    (hy : ∀ i : Fin 15, |ℓ (y i.succ) - ℓ (y i.castSucc) * ℓ (y i.castSucc)| ≤ c) :
    |ℓ (y 15) - x ^ 65536| ≤ 4 ^ 17 * c := by
  set u : ℕ → ℝ := fun i => if hi : i < 16 then ℓ (y ⟨i, hi⟩) else 0 with hu
  have key := PosetLaws.Tools.abs_sub_pow_two_pow_le_add (c := u) (x := x * x) (B := 2) (η := c)
    (n := 15) one_le_two
    (fun k hk => by simp only [hu, dite_eq_left (show k < 16 by omega)]; exact hrange _)
    (mul_nonneg hx0 hx0) ((mul_le_of_le_one_left hx0 hx1).trans hx1)
    (fun k hk => by
      simp only [hu, dite_eq_left (show k < 16 by omega), dite_eq_left (show k + 1 < 16 by omega)]
      rw [sq]
      exact hy ⟨k, by omega⟩)
  have e15 : u 15 = ℓ (y 15) := by simp only [hu, dite_eq_left (show 15 < 16 by omega)]; rfl
  have hu0 : u 0 = ℓ (y 0) := by simp only [hu, dite_eq_left (show 0 < 16 by omega)]; rfl
  have hS : ∑ i ∈ range 15, (2 * 2 : ℝ) ^ i ≤ 4 ^ 15 := by norm_num [sum_range_succ]
  have hc : 0 ≤ c := (abs_nonneg _).trans hy₀
  rw [e15, hu0, show (x * x) ^ 2 ^ 15 = x ^ 65536 by ring] at key
  calc |ℓ (y 15) - x ^ 65536|
      ≤ (2 * 2) ^ 15 * |ℓ (y 0) - x * x| + (∑ i ∈ range 15, (2 * 2 : ℝ) ^ i) * c := key
    _ ≤ (2 * 2) ^ 15 * c + 4 ^ 15 * c := by gcongr
    _ ≤ 4 ^ 17 * c := by linarith

/-- **Step 1, assembled**: with `ξ ≤ ε`, `ξ h ≥ 1`, `h ≥ 4 K₂ + 4`, readings in `[0, 2]`, the
constraint `x + σ_x = ξ`, the chain, the product `P_* = y₁₆ V` and the linking residuals within
`η`, and `h η < b₁ b₂`: the scale `x = ℓ_{v₀}` is positive, `K x ≤ 1`, `x ≤ x₀`,
`η ≤ x^65537`, `b₁ ≤ x + η` and `b₂ ≤ x^65536 ℓ_V + K₂ η`. -/
theorem scale_bounds_of_approx {E : Representation} {C x₀ ξ η b₁ b₂ h : ℝ} (hC : 1 ≤ C)
    (hξε : ξ ≤ upperEps E C x₀) (hhξ : 1 ≤ ξ * h) (hhK : 4 * chainConst C + 4 ≤ h)
    {ℓ : Slot E → ℝ} (hη : 0 ≤ η) (hrange : ∀ w, 0 ≤ ℓ w ∧ ℓ w ≤ 2)
    (hσx : |ℓ (v 0) + ℓ (nm .sigX) - ξ| ≤ η) (hy₀ : |ℓ (y 0) - ℓ (v 0) * ℓ (v 0)| ≤ C * η)
    (hy : ∀ i : Fin 15, |ℓ (y i.succ) - ℓ (y i.castSucc) * ℓ (y i.castSucc)| ≤ C * η)
    (hpS : |ℓ (nm .pStar) - ℓ (y 15) * ℓ (nm .lab)| ≤ C * η) (hb₁ : |b₁ - ℓ (v 0)| ≤ η)
    (hb₂ : |b₂ - ℓ (nm .pStar)| ≤ η) (hb₂0 : 0 ≤ b₂) (hb₁1 : b₁ ≤ 1) (hb₂1 : b₂ ≤ 1)
    (hβ : h * η < b₁ * b₂) :
    0 < ℓ (v 0) ∧ scaleConst E C * ℓ (v 0) ≤ 1 ∧ ℓ (v 0) ≤ x₀ ∧ η ≤ ℓ (v 0) ^ 65537 ∧
      b₁ ≤ ℓ (v 0) + η ∧ b₂ ≤ ℓ (v 0) ^ 65536 * ℓ (nm .lab) + chainConst C * η := by
  set x := ℓ (v 0) with hx_def
  have hC0 : (0 : ℝ) ≤ C := by linarith
  have hK₂ := chainConst_nonneg hC0
  have hh0 : 0 < h := by linarith
  have hβ1 : b₁ * b₂ ≤ 1 := (mul_le_mul hb₁1 hb₂1 hb₂0 zero_le_one).trans_eq (one_mul 1)
  have hηξ : η ≤ ξ := le_of_mul_le_mul_right (by linarith [mul_comm η h]) hh0
  have hx0' : 0 ≤ x := (hrange _).1
  have hx2ξ : x ≤ 2 * ξ := by linarith [(abs_le.1 hσx).2, (hrange (nm .sigX)).1]
  have hxK : scaleConst E C * x ≤ 1 := by
    have hsc := scaleConst_pos E hC0
    have h2 : ξ ≤ 1 / (2 * scaleConst E C) := hξε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    calc scaleConst E C * x ≤ scaleConst E C * (2 * ξ) := mul_le_mul_of_nonneg_left hx2ξ hsc.le
      _ = ξ * (2 * scaleConst E C) := by ring
      _ ≤ 1 := h2
  have hx1 : x ≤ 1 := (scale_requirements hC hx0' hxK).1.trans (by norm_num)
  have hb₁' : b₁ ≤ x + η := by linarith [(abs_le.1 hb₁).2]
  have hb₂' := le_mul_add_chainConst_mul hC0 hη (hrange _).1 (hrange _).2 hb₂ hpS
    ((abs_chain_sub_pow_le hx0' hx1 hrange hy₀ hy).trans_eq (mul_assoc _ _ _).symm)
  have hβ4 : b₁ * b₂ ≤ 4 * x ^ 65537 := mul_le_four_mul_pow (N := 65536) hx0' hx1 hη hK₂
    (hrange _).2 hb₂0 hb₁1 hb₂1 hb₁' hb₂' hhK hβ
  have hx0 : 0 < x := by
    rcases hx0'.lt_or_eq with hlt | heq
    · exact hlt
    · rw [← heq, zero_pow (by norm_num), mul_zero] at hβ4
      linarith [mul_nonneg hh0.le hη]
  refine ⟨hx0, hxK, ?_, ?_, hb₁', hb₂'⟩
  · linarith [hξε.trans (min_le_left _ _)]
  · have : 4 * η ≤ h * η := mul_le_mul_of_nonneg_right (by linarith) hη
    linarith

/-- **Steps 2–3, a certificate**: if `x > 0`, `η ≤ x^26`, `C x^26 ≤ 1`, `(6 C A_E + 1) x^24 < 1`,
the readings lie in `[0, 2]`, the product slots and the form constraints hold within `C η` and
`η`, and the registers `v₁, …, v_k` are within `C x^26` of `x n_i` (`ℓ_{v₀} = x`), then
`N = (1, n)` is a certificate of its ports, and every register is within `C x^26` of `x N_a`. -/
theorem exists_isCertificate_of_approx {E : Representation} {ℓ : Slot E → ℝ} {x η C : ℝ}
    (hx : 0 < x) (hηx : η ≤ x ^ 26) (hC : 1 ≤ C) (hCx : C * x ^ 26 ≤ 1)
    (hAx : (6 * C * E.coeffSum + 1) * x ^ 24 < 1) (hrange : ∀ w, 0 ≤ ℓ w ∧ ℓ w ≤ 2)
    (hpi : ∀ s : {s // s ∈ E.pairs},
      |ℓ (pi s) - ℓ (v (E.pairFst s.val)) * ℓ (v (E.pairSnd s.val))| ≤ C * η)
    (hF : ∀ F ∈ E.forms, |∑ s : {s // s ∈ E.pairs}, (F.coeff s.val : ℝ) * ℓ (pi s)| ≤ η)
    (hx0 : ℓ (v 0) = x) {n : Fin E.k → ℕ} (hn : ∀ i, |ℓ (v i.succ) - x * n i| ≤ C * x ^ 26) :
    ∃ N : Fin (E.k + 1) → ℕ, E.IsCertificate (fun i => N (E.port i)) N ∧
      ∀ a, |ℓ (v a) - x * N a| ≤ C * x ^ 26 := by
  have hN : ∀ a, |ℓ (v a) - x * (Fin.cons 1 n : Fin (E.k + 1) → ℕ) a| ≤ C * x ^ 26 := by
    intro a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp only [Fin.cons_zero, Nat.cast_one, mul_one, hx0, sub_self, abs_zero]
      positivity
    · simpa only [Fin.cons_succ] using hn i
  refine ⟨Fin.cons 1 n, ⟨Fin.cons_zero _ _, fun i => rfl, fun F hFm => ?_⟩, hN⟩
  exact eval_eq_zero_of_approx hFm hx hηx hC hCx (E.sum_abs_coeff_le_coeffSum hFm) hAx hrange hN
    hpi (hF F hFm)

/-! ### Steps 1–8 together -/

/-- **Steps 1–8** of the relative upper bound, on readings. Let `ξ ≤ upperEps E C x₀` and
`h ≥ upperH d C ξ`. Let `ℓ` be readings of the price program within `η ≥ 0` of its constraints
(products within `C η`, affine constraints within `η`), with `0 ≤ ℓ ≤ 1 + 2^d η`, rounding as in
statement 2 of the machine, output masses `b₁, b₂ ∈ [0, 1]` within `η` of `ℓ_x` and `ℓ_{P_*}`, and
`h η < b₁ b₂`. Then every `Q ≤ (b₁ b₂)²` is at most `(1 + C_p / R_j) π_jl(t)` for an active
record `(j, l)` of `W`. -/
theorem exists_charge_of_approx {W : Set (Fin 4 → ℕ)} {E : Representation}
    (hE : E.Represents W) (hW : ∀ j ∈ W, ∀ i, 1 ≤ j i) {d : ℕ} {C x₀ : ℝ} (hC : 1 ≤ C)
    {ξ : ℚ} (hξ : 0 < ξ) (hξε : (ξ : ℝ) ≤ upperEps E C x₀) {h : ℕ} (hh : upperH d C ξ ≤ h)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {ℓ : Slot E → ℝ} {η b₁ b₂ Q : ℝ} (hη : 0 ≤ η)
    (hrange : ∀ w, 0 ≤ ℓ w ∧ ℓ w ≤ 1 + 2 ^ d * η)
    (hprod : ∀ p ∈ E.prods, |ℓ p.2.2 - ℓ p.1 * ℓ p.2.1| ≤ C * η)
    (haff : ∀ a ∈ E.affs ξ, |a.eval t ℓ| ≤ η)
    (hround : 0 < ℓ (v 0) → ℓ (v 0) ≤ x₀ → η ≤ ℓ (v 0) ^ 51201 →
      ∃ n : Fin E.k → ℕ, ∀ i, |ℓ (v i.succ) - ℓ (v 0) * n i| ≤ C * ℓ (v 0) ^ 26)
    (hb₁ : |b₁ - ℓ (v 0)| ≤ η) (hb₂ : |b₂ - ℓ (nm .pStar)| ≤ η) (hb₁0 : 0 ≤ b₁)
    (hb₂0 : 0 ≤ b₂) (hb₁1 : b₁ ≤ 1) (hb₂1 : b₂ ≤ 1) (hβ : h * η < b₁ * b₂)
    (hQ : Q ≤ (b₁ * b₂) ^ 2) :
    ∃ j ∈ W, ∃ l : Fin 2, 0 < ramp j l t ∧
      Q ≤ (1 + upperCp C / E.leastHeight j) * pricePi E j l t := by
  set x := ℓ (v 0) with hx_def
  have hC0 : (0 : ℝ) ≤ C := by linarith
  have hK₂ : 0 ≤ chainConst C := chainConst_nonneg hC0
  have hξ0 : (0 : ℝ) < ξ := by exact_mod_cast hξ
  obtain ⟨hhξ, hhd, hhK⟩ := le_of_upperH_le hC0 hξ0 hh
  have hh1 : (1 : ℝ) ≤ h := by linarith only [hhK, hK₂]
  have hh0 : (0 : ℝ) < h := by linarith only [hh1]
  have hhξ' : 1 ≤ (ξ : ℝ) * h := by
    rw [div_le_iff₀ hξ0] at hhξ
    linarith only [hhξ]
  have hβ1 : b₁ * b₂ ≤ 1 := (mul_le_mul hb₁1 hb₂1 hb₂0 zero_le_one).trans_eq (one_mul 1)
  have hβ0 : 0 < b₁ * b₂ := lt_of_le_of_lt (mul_nonneg hh0.le hη) hβ
  have hdη : 2 ^ d * η ≤ h * η := mul_le_mul_of_nonneg_right hhd hη
  have hrange2 : ∀ w, 0 ≤ ℓ w ∧ ℓ w ≤ 2 := fun w =>
    ⟨(hrange w).1, by linarith only [(hrange w).2, hdη, hβ, hβ1]⟩
  -- the constraints, explicitly
  obtain ⟨hpi, hθ₂, he₁, he₂, he₃, he₄, he₅, hy₀, hy, hpS⟩ :=
    (E.forall_mem_prods_iff (w := ℓ) fun a b => |a - b| ≤ C * η).1 hprod
  obtain ⟨hF, ht', hθ, hz, hγ, hσx, hmL, hmR, hV⟩ :=
    (E.forall_mem_affs_iff (ξ := ξ) (t := t) (w := ℓ) fun r => |r| ≤ η).1 haff
  -- Step 1: the scale is small and positive
  obtain ⟨hx0, hxK, hxx₀, hηx, hb₁', hb₂'⟩ := scale_bounds_of_approx hC hξε hhξ' hhK hη hrange2
    hσx hy₀ hy hpS hb₁ hb₂ hb₂0 hb₁1 hb₂1 hβ
  obtain ⟨hx12, hCx, hAx, hK₅x, hMx, hK₇', hK₆x, hK₇x⟩ := scale_requirements hC hx0.le hxK
  have hx1 : x ≤ 1 := by linarith only [hx12]
  have hpow : ∀ m ≤ 65537, η ≤ x ^ m := fun m hm =>
    hηx.trans (pow_le_pow_of_le_one hx0.le hx1 hm)
  have hη26 : η ≤ x ^ 26 := hpow 26 (by norm_num)
  -- Steps 2–3: rounding and a genuine certificate
  obtain ⟨n, hn⟩ := hround hx0 hxx₀ (hpow 51201 (by norm_num))
  obtain ⟨N, hcert, hN⟩ :=
    exists_isCertificate_of_approx hx0 hη26 hC hCx hAx hrange2 hpi hF hx_def.symm hn
  have hjW : (fun i => N (E.port i)) ∈ W := (hE _).2 ⟨N, hcert⟩
  -- Step 4: the phase
  have hθθ : |ℓ (nm .phase) - ℓ (nm .phase) * ℓ (nm .phase)| ≤ (C + 1) * η := by
    rw [abs_le] at hθ₂ hθ ⊢
    rw [add_mul, one_mul]
    constructor <;> linarith only [hθ₂.1, hθ₂.2, hθ.1, hθ.2]
  obtain ⟨l, hl⟩ := exists_abs_sub_le_of_abs_sub_mul_self_le (hrange2 _).1 hθθ
  have hl' : |ℓ (nm .phase) - (l : ℕ)| ≤ 2 * (C + 1) * η := by rwa [mul_assoc]
  have hzl := abs_sub_div_two_pow_le hη ht.1 ht.2 (hrange2 _).1 (hrange2 _).2 hz ht' he₁ hl'
  -- Step 5: the tent
  have hxR : x * E.height N ≤ ℓ (nm .gam) + 2 * C * x ^ 26 := by
    refine Representation.mul_height_le fun a => ?_
    have h1 := abs_le.1 (hγ a)
    have h2 := abs_le.1 (hN a)
    have h4 : x ^ 26 ≤ C * x ^ 26 := le_mul_of_one_le_left (by positivity) hC
    linarith only [h1.1, h2.1, (hrange (sig a)).1, h4, hη26]
  have hB0 : 0 ≤ x * (N (E.port 1) : ℝ) := by positivity
  have hB3 : x * (N (E.port 1) : ℝ) ≤ 3 := by
    linarith only [(abs_le.1 (hN (E.port 1))).1, (hrange2 (v (E.port 1))).2, hCx]
  have hLm := le_sub_add_of_margin_left hx0 hC0 hη26 (hrange (nm .sigL)).1 (hrange2 _).1
    (hrange2 _).2 hB0 hB3 hmL he₃ he₂ (hN (E.port 0)) (hN (E.port 1)) hzl
  have hRm := le_add_sub_of_margin_right hx0 hC0 hη26 (hrange (nm .sigR)).1 (hrange2 _).1
    (hrange2 _).2 hB0 hB3 hmR he₃ he₂ (hN (E.port 0)) (hN (E.port 1)) hzl
  have hR1 : (1 : ℝ) ≤ E.height N := by exact_mod_cast hcert.one_le_height
  obtain ⟨hΓ, hxRΓ⟩ := tent_pos_and_mul_le hx0 hx1 hC hR1 hxR hLm
    (hRm.trans_eq (by ring)) hK₅x
  have hramp : ramp (fun i => N (E.port i)) l t =
      tent ((N (E.port 1) : ℝ) * (t / 2 ^ (l : ℕ)) - N (E.port 0)) := by
    change tent ((N (E.port 1) : ℝ) * t / 2 ^ (l : ℕ) - N (E.port 0)) = _
    rw [mul_div_assoc]
  -- Step 6: the label
  have hlab := abs_sub_label_le hC0 hη (hrange2 (v (E.port 1))).1 (hrange2 _).2
    (hrange2 (v (E.port 2))).1 (hrange2 _).2 hV he₄ he₅ hl'
  have hPl : |![ℓ (v (E.port 1)), ℓ (v (E.port 2))] l - x * label (fun i => N (E.port i)) l| ≤
      C * x ^ 26 := by
    fin_cases l
    · simpa [label] using hN (E.port 1)
    · simpa [label] using hN (E.port 2)
  have hV' : ℓ (nm .lab) ≤ x * label (fun i => N (E.port i)) l + (11 * C + 9) * x ^ 26 := by
    have h3 : (10 * C + 9) * η ≤ (10 * C + 9) * x ^ 26 :=
      mul_le_mul_of_nonneg_left hη26 (by linarith only [hC0])
    linarith only [(abs_le.1 hlab).2, (abs_le.1 hPl).2, h3]
  have hP1 : (1 : ℝ) ≤ label (fun i => N (E.port i)) l := by
    have := hW _ hjW
    fin_cases l
    · exact_mod_cast this 1
    · exact_mod_cast this 2
  -- Step 7
  have hβ7 := mul_le_pow_mul_one_add (N := 65536) (by norm_num) hx0 hx1 hK₂ (hrange2 _).1
    (hrange2 _).2 hb₁0 hb₂0 hb₂1 hb₁' hb₂' hh1 hβ hηx hK₇'
  -- Step 8
  have hK₆0 : (0 : ℝ) ≤ 11 * C + 9 := by linarith only [hC0]
  have hK₇0 : (0 : ℝ) ≤ 6 + 4 * chainConst C := by linarith only [hK₂]
  have hQ8 := le_pow_mul_sq_mul_sq (N := 65537) priceExp_eq_two_mul hQ hβ0.le hβ7 hV' hP1 hx0
    hx1 hK₆0 hK₇0
  have ha0 : 0 ≤ 2 * (13 * C + 13) * x ^ 24 := by positivity
  have ha1 : 2 * (13 * C + 13) * x ^ 24 ≤ 1 := by linarith only [hK₅x]
  -- with `a = 2 K₅ x^24`: `2 M a = 4 M K₅ x^24 ≤ x ≤ 1`, and `(1 + a)^M ≤ 1 + 2 M a`
  have hapow : (1 + 2 * (13 * C + 13) * x ^ 24) ^ priceExp ≤ 1 + x := by
    have e : 2 * (priceExp : ℝ) * (2 * (13 * C + 13) * x ^ 24) =
        4 * priceExp * (13 * C + 13) * x ^ 24 := by ring
    have hMa : (priceExp : ℝ) * (2 * (13 * C + 13) * x ^ 24) ≤ 1 / 2 := by
      linarith only [e, hMx, hx12]
    calc (1 + 2 * (13 * C + 13) * x ^ 24) ^ priceExp
        ≤ 1 + 2 * priceExp * (2 * (13 * C + 13) * x ^ 24) :=
          one_add_pow_le_of_mul_le_half ha0 hMa
      _ ≤ 1 + x := by linarith only [e, hMx]
  have hRpos : (1 : ℝ) ≤ E.leastHeight (fun i => N (E.port i)) := by
    exact_mod_cast Representation.one_le_leastHeight ⟨N, hcert⟩
  have hRR : (E.leastHeight (fun i => N (E.port i)) : ℝ) ≤ E.height N := by
    exact_mod_cast Representation.leastHeight_le hcert
  have hfin := le_one_add_div_mul_sq_mul_div_pow hQ8 hx0 hx1 hK₆0 hK₇0 hK₆x hK₇x (tent_nonneg _)
    (tent_le_one _) hRpos hRR ha0 ha1 hxRΓ hapow
  refine ⟨fun i => N (E.port i), hjW, l, by rw [hramp]; exact hΓ, ?_⟩
  rw [pricePi, hramp, upperCp]
  exact hfin

end PosetLaws.Undecidability.FourPortPrice
