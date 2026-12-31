/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Cubic.ProfileEval
public import PosetLaws.Mk.Cubic.ProfileInequality

/-!
# The sharp cubic inequality for every number of colors

Let `(o; x₁, …, x_k; w)` be the law of an increasing map of independent bits into the star `Mₖ`,
`H = o w - e₂`, and let `e₂`, `e₃` be the elementary symmetric functions of the colors.

Statements in words, for every `k`:
* **the rank split** (`exists_rankSplit_cubic`): `H`, as a polynomial in the biases of the bits, has
  coefficients `pairH` at the profiles of pairs. These coefficients have nonnegative parts `r` and
  `pairH - r`, which do not depend on the biases, such that `e₃ ≤ w R + o (H - R)` for all biases,
  where `R` is the value for the coefficients `r`;
* **the sharp cubic inequality** `e₃ ≤ max(o, w) H`, for these laws
  (`e_three_le_max_mul_H_readingLaw`) and for their limits (`e_three_le_max_mul_H_of_mem_closure`);
* `min(o, w)ⁿ⁺¹ H + uₙ e₃ ≤ uₙ₊₁ H` for the limits of such laws and all `n`, where
  `uₙ = ∑ i ≤ n, oⁱ wⁿ⁻ⁱ` (`cubicLadder_remainder_of_mem_closure`);
* if the sharp cubic inequality is an equality for some biases in `(0, 1)`, then
  `min(o, w) H ≤ e₃` for the same map and all biases (`min_mul_H_le_e_three_of_e_three_eq`).

See `GUIDE.md` §§3.5–3.8.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset BernoulliCube PosetLaws.Laws

/-- For `0 ≤ R ≤ H` the number `w R + o (H - R)` lies between `min(o, w) H` and `max(o, w) H`. -/
theorem mul_add_mul_sub_mem_Icc {o w H R : ℝ} (hR : R ∈ Set.Icc 0 H) :
    w * R + o * (H - R) ∈ Set.Icc (min o w * H) (max o w * H) := by
  have h1 : 0 ≤ H - R := sub_nonneg.2 hR.2
  constructor
  · calc min o w * H = min o w * R + min o w * (H - R) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.1)
        (mul_le_mul_of_nonneg_right (min_le_left _ _) h1)
  · calc w * R + o * (H - R) ≤ max o w * R + max o w * (H - R) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.1)
            (mul_le_mul_of_nonneg_right (le_max_left _ _) h1)
      _ = _ := by ring

section ReadingLaw

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Mk k}

/-- The value of nonnegative coefficients that are at most those of `H` lies between `0` and
`H`. -/
theorem evalPair_mem_Icc {p : ι → ℝ} (hp : IsBias p) {r : (ι → ℕ) → ℝ}
    (hr : ∀ μ, 0 ≤ r μ ∧ r μ ≤ pairH (fun S => f (onesPoint S)) μ) :
    evalPair p r ∈ Set.Icc 0 (H (readingLaw p f)) := by
  refine ⟨evalPair_nonneg hp fun μ => (hr μ).1, sub_nonneg.1 ?_⟩
  rw [← evalPair_pairH, ← evalPair_sub]
  exact evalPair_nonneg hp fun μ => sub_nonneg.2 (hr μ).2

/-- The polynomial with the coefficients of the rank split is `w R + o (H - R)`. -/
theorem sum_rankSplit_mul_profileWeight (p : ι → ℝ) {r : (ι → ℕ) → ℝ}
    (hr : ∀ μ, 0 ≤ r μ ∧ r μ ≤ pairH (fun S => f (onesPoint S)) μ) :
    ∑ ν ∈ profilesOf ι 3, (profileConv (fun S => f (onesPoint S)) .top r ν +
        profileConv (fun S => f (onesPoint S)) .bot (pairH (fun S => f (onesPoint S)) - r) ν) *
          profileWeight 3 p ν =
      readingLaw p f .top * evalPair p r +
        readingLaw p f .bot * (H (readingLaw p f) - evalPair p r) := by
  have h0 : ∀ μ, ¬IsPairProfile μ → r μ = 0 := fun μ hμ =>
    le_antisymm ((hr μ).2.trans_eq (pairH_eq_zero _ hμ)) (hr μ).1
  simp only [add_mul, sum_add_distrib]
  rw [sum_profileConv_mul_profileWeight p f .top h0, sum_profileConv_mul_profileWeight p f .bot
    fun μ hμ => by rw [Pi.sub_apply, h0 μ hμ, pairH_eq_zero _ hμ, sub_self], evalPair_sub,
    evalPair_pairH]

/-- **The rank split of the cubic**: the coefficients of `H` have nonnegative parts `r` and
`pairH - r` that do not depend on the biases, such that `e₃ ≤ w R + o (H - R)` for all biases, where
`R` is the value for the coefficients `r`. -/
theorem exists_rankSplit_cubic (hf : Monotone f) :
    ∃ r : (ι → ℕ) → ℝ, (∀ μ, 0 ≤ r μ ∧ r μ ≤ pairH (fun S => f (onesPoint S)) μ) ∧
      ∀ p, IsBias p → e 3 (readingLaw p f) ≤
        readingLaw p f .top * evalPair p r +
          readingLaw p f .bot * (H (readingLaw p f) - evalPair p r) := by
  obtain ⟨r, hr, h⟩ := exists_rankSplit_e3Count (hf.comp monotone_onesPoint)
  refine ⟨r, hr, fun p hp => ?_⟩
  rw [← sum_e3Count_mul_profileWeight, ← sum_rankSplit_mul_profileWeight p hr]
  exact sum_le_sum fun ν _ => mul_le_mul_of_nonneg_right (h ν) (profileWeight_nonneg hp ν)

/-- **The sharp cubic inequality** for the law of an increasing map of independent bits:
`e₃ ≤ max(o, w) H`. -/
theorem e_three_le_max_mul_H_readingLaw {p : ι → ℝ} (hp : IsBias p) (hf : Monotone f) :
    e 3 (readingLaw p f) ≤
      max (readingLaw p f .bot) (readingLaw p f .top) * H (readingLaw p f) := by
  obtain ⟨r, hr, h⟩ := exists_rankSplit_cubic hf
  exact (h p hp).trans (mul_add_mul_sub_mem_Icc (evalPair_mem_Icc hp hr)).2

/-- **Rigidity of equality**: if `e₃ = max(o, w) H` for some biases in `(0, 1)`, then the rank split
is an equality of polynomials, and `min(o, w) H ≤ e₃` for all biases. -/
theorem min_mul_H_le_e_three_of_e_three_eq {p q : ι → ℝ} (hp : FullSupport p) (hq : IsBias q)
    (hf : Monotone f)
    (h : e 3 (readingLaw p f) =
      max (readingLaw p f .bot) (readingLaw p f .top) * H (readingLaw p f)) :
    min (readingLaw q f .bot) (readingLaw q f .top) * H (readingLaw q f) ≤
      e 3 (readingLaw q f) := by
  obtain ⟨r, hr, hle⟩ := exists_rankSplit_e3Count (hf.comp monotone_onesPoint)
  -- the coefficients of `e₃` are those of the rank split
  have heq : ∀ ν ∈ profilesOf ι 3, (e3Count (fun S => f (onesPoint S)) ν : ℝ) =
      profileConv (fun S => f (onesPoint S)) .top r ν +
        profileConv (fun S => f (onesPoint S)) .bot (pairH (fun S => f (onesPoint S)) - r) ν := by
    have hsum : ∑ ν ∈ profilesOf ι 3,
        (e3Count (fun S => f (onesPoint S)) ν : ℝ) * profileWeight 3 p ν =
        ∑ ν ∈ profilesOf ι 3, (profileConv (fun S => f (onesPoint S)) .top r ν +
          profileConv (fun S => f (onesPoint S)) .bot (pairH (fun S => f (onesPoint S)) - r) ν) *
            profileWeight 3 p ν := by
      refine le_antisymm (sum_le_sum fun ν _ => mul_le_mul_of_nonneg_right (hle ν)
        (profileWeight_nonneg hp.isBias ν)) ?_
      rw [sum_e3Count_mul_profileWeight, sum_rankSplit_mul_profileWeight p hr, h]
      exact (mul_add_mul_sub_mem_Icc (evalPair_mem_Icc hp.isBias hr)).2
    intro ν hν
    exact mul_right_cancel₀ (profileWeight_pos hp ν).ne'
      ((sum_eq_sum_iff_of_le fun ν _ => mul_le_mul_of_nonneg_right (hle ν)
        (profileWeight_nonneg hp.isBias ν)).1 hsum ν hν)
  rw [← sum_e3Count_mul_profileWeight, sum_congr rfl fun ν hν => by rw [heq ν hν],
    sum_rankSplit_mul_profileWeight q hr]
  exact (mul_add_mul_sub_mem_Icc (evalPair_mem_Icc hq hr)).1

end ReadingLaw

/-! ### Limits of laws -/

variable {k : ℕ} {ν : Mk k → ℝ}

/-- **The sharp cubic inequality for every number of colors**: for a law on `Mₖ` from independent
bits, or a limit of such laws, `e₃ ≤ max(o, w) H`. -/
theorem e_three_le_max_mul_H_of_mem_closure (hν : ν ∈ closure (finiteImageLaws (Mk k))) :
    e 3 ν ≤ max (ν .bot) (ν .top) * H ν := by
  have hcl : IsClosed {ν : Mk k → ℝ | e 3 ν ≤ max (ν .bot) (ν .top) * H ν} :=
    isClosed_le (by unfold e; fun_prop) (by unfold H e; fun_prop)
  refine closure_minimal (fun ν hν => ?_) hcl hν
  obtain ⟨m, p, f, hp, hf, rfl⟩ := exists_fullSupport_reading hν
  exact e_three_le_max_mul_H_readingLaw hp.isBias hf

/-- **The cubic ladder with a remainder**: for a law on `Mₖ` from independent bits, or a limit of
such laws, and for all `n`, `min(o, w)ⁿ⁺¹ H + uₙ e₃ ≤ uₙ₊₁ H`, where `uₙ = ∑ i ≤ n, oⁱ wⁿ⁻ⁱ`. -/
theorem cubicLadder_remainder_of_mem_closure (n : ℕ)
    (hν : ν ∈ closure (finiteImageLaws (Mk k))) :
    min (ν .bot) (ν .top) ^ (n + 1) * H ν + u n (ν .bot) (ν .top) * e 3 ν ≤
      u (n + 1) (ν .bot) (ν .top) * H ν := by
  have hs := (closure_finiteImageLaws_subset_simplex hν).1
  have hu : 0 ≤ u n (ν .bot) (ν .top) :=
    (pow_nonneg ((hs .bot).trans (le_max_left _ _)) n).trans (max_pow_le_u (hs _) (hs _) n)
  rw [u_succ_max]
  linear_combination mul_le_mul_of_nonneg_left (e_three_le_max_mul_H_of_mem_closure hν) hu

end PosetLaws.Mk
