/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Algebra.ProductEstimates
public import Percolation.Undecidability.Site.Tables.Patterns

/-!
# Means from the values on disjoint events

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

All tables of the register pass to the localized fields by one argument. Let the disjoint events
`Q i` of a table have the probabilities `c i` on a pattern, and let the function `U` have a mean of
at most `∑ i, c i` and be one on every `Q i`, up to small errors: the events *exhaust* `U`
(`Exhausts`). If `0 ≤ f ≤ U` and `f` is close to the constant `ε i` on `Q i`, then the mean of
`f` is close to `∑ i, ε i c i` (`Exhausts.abs_EP_sub_le`): outside the events there is no room left
under `U`.

`Reads` bundles what is needed of `f`: it is a Lipschitz test with values in `[0, 1]` and has the
values `ε i` on `Q i`. This notion is stable under products and complements (`Reads.mul`,
`Reads.one_sub`), so the tables for products of localized bits follow from those of the single bits
(`Exhausts.abs_EH_sub_le`).
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.SiteRegister.Setup

variable {σ : Setup} {I : Type*} {A : Finset Port} {S : Finset I}
  {Q : I → Set (Setoid RegTerminal)} {c ε ε' : I → ℝ} {κ κ' : ℝ} {n n' : ℕ}
  {U f f' : (Fin σ.n → Bool) → ℝ}

/-- The disjoint events `Q i`, `i ∈ S`, *exhaust* the function `U` on the pattern `A`: their
probabilities are the `c i` up to the error of the tables, the mean of `U` is at most the sum of the
`c i` up to `κ`, and `U` is one on each of them up to a tiny error. -/
structure Exhausts (σ : Setup) (A : Finset Port) (S : Finset I) (Q : I → Set (Setoid RegTerminal))
    (c : I → ℝ) (κ : ℝ) (U : (Fin σ.n → Bool) → ℝ) : Prop where
  disjoint : (S : Set I).PairwiseDisjoint Q
  abs_sub_le : ∀ i ∈ S, |σ.EP A (σ.ev (Q i)) - c i| ≤ 5 * √σ.t
  le_sum : σ.EP A U ≤ ∑ i ∈ S, c i + κ
  one_sub_le : ∀ i ∈ S, σ.EP A (fun ω => σ.ev (Q i) ω * (1 - U ω)) ≤ 2 * σ.t ^ 500

/-- `f` *reads* the values `ε i` on the events `Q i`, `i ∈ S`, on the pattern `A`, as a product of
`n` localized bits does that are read with the error `κ`. -/
structure Reads (σ : Setup) (A : Finset Port) (S : Finset I) (Q : I → Set (Setoid RegTerminal))
    (κ : ℝ) (n : ℕ) (f : (Fin σ.n → Bool) → ℝ) (ε : I → ℝ) : Prop where
  isLipTest : σ.IsLipTest A (σ.t ^ 900) (2 * n) f
  mem_Icc : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1
  value_mem_Icc : ∀ i, ε i ∈ Set.Icc (0 : ℝ) 1
  close : ∀ i ∈ S, σ.EP A (fun ω => σ.ev (Q i) ω * |f ω - ε i|) ≤ n * κ

namespace Reads

/-- Products of readings. -/
protected theorem mul (hf : σ.Reads A S Q κ n f ε) (hf' : σ.Reads A S Q κ n' f' ε') :
    σ.Reads A S Q κ (n + n') (fun ω => f ω * f' ω) fun i => ε i * ε' i where
  isLipTest := by
    rw [Nat.cast_add, mul_add]
    exact hf.isLipTest.mul hf'.isLipTest
  mem_Icc ω := unitInterval.mul_mem (hf.mem_Icc ω) (hf'.mem_Icc ω)
  value_mem_Icc i := unitInterval.mul_mem (hf.value_mem_Icc i) (hf'.value_mem_Icc i)
  close i hi := by
    have h₁ := hf'.mem_Icc
    have h₂ := hf.value_mem_Icc i
    rw [Nat.cast_add, add_mul]
    refine (EP_mono fun ω => ?_).trans
      ((EP_add _ _).trans_le (add_le_add (hf.close i hi) (hf'.close i hi)))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_mul_sub_mul_le_of_abs_le_one
      ((abs_of_nonneg (h₁ ω).1).trans_le (h₁ ω).2) ((abs_of_nonneg h₂.1).trans_le h₂.2))
      (σ.ev_nonneg _ ω)

/-- The complement of a reading. -/
theorem one_sub (hf : σ.Reads A S Q κ n f ε) :
    σ.Reads A S Q κ n (fun ω => 1 - f ω) fun i => 1 - ε i where
  isLipTest := LipschitzOver.one_sub hf.isLipTest fun ω => (hf.mem_Icc ω).1
  mem_Icc ω := ⟨sub_nonneg.2 (hf.mem_Icc ω).2, sub_le_self _ (hf.mem_Icc ω).1⟩
  value_mem_Icc i := ⟨sub_nonneg.2 (hf.value_mem_Icc i).2, sub_le_self _ (hf.value_mem_Icc i).1⟩
  close i hi := by
    simpa only [sub_sub_sub_cancel_left, abs_sub_comm (ε i)] using hf.close i hi

end Reads

namespace Exhausts

/-- **Means from the values on exhausting events**: if `0 ≤ f ≤ U` and `f` is close to `ε i` on
`Q i`, then the mean of `f` is close to `∑ i, ε i c i`. -/
theorem abs_EP_sub_le (h : σ.Exhausts A S Q c κ U) (ht : σ.t ≤ 1 / 1000000) (hf : ∀ ω, 0 ≤ f ω)
    (hfU : ∀ ω, f ω ≤ U ω) (hε : ∀ i ∈ S, |ε i| ≤ 1)
    (hf' : ∀ i ∈ S, σ.EP A (fun ω => σ.ev (Q i) ω * |f ω - ε i|) ≤ κ') :
    |σ.EP A f - ∑ i ∈ S, ε i * c i| ≤ S.card * (κ' + 11 * √σ.t) + κ := by
  have key : ∀ ω, |f ω - ∑ i ∈ S, ε i * σ.ev (Q i) ω| ≤ ∑ i ∈ S, σ.ev (Q i) ω * |f ω - ε i| +
      (U ω - ∑ i ∈ S, σ.ev (Q i) ω) + ∑ i ∈ S, σ.ev (Q i) ω * (1 - U ω) := fun ω => by
    by_cases hω : ∃ i ∈ S, σ.f ω ∈ Q i
    · obtain ⟨i, hi, hm⟩ := hω
      have e : ∀ j ∈ S, j ≠ i → σ.ev (Q j) ω = 0 := fun j hj hne =>
        ev_of_notMem fun hm' => Set.disjoint_left.1 (h.disjoint hj hi hne) hm' hm
      have e' : ∀ g : I → ℝ, ∑ j ∈ S, σ.ev (Q j) ω * g j = g i := fun g => by
        rw [sum_eq_single_of_mem i hi fun j hj hne => by rw [e j hj hne, zero_mul], ev_of_mem hm,
          one_mul]
      have e₁ := e' fun _ => 1
      simp only [mul_one] at e₁
      simp only [mul_comm (ε _), e', e₁]
      linarith
    · have e : ∀ i ∈ S, σ.ev (Q i) ω = 0 := fun i hi => ev_of_notMem fun hm => hω ⟨i, hi, hm⟩
      rw [sum_eq_zero fun i hi => by rw [e i hi, mul_zero], sum_eq_zero fun i hi => by
        rw [e i hi, zero_mul], sum_eq_zero e, sum_eq_zero fun i hi => by rw [e i hi, zero_mul],
        sub_zero, abs_of_nonneg (hf ω)]
      linarith [hfU ω]
  have h₁ := (Setup.abs_EP_sub_le (A := A) _ _).trans (EP_mono key)
  simp only [EP_add, EP_sub, EP_finset_sum, EP_const_mul] at h₁
  have h₂ := sum_le_card_nsmul _ _ _ hf'
  have h₃ := sum_le_card_nsmul _ _ _ h.one_sub_le
  have h₄ : ∀ i ∈ S, |ε i * (σ.EP A (σ.ev (Q i)) - c i)| ≤ 5 * √σ.t := fun i hi => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hε i hi)).trans (h.abs_sub_le i hi)
  have h₅ := (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ h.abs_sub_le)
  have h₆ := (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ h₄)
  rw [nsmul_eq_mul] at h₂ h₃
  simp only [mul_sub, sum_sub_distrib, nsmul_eq_mul] at h₅ h₆
  have h₇ := mul_le_mul_of_nonneg_left (pow_500_le_sqrt ht) (Nat.cast_nonneg (α := ℝ) S.card)
  have h₈ := mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) (Real.sqrt_nonneg σ.t)
  rw [abs_le] at h₁ h₅ h₆ ⊢
  constructor <;> linarith [h.le_sum, h₁.1, h₁.2, h₅.1, h₅.2, h₆.1, h₆.2]

/-- **The mean of a reading** under the condition that all guards are on. -/
theorem abs_EH_sub_le (h : σ.Exhausts A S Q c κ U) (ht : σ.t ≤ 1 / 1000000)
    (hf : σ.Reads A S Q κ' n f ε) (hfU : ∀ ω, f ω ≤ U ω) :
    |σ.EH f - ∑ i ∈ S, ε i * c i| ≤ S.card * (n * κ' + 11 * √σ.t) + κ + (1 + 2 * n) * √σ.t := by
  have h₁ := h.abs_EP_sub_le ht (fun ω => (hf.mem_Icc ω).1) hfU (fun i _ =>
    (abs_of_nonneg (hf.value_mem_Icc i).1).trans_le (hf.value_mem_Icc i).2) hf.close
  have h₂ := hf.isLipTest.abs_EP_sub_EH_le (ht.trans (by norm_num))
  have h₃ := mul_le_mul_of_nonneg_left (pow_500_le_sqrt ht) (by positivity : 0 ≤ 1 + 2 * (n : ℝ))
  have h₄ : 0 ≤ (1 + 2 * (n : ℝ)) * √σ.t := by positivity
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

end Exhausts

end Percolation.SiteRegister.Setup
