/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Probability.PenaltyProjection

/-!
# Families of guards on a Bernoulli cube

Tool on Mathlib and BernoulliCube. Outline: GUIDE.md §6.5, projections with a penalty. Used by
Percolation for the site register.

A *family of guards* (`IsGuardFamily p G T`) consists of increasing functions `G y` with values `0`
and `1` and means at most `1 / 2`, such that the covariances of every guard with all others add up
to at most `T`; no independence is assumed. `allOn G A` is the indicator that the guards of `A` are
on, and `onOff G A C` the indicator that the guards of `A` are on and those of `C` are off; so
`onOff G A Aᶜ` is the exact pattern `A`. `IsLocalOn G A q` says that `q` is increasing and
`0 ≤ q ≤ allOn G A`.

The increments of `onOff G A C` are bounded by those of the sum of the guards of `A` and of `C`.
Hence a guard outside `A` and `C` hardly feels it (`IsGuardFamily.abs_bernCov_mul_onOff_le`), and
the reset of a function at such a guard `y` has nearly the same integrals over the patterns with `y`
off as the function (`IsGuardFamily.abs_guardReset_mul_onOff_sub_le`).
-/

@[expose] public section

namespace PosetLaws.Tools

open BernoulliCube Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {p : ι → ℝ}
  {G : κ → (ι → Bool) → ℝ} {T : ℝ}

/-- **A family of guards**: increasing functions with values `0` and `1` and means at most `1 / 2`;
the covariances of one of them with all the others add up to at most `T`. -/
structure IsGuardFamily (p : ι → ℝ) (G : κ → (ι → Bool) → ℝ) (T : ℝ) : Prop where
  monotone : ∀ y, Monotone (G y)
  eq_zero_or_one : ∀ y ω, G y ω = 0 ∨ G y ω = 1
  mean_le : ∀ y, bernExp p (G y) ≤ 1 / 2
  sum_cov_le : ∀ y, ∑ x ∈ univ.erase y, bernCov p (G x) (G y) ≤ T

/-- All guards of `A` are on. -/
def allOn {ι κ : Type*} (G : κ → (ι → Bool) → ℝ) (A : Finset κ) (ω : ι → Bool) : ℝ :=
  ∏ y ∈ A, G y ω

/-- All guards of `A` are on and all guards of `C` are off. -/
def onOff {ι κ : Type*} (G : κ → (ι → Bool) → ℝ) (A C : Finset κ) (ω : ι → Bool) : ℝ :=
  allOn G A ω * ∏ y ∈ C, (1 - G y ω)

/-- An increasing function with values in `[0, 1]` that vanishes unless all guards of `A` are
on. -/
structure IsLocalOn {ι κ : Type*} (G : κ → (ι → Bool) → ℝ) (A : Finset κ)
    (q : (ι → Bool) → ℝ) : Prop where
  monotone : Monotone q
  nonneg : ∀ ω, 0 ≤ q ω
  le : ∀ ω, q ω ≤ allOn G A ω

/-! ### Patterns -/

section Patterns

variable {A A' C : Finset κ} {y z : κ} {f q : (ι → Bool) → ℝ} {Λ : ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- The exact pattern `A` splits off the guard `y ∉ A`, which is off. -/
theorem onOff_compl_eq (hy : y ∉ A) (ω : ι → Bool) :
    onOff G A Aᶜ ω = (1 - G y ω) * onOff G A (Aᶜ.erase y) ω := by
  rw [onOff, onOff, ← mul_prod_erase Aᶜ (fun z => 1 - G z ω) (mem_compl.2 hy)]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- The exact pattern `A ∪ {y}` splits off the guard `y`, which is on. -/
theorem onOff_insert_compl_eq (hy : y ∉ A) (ω : ι → Bool) :
    onOff G (insert y A) (insert y A)ᶜ ω = G y ω * onOff G A (Aᶜ.erase y) ω := by
  rw [onOff, onOff, allOn, allOn, prod_insert hy, compl_insert, mul_assoc]

namespace IsGuardFamily

variable (hG : IsGuardFamily p G T)

include hG

/-- A guard has values in `[0, 1]`. -/
theorem mem_Icc (y : κ) (ω : ι → Bool) : G y ω ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hG.eq_zero_or_one y ω with h | h <;> simp [h]

/-- A guard has absolute value at most one. -/
theorem abs_le_one (y : κ) (ω : ι → Bool) : |G y ω| ≤ 1 :=
  (abs_of_nonneg (hG.mem_Icc y ω).1).trans_le (hG.mem_Icc y ω).2

/-- The mean of a guard is less than one. -/
theorem mean_lt_one (y : κ) : bernExp p (G y) < 1 := (hG.mean_le y).trans_lt (by norm_num)

/-- A guard is idempotent. -/
theorem mul_self (y : κ) (ω : ι → Bool) : G y ω * G y ω = G y ω := by
  rcases hG.eq_zero_or_one y ω with h | h <;> simp [h]

/-- The indicator that all guards of `A` are on has values in `[0, 1]`. -/
theorem allOn_mem_Icc (A : Finset κ) (ω : ι → Bool) : allOn G A ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨prod_nonneg fun y _ => (hG.mem_Icc y ω).1,
    prod_le_one₀ (fun y _ => (hG.mem_Icc y ω).1) fun y _ => (hG.mem_Icc y ω).2⟩

/-- The indicator that all guards of `C` are off has values in `[0, 1]`. -/
theorem prod_one_sub_mem_Icc (C : Finset κ) (ω : ι → Bool) :
    ∏ y ∈ C, (1 - G y ω) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨prod_nonneg fun y _ => sub_nonneg.2 (hG.mem_Icc y ω).2,
    prod_le_one₀ (fun y _ => sub_nonneg.2 (hG.mem_Icc y ω).2) fun y _ =>
      sub_le_self _ (hG.mem_Icc y ω).1⟩

/-- The indicator of a pattern has values in `[0, 1]`. -/
theorem onOff_mem_Icc (A C : Finset κ) (ω : ι → Bool) : onOff G A C ω ∈ Set.Icc (0 : ℝ) 1 :=
  have h := hG.allOn_mem_Icc A ω
  have h' := hG.prod_one_sub_mem_Icc C ω
  ⟨mul_nonneg h.1 h'.1, (mul_le_of_le_one_left h'.1 h.2).trans h'.2⟩

/-- The event that all guards of `A` are on is increasing. -/
theorem monotone_allOn (A : Finset κ) : Monotone (allOn G A) := fun _ _ h =>
  prod_le_prod₀ (fun y _ => (hG.mem_Icc y _).1) fun y _ => hG.monotone y h

/-- The event that all guards of `C` are off is decreasing. -/
theorem antitone_prod_one_sub (C : Finset κ) : Antitone fun ω => ∏ y ∈ C, (1 - G y ω) :=
  fun _ _ h => prod_le_prod₀ (fun y _ => sub_nonneg.2 (hG.mem_Icc y _).2) fun y _ =>
    sub_le_sub_left (hG.monotone y h) 1

/-- The guards of a smaller set are absorbed. -/
theorem allOn_mul_allOn (h : A ⊆ A') (ω : ι → Bool) :
    allOn G A ω * allOn G A' ω = allOn G A' ω := by
  simp only [allOn]
  rw [← prod_sdiff h, mul_left_comm, ← prod_mul_distrib]
  simp only [hG.mul_self]

/-- The guards of a smaller set are absorbed by a pattern. -/
theorem allOn_mul_onOff (h : A ⊆ A') (C : Finset κ) (ω : ι → Bool) :
    allOn G A ω * onOff G A' C ω = onOff G A' C ω := by
  rw [onOff, ← mul_assoc, hG.allOn_mul_allOn h]

/-- A pattern absorbs the event that its guards of `C` are off. -/
theorem prod_one_sub_mul_onOff (A C : Finset κ) (ω : ι → Bool) :
    (∏ y ∈ C, (1 - G y ω)) * onOff G A C ω = onOff G A C ω := by
  rw [onOff, mul_left_comm, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun y _ => ?_
  rcases hG.eq_zero_or_one y ω with h | h <;> simp [h]

/-- The increments of a pattern are bounded by those of the sum of its guards. -/
theorem incrementLE_onOff (A C : Finset κ) :
    IncrementLE (onOff G A C) fun ω => ∑ y ∈ A, G y ω + ∑ y ∈ C, G y ω := by
  refine .mul (.finset_prod (fun y _ => (hG.monotone y).incrementLE) fun y _ => hG.abs_le_one y)
    (.finset_prod (fun y _ => (hG.monotone y).incrementLE.const_sub 1) fun y _ ω => ?_)
    (fun ω => (abs_of_nonneg (hG.allOn_mem_Icc A ω).1).trans_le (hG.allOn_mem_Icc A ω).2)
    fun ω => (abs_of_nonneg (hG.prod_one_sub_mem_Icc C ω).1).trans_le
      (hG.prod_one_sub_mem_Icc C ω).2
  exact abs_le.2 ⟨by linarith [(hG.mem_Icc y ω).2], by linarith [(hG.mem_Icc y ω).1]⟩

/-- A function that is local on `A` has values in `[0, 1]`. -/
theorem mem_Icc_of_isLocalOn (hq : IsLocalOn G A q) (ω : ι → Bool) : q ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hq.nonneg ω, (hq.le ω).trans (hG.allOn_mem_Icc A ω).2⟩

/-- A function that is local on `A` absorbs the guards of `A`. -/
theorem mul_allOn_of_isLocalOn (hq : IsLocalOn G A q) (ω : ι → Bool) :
    q ω * allOn G A ω = q ω := by
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 (hG.allOn_mul_allOn (subset_refl A) ω) with h | h
  · rw [le_antisymm ((hq.le ω).trans h.le) (hq.nonneg ω), zero_mul]
  · rw [h, mul_one]

/-! ### Covariances with one guard -/

variable (hp : FullSupport p)

include hp

/-- The covariances of `G y` with the guards of a set without `y` add up to at most `T`. -/
theorem sum_cov_le_of_notMem (hy : y ∉ A) : ∑ x ∈ A, bernCov p (G x) (G y) ≤ T :=
  (sum_le_sum_of_subset_of_nonneg (fun _ hx => mem_erase.2 ⟨ne_of_mem_of_not_mem hx hy, mem_univ _⟩)
    fun x _ _ => bernCov_nonneg hp.isBias (hG.monotone x) (hG.monotone y)).trans (hG.sum_cov_le y)

/-- The bound of the covariances is nonnegative. -/
theorem nonneg (y : κ) : 0 ≤ T := by
  simpa using hG.sum_cov_le_of_notMem hp (notMem_empty y)

/-- Two different guards have covariance at most `T`. -/
theorem bernCov_le (h : z ≠ y) : bernCov p (G z) (G y) ≤ T := by
  simpa using hG.sum_cov_le_of_notMem hp (y := y) (A := {z}) (by simpa using h.symm)

/-- The guard `y` hardly feels the event that all guards of `A` are on. -/
theorem bernCov_allOn_le (hy : y ∉ A) : bernCov p (allOn G A) (G y) ≤ T :=
  (bernCov_finset_prod_le hp.isBias (fun x _ => hG.monotone x) (fun x _ => hG.mem_Icc x)
    (hG.monotone y)).trans (hG.sum_cov_le_of_notMem hp hy)

/-- The guard `y` hardly feels the event that some guard of `C` is on. -/
theorem bernCov_one_sub_prod_one_sub_le (hy : y ∉ C) :
    bernCov p (fun ω => 1 - ∏ x ∈ C, (1 - G x ω)) (G y) ≤ T :=
  (bernCov_one_sub_finset_prod_le hp.isBias (fun x _ => hG.monotone x) (fun x _ => hG.mem_Icc x)
    (hG.monotone y)).trans (hG.sum_cov_le_of_notMem hp hy)

/-- The sum of the guards of a pattern hardly feels a guard that is not in the pattern. -/
theorem bernCov_sum_add_sum_le (hA : y ∉ A) (hC : y ∉ C) :
    bernCov p (fun ω => ∑ x ∈ A, G x ω + ∑ x ∈ C, G x ω) (G y) ≤ 2 * T := by
  rw [bernCov_add_left, bernCov_finset_sum_left, bernCov_finset_sum_left]
  linarith [hG.sum_cov_le_of_notMem hp hA, hG.sum_cov_le_of_notMem hp hC]

/-- An increasing function on a pattern feels a guard that is not in the pattern as little as the
function does. -/
theorem abs_bernCov_mul_onOff_le (hf : Monotone f) (hf01 : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1)
    (hA : y ∉ A) (hC : y ∉ C) :
    |bernCov p (fun ω => f ω * onOff G A C ω) (G y)| ≤ bernCov p f (G y) + 2 * T := by
  have h := (hf.incrementLE.mul (hG.incrementLE_onOff A C)
    (fun ω => (abs_of_nonneg (hf01 ω).1).trans_le (hf01 ω).2) fun ω =>
      (abs_of_nonneg (hG.onOff_mem_Icc A C ω).1).trans_le
        (hG.onOff_mem_Icc A C ω).2).abs_bernCov_le_of_monotone hp.isBias (hG.monotone y)
  rw [bernCov_add_left] at h
  exact h.trans (add_le_add_right (hG.bernCov_sum_add_sum_le hp hA hC) _)

/-! ### The reset at one guard -/

/-- The reset at a guard is increasing. -/
theorem monotone_guardReset (y : κ) (Λ : ℝ) (f : (ι → Bool) → ℝ) :
    Monotone (guardReset p (G y) Λ f) :=
  Tools.monotone_guardReset hp (hG.mean_lt_one y) Λ f

/-- The reset is monotone in the function. -/
theorem guardReset_mono {f f' : (ι → Bool) → ℝ} (h : ∀ ω, f ω ≤ f' ω) (y : κ) (ω : ι → Bool) :
    guardReset p (G y) Λ f ω ≤ guardReset p (G y) Λ f' ω :=
  Tools.guardReset_mono hp (fun ω => (hG.mem_Icc y ω).2) (hG.mean_lt_one y) h ω

/-- The reset at a guard has values in `[0, 1]`. -/
theorem guardReset_mem_Icc (hΛ : 1 ≤ Λ) (hf : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) (y : κ)
    (ω : ι → Bool) : guardReset p (G y) Λ f ω ∈ Set.Icc (0 : ℝ) 1 :=
  Tools.guardReset_mem_Icc hp (hG.monotone y) (fun ω => (hG.mem_Icc y ω).2) (hG.mean_lt_one y) hΛ
    hf ω

/-- **The reset at `y` agrees with `f` on the patterns with `y` off.** -/
theorem abs_guardReset_mul_onOff_sub_le (hΛ : 1 ≤ Λ) (hf : Monotone f) (hf1 : ∀ ω, f ω ≤ 1)
    (hA : y ∉ A) (hC : y ∉ C) :
    |(1 - bernExp p (G y)) * bernExp p (fun ω => guardReset p (G y) Λ f ω * onOff G A C ω) -
      bernExp p (fun ω => f ω * (1 - G y ω) * onOff G A C ω)| ≤ 2 * Λ * T := by
  refine (abs_guardReset_mul_sub_le hp (hG.monotone y) (fun ω => (hG.mem_Icc y ω).2)
    (hG.mean_lt_one y) hΛ hf hf1 (hG.incrementLE_onOff A C)).trans ?_
  rw [bernCov_comm, mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hG.bernCov_sum_add_sum_le hp hA hC) (zero_le_one.trans hΛ)

/-- The reset at `y` hardly feels `y`. -/
theorem bernCov_guardReset_self_le (hΛ : 1 ≤ Λ) (hf : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) (y : κ) :
    bernCov p (guardReset p (G y) Λ f) (G y) ≤ 1 / (2 * Λ) := by
  refine (Tools.bernCov_guardReset_self_le hp (hG.monotone y) (hG.mem_Icc y) (hG.mean_lt_one y) hΛ
    hf).trans (one_div_le_one_div_of_le (by linarith) ?_)
  linarith [mul_le_mul_of_nonneg_left (hG.mean_le y) (by linarith : 0 ≤ 4 * Λ)]

/-- The reset at `y` at most doubles the covariance with another guard. -/
theorem bernCov_guardReset_le (hΛ : 0 ≤ Λ) (hf : Monotone f)
    (hf01 : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) (hzy : z ≠ y) :
    bernCov p (guardReset p (G y) Λ f) (G z) ≤ 2 * (bernCov p f (G z) + T) := by
  have h := bernCov_nonneg hp.isBias hf (hG.monotone z)
  have hg := hG.mean_le y
  refine (Tools.bernCov_guardReset_le hp (hG.monotone y) (hG.mem_Icc y) (hG.mean_lt_one y) hΛ hf
    hf01 (hG.monotone z)).trans ((div_le_iff₀ (by linarith)).2 ?_)
  have h₁ := mul_le_mul_of_nonneg_left hg (add_nonneg h (hG.nonneg hp y))
  linarith [bernCov_comm p (G y) (G z), hG.bernCov_le hp hzy]

/-- A function that hardly feels the guard `y` is close to its reset at `y` in mean. -/
theorem bernExp_abs_guardReset_sub_le {c s : ℝ} (hΛ : 1 ≤ Λ) (hf : Monotone f)
    (hf01 : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) (hc : bernCov p f (G y) ≤ c) (hs : 0 ≤ s)
    (hcs : 6 * Λ * c ≤ s ^ 2) :
    bernExp p (fun ω => |guardReset p (G y) Λ f ω - f ω|) ≤ s := by
  have hg := hG.mean_le y
  have h₀ := bernCov_nonneg hp.isBias hf (hG.monotone y)
  have h₁ := bernExp_guardReset_sub_sq_le hp (hG.monotone y) (fun ω => (hG.mem_Icc y ω).2)
    (hG.mean_lt_one y) hΛ hf hf01
  have h₂ : (Λ + 2) * bernCov p f (G y) / (1 - bernExp p (G y)) ≤ s ^ 2 := by
    refine le_trans ((div_le_iff₀ (by linarith)).2 ?_) hcs
    calc (Λ + 2) * bernCov p f (G y) ≤ 3 * Λ * c :=
          mul_le_mul (by linarith) hc h₀ (by linarith)
      _ ≤ 6 * Λ * c * (1 - bernExp p (G y)) := by
          linarith [mul_le_mul_of_nonneg_left hg
            (mul_nonneg (by linarith : 0 ≤ 6 * Λ) (h₀.trans hc))]
  have h₃ := bernExp_mul_sq_le hp.isBias (fun _ => (1 : ℝ))
    fun ω => |guardReset p (G y) Λ f ω - f ω|
  simp only [one_mul, one_pow, bernExp_const, sq_abs] at h₃
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq (h₃.trans (h₁.trans h₂)) hs)

end IsGuardFamily

end Patterns

end PosetLaws.Tools
