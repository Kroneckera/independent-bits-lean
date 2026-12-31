/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.SeedMass
public import Percolation.Influence.HyperedgeClock.Ordinary.MarkFreeExp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second moment of an exhausted component scan

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype E] [DecidableEq E]

open Real (exp exp_pos exp_add exp_zero exp_le_exp)

/-! The budget at multiplier `c` is the second moment of `c Λ - 1` for the padded
scan. At a first arrival the multiplier absorbs the elapsed part of the interval and
one atom factor. The branch with no arrival retains the same number of waits. -/

private noncomputable def budget (A c : ℝ) : ℝ := c ^ 2 * A - 2 * c + 1

private theorem budget_ge_sq {A : ℝ} (hA : 1 ≤ A) (c : ℝ) : (c - 1) ^ 2 ≤ budget A c := by
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left hA (sq_nonneg c)]

private theorem budget_nonneg {A : ℝ} (hA : 1 ≤ A) (c : ℝ) : 0 ≤ budget A c :=
  (sq_nonneg _).trans (budget_ge_sq hA c)

private theorem exp_neg_mul_deriv (b R x : ℝ) :
    HasDerivAt (fun a => exp (-(b * (a * R)))) (exp (-(b * (x * R))) * (-(b * R))) x := by
  simpa only [one_mul, Pi.neg_apply] using (((hasDerivAt_id' x).mul_const R).const_mul b).neg.exp

private theorem budget_deriv (R t c A B : ℝ) (h : A * (1 - 2 * t) = (1 - t) ^ 2 * B)
    (x : ℝ) :
    HasDerivAt (fun a => -(c ^ 2 * A) * exp (-((1 - 2 * t) * (a * R))) +
      2 * c * exp (-((1 - t) * (a * R))) - exp (-(1 * (a * R))))
      (R * (exp (-(x * R)) * budget B (c * (exp (t * (x * R)) * (1 - t))))) x := by
  have hd := (((exp_neg_mul_deriv (1 - 2 * t) R x).const_mul (-(c ^ 2 * A))).add
    ((exp_neg_mul_deriv (1 - t) R x).const_mul (2 * c))).sub (exp_neg_mul_deriv 1 R x)
  convert hd using 1
  rw [show -((1 - 2 * t) * (x * R)) = -(x * R) + 2 * (t * (x * R)) by ring,
    show -((1 - t) * (x * R)) = -(x * R) + t * (x * R) by ring,
    exp_add, exp_add, two_mul (t * (x * R)), exp_add, one_mul]
  unfold budget
  linear_combination -(R * exp (-(x * R)) * c ^ 2 * exp (t * (x * R)) ^ 2) * h

private theorem budget_integral (R t c A B : ℝ) (h : A * (1 - 2 * t) = (1 - t) ^ 2 * B) :
    exp (-R) * budget A (c * exp (t * R)) +
      R * (∫ x in Set.Ioo (0 : ℝ) 1, exp (-(x * R)) *
        budget B (c * (exp (t * (x * R)) * (1 - t)))) = budget A c := by
  have hd := budget_deriv R t c A B h
  rw [← integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((by unfold budget; fun_prop : Continuous (fun x => R * (exp (-(x * R)) *
        budget B (c * (exp (t * (x * R)) * (1 - t)))))).intervalIntegrable _ _)]
  simp only [one_mul, zero_mul, mul_zero, neg_zero, exp_zero]
  rw [show -((1 - 2 * t) * R) = -R + 2 * (t * R) by ring,
    show -((1 - t) * R) = -R + t * R by ring, exp_add, exp_add, two_mul (t * R), exp_add]
  unfold budget
  ring

variable (G : Network V E) (e : E) (eqv : Setoid V) (r : E → ℝ) (t : ℝ) (K : ℕ) (c : ℝ)

private noncomputable def scanError {m : ℕ} (π : Fin m → E) : ℝ :=
  if seedMass G eqv e π < K then (c * seedLikelihood G eqv e r t π - 1) ^ 2 else 0

private theorem scanError_nonneg {m : ℕ} (π : Fin m → E) : 0 ≤ scanError G e eqv r t K c π := by
  unfold scanError
  split_ifs <;> first | exact sq_nonneg _ | exact le_rfl

private theorem scanError_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (π : Fin m → E) :
    scanError G e eqv r t K c (π ∘ σ) = scanError G e eqv r t K c π := by
  simp only [scanError, seedMass_perm, seedLikelihood, occupied_perm]

variable {r t}

private theorem scanError_bound (hr : ∀ f, 0 ≤ r f) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {m : ℕ} (π : Fin m → E) :
    scanError G e eqv r t K c π ≤ (|c| * exp (t * ∑ f, r f) + 1) ^ 2 := by
  have h0 := pow_nonneg (sub_nonneg.mpr ht.2) (seedMass G eqv e π)
  have h1 := pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self 1 ht.1) (n := seedMass G eqv e π)
  have hL : |seedLikelihood G eqv e r t π| ≤ exp (t * ∑ f, r f) := by
    rw [seedLikelihood, abs_of_nonneg (mul_nonneg (exp_pos _).le h0)]
    exact (mul_le_of_le_one_right (exp_pos _).le h1).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg hr) ht.1))
  unfold scanError
  split_ifs
  · refine sq_le_sq.mpr ((abs_sub _ _).trans ?_)
    rw [abs_one, abs_mul, abs_of_nonneg (by positivity : 0 ≤ |c| * exp (t * ∑ f, r f) + 1)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hL (abs_nonneg _)) _
  · exact sq_nonneg _

private theorem scanError_cons {f : E} (hf : f ∈ edgeCompInc G eqv (fun _ => false) e)
    (x : ℝ) {m : ℕ} (π : Fin m → E) :
    scanError G e eqv r t (K + 1) c (Fin.cons f π) =
      scanError G e (eqvAdd G eqv f) (Function.update r f ((1 - x) * r f)) t K
        (c * (exp (t * (x * r f)) * (1 - t))) π := by
  simp only [scanError, seedMass_cons G eqv e hf, Nat.succ_lt_succ_iff,
    seedLikelihood_cons G eqv e hf π r t x, ← mul_assoc]

private theorem scanError_zero {f : E} (hf : f ∈ edgeCompInc G eqv (fun _ => false) e)
    {m : ℕ} (π : Fin m → E) :
    scanError G e eqv r t K c π =
      scanError G e eqv (Function.update r f 0) t K (c * exp (t * r f)) π := by
  have h := edgeCompInc_mono G eqv (fun _ => Bool.false_le _) e hf (η := occupied π)
  rw [scanError, scanError, seedLikelihood, seedLikelihood, sum_update_of_mem h,
    sdiff_singleton_eq_erase, zero_add, ← add_sum_erase _ r h, mul_add, exp_add]
  simp only [mul_assoc]

private noncomputable def errorMean (eqv : Setoid V) (r : E → ℝ) (t : ℝ) (K : ℕ) (c : ℝ) : ℝ :=
  markedPoissonExp r (fun _ π _ _ => scanError G e eqv r t K c π)

private theorem errorMean_split (hr : ∀ f, 0 ≤ r f) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {f : E} (hf : f ∈ edgeCompInc G eqv (fun _ => false) e) :
    errorMean G e eqv r t (K + 1) c =
      exp (-r f) * errorMean G e eqv (Function.update r f 0) t (K + 1) (c * exp (t * r f)) +
      r f * ∫ x in Set.Ioo (0 : ℝ) 1, exp (-(x * r f)) *
        errorMean G e (eqvAdd G eqv f) (Function.update r f ((1 - x) * r f)) t K
          (c * (exp (t * (x * r f)) * (1 - t))) := by
  unfold errorMean
  rw [markedPoissonExp_split_first_edge r hr f (fun _ π => scanError G e eqv r t (K + 1) c π)
    (fun _ π => ⟨scanError_nonneg _ _ _ _ _ _ _ π, scanError_bound G e eqv _ _ hr ht π⟩)
    (fun _ σ π => scanError_perm _ _ _ _ _ _ _ σ π)]
  congr 1
  · exact congrArg (exp (-r f) * ·) (congrArg (markedPoissonExp _) (by
      funext m π _ _; exact scanError_zero G e eqv _ c hf π))
  · congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact congrArg (exp (-(x * r f)) * ·) (congrArg (markedPoissonExp _) (by
      funext m π _ _; exact scanError_cons G e eqv K c hf x π))

omit [Fintype E] in
private theorem update_nonneg (hr : ∀ f, 0 ≤ r f) (f : E) {x : ℝ} (hx : 0 ≤ x) (g : E) :
    0 ≤ Function.update r f x g := by
  by_cases h : g = f
  · rwa [h, Function.update_self]
  · rw [Function.update_of_ne h]; exact hr g

private theorem fewer_positive {f : E} (hf : 0 < r f) :
    #{g | 0 < Function.update r f 0 g} < #{g | 0 < r g} := by
  refine card_lt_card ⟨?_, ?_⟩
  · intro g hg
    by_cases h : g = f
    · simp [h] at hg
    · simpa only [mem_filter, Function.update_of_ne h] using hg
  · intro h
    simpa using h (mem_filter.mpr ⟨mem_univ f, hf⟩)

private theorem errorMean_step (hr : ∀ f, 0 ≤ r f) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A B : ℝ} (h : A * (1 - 2 * t) = (1 - t) ^ 2 * B)
    {f : E} (hf : f ∈ edgeCompInc G eqv (fun _ => false) e)
    (hz : ∀ d, errorMean G e eqv (Function.update r f 0) t (K + 1) d ≤ budget A d)
    (hi : ∀ (q : E → ℝ), (∀ g, 0 ≤ q g) → ∀ d,
      errorMean G e (eqvAdd G eqv f) q t K d ≤ budget B d) :
    errorMean G e eqv r t (K + 1) c ≤ budget A c := by
  rw [errorMean_split G e eqv K c hr ht hf]
  refine le_trans ?_ (budget_integral (r f) t c A B h).le
  refine add_le_add (mul_le_mul_of_nonneg_left (hz _) (exp_pos _).le)
    (mul_le_mul_of_nonneg_left ?_ (hr f))
  have hm (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :=
    update_nonneg hr f (mul_nonneg (sub_nonneg.mpr hx.2.le) (hr f))
  refine integral_mono_of_nonneg ?_ ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (exp_pos _).le (markedPoissonExp_nonneg (hm x hx)
      (fun _ π _ _ => scanError_nonneg _ _ _ _ _ _ _ π))
  · exact (show Continuous (fun x => exp (-(x * r f)) *
      budget B (c * (exp (t * (x * r f)) * (1 - t)))) by
        unfold budget; fun_prop).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_le_mul_of_nonneg_left (hi _ (hm x hx) _) (exp_pos _).le

private theorem errorMean_le (ht0 : 0 ≤ t) (ht : 2 * t < 1) {A : ℝ}
    (hA : 1 ≤ A) (ha : A * (1 - 2 * t) = (1 - t) ^ 2) (K : ℕ) :
    ∀ (eqv : Setoid V) (r : E → ℝ), (∀ f, 0 ≤ r f) → ∀ c,
      errorMean G e eqv r t K c ≤ budget (A ^ K) c := by
  induction K with
  | zero =>
    intro eqv r hr c
    simp only [errorMean, scanError, Nat.not_lt_zero, ite_false, markedPoissonExp_const]
    exact budget_nonneg (one_le_pow₀ hA) _
  | succ K ih =>
    intro eqv r hr c
    induction hn : #{g | 0 < r g} using Nat.strong_induction_on generalizing r c with
    | ind n ihs =>
      by_cases h : ∃ f ∈ edgeCompInc G eqv (fun _ => false) e, 0 < r f
      · obtain ⟨f, hf, hp⟩ := h
        refine errorMean_step G e eqv K c hr ⟨ht0, by linarith only [ht]⟩
          (B := A ^ K) ?_ hf ?_ (ih _)
        · rw [pow_succ, mul_assoc, ha, mul_comm]
        · intro d
          exact ihs _ ((fewer_positive hp).trans_eq hn) _ (update_nonneg hr f le_rfl) d rfl
      · have hb := one_le_pow₀ (n := K + 1) hA
        have heq := markedPoissonExp_markFree_congr r hr
          (F := fun _ π => scanError G e eqv r t (K + 1) c π)
          (G := fun _ π => if seedMass G eqv e π < K + 1 then (c - 1) ^ 2 else 0)
          (fun _ π hπ => by rw [scanError, seedLikelihood_of_exhausted G eqv e hr h π hπ, mul_one])
        refine heq.le.trans (le_trans ?_ (markedPoissonExp_const r (budget (A ^ (K + 1)) c)).le)
        refine markedPoissonExp_markFree_mono r hr ?_ ?_ (C := budget (A ^ (K + 1)) c)
          (fun _ _ => ⟨budget_nonneg hb _, le_rfl⟩)
        · intro m π; split_ifs <;> positivity
        · intro m π; split_ifs
          · exact budget_ge_sq hb c
          · exact budget_nonneg hb c

/-- On profiles completed before the `K`th arrival the squared likelihood fluctuation
is bounded in expectation by the variance for `K` independent exponential waits. -/
theorem seedLikelihood_variance_le (hr : ∀ f, 0 ≤ r f) (ht0 : 0 ≤ t) (ht : 2 * t < 1) :
    markedPoissonExp r (fun _ π _ _ => if seedMass G eqv e π < K then
      (seedLikelihood G eqv e r t π - 1) ^ 2 else 0) ≤ (1 + t ^ 2 / (1 - 2 * t)) ^ K - 1 := by
  have hd := sub_pos.mpr ht
  have ha : (1 + t ^ 2 / (1 - 2 * t)) * (1 - 2 * t) = (1 - t) ^ 2 := by
    rw [add_mul, div_mul_cancel₀ _ hd.ne']; ring
  have h := errorMean_le G e ht0 ht (le_add_of_nonneg_right
    (div_nonneg (sq_nonneg _) hd.le)) ha K eqv r hr 1
  simp only [errorMean, scanError, one_mul, budget, one_pow, mul_one] at h
  exact h.trans (by linarith only)

/-! Transfer the completed-scan estimate to a sum over the atoms of the original process. -/

variable {m : ℕ}

/-- Positive likelihood excess on a nonempty edge whose component has at most `K` atoms. -/
noncomputable def cappedLoss (r : E → ℝ) (t : ℝ) (K : ℕ) (π : Fin m → E) (j : Fin m) : ℝ :=
  if (G.members (π j)).Nonempty ∧ edgeCompMass G eqv π j ≤ K then
    max (edgeCompLikelihood G eqv r π j t - 1) 0 else 0

/-- A completed nonempty scan pays precisely its positive likelihood excess. -/
theorem cappedLoss_of_le (π : Fin m → E) (j : Fin m) (he : (G.members (π j)).Nonempty)
    (hm : edgeCompMass G eqv π j ≤ K) :
    cappedLoss G eqv r t K π j = max (edgeCompLikelihood G eqv r π j t - 1) 0 :=
  ite_eq_left ⟨he, hm⟩

/-- Range of the capped component loss, uniformly in the placement and cutoff. -/
theorem cappedLoss_bounds (hr : ∀ f, 0 ≤ r f) (ht0 : 0 ≤ t) (ht : t ≤ 1)
    (π : Fin m → E) (j : Fin m) :
    0 ≤ cappedLoss G eqv r t K π j ∧ cappedLoss G eqv r t K π j ≤ exp (t * ∑ f, r f) := by
  unfold cappedLoss
  split_ifs
  · exact ⟨le_max_right _ _, max_le ((sub_le_self _ zero_le_one).trans
      (edgeCompLikelihood_le_exp G eqv hr π j ht0 ht)) (exp_pos _).le⟩
  · exact ⟨le_rfl, (exp_pos _).le⟩

/-- Summability of the terms for a capped loss summed over all atoms. -/
theorem summable_poissonTerm_cappedLoss (hr : ∀ f, 0 ≤ r f) (ht0 : 0 ≤ t) (ht : t ≤ 1) :
    Summable fun m => poissonTerm r
      (fun n π _ _ => ∑ j : Fin n, cappedLoss G eqv r t K π j) m := by
  exact summable_poissonTerm_atomSum hr (exp_pos _).le
    (fun _ π j => cappedLoss_bounds G eqv K hr ht0 ht π j)

private theorem cappedLoss_perm (π : Fin m → E) (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    cappedLoss G eqv r t K (π ∘ σ) (σ.symm j) = cappedLoss G eqv r t K π j := by
  have hm : edgeCompMass G eqv (π ∘ σ) (σ.symm j) = edgeCompMass G eqv π j := by
    rw [edgeCompMass_eq_card, edgeCompMass_eq_card]
    change seedMass G eqv ((π ∘ σ) (σ.symm j)) (π ∘ σ) = seedMass G eqv (π j) π
    rw [seedMass_perm, Function.comp_apply, Equiv.apply_symm_apply]
  simp only [cappedLoss, edgeCompLikelihood, edgeCompRate, hm, occupied_perm,
    Function.comp_apply, Equiv.apply_symm_apply]

private theorem young_posPart {x δ : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hd : 0 ≤ δ) :
    2 * δ * max (x * (1 - t) - 1) 0 ≤ (x - 1) ^ 2 + δ ^ 2 := by
  rcases le_total (x * (1 - t) - 1) 0 with h | h
  · rw [max_eq_right h, mul_zero]; positivity
  rw [max_eq_left h]
  have hle : x * (1 - t) - 1 ≤ x - 1 := by
    gcongr; exact mul_le_of_le_one_right hx (sub_le_self _ ht)
  exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * δ)).trans
    (by linarith only [sq_nonneg (x - 1 - δ)])

private theorem cappedLoss_cons_le (ht : t ≤ 1) (ht0 : 0 ≤ t) {δ : ℝ} (hd : 0 ≤ δ)
    (π : Fin m → E) :
    2 * δ * cappedLoss G eqv r t K (Fin.cons e π) 0 ≤
      scanError G e (eqvAdd G eqv e) r t K 1 π + δ ^ 2 := by
  rw [cappedLoss]
  split_ifs with h
  · rw [Fin.cons_zero] at h
    have hi : e ∈ edgeCompInc G eqv (fun _ => false) e := by
      obtain ⟨v, hv⟩ := h.1
      exact (mem_edgeCompInc G eqv _ _ _).mpr ⟨v, hv, v, hv, Setoid.refl' _ _⟩
    have hm := h.2
    rw [edgeCompMass_eq_card, Fin.cons_zero] at hm
    change seedMass G eqv e (Fin.cons e π) ≤ K at hm
    rw [seedMass_cons G eqv e hi] at hm
    rw [scanError, ite_eq_left (show seedMass G (eqvAdd G eqv e) e π < K from hm), one_mul,
      edgeCompLikelihood_cons G eqv e h.1]
    exact young_posPart (mul_nonneg (exp_pos _).le (pow_nonneg (sub_nonneg.mpr ht) _)) ht0 hd
  · rw [mul_zero]; exact add_nonneg (scanError_nonneg _ _ _ _ _ _ _ _) (sq_nonneg _)

private theorem cappedLoss_palm_le (hr : ∀ f, 0 ≤ r f) (ht0 : 0 ≤ t) (ht : 2 * t < 1)
    {δ : ℝ} (hd : 0 < δ) (hb : (1 + t ^ 2 / (1 - 2 * t)) ^ K - 1 ≤ δ ^ 2) :
    markedPoissonExp r (fun _ π _ _ => cappedLoss G eqv r t K (Fin.cons e π) 0) ≤ δ := by
  have ht1 : t ≤ 1 := by linarith only [ht]
  let q := eqvAdd G eqv e
  let F := fun (m : ℕ) (π : Fin m → E) => scanError G e q r t K 1 π
  let B := (|(1 : ℝ)| * exp (t * ∑ f, r f) + 1) ^ 2
  have hf (m π) : 0 ≤ F m π ∧ F m π ≤ B :=
    ⟨scanError_nonneg _ _ _ _ _ _ _ π, scanError_bound G e q K 1 hr ⟨ht0, ht1⟩ π⟩
  have hvar : markedPoissonExp r (fun m π _ _ => F m π) ≤ δ ^ 2 := by
    simpa only [F, scanError, one_mul] using (seedLikelihood_variance_le G e q K hr ht0 ht).trans hb
  have hadd := split_markedPoissonExp_add hr (G := F) (H := fun _ _ => δ ^ 2) (C := B + δ ^ 2)
    (fun m π => ⟨(hf m π).1, (hf m π).2.trans (le_add_of_nonneg_right (sq_nonneg _))⟩)
    (fun _ _ => ⟨sq_nonneg _, le_add_of_nonneg_left (sq_nonneg _)⟩)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * δ)
  rw [← markedPoissonExp_const_mul]
  refine le_trans (markedPoissonExp_markFree_mono r hr (G := fun m π => F m π + δ ^ 2)
    (C := B + δ ^ 2) (fun _ π => mul_nonneg (by positivity)
      (cappedLoss_bounds G eqv K hr ht0 ht1 (Fin.cons e π) 0).1)
    (fun _ π => cappedLoss_cons_le G e eqv K ht1 ht0 hd.le π)
    (fun m π => ⟨add_nonneg (hf m π).1 (sq_nonneg _), by gcongr; exact (hf m π).2⟩)) ?_
  rw [hadd, markedPoissonExp_const]
  linarith only [hvar]

/-- A second-moment envelope for the stopped likelihood controls the unnormalised loss
at all atoms of mass at most `K`. No positivity of the total intensity is required. -/
theorem markedPoissonExp_cappedLoss_le (hr : ∀ f, 0 ≤ r f) (ht0 : 0 ≤ t) (ht : 2 * t < 1)
    {δ : ℝ} (hd : 0 < δ) (hb : (1 + t ^ 2 / (1 - 2 * t)) ^ K - 1 ≤ δ ^ 2) :
    markedPoissonExp r (fun m π _ _ => ∑ j : Fin m, cappedLoss G eqv r t K π j) ≤
      (∑ f, r f) * δ := by
  have ht1 : t ≤ 1 := by linarith only [ht]
  rw [markedPoissonExp_palm hr (fun _ π _ _ j => cappedLoss G eqv r t K π j)
    (fun _ π _ _ j => cappedLoss_bounds G eqv K hr ht0 ht1 π j)
    (fun _ σ π _ _ j => cappedLoss_perm G eqv K π σ j) (fun _ _ _ => aestronglyMeasurable_const),
    sum_mul]
  simp only [integral_const, probReal_univ, one_smul]
  exact sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
    (cappedLoss_palm_le G f eqv K hr ht0 ht hd hb) (hr f)

/-- A rational bound for the variance of the padded likelihood. -/
theorem scan_variance_le {δ : ℝ} (ht : 2 * t < 1) (hk : (K : ℝ) * t ^ 2 < 1 - 2 * t)
    (hb : (K : ℝ) * t ^ 2 ≤ (1 - 2 * t - (K : ℝ) * t ^ 2) * δ ^ 2) :
    (1 + t ^ 2 / (1 - 2 * t)) ^ K - 1 ≤ δ ^ 2 := by
  let A := 1 + t ^ 2 / (1 - 2 * t)
  have hA : 1 ≤ A := le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.le))
  have hd : (A - 1) * (1 - 2 * t) = t ^ 2 := by
    rw [show A - 1 = t ^ 2 / (1 - 2 * t) by unfold A; ring, div_mul_cancel₀ _ (sub_pos.mpr ht).ne']
  have hs : (∑ i ∈ range K, A ^ i) ≤ K * A ^ K := by
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      (sum_le_sum (s := range K) (fun i hi => pow_le_pow_right₀ hA (mem_range.mp hi).le))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hk)
  refine le_trans ?_ hb
  have h := mul_le_mul_of_nonneg_right hs (sq_nonneg t)
  conv_lhs at h => rw [← hd, ← mul_assoc, geom_sum_mul]
  change (1 - 2 * t - (K : ℝ) * t ^ 2) * (A ^ K - 1) ≤ _
  linarith only [h]

end Percolation.Influence.HyperedgeClock
