/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Probability.GuardFamily
import Mathlib.Tactic.LinearCombination

/-!
# Localization of an increasing function to a set of guards

Tool on Mathlib and BernoulliCube. Outline: GUIDE.md §6.5, projections with a penalty. Used by
Percolation for the site register.

Let `G` be a family of guards (`IsGuardFamily p G T`), `q` increasing with `0 ≤ q ≤ allOn G A`, and
suppose that on the exact patterns of the guards `q` does not feel one further guard: the *defect*
`E G_y · E[q; A] - (1 - E G_y) · E[q; A ∪ {y}]` is small for `y ∉ A`. Then `q` can be replaced by an
increasing function below `allOn G A` that is close to `q` on the pattern `A` and has a small
covariance with every guard outside `A`.

* One step (`localizeStep`) resets `q` at the guard `y` and multiplies by `allOn G A`. It makes the
  covariance with `G y` small (`bernCov_localizeStep_self_le`), at most doubles the other
  covariances (`bernCov_localizeStep_le`), hardly changes the integrals over the exact patterns
  without `y` (`abs_bernExp_onOff_mul_localizeStep_sub_le`), and is close to `q` on the pattern `A`
  if the defect at `y` is small (`bernExp_onOff_mul_abs_localizeStep_sub_le`).
* `localize` runs through a list of guards. The penalty of a step is `L ^ k` for the length `k` of
  the remaining list, so the penalties decrease by the factor `L`; with equal penalties the errors
  of the earlier steps would not be small against the next penalty. The results are
  `bernCov_localize_le` and `bernExp_onOff_mul_abs_localize_sub_le`.
-/

@[expose] public section

namespace PosetLaws.Tools

open BernoulliCube Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {p : ι → ℝ}
  {G : κ → (ι → Bool) → ℝ} {T : ℝ} {A A' : Finset κ} {y z : κ} {q q₁ q₂ : (ι → Bool) → ℝ}

/-! ### One step -/

section Step

variable {Λ : ℝ}

/-- One step of the localization: the reset of `q` at the guard `y`, on the event that all guards of
`A` are on. -/
noncomputable def localizeStep (p : ι → ℝ) (G : κ → (ι → Bool) → ℝ) (A : Finset κ) (Λ : ℝ) (y : κ)
    (q : (ι → Bool) → ℝ) (ω : ι → Bool) : ℝ :=
  allOn G A ω * guardReset p (G y) Λ q ω

variable (hG : IsGuardFamily p G T) (hp : FullSupport p)

include hG hp

/-- A step keeps the class of functions. -/
theorem isLocalOn_localizeStep (hq : IsLocalOn G A q) (hΛ : 1 ≤ Λ) (y : κ) :
    IsLocalOn G A (localizeStep p G A Λ y q) :=
  have hr := hG.guardReset_mem_Icc hp hΛ (hG.mem_Icc_of_isLocalOn hq) y
  have hA := hG.allOn_mem_Icc A
  ⟨(hG.monotone_allOn A).mul (hG.monotone_guardReset hp y Λ q) (fun ω => (hA ω).1)
    fun ω => (hr ω).1, fun ω => mul_nonneg (hA ω).1 (hr ω).1,
    fun ω => mul_le_of_le_one_right (hA ω).1 (hr ω).2⟩

/-- A step is monotone in the function. -/
theorem localizeStep_mono (h : ∀ ω, q₁ ω ≤ q₂ ω) (y : κ) (ω : ι → Bool) :
    localizeStep p G A Λ y q₁ ω ≤ localizeStep p G A Λ y q₂ ω :=
  mul_le_mul_of_nonneg_left (hG.guardReset_mono hp h y ω) (hG.allOn_mem_Icc A ω).1

/-- A step feels a guard outside `A` as little as the reset does. -/
private theorem bernCov_localizeStep_le_add (hq : IsLocalOn G A q) (hΛ : 1 ≤ Λ) (hz : z ∉ A) :
    bernCov p (localizeStep p G A Λ y q) (G z) ≤
      T + bernCov p (guardReset p (G y) Λ q) (G z) :=
  (bernCov_mul_le hp.isBias (hG.monotone_allOn A) (hG.monotone_guardReset hp y Λ q)
    (hG.monotone z) (hG.allOn_mem_Icc A) (hG.guardReset_mem_Icc hp hΛ
      (hG.mem_Icc_of_isLocalOn hq) y)).trans (add_le_add_left (hG.bernCov_allOn_le hp hz) _)

/-- After the step at `y` the function hardly feels `y`. -/
theorem bernCov_localizeStep_self_le (hq : IsLocalOn G A q) (hΛ : 1 ≤ Λ) (hy : y ∉ A) :
    bernCov p (localizeStep p G A Λ y q) (G y) ≤ T + 1 / (2 * Λ) :=
  (bernCov_localizeStep_le_add hG hp hq hΛ hy).trans (add_le_add_right
    (hG.bernCov_guardReset_self_le hp hΛ (hG.mem_Icc_of_isLocalOn hq) y) _)

/-- A step at `y` at most doubles the covariance with another guard. -/
theorem bernCov_localizeStep_le (hq : IsLocalOn G A q) (hΛ : 1 ≤ Λ) (hz : z ∉ A) (hzy : z ≠ y) :
    bernCov p (localizeStep p G A Λ y q) (G z) ≤ 2 * bernCov p q (G z) + 3 * T := by
  linarith [bernCov_localizeStep_le_add hG hp hq hΛ hz (y := y), hG.bernCov_guardReset_le hp
    (zero_le_one.trans hΛ) hq.monotone (hG.mem_Icc_of_isLocalOn hq) hzy]

/-- A step at `y` hardly changes the integrals over the exact patterns `A' ⊇ A` without `y`. -/
theorem abs_bernExp_onOff_mul_localizeStep_sub_le (hq : IsLocalOn G A q) (hΛ : 1 ≤ Λ)
    (hA : A ⊆ A') (hy : y ∉ A') :
    |bernExp p (fun ω => onOff G A' A'ᶜ ω * localizeStep p G A Λ y q ω) -
      bernExp p (fun ω => onOff G A' A'ᶜ ω * q ω)| ≤ 5 * Λ * T + 1 / (2 * Λ) := by
  have hC : y ∉ A'ᶜ.erase y := notMem_erase y _
  have hq' := isLocalOn_localizeStep hG hp hq hΛ y
  have h₁ := hG.abs_guardReset_mul_onOff_sub_le hp hΛ hq.monotone
    (fun ω => (hG.mem_Icc_of_isLocalOn hq ω).2) hy hC
  have h₂ := hG.abs_bernCov_mul_onOff_le hp hq'.monotone (hG.mem_Icc_of_isLocalOn hq') hy hC
  have h₃ := bernCov_localizeStep_self_le hG hp hq hΛ fun h => hy (hA h)
  have hT := le_mul_of_one_le_left (hG.nonneg hp y) hΛ
  -- on the pattern the step is the reset
  have hR : ∀ ω, localizeStep p G A Λ y q ω * onOff G A' (A'ᶜ.erase y) ω =
      guardReset p (G y) Λ q ω * onOff G A' (A'ᶜ.erase y) ω := fun ω => by
    rw [localizeStep, mul_right_comm, hG.allOn_mul_onOff hA, mul_comm]
  have e₁ : bernExp p (fun ω => onOff G A' A'ᶜ ω * localizeStep p G A Λ y q ω) =
      (1 - bernExp p (G y)) * bernExp p (fun ω => guardReset p (G y) Λ q ω *
        onOff G A' (A'ᶜ.erase y) ω) -
      bernCov p (fun ω => localizeStep p G A Λ y q ω * onOff G A' (A'ᶜ.erase y) ω) (G y) := by
    rw [bernCov_comm]
    simp only [← hR, bernCov, ← bernExp_const_mul, ← bernExp_sub]
    exact bernExp_congr p fun ω => by rw [onOff_compl_eq hy]; ring
  have e₂ : bernExp p (fun ω => onOff G A' A'ᶜ ω * q ω) =
      bernExp p (fun ω => q ω * (1 - G y ω) * onOff G A' (A'ᶜ.erase y) ω) :=
    bernExp_congr p fun ω => by rw [onOff_compl_eq hy]; ring
  rw [e₁, e₂, abs_le]
  rw [abs_le] at h₁ h₂
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- If the defect of `q` at `y` is small, then the function that is `q` where the other guards
outside `A` are off, and `1` elsewhere, hardly feels `y`. -/
private theorem bernCov_one_sub_mul_prod_le (hq : IsLocalOn G A q) (hy : y ∉ A) {ν : ℝ}
    (h : |bernExp p (G y) * bernExp p (fun ω => onOff G A Aᶜ ω * q ω) -
      (1 - bernExp p (G y)) *
        bernExp p (fun ω => onOff G (insert y A) (insert y A)ᶜ ω * q ω)| ≤ ν) :
    bernCov p (fun ω => 1 - (1 - q ω) * ∏ x ∈ Aᶜ.erase y, (1 - G x ω)) (G y) ≤ T + ν := by
  have hqA : ∀ ω, onOff G A (Aᶜ.erase y) ω * q ω = q ω * ∏ x ∈ Aᶜ.erase y, (1 - G x ω) :=
    fun ω => by rw [onOff, mul_right_comm, mul_comm (allOn G A ω), hG.mul_allOn_of_isLocalOn hq]
  have e : bernCov p (fun ω => q ω * ∏ x ∈ Aᶜ.erase y, (1 - G x ω)) (G y) =
      (1 - bernExp p (G y)) *
          bernExp p (fun ω => onOff G (insert y A) (insert y A)ᶜ ω * q ω) -
        bernExp p (G y) * bernExp p (fun ω => onOff G A Aᶜ ω * q ω) := by
    rw [bernCov_comm]
    simp only [← hqA, bernCov, ← bernExp_const_mul, ← bernExp_sub]
    exact bernExp_congr p fun ω => by rw [onOff_compl_eq hy, onOff_insert_compl_eq hy]; ring
  rw [show (fun ω => 1 - (1 - q ω) * ∏ x ∈ Aᶜ.erase y, (1 - G x ω)) = fun ω =>
    (1 - ∏ x ∈ Aᶜ.erase y, (1 - G x ω)) + q ω * ∏ x ∈ Aᶜ.erase y, (1 - G x ω) from
      funext fun ω => by ring, bernCov_add_left, e]
  linarith [hG.bernCov_one_sub_prod_one_sub_le hp (notMem_erase y Aᶜ), (abs_le.1 h).1]

/-- The resets at `y` of two functions that agree on a pattern with `y` off are close on this
pattern. -/
private theorem bernExp_onOff_mul_guardReset_sub_le {f : (ι → Bool) → ℝ} {C : Finset κ}
    (hΛ : 1 ≤ Λ) (hf : Monotone f) (hf1 : ∀ ω, f ω ≤ 1) (hq : Monotone q) (hqf : ∀ ω, q ω ≤ f ω)
    (hA : y ∉ A) (hC : y ∉ C) (h : ∀ ω, f ω * onOff G A C ω = q ω * onOff G A C ω) :
    bernExp p (fun ω => onOff G A C ω * (guardReset p (G y) Λ f ω - guardReset p (G y) Λ q ω)) ≤
      8 * Λ * T := by
  have h₁ := (abs_le.1 (hG.abs_guardReset_mul_onOff_sub_le hp hΛ hf hf1 hA hC)).2
  have h₂ := (abs_le.1 (hG.abs_guardReset_mul_onOff_sub_le hp hΛ hq
    (fun ω => (hqf ω).trans (hf1 ω)) hA hC)).1
  have h₀ : 0 ≤ bernExp p fun ω =>
      onOff G A C ω * (guardReset p (G y) Λ f ω - guardReset p (G y) Λ q ω) :=
    bernExp_nonneg hp.isBias fun ω => mul_nonneg (hG.onOff_mem_Icc A C ω).1
      (sub_nonneg.2 (hG.guardReset_mono hp hqf y ω))
  simp only [mul_right_comm _ (1 - G y _), h] at h₁
  simp only [mul_right_comm _ (1 - G y _)] at h₂
  simp only [mul_comm (onOff G A C _), sub_mul, bernExp_sub] at h₀ ⊢
  linarith [mul_nonneg (sub_nonneg.2 (hG.mean_le y)) h₀]

/-- **If the defect of `q` at `y` is small, a step at `y` hardly changes `q` on the pattern
`A`.** -/
theorem bernExp_onOff_mul_abs_localizeStep_sub_le (hq : IsLocalOn G A q) (hΛ : 1 ≤ Λ)
    (hy : y ∉ A) {ν s : ℝ} (hs : 0 ≤ s) (hν : 6 * Λ * (T + ν) ≤ s ^ 2)
    (h : |bernExp p (G y) * bernExp p (fun ω => onOff G A Aᶜ ω * q ω) -
      (1 - bernExp p (G y)) *
        bernExp p (fun ω => onOff G (insert y A) (insert y A)ᶜ ω * q ω)| ≤ ν) :
    bernExp p (fun ω => onOff G A Aᶜ ω * |localizeStep p G A Λ y q ω - q ω|) ≤
      8 * Λ * T + s := by
  have hcov := bernCov_one_sub_mul_prod_le hG hp hq hy h
  -- `f` is `q` where the other guards outside `A` are off, and `1` elsewhere
  obtain ⟨f, hf⟩ : ∃ f, f = fun ω => 1 - (1 - q ω) * ∏ x ∈ Aᶜ.erase y, (1 - G x ω) := ⟨_, rfl⟩
  rw [← hf] at hcov
  have hB := hG.prod_one_sub_mem_Icc (Aᶜ.erase y)
  have hq1 := fun ω => sub_nonneg.2 (hG.mem_Icc_of_isLocalOn hq ω).2
  have hqf : ∀ ω, q ω ≤ f ω := fun ω => by
    rw [hf]
    linarith [mul_le_of_le_one_right (hq1 ω) (hB ω).2]
  have hf1 : ∀ ω, f ω ≤ 1 := fun ω => by
    rw [hf]
    exact sub_le_self _ (mul_nonneg (hq1 ω) (hB ω).1)
  have hfm : Monotone f := hf ▸ fun a b hab => sub_le_sub_left (mul_le_mul
    (sub_le_sub_left (hq.monotone hab) 1) (hG.antitone_prod_one_sub _ hab) (hB b).1 (hq1 a)) 1
  have hfq : ∀ ω, f ω * onOff G A (Aᶜ.erase y) ω = q ω * onOff G A (Aᶜ.erase y) ω := fun ω => by
    rw [hf]
    linear_combination (q ω - 1) * hG.prod_one_sub_mul_onOff A (Aᶜ.erase y) ω
  have hle : ∀ ω, onOff G A Aᶜ ω * |localizeStep p G A Λ y q ω - q ω| ≤
      onOff G A (Aᶜ.erase y) ω * (guardReset p (G y) Λ f ω - guardReset p (G y) Λ q ω) +
        |guardReset p (G y) Λ f ω - f ω| := fun ω => by
    have hP := hG.onOff_mem_Icc A (Aᶜ.erase y) ω
    have hR := sub_nonneg.2 (hG.guardReset_mono hp hqf y ω (Λ := Λ))
    have e : onOff G A (Aᶜ.erase y) ω * (localizeStep p G A Λ y q ω - q ω) =
        onOff G A (Aᶜ.erase y) ω * (guardReset p (G y) Λ q ω - f ω) := by
      rw [localizeStep]
      linear_combination guardReset p (G y) Λ q ω * hG.allOn_mul_onOff (subset_refl A) _ ω + hfq ω
    calc onOff G A Aᶜ ω * |localizeStep p G A Λ y q ω - q ω|
        ≤ onOff G A (Aᶜ.erase y) ω * |localizeStep p G A Λ y q ω - q ω| := by
          rw [onOff_compl_eq hy]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hP.1
            (sub_le_self _ (hG.mem_Icc y ω).1)) (abs_nonneg _)
      _ = onOff G A (Aᶜ.erase y) ω * |guardReset p (G y) Λ q ω - f ω| := by
          nth_rw 1 [← abs_of_nonneg hP.1]
          rw [← abs_mul, e, abs_mul, abs_of_nonneg hP.1]
      _ ≤ onOff G A (Aᶜ.erase y) ω * ((guardReset p (G y) Λ f ω - guardReset p (G y) Λ q ω) +
            |guardReset p (G y) Λ f ω - f ω|) := by
          refine mul_le_mul_of_nonneg_left ?_ hP.1
          rw [← abs_of_nonneg hR, abs_sub_comm (guardReset p (G y) Λ f ω)]
          exact abs_sub_le _ _ _
      _ ≤ _ := by
          rw [mul_add]
          exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) hP.2) _
  have h₁ := bernExp_mono hp.isBias hle
  rw [bernExp_add] at h₁
  exact h₁.trans (add_le_add
    (bernExp_onOff_mul_guardReset_sub_le hG hp hΛ hfm hf1 hq.monotone hqf hy (notMem_erase y _) hfq)
    (hG.bernExp_abs_guardReset_sub_le hp hΛ hfm
      (fun ω => ⟨(hq.nonneg ω).trans (hqf ω), hf1 ω⟩) hcov hs hν))

end Step

/-! ### The recursion over a list of guards -/

/-- Localization at the guards of a list; the penalty of a step is `L` to the power of the length
of the remaining list. -/
noncomputable def localize (p : ι → ℝ) (G : κ → (ι → Bool) → ℝ) (A : Finset κ) (L : ℝ) :
    List κ → ((ι → Bool) → ℝ) → (ι → Bool) → ℝ
  | [], q => q
  | y :: ys, q => localize p G A L ys (localizeStep p G A (L ^ (ys.length + 1)) y q)

section Recursion

variable {ys : List κ} {L s : ℝ} {N : ℕ}

variable (hG : IsGuardFamily p G T) (hp : FullSupport p)

include hG hp

/-- The localized function is local on `A`. -/
theorem isLocalOn_localize (hL : 1 ≤ L) (ys : List κ) (hq : IsLocalOn G A q) :
    IsLocalOn G A (localize p G A L ys q) := by
  induction ys generalizing q with
  | nil => exact hq
  | cons y ys ih => exact ih (isLocalOn_localizeStep hG hp hq (one_le_pow₀ hL) y)

/-- Localization is monotone in the function. -/
theorem localize_mono (ys : List κ) (h : ∀ ω, q₁ ω ≤ q₂ ω) (ω : ι → Bool) :
    localize p G A L ys q₁ ω ≤ localize p G A L ys q₂ ω := by
  induction ys generalizing q₁ q₂ with
  | nil => exact h ω
  | cons y ys ih => exact ih (localizeStep_mono hG hp h y)

/-- The covariance with a guard that is not in the list grows at most by a factor two in every
step. -/
theorem bernCov_localize_add_le (hL : 1 ≤ L) (hq : IsLocalOn G A q) (hyA : y ∉ A) (hy : y ∉ ys) :
    bernCov p (localize p G A L ys q) (G y) + 3 * T ≤
      2 ^ ys.length * (bernCov p q (G y) + 3 * T) := by
  induction ys generalizing q with
  | nil => simp [localize]
  | cons z ys ih =>
    obtain ⟨hyz, hy⟩ : y ≠ z ∧ y ∉ ys := by simpa using hy
    have hΛ := one_le_pow₀ hL (n := ys.length + 1)
    refine (ih (isLocalOn_localizeStep hG hp hq hΛ z) hy).trans ?_
    rw [List.length_cons, pow_succ (2 : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by linarith [bernCov_localizeStep_le hG hp hq hΛ hyA hyz]) (by positivity)

/-- **The localized function hardly feels the guards of the list.** -/
theorem bernCov_localize_le (hL : 1 ≤ L) (hT : L * T ≤ 1) (hq : IsLocalOn G A q)
    (hys : ys.Nodup) (hA : ∀ y ∈ ys, y ∉ A) (hy : y ∈ ys) :
    bernCov p (localize p G A L ys q) (G y) ≤ 2 ^ ys.length * (5 / L) := by
  induction ys generalizing q with
  | nil => simp at hy
  | cons z ys ih =>
    obtain ⟨hz, hys⟩ := List.nodup_cons.1 hys
    have hL0 : 0 < L := zero_lt_one.trans_le hL
    have hΛ := one_le_pow₀ hL (n := ys.length + 1)
    have hq₁ := isLocalOn_localizeStep hG hp hq hΛ z
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two
      (Nat.le_succ ys.length)) (by positivity : 0 ≤ 5 / L))
    rw [localize]
    rcases List.mem_cons.1 hy with rfl | hy
    · have hyA := hA y List.mem_cons_self
      have h₁ := bernCov_localizeStep_self_le hG hp hq hΛ hyA
      have h₂ : 1 / (2 * L ^ (ys.length + 1)) ≤ 1 / L := one_div_le_one_div_of_le hL0
        (by linarith [le_self_pow₀ hL (n := ys.length + 1) (Nat.succ_ne_zero _)])
      have h₃ : T ≤ 1 / L := (le_div_iff₀' hL0).2 hT
      have h₄ : bernCov p (localizeStep p G A (L ^ (ys.length + 1)) y q) (G y) + 3 * T ≤ 5 / L := by
        rw [show 5 / L = 1 / L + 4 * (1 / L) by ring]
        linarith
      linarith [bernCov_localize_add_le hG hp hL hq₁ hyA hz, hG.nonneg hp y,
        mul_le_mul_of_nonneg_left h₄ (by positivity : (0 : ℝ) ≤ 2 ^ ys.length)]
    · exact ih hq₁ hys (fun y hy => hA y (List.mem_cons_of_mem _ hy)) hy

omit hG hp in
/-- The defect grows by at most `e` if both integrals change by at most `e`. -/
private theorem abs_defect_le {g a a' b b' e ε : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (ha : |a' - a| ≤ e) (hb : |b' - b| ≤ e) (h : |g * a - (1 - g) * b| ≤ ε) :
    |g * a' - (1 - g) * b'| ≤ ε + e := by
  have h₁ := sub_nonneg.2 hg.2
  rw [abs_le] at ha hb h ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left ha.1 hg.1,
    mul_le_mul_of_nonneg_left ha.2 hg.1, mul_le_mul_of_nonneg_left hb.1 h₁,
    mul_le_mul_of_nonneg_left hb.2 h₁]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] hG hp in
/-- The constants of one step with the penalty `P`, when the next penalty is `P / L`: the two errors
of the step on the pattern, and the growth of the defect. -/
private theorem step_constants {P : ℝ} (hT0 : 0 ≤ T) (hs : 0 ≤ s) (hL : 4 ≤ L)
    (hLs : L * s ^ 2 = 1) (hP : 1 ≤ P) (hT : 10 * (L * P ^ 2 * T) ≤ 1) :
    6 * P * (T + 2 / (P * L)) ≤ (4 * s) ^ 2 ∧ 8 * P * T ≤ s ∧
      2 / (P * L) + (5 * P * T + 1 / (2 * P)) ≤ 2 / P := by
  have hP0 : 0 < P := by linarith
  have hL0 : 0 < L := by linarith
  have hPT := mul_nonneg hP0.le hT0
  have hLinv : 1 / L = s ^ 2 := (eq_one_div_of_mul_eq_one_right hLs).symm
  have hs2 : s ^ 2 ≤ 1 / 4 := hLinv ▸ one_div_le_one_div_of_le four_pos hL
  have h₁ : 10 * (P * (P * T)) ≤ s ^ 2 := by
    rw [← hLinv, le_div_iff₀ hL0]
    linarith
  have h₂ := le_mul_of_one_le_left hPT hP
  refine ⟨?_, ?_, ?_⟩
  · have e : 6 * P * (T + 2 / (P * L)) = 6 * (P * T) + 12 * (1 / L) := by
      field_simp
      ring
    rw [e, hLinv]
    linarith
  · linarith [pow_le_of_le_one hs (by_contra fun h => by nlinarith [not_le.1 h]) two_ne_zero]
  · have e : 2 / (P * L) + (5 * P * T + 1 / (2 * P)) =
        (2 * (1 / L) + 5 * (P * (P * T)) + 1 / 2) / P := by
      field_simp
      ring
    rw [e, hLinv]
    exact div_le_div_of_nonneg_right (by linarith) hP0.le

/-- **The localized function is close to `q` on the pattern `A`**, if the defects of `q` at the
guards of the list are small against the penalties. -/
theorem bernExp_onOff_mul_abs_localize_sub_le (hs : 0 ≤ s) (hL : 4 ≤ L) (hLs : L * s ^ 2 = 1)
    (hT : 10 * (L ^ (2 * N + 1) * T) ≤ 1) (hq : IsLocalOn G A q) (hys : ys.Nodup)
    (hA : ∀ y ∈ ys, y ∉ A) (hN : ys.length ≤ N)
    (h : ∀ y ∈ ys, |bernExp p (G y) * bernExp p (fun ω => onOff G A Aᶜ ω * q ω) -
      (1 - bernExp p (G y)) * bernExp p (fun ω =>
        onOff G (insert y A) (insert y A)ᶜ ω * q ω)| ≤ 2 / L ^ (ys.length + 1)) :
    bernExp p (fun ω => onOff G A Aᶜ ω * |localize p G A L ys q ω - q ω|) ≤
      ys.length * (5 * s) := by
  induction ys generalizing q with
  | nil => simp [localize, bernExp_const]
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.nodup_cons.1 hys
    have hyA := hA y List.mem_cons_self
    have hL1 : 1 ≤ L := by linarith
    have hT0 := hG.nonneg hp y
    have hΛ := one_le_pow₀ hL1 (n := ys.length + 1)
    have hq₁ := isLocalOn_localizeStep hG hp hq hΛ y
    rw [List.length_cons] at hN h
    obtain ⟨c₁, c₂, c₃⟩ := step_constants (P := L ^ (ys.length + 1)) hT0 hs hL hLs hΛ <| by
      refine le_trans ?_ hT
      rw [← pow_mul, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hL1 (by lia)) hT0) (by norm_num)
    rw [← pow_succ] at c₁ c₃
    have hstep := bernExp_onOff_mul_abs_localizeStep_sub_le hG hp hq hΛ hyA (by positivity) c₁
      (h y List.mem_cons_self)
    have hrest := ih hq₁ hys (fun z hz => hA z (List.mem_cons_of_mem _ hz)) (by lia) fun z hz => ?_
    · refine (bernExp_mono hp.isBias fun ω => mul_le_mul_of_nonneg_left (abs_sub_le _
        (localizeStep p G A (L ^ (ys.length + 1)) y q ω) _) (hG.onOff_mem_Icc A _ ω).1).trans ?_
      simp only [mul_add, bernExp_add, localize, List.length_cons, Nat.cast_succ, add_mul, one_mul]
      linarith
    · have hyz : y ∉ insert z A := by
        rw [mem_insert, not_or]
        exact ⟨fun hyz => hy (hyz ▸ hz), hyA⟩
      exact (abs_defect_le ⟨bernExp_nonneg hp.isBias fun ω => (hG.mem_Icc z ω).1,
        (hG.mean_lt_one z).le⟩
        (abs_bernExp_onOff_mul_localizeStep_sub_le hG hp hq hΛ (subset_refl A) hyA)
        (abs_bernExp_onOff_mul_localizeStep_sub_le hG hp hq hΛ (subset_insert z A) hyz)
        (h z (List.mem_cons_of_mem _ hz))).trans c₃

end Recursion

end PosetLaws.Tools
