/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.PoissonOccupancy
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform marks and Poisson placements

We integrate functionals of ordered placements with two independent uniform marks
per atom. Ignoring the marks and retaining only occupied coordinates gives the
Bernoulli product law.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- The uniform probability measure on `(0, 1)^n` inside `Fin n → ℝ`. -/
noncomputable def unitCubeMeas (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- Normalized Lebesgue measure on the open unit interval. -/
instance isProbabilityMeasure_volume_Ioo :
    IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  simp

/-- The uniform cube law has total mass one, also in dimension zero. -/
instance isProbabilityMeasure_unitCubeMeas (n : ℕ) :
    IsProbabilityMeasure (unitCubeMeas n) := by
  unfold unitCubeMeas
  infer_instance

variable {E : Type*} [Fintype E]

/-- The `n`-atom term of the marked Poisson expectation with rates `r : E → ℝ`. -/
noncomputable def poissonTerm (r : E → ℝ)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (n : ℕ) : ℝ :=
  Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
    ∑ π : Fin n → E, (∏ k, r (π k)) *
      ∫ s, (∫ u, F n π s u ∂unitCubeMeas n) ∂unitCubeMeas n

/-- The expectation of a marked-atom functional `F` under independent unit-intensity marked
Poisson processes on `[0, r e] × (0, 1)`. -/
noncomputable def markedPoissonExp (r : E → ℝ)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : ℝ :=
  ∑' n : ℕ, poissonTerm r F n

/-- Expansion into the contributions from fixed numbers of atoms. -/
theorem markedPoissonExp_def (r : E → ℝ)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :
    markedPoissonExp r F = ∑' n, poissonTerm r F n := rfl

/-- **Occupancy agreement**: when `F` depends only on `occupied π`, the marked Poisson
expectation equals the Bernoulli expectation `bernExp (rateBias r)`. -/
theorem markedPoissonExp_occupied [DecidableEq E] (r : E → ℝ) (G : (E → Bool) → ℝ) :
    markedPoissonExp r (fun _ π _ _ => G (occupied π)) = bernExp (rateBias r) G := by
  have hterm : ∀ n : ℕ, poissonTerm r (fun _ π _ _ => G (occupied π)) n =
      Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
        ∑ π : Fin n → E, (∏ k, r (π k)) * G (occupied π) := by
    intro n
    simp [poissonTerm]
  simp only [markedPoissonExp, hterm]
  exact (hasSum_poissonOccupancy r G).tsum_eq

/-- Expectation of a constant functional is that constant. -/
theorem markedPoissonExp_const (r : E → ℝ) (c : ℝ) :
    markedPoissonExp r (fun _ _ _ _ => c) = c := by
  classical
  simpa using (markedPoissonExp_occupied r (fun _ => c)).trans (bernExp_const (rateBias r) c)

/-- Nonnegativity of `markedPoissonExp` for nonnegative rates and nonnegative functionals. -/
theorem markedPoissonExp_nonneg {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hF : ∀ n π s u, 0 ≤ F n π s u) :
    0 ≤ markedPoissonExp r F := by
  refine tsum_nonneg fun n => mul_nonneg (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) ?_
  refine sum_nonneg fun π _ => mul_nonneg (prod_nonneg fun k _ => hr (π k)) ?_
  exact integral_nonneg fun s => integral_nonneg fun u => hF n π s u

/-- Scalar multiplication pulls out of `markedPoissonExp`. -/
theorem markedPoissonExp_const_mul (r : E → ℝ) (c : ℝ)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :
    markedPoissonExp r (fun n π s u => c * F n π s u) = c * markedPoissonExp r F := by
  rw [markedPoissonExp, markedPoissonExp, ← tsum_mul_left]
  congr 1; funext n
  simp only [poissonTerm, integral_const_mul]
  have hsum :
      (∑ π : Fin n → E, (∏ k, r (π k)) *
        (c * ∫ s, (∫ u, F n π s u ∂unitCubeMeas n) ∂unitCubeMeas n)) =
      c * ∑ π : Fin n → E, (∏ k, r (π k)) *
        ∫ s, (∫ u, F n π s u ∂unitCubeMeas n) ∂unitCubeMeas n := by
    rw [mul_sum]
    refine sum_congr rfl fun π _ => by ring
  rw [hsum]
  ring

/-- Mean of the total atom count `N` equals `M = ∑ e, r e`. -/
theorem markedPoissonExp_atomCount (r : E → ℝ) :
    markedPoissonExp r (fun n _ _ _ => (n : ℝ)) = ∑ e, r e := by
  have hterm : ∀ n : ℕ, poissonTerm r (fun n _ _ _ => (n : ℝ)) n =
      Real.exp (-∑ e, r e) * ((n : ℝ) * (∑ e, r e) ^ n / (n.factorial : ℝ)) := by
    intro n
    simp only [poissonTerm, integral_const, probReal_univ, one_smul, ← sum_mul,
      ← Fintype.sum_pow]
    ring
  rw [markedPoissonExp, funext hterm, tsum_mul_left]
  have hsum : HasSum (fun n : ℕ => (n : ℝ) * (∑ e, r e) ^ n / (n.factorial : ℝ))
      ((∑ e, r e) * Real.exp (∑ e, r e)) := by
    have h0 := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (∑ e, r e)).mul_left (∑ e, r e)
    rw [← Real.exp_eq_exp_ℝ] at h0
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    convert h0 using 1
    funext n
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [hsum.tsum_eq, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, mul_one]

/-- Second central moment (variance) of the total atom count `N` equals `M = ∑ e, r e`. -/
theorem markedPoissonExp_atomCount_var (r : E → ℝ) :
    markedPoissonExp r (fun n _ _ _ => ((n : ℝ) - ∑ e, r e) ^ 2) = ∑ e, r e := by
  set M := ∑ e, r e
  have hterm : ∀ n : ℕ, poissonTerm r (fun n _ _ _ => ((n : ℝ) - M) ^ 2) n =
      Real.exp (-M) * (((n : ℝ) - M) ^ 2 * M ^ n / (n.factorial : ℝ)) := by
    intro n
    simp only [poissonTerm, integral_const, probReal_univ, one_smul, ← sum_mul,
      ← Fintype.sum_pow, M]
    ring
  have h0 : HasSum (fun n : ℕ => M ^ n / (n.factorial : ℝ)) (Real.exp M) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) M
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * M ^ n / (n.factorial : ℝ)) (M * Real.exp M) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    convert h0.mul_left M using 1
    funext n
    rw [Nat.factorial_succ, pow_succ]; push_cast
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have h2 : HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * M ^ n / (n.factorial : ℝ))
      (M ^ 2 * Real.exp M) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_mul,
      zero_div, Nat.cast_one, sub_self, mul_zero, sub_zero]
    convert h0.mul_left (M ^ 2) using 1
    funext n
    rw [Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]; push_cast
    have h1' : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2' : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp
    ring
  have hcomb : HasSum (fun n : ℕ => ((n : ℝ) - M) ^ 2 * M ^ n / (n.factorial : ℝ))
      (M * Real.exp M) := by
    have hs := (h2.add (h1.mul_left (1 - 2 * M))).add (h0.mul_left (M ^ 2))
    convert hs using 1
    · funext n; ring
    · ring
  rw [markedPoissonExp, funext hterm, tsum_mul_left, hcomb.tsum_eq, ← mul_assoc,
    mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-! ### Intensity derivative `I` and the covariance bound `I ≤ √M / 2` -/

/-- The intensity derivative of `bernExp (rateBias (p • r)) G` at `p = 1`:
`rateDeriv r G = ∑ e, r e * E[G(ω with e open) - G(ω)]`. -/
noncomputable def rateDeriv [DecidableEq E] (r : E → ℝ) (G : (E → Bool) → ℝ) : ℝ :=
  ∑ e, r e * bernExp (rateBias r) (fun ω => G (Function.update ω e true) - G ω)

/-- `rateDeriv r G` is the derivative of `p ↦ bernExp (rateBias (p • r)) G` at `p = 1`. -/
theorem hasDerivAt_bernExp_smul_rateBias [DecidableEq E] (r : E → ℝ) (G : (E → Bool) → ℝ) :
    HasDerivAt (fun p : ℝ => bernExp (rateBias (fun e => p * r e)) G) (rateDeriv r G) 1 := by
  have hr : ∀ e : E, HasDerivAt (fun p : ℝ => p * r e) (r e) 1 := fun e => by
    simpa only [one_mul] using (hasDerivAt_id' (1 : ℝ)).mul_const (r e)
  have h := hasDerivAt_bernExp_rateBias hr G
  simp only [one_mul, bernExp_finset_sum, bernExp_const_mul] at h
  exact h

omit [Fintype E] in
/-- Adding the atom `e` in front of a placement `π` adds `e` to the occupied cells. -/
private theorem occupied_cons [DecidableEq E] {n : ℕ} (e : E) (π : Fin n → E) :
    occupied (Fin.cons e π : Fin (n + 1) → E) = Function.update (occupied π) e true := by
  funext a
  by_cases h : a = e
  · subst h
    simp [occupied, Fin.exists_fin_succ]
  · rw [Function.update_of_ne h]
    simp [occupied, Fin.exists_fin_succ, Ne.symm h]

omit [Fintype E] in
/-- The weight of a placement of `n + 1` atoms whose first atom has edge `e`. -/
theorem prod_cons_rate (r : E → ℝ) {n : ℕ} (e : E) (π : Fin n → E) :
    ∏ k : Fin (n + 1), r ((Fin.cons e π : Fin (n + 1) → E) k) = r e * ∏ k, r (π k) := by
  rw [Fin.prod_univ_succ]
  simp

/-- Sums over placements of `n + 1` atoms split by the first atom. -/
theorem sum_pi_succ {M : Type*} [AddCommMonoid M] (n : ℕ)
    (g : (Fin (n + 1) → E) → M) :
    ∑ π : Fin (n + 1) → E, g π = ∑ e : E, ∑ π : Fin n → E, g (Fin.cons e π) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => E).sum_comp g, Fintype.sum_prod_type]
  rfl

/-- The one-atom shift of the occupancy series: the mean of `N · H(occupied)` is
`∑ e, r e · E[H(occupied with e added)]`. -/
private theorem hasSum_mecke_shift [DecidableEq E] (r : E → ℝ) (H : (E → Bool) → ℝ) :
    HasSum (fun n : ℕ => Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
        ∑ π : Fin n → E, (∏ k, r (π k)) * ((n : ℝ) * H (occupied π)))
      (∑ e, r e * bernExp (rateBias r) (fun ω => H (Function.update ω e true))) := by
  have hterm : ∀ n : ℕ, Real.exp (-∑ e, r e) / ((n + 1).factorial : ℝ) *
      ∑ π : Fin (n + 1) → E, (∏ k, r (π k)) * (((n + 1 : ℕ) : ℝ) * H (occupied π)) =
      ∑ e, r e * (Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
        ∑ π : Fin n → E, (∏ k, r (π k)) * H (Function.update (occupied π) e true)) := by
    intro n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [sum_pi_succ]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun π _ => ?_
    rw [prod_cons_rate, occupied_cons, Nat.factorial_succ]
    push_cast
    field_simp
  have hsum : HasSum (fun n : ℕ => ∑ e, r e * (Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
        ∑ π : Fin n → E, (∏ k, r (π k)) * H (Function.update (occupied π) e true)))
      (∑ e, r e * bernExp (rateBias r) (fun ω => H (Function.update ω e true))) :=
    hasSum_sum fun e _ =>
      (hasSum_poissonOccupancy r (fun ω => H (Function.update ω e true))).mul_left (r e)
  have hsum' : HasSum (fun n : ℕ => Real.exp (-∑ e, r e) / ((n + 1).factorial : ℝ) *
      ∑ π : Fin (n + 1) → E, (∏ k, r (π k)) * (((n + 1 : ℕ) : ℝ) * H (occupied π)))
      (∑ e, r e * bernExp (rateBias r) (fun ω => H (Function.update ω e true))) := by
    convert hsum using 1
    funext n
    exact hterm n
  refine (hasSum_nat_add_iff' 1).mp ?_
  convert hsum' using 1
  simp

/-- **Total-atom-count covariance bound (eq. (1))**: for any function `G : (E → Bool) → ℝ` with
`0 ≤ G ω ≤ 1` and nonnegative rates `r`, `rateDeriv r G ≤ √(∑ e, r e) / 2`. -/
theorem rateDeriv_le_half_sqrt_totalRate [DecidableEq E] {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {G : (E → Bool) → ℝ} (hG0 : ∀ ω, 0 ≤ G ω) (hG1 : ∀ ω, G ω ≤ 1) :
    rateDeriv r G ≤ Real.sqrt (∑ e, r e) / 2 := by
  have hM0 : 0 ≤ ∑ e, r e := Finset.sum_nonneg fun e _ => hr e
  rcases hM0.eq_or_lt with hM | hMpos
  · have hr0 : ∀ e, r e = 0 := fun e =>
      (Finset.sum_eq_zero_iff_of_nonneg fun e _ => hr e).1 hM.symm e (Finset.mem_univ e)
    simp [rateDeriv, hr0]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = bernExp (rateBias r) G := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (∑ e, r e) := ⟨_, rfl⟩
  have hspos : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.2 hMpos
  have hs2 : s ^ 2 = ∑ e, r e := by rw [hsdef]; exact Real.sq_sqrt hM0
  have hbias : IsBias (rateBias r) := isBias_rateBias (fun e => hr e)
  have hrd : rateDeriv r G =
      (∑ e, r e * bernExp (rateBias r) (fun ω => G (Function.update ω e true))) -
        (∑ e, r e) * μ := by
    rw [hμ, rateDeriv]
    simp only [bernExp_sub, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have h1 := hasSum_mecke_shift r G
  have h2 := hasSum_mecke_shift r (fun _ => 1)
  have h3 := hasSum_poissonOccupancy r G
  have h4 := hasSum_poissonOccupancy r (fun _ => 1)
  simp only [bernExp_const, mul_one] at h2 h4
  rw [← hμ] at h3
  have hT : HasSum (fun n : ℕ => Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
      ∑ π : Fin n → E, (∏ k, r (π k)) * (((n : ℝ) - ∑ e, r e) * (G (occupied π) - μ)))
      ((∑ e, r e * bernExp (rateBias r) (fun ω => G (Function.update ω e true))) -
        (∑ e, r e) * μ) := by
    have h := ((h1.sub (h2.mul_left μ)).sub (h3.mul_left (∑ e, r e))).add
      (h4.mul_left ((∑ e, r e) * μ))
    convert h using 1
    · funext n
      have key : ∀ π : Fin n → E,
          (∏ k, r (π k)) * (((n : ℝ) - ∑ e, r e) * (G (occupied π) - μ)) =
            (∏ k, r (π k)) * ((n : ℝ) * G (occupied π)) -
              μ * ((∏ k, r (π k)) * (n : ℝ)) -
              (∑ e, r e) * ((∏ k, r (π k)) * G (occupied π)) +
              (∑ e, r e) * μ * ∏ k, r (π k) :=
        fun π => by ring
      simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    · ring
  have hQ : HasSum (fun n : ℕ => Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
      ∑ π : Fin n → E, (∏ k, r (π k)) * (((n : ℝ) - ∑ e, r e) ^ 2)) (∑ e, r e) := by
    have hterm : ∀ n : ℕ, poissonTerm r (fun n _ _ _ => ((n : ℝ) - ∑ e, r e) ^ 2) n =
        Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
          ∑ π : Fin n → E, (∏ k, r (π k)) * (((n : ℝ) - ∑ e, r e) ^ 2) := by
      intro n
      simp only [poissonTerm, integral_const, probReal_univ, one_smul]
    have hval : ∑' n : ℕ, poissonTerm r (fun n _ _ _ => ((n : ℝ) - ∑ e, r e) ^ 2) n =
        ∑ e, r e := markedPoissonExp_atomCount_var r
    have hsum : Summable
        (fun n : ℕ => poissonTerm r (fun n _ _ _ => ((n : ℝ) - ∑ e, r e) ^ 2) n) := by
      by_contra hns
      rw [tsum_eq_zero_of_not_summable hns] at hval
      linarith
    have h := hsum.hasSum
    rw [hval] at h
    convert h using 1
    funext n
    exact (hterm n).symm
  have hR := hasSum_poissonOccupancy r (fun ω => (G ω - μ) ^ 2)
  have hB : bernExp (rateBias r) (fun ω => (G ω - μ) ^ 2) ≤ 1 / 4 := by
    have e1 : (fun ω => (G ω - μ) ^ 2) =
        fun ω => (G ω * G ω + -(2 * μ) * G ω) + μ ^ 2 := by
      funext ω
      ring
    have hle1 : bernExp (rateBias r) (fun ω => G ω * G ω) ≤ μ := by
      rw [hμ]
      exact bernExp_mono hbias fun ω => mul_le_of_le_one_right (hG0 ω) (hG1 ω)
    rw [e1, bernExp_add, bernExp_add, bernExp_const_mul, bernExp_const, ← hμ]
    nlinarith [sq_nonneg (μ - 1 / 2)]
  have hU : HasSum (fun n : ℕ => (1 / (4 * s)) * (Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
      ∑ π : Fin n → E, (∏ k, r (π k)) * (((n : ℝ) - ∑ e, r e) ^ 2)) +
      s * (Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
      ∑ π : Fin n → E, (∏ k, r (π k)) * (G (occupied π) - μ) ^ 2))
      ((1 / (4 * s)) * (∑ e, r e) + s * bernExp (rateBias r) (fun ω => (G ω - μ) ^ 2)) :=
    (hQ.mul_left (1 / (4 * s))).add (hR.mul_left s)
  have hle : ∀ n : ℕ, (Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
      ∑ π : Fin n → E, (∏ k, r (π k)) * (((n : ℝ) - ∑ e, r e) * (G (occupied π) - μ))) ≤
      (1 / (4 * s)) * (Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
      ∑ π : Fin n → E, (∏ k, r (π k)) * (((n : ℝ) - ∑ e, r e) ^ 2)) +
      s * (Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
      ∑ π : Fin n → E, (∏ k, r (π k)) * (G (occupied π) - μ) ^ 2) := by
    intro n
    have amgm : ∀ x y : ℝ, x * y ≤ (1 / (4 * s)) * x ^ 2 + s * y ^ 2 := by
      intro x y
      have hid : (1 / (4 * s)) * (x - 2 * s * y) ^ 2 =
          (1 / (4 * s)) * x ^ 2 + s * y ^ 2 - x * y := by
        field_simp
        ring
      have hsq : 0 ≤ (1 / (4 * s)) * (x - 2 * s * y) ^ 2 :=
        mul_nonneg (one_div_nonneg.2 (by linarith)) (sq_nonneg _)
      linarith
    have hsum : ∑ π : Fin n → E, (∏ k, r (π k)) * (((n : ℝ) - ∑ e, r e) * (G (occupied π) - μ)) ≤
        ∑ π : Fin n → E, ((1 / (4 * s)) * ((∏ k, r (π k)) * ((n : ℝ) - ∑ e, r e) ^ 2) +
          s * ((∏ k, r (π k)) * (G (occupied π) - μ) ^ 2)) := by
      refine Finset.sum_le_sum fun π _ => ?_
      have hw : 0 ≤ ∏ k, r (π k) := Finset.prod_nonneg fun k _ => hr (π k)
      calc (∏ k, r (π k)) * (((n : ℝ) - ∑ e, r e) * (G (occupied π) - μ))
          ≤ (∏ k, r (π k)) * ((1 / (4 * s)) * ((n : ℝ) - ∑ e, r e) ^ 2 +
            s * (G (occupied π) - μ) ^ 2) :=
            mul_le_mul_of_nonneg_left (amgm _ _) hw
        _ = (1 / (4 * s)) * ((∏ k, r (π k)) * ((n : ℝ) - ∑ e, r e) ^ 2) +
            s * ((∏ k, r (π k)) * (G (occupied π) - μ) ^ 2) := by ring
    have hc : 0 ≤ Real.exp (-∑ e, r e) / (n.factorial : ℝ) := by positivity
    calc Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
          ∑ π : Fin n → E, (∏ k, r (π k)) * (((n : ℝ) - ∑ e, r e) * (G (occupied π) - μ))
        ≤ Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
          ∑ π : Fin n → E, ((1 / (4 * s)) * ((∏ k, r (π k)) * ((n : ℝ) - ∑ e, r e) ^ 2) +
            s * ((∏ k, r (π k)) * (G (occupied π) - μ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum hc
      _ = (1 / (4 * s)) * (Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
          ∑ π : Fin n → E, (∏ k, r (π k)) * (((n : ℝ) - ∑ e, r e) ^ 2)) +
          s * (Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
          ∑ π : Fin n → E, (∏ k, r (π k)) * (G (occupied π) - μ) ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
  have hfin := hasSum_le hle hT hU
  have hsM : (1 / (4 * s)) * (∑ e, r e) = s / 4 := by
    rw [← hs2]
    field_simp
  have hsB : s * bernExp (rateBias r) (fun ω => (G ω - μ) ^ 2) ≤ s * (1 / 4) :=
    mul_le_mul_of_nonneg_left hB hspos.le
  rw [hrd, ← hsdef]
  linarith

end ProbabilityTheory
