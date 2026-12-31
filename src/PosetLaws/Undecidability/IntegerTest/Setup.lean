/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ConditionalMean
public import PosetLaws.Tools.Combinatorics.FinThree
public import PosetLaws.Undecidability.CombLaw
public import PosetLaws.Tools.Probability.IsotonicBounds
public import PosetLaws.Tools.Probability.PenaltyProjection

/-!
# The setting of the robust integer test

Outline: GUIDE.md §6.7.

Twelve-bit report functions: the guards (presence bits) `guard i`, the oriented sign bits
`cmpBit i j a` (sign `a ∈ {<, =, >}` of type `i` against type `j`), the flags
`flag i j a = guard i · guard j · cmpBit i j a`, the event `allGuard` that all three types are
present, the unique-sign events `uniq j k a`, and the price function `priceFn i j k`. The law of
three singletons: the reports `singleReport x` of the weak orders `x` of three names, with the
weights `orderWeight₃ s x`, and the expectation `singleExp`.

A `Setup` is a full-support monotone reading of twelve bits whose law is within `2 t¹⁰⁰` of
`w₁₂(s, t)`. On it, with expectation `bernExp σ.p` and covariance `bernCov σ.p` of the input
product: the fields `G i`, `B i j a`, `H`, the guard probabilities `pr i`, the penalty
`L = t⁻³⁰`, the isotonic projections `P i j a = P_K(B i j a - L (G i - pr i))` and
`U i j a = P i j a / pr i`, and the expectation `EH` conditional on `H`. Every estimate of the
proof has an explicit constant and holds for all setups with `t ≤ tMax = 1/1000`, uniformly over
all other data, in particular in `s`. It is written with the filter `smallT` of these setups,
`∀ᶠ σ in smallT, … ≤ c * σ.t ^ e`, so that estimates combine with `filter_upwards`.

The basic API of the setting: ranges, monotonicity and pair dependence of the report functions;
the same for the fields; the linearity, monotonicity, Cauchy–Schwarz and AM-GM (`EH_mul_le`,
`EH_mul_le_of_EH_mul_sq_le`) of `EH`; powers of small `t`; and the transfer: a bounded function
of the twelve bits has nearly the same expectation under the reading as under `w₁₂(s, t)`.
-/

@[expose] public section

namespace PosetLaws.Undecidability.IntegerTest

open Finset BernoulliCube PosetLaws.Tools Filter PosetLaws.Laws

/-! ### Twelve-bit report functions -/

/-- The index of the unordered pair `{i, j}` of distinct types in `typePair`. -/
def pairIdx (i j : Fin 3) : Fin 3 := ⟨min ((i : ℕ) + j - 1) 2, by omega⟩

/-- The payload position of the sign `a` of type `i` against type `j` (`i ≠ j`). -/
def sgnPos (i j a : Fin 3) : Fin 12 := signBit (pairIdx i j) (if i < j then a else revSign a)

/-- The guard (presence bit) of type `i`, as a real function of the twelve bits. -/
def guard (i : Fin 3) (y : Cube 12) : ℝ := if y (presBit i) then 1 else 0

/-- The raw sign bit: sign `a` occurs between type `i` and type `j` (in this orientation). -/
def cmpBit (i j a : Fin 3) (y : Cube 12) : ℝ := if y (sgnPos i j a) then 1 else 0

/-- The flag of sign `a` of `i` against `j`, with both guards. -/
def flag (i j a : Fin 3) (y : Cube 12) : ℝ := guard i y * guard j y * cmpBit i j a y

/-- All three types are present. -/
def allGuard (y : Cube 12) : ℝ := guard 0 y * guard 1 y * guard 2 y

/-- Both guards of `j, k` are on, and `a` is the only sign of `j` against `k`. -/
def uniq (j k a : Fin 3) (y : Cube 12) : ℝ :=
  flag j k a y * ∏ b ∈ univ.erase a, (1 - cmpBit j k b y)

/-- The price function: the sum over `doubleReports` of `uniq j k a · flag i j u · flag i k v`. -/
def priceFn (i j k : Fin 3) (y : Cube 12) : ℝ :=
  (doubleReports.map fun q => uniq j k q.1 y * flag i j q.2.1 y * flag i k q.2.2 y).sum

/-! ### Three singletons -/

/-- The twelve-bit report of three singletons ranked by `x`: all guards on, and the sign bit
`a` of the pair `π` on iff the ranks of its two types compare with sign `a`. -/
def singleReport (x : Fin 3 → Fin 3) : Cube 12 := fun m =>
  if h : (m : ℕ) < 3 then true
  else decide (rankSign (x (typePair ⟨((m : ℕ) - 3) / 3, by omega⟩).1)
    (x (typePair ⟨((m : ℕ) - 3) / 3, by omega⟩).2) = ⟨((m : ℕ) - 3) % 3, by omega⟩)

/-- Expectation under the law of three singletons. -/
noncomputable def singleExp (s : ℝ) (φ : Cube 12 → ℝ) : ℝ :=
  ∑ x : Fin 3 → Fin 3, if IsRanking x then orderWeight₃ s x * φ (singleReport x) else 0

/-- The report is that of three singletons (consistent weak order of all three types). -/
def IsSingle (y : Cube 12) : Prop := ∃ x : Fin 3 → Fin 3, IsRanking x ∧ singleReport x = y

instance (y : Cube 12) : Decidable (IsSingle y) := by
  unfold IsSingle; infer_instance

/-- The indicator that the report is not that of three singletons. -/
def notSingle (y : Cube 12) : ℝ := if IsSingle y then 0 else 1

/-! ### The reference law -/

/-- Expectation under the comparison law `w₁₂(s, t)`. -/
noncomputable def refExp (s t : ℝ) (φ : Cube 12 → ℝ) : ℝ := ∑ y, w12 s t y * φ y

/-- The reference guard probability `(t + b t² + t³) / D₀`, `b = (1 - s)/2`. -/
noncomputable def refGuard (s t : ℝ) : ℝ := (t + (1 - s) / 2 * t ^ 2 + t ^ 3) / countNorm s t

/-- A function of the twelve bits that depends only on the pair `{i, j}`: its two guards and its
three sign bits. -/
def PairDep (i j : Fin 3) (φ : Cube 12 → ℝ) : Prop :=
  ∀ y y' : Cube 12, y (presBit i) = y' (presBit i) → y (presBit j) = y' (presBit j) →
    (∀ a, y (sgnPos i j a) = y' (sgnPos i j a)) → φ y = φ y'

/-! ### Basic facts on the report functions -/

theorem guard_mem_Icc (i : Fin 3) (y : Cube 12) : 0 ≤ guard i y ∧ guard i y ≤ 1 :=
  ⟨bitInd_nonneg (y (presBit i)), bitInd_le_one (y (presBit i))⟩

theorem cmpBit_mem_Icc (i j a : Fin 3) (y : Cube 12) : 0 ≤ cmpBit i j a y ∧ cmpBit i j a y ≤ 1 :=
  ⟨bitInd_nonneg (y (sgnPos i j a)), bitInd_le_one (y (sgnPos i j a))⟩

theorem flag_mem_Icc (i j a : Fin 3) (y : Cube 12) : 0 ≤ flag i j a y ∧ flag i j a y ≤ 1 := by
  unfold flag guard cmpBit; split_ifs <;> norm_num

theorem flag_le_guard (i j a : Fin 3) (y : Cube 12) : flag i j a y ≤ guard i y := by
  unfold flag guard cmpBit; split_ifs <;> norm_num

theorem allGuard_mem_Icc (y : Cube 12) : 0 ≤ allGuard y ∧ allGuard y ≤ 1 := by
  unfold allGuard guard; split_ifs <;> norm_num

theorem uniq_mem_Icc (j k a : Fin 3) (y : Cube 12) : 0 ≤ uniq j k a y ∧ uniq j k a y ≤ 1 := by
  have hp : ∀ b ∈ univ.erase a, 0 ≤ 1 - cmpBit j k b y ∧ 1 - cmpBit j k b y ≤ 1 := fun b _ =>
    ⟨sub_nonneg.2 (cmpBit_mem_Icc j k b y).2, sub_le_self _ (cmpBit_mem_Icc j k b y).1⟩
  exact unitInterval.mul_mem (flag_mem_Icc j k a y)
    ⟨prod_nonneg fun b hb => (hp b hb).1, prod_le_one₀ (fun b hb => (hp b hb).1)
      fun b hb => (hp b hb).2⟩

theorem notSingle_mem_Icc (y : Cube 12) : 0 ≤ notSingle y ∧ notSingle y ≤ 1 := by
  unfold notSingle; split_ifs <;> norm_num

theorem abs_guard_le (i : Fin 3) (y : Cube 12) : |guard i y| ≤ 1 := by
  unfold guard; split_ifs <;> norm_num

theorem abs_flag_le (i j a : Fin 3) (y : Cube 12) : |flag i j a y| ≤ 1 := by
  rw [abs_of_nonneg (flag_mem_Icc i j a y).1]; exact (flag_mem_Icc i j a y).2

theorem abs_allGuard_le (y : Cube 12) : |allGuard y| ≤ 1 := by
  rw [abs_of_nonneg (allGuard_mem_Icc y).1]; exact (allGuard_mem_Icc y).2

theorem guard_mul_self (i : Fin 3) (y : Cube 12) : guard i y * guard i y = guard i y :=
  bitInd_mul_self (y (presBit i))

theorem monotone_guard (i : Fin 3) : Monotone (guard i) :=
  monotone_bitInd.comp (Function.monotone_eval (presBit i))

theorem monotone_cmpBit (i j a : Fin 3) : Monotone (cmpBit i j a) :=
  monotone_bitInd.comp (Function.monotone_eval (sgnPos i j a))

theorem monotone_flag (i j a : Fin 3) : Monotone (flag i j a) :=
  ((monotone_guard i).mul (monotone_guard j) (fun y => (guard_mem_Icc i y).1)
    fun y => (guard_mem_Icc j y).1).mul (monotone_cmpBit i j a)
    (fun y => mul_nonneg (guard_mem_Icc i y).1 (guard_mem_Icc j y).1)
    fun y => (cmpBit_mem_Icc i j a y).1

theorem pairDep_guard_left (i j : Fin 3) : PairDep i j (guard i) := fun y y' hi _ _ => by
  simp only [guard, hi]

theorem pairDep_guard_mul (i j : Fin 3) : PairDep i j (fun y => guard i y * guard j y) :=
  fun y y' hi hj _ => by simp only [guard, hi, hj]

theorem pairDep_flag (i j a : Fin 3) : PairDep i j (flag i j a) := fun y y' hi hj ha => by
  simp only [flag, guard, cmpBit, hi, hj, ha]

theorem pairDep_uniq (i j a : Fin 3) : PairDep i j (uniq i j a) := fun y y' hi hj ha => by
  simp only [uniq, flag, guard, cmpBit, hi, hj, ha]

/-- With three distinct types, the three guards are all of them. -/
theorem allGuard_eq_of_ne {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (y : Cube 12) : allGuard y = guard i y * guard j y * guard k y := by
  rw [allGuard, ← Fin.prod_univ_three (guard · y), Fin.prod_univ_three_of_ne hij hik hjk]

theorem guard_singleReport (x : Fin 3 → Fin 3) (i : Fin 3) : guard i (singleReport x) = 1 := by
  simp [guard, singleReport, presBit]

theorem guard_eq_one_of_isSingle {y : Cube 12} (h : IsSingle y) (i : Fin 3) : guard i y = 1 := by
  obtain ⟨x, -, rfl⟩ := h
  exact guard_singleReport x i

/-! ### Setups -/

/-- A full-support monotone reading of twelve bits within `2 t¹⁰⁰` of `w₁₂(s, t)`. -/
structure Setup where
  /-- The tie parameter. -/
  s : ℝ
  /-- The exposure parameter. -/
  t : ℝ
  /-- The number of input bits. -/
  n : ℕ
  /-- The biases of the input bits. -/
  p : Fin n → ℝ
  /-- The reading. -/
  f : (Fin n → Bool) → Cube 12
  s_pos : 0 < s
  s_lt : s < 1 / 6
  t_pos : 0 < t
  fullSupport : FullSupport p
  monotone : Monotone f
  near : ∑ y, |w12 s t y - readingLaw p f y| ≤ 2 * t ^ 100

/-- The largest exposure parameter `t` for which the estimates of the integer test are stated. -/
noncomputable def tMax : ℝ := 1 / 1000

/-- The setups with small `t`, uniformly over everything else: `∀ᶠ σ in smallT, P σ` says that `P`
holds for every setup with `t ≤ tMax` (`eventually_smallT_iff`). -/
def smallT : Filter Setup := 𝓟 {σ | σ.t ≤ tMax}

namespace Setup

variable (σ : Setup)

/-- A function of the twelve output bits, read on the inputs. -/
def rd (φ : Cube 12 → ℝ) : (Fin σ.n → Bool) → ℝ := fun x => φ (σ.f x)

/-- The guard field `Gᵢ`. -/
def G (i : Fin 3) : (Fin σ.n → Bool) → ℝ := σ.rd (guard i)

/-- The flag field `Bᵢⱼᵃ`. -/
def B (i j a : Fin 3) : (Fin σ.n → Bool) → ℝ := σ.rd (flag i j a)

/-- The field `H = G₀ G₁ G₂`. -/
def H : (Fin σ.n → Bool) → ℝ := σ.rd allGuard

/-- The guard probability `pᵢ = E Gᵢ`. -/
noncomputable def pr (i : Fin 3) : ℝ := bernExp σ.p (σ.G i)

/-- The penalty `L = t⁻³⁰`. -/
noncomputable def L : ℝ := 1 / σ.t ^ 30

/-- The isotonic projection `P_K(Bᵢⱼᵃ - L (Gᵢ - pᵢ))`. -/
noncomputable def P (i j a : Fin 3) : (Fin σ.n → Bool) → ℝ :=
  penaltyProj σ.p (σ.G i) σ.L (σ.B i j a)

/-- The projected chance `Uᵢⱼᵃ = P_K(Bᵢⱼᵃ - L (Gᵢ - pᵢ)) / pᵢ` (averaging type `i`). -/
noncomputable def U (i j a : Fin 3) : (Fin σ.n → Bool) → ℝ :=
  guardAverage σ.p (σ.G i) σ.L (σ.B i j a)

/-- Expectation conditional on all three types being present. -/
noncomputable def EH (φ : (Fin σ.n → Bool) → ℝ) : ℝ :=
  bernCondExp σ.p σ.H φ

end Setup

/-! ### The filter of small `t` -/

theorem eventually_smallT_iff {P : Setup → Prop} :
    (∀ᶠ σ in smallT, P σ) ↔ ∀ σ : Setup, σ.t ≤ tMax → P σ :=
  eventually_principal

theorem eventually_t_le {c : ℝ} (hc : tMax ≤ c) : ∀ᶠ σ in smallT, σ.t ≤ c :=
  eventually_smallT_iff.mpr fun _ h => h.trans hc

theorem tMax_le_one : tMax ≤ 1 := by norm_num [tMax]

theorem eventually_t_le_one : ∀ᶠ σ in smallT, σ.t ≤ 1 := eventually_t_le tMax_le_one

/-- For small `t`, a constant below `1000` times a higher power of `t` is below a lower power. -/
theorem eventually_mul_pow_le {K : ℝ} (hK : K ≤ 1000) {e e' : ℕ} (h : e' < e) :
    ∀ᶠ σ in smallT, K * σ.t ^ e ≤ σ.t ^ e' := by
  refine eventually_smallT_iff.mpr fun σ hσ => ?_
  have ht := σ.t_pos
  have h1 : σ.t ≤ 1 := hσ.trans tMax_le_one
  calc K * σ.t ^ e ≤ 1000 * σ.t ^ (e' + 1) :=
        mul_le_mul hK (pow_le_pow_of_le_one ht.le h1 h) (by positivity) (by norm_num)
    _ = 1000 * σ.t * σ.t ^ e' := by ring
    _ ≤ σ.t ^ e' := mul_le_of_le_one_left (by positivity) (by rw [tMax] at hσ; linarith)

/-! ### Basic facts on the fields -/

namespace Setup

variable (σ : Setup)

theorem isBias : IsBias σ.p := σ.fullSupport.isBias

/-- **Transfer**: a function of the twelve bits bounded by `c` has its expectations under the
reading and under `w₁₂(s, t)` within `2 c t¹⁰⁰`. -/
theorem abs_E_rd_sub_refExp_le {φ : Cube 12 → ℝ} {c : ℝ} (hφ : ∀ y, |φ y| ≤ c) :
    |bernExp σ.p (σ.rd φ) - refExp σ.s σ.t φ| ≤ 2 * c * σ.t ^ 100 := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hφ fun _ => false)
  rw [show bernExp σ.p (σ.rd φ) = _ from (sum_readingLaw_mul σ.p σ.f φ).symm, refExp,
    ← Finset.sum_sub_distrib]
  calc |∑ y, (readingLaw σ.p σ.f y * φ y - w12 σ.s σ.t y * φ y)|
      ≤ ∑ y, |w12 σ.s σ.t y - readingLaw σ.p σ.f y| * c := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [← sub_mul, abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (hφ y) (abs_nonneg _)
    _ ≤ 2 * σ.t ^ 100 * c := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right σ.near hc
    _ = 2 * c * σ.t ^ 100 := by ring

theorem monotone_rd {φ : Cube 12 → ℝ} (hφ : Monotone φ) : Monotone (σ.rd φ) :=
  hφ.comp σ.monotone

theorem monotone_G (i : Fin 3) : Monotone (σ.G i) := σ.monotone_rd (monotone_guard i)

theorem monotone_B (i j a : Fin 3) : Monotone (σ.B i j a) := σ.monotone_rd (monotone_flag i j a)

theorem G_mem_Icc (i : Fin 3) (x : Fin σ.n → Bool) : 0 ≤ σ.G i x ∧ σ.G i x ≤ 1 :=
  guard_mem_Icc i (σ.f x)

theorem B_mem_Icc (i j a : Fin 3) (x : Fin σ.n → Bool) : 0 ≤ σ.B i j a x ∧ σ.B i j a x ≤ 1 :=
  flag_mem_Icc i j a (σ.f x)

theorem H_mem_Icc (x : Fin σ.n → Bool) : 0 ≤ σ.H x ∧ σ.H x ≤ 1 := allGuard_mem_Icc (σ.f x)

theorem H_nonneg (x : Fin σ.n → Bool) : 0 ≤ σ.H x := (σ.H_mem_Icc x).1

theorem G_eq_zero_or_one (i : Fin 3) (x : Fin σ.n → Bool) : σ.G i x = 0 ∨ σ.G i x = 1 := by
  unfold Setup.G Setup.rd guard
  split_ifs <;> norm_num

theorem G_mul_self (i : Fin 3) (x : Fin σ.n → Bool) : σ.G i x * σ.G i x = σ.G i x :=
  guard_mul_self i (σ.f x)

theorem B_le_G (i j a : Fin 3) (x : Fin σ.n → Bool) : σ.B i j a x ≤ σ.G i x :=
  flag_le_guard i j a (σ.f x)

theorem B_eq (i j a : Fin 3) (x : Fin σ.n → Bool) :
    σ.B i j a x = σ.G i x * σ.G j x * σ.rd (cmpBit i j a) x := rfl

/-- `Bᵢⱼᵃ Gᵢ = Bᵢⱼᵃ`: a flag carries its own guard. -/
theorem B_mul_G_left (i j a : Fin 3) (x : Fin σ.n → Bool) :
    σ.B i j a x * σ.G i x = σ.B i j a x := by
  rw [σ.B_eq]
  linear_combination σ.G j x * σ.rd (cmpBit i j a) x * σ.G_mul_self i x

/-- `Bᵢⱼᵃ Gⱼ = Bᵢⱼᵃ`: a flag carries the opponent guard. -/
theorem B_mul_G_right (i j a : Fin 3) (x : Fin σ.n → Bool) :
    σ.B i j a x * σ.G j x = σ.B i j a x := by
  rw [σ.B_eq]
  linear_combination σ.G i x * σ.rd (cmpBit i j a) x * σ.G_mul_self j x

/-- `H = Gᵢ Gⱼ Gₖ` for distinct types. -/
theorem H_eq_mul {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : Fin σ.n → Bool) : σ.H x = σ.G i x * σ.G j x * σ.G k x :=
  allGuard_eq_of_ne hij hik hjk (σ.f x)

theorem pr_nonneg (i : Fin 3) : 0 ≤ σ.pr i :=
  bernExp_nonneg σ.isBias fun x => (σ.G_mem_Icc i x).1

/-- `E[Gᵢ ψ] = Cov(Gᵢ, ψ) + pᵢ E ψ`. -/
theorem bernExp_G_mul (i : Fin 3) (ψ : (Fin σ.n → Bool) → ℝ) :
    bernExp σ.p (fun x => σ.G i x * ψ x) = bernCov σ.p (σ.G i) ψ + σ.pr i * bernExp σ.p ψ :=
  bernExp_mul_eq_bernCov_add σ.p (σ.G i) ψ

/-- The product of two guards is increasing. -/
theorem monotone_G_mul (j k : Fin 3) : Monotone fun x => σ.G j x * σ.G k x :=
  (σ.monotone_G j).mul (σ.monotone_G k) (fun x => (σ.G_mem_Icc j x).1)
    fun x => (σ.G_mem_Icc k x).1

theorem L_pos : 0 < σ.L := by
  have := σ.t_pos
  unfold Setup.L
  positivity

theorem monotone_P (i j a : Fin 3) : Monotone (σ.P i j a) :=
  monotone_penaltyProj σ.fullSupport _ _ _

theorem monotone_U (i j a : Fin 3) : Monotone (σ.U i j a) := fun _ _ hxy =>
  div_le_div_of_nonneg_right (σ.monotone_P i j a hxy) (σ.pr_nonneg i)

theorem monotone_sum_U (i j : Fin 3) (A : Finset (Fin 3)) :
    Monotone fun x => ∑ a ∈ A, σ.U i j a x :=
  fun _ _ h => Finset.sum_le_sum fun a _ => σ.monotone_U i j a h

/-- `0 ≤ U ≤ 1` (for `t ≤ 1`, so that `L ≥ 1`). -/
theorem U_mem_Icc (ht : σ.t ≤ 1) (i j a : Fin 3) (x : Fin σ.n → Bool) :
    0 ≤ σ.U i j a x ∧ σ.U i j a x ≤ 1 := by
  have hL1 : 1 ≤ σ.L := (one_le_div (pow_pos σ.t_pos 30)).2 (pow_le_one₀ σ.t_pos.le ht)
  rcases (σ.pr_nonneg i).eq_or_lt with h | h
  · rw [show σ.U i j a x = σ.P i j a x / σ.pr i from rfl, ← h, div_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · exact guardAverage_mem_Icc σ.fullSupport (σ.monotone_G i) h hL1
      (fun y => (σ.B_mem_Icc i j a y).1) (σ.B_le_G i j a) x

/-- A partial sum of projected chances lies in `[0, 3]`. -/
theorem sum_U_mem_Icc (ht : σ.t ≤ 1) (i j : Fin 3) (A : Finset (Fin 3)) (x : Fin σ.n → Bool) :
    0 ≤ ∑ a ∈ A, σ.U i j a x ∧ ∑ a ∈ A, σ.U i j a x ≤ 3 := by
  refine ⟨sum_nonneg fun a _ => (σ.U_mem_Icc ht i j a x).1, ?_⟩
  calc ∑ a ∈ A, σ.U i j a x ≤ ∑ _a ∈ A, (1 : ℝ) := sum_le_sum fun a _ => (σ.U_mem_Icc ht i j a x).2
    _ ≤ 3 := by simpa using (card_le_univ A).trans_eq (Fintype.card_fin 3)

/-! ### The conditional expectation `EH` -/

theorem EH_congr {φ ψ : (Fin σ.n → Bool) → ℝ} (h : ∀ x, φ x = ψ x) : σ.EH φ = σ.EH ψ :=
  congrArg σ.EH (funext h)

theorem EH_add (φ ψ : (Fin σ.n → Bool) → ℝ) :
    σ.EH (fun x => φ x + ψ x) = σ.EH φ + σ.EH ψ :=
  bernCondExp_add _ _ φ ψ

theorem EH_sub (φ ψ : (Fin σ.n → Bool) → ℝ) :
    σ.EH (fun x => φ x - ψ x) = σ.EH φ - σ.EH ψ :=
  bernCondExp_sub _ _ φ ψ

theorem EH_const_mul (c : ℝ) (φ : (Fin σ.n → Bool) → ℝ) :
    σ.EH (fun x => c * φ x) = c * σ.EH φ :=
  bernCondExp_const_mul _ _ φ c

theorem EH_finset_sum {α : Type*} (s : Finset α) (φ : α → (Fin σ.n → Bool) → ℝ) :
    σ.EH (fun x => ∑ a ∈ s, φ a x) = ∑ a ∈ s, σ.EH (φ a) :=
  bernCondExp_finset_sum _ _ s φ

theorem EH_const (hH : 0 < bernExp σ.p σ.H) (c : ℝ) : σ.EH (fun _ => c) = c :=
  bernCondExp_const hH c

theorem EH_mono {φ ψ : (Fin σ.n → Bool) → ℝ} (h : ∀ x, φ x ≤ ψ x) : σ.EH φ ≤ σ.EH ψ :=
  bernCondExp_mono σ.isBias σ.H_nonneg h

theorem EH_nonneg {φ : (Fin σ.n → Bool) → ℝ} (h : ∀ x, 0 ≤ φ x) : 0 ≤ σ.EH φ :=
  bernCondExp_nonneg σ.isBias σ.H_nonneg h

theorem EH_mem_Icc {φ : (Fin σ.n → Bool) → ℝ} (h : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    0 ≤ σ.EH φ ∧ σ.EH φ ≤ 1 :=
  bernCondExp_mem_Icc σ.isBias σ.H_nonneg h

theorem abs_EH_le (φ : (Fin σ.n → Bool) → ℝ) : |σ.EH φ| ≤ σ.EH (fun x => |φ x|) :=
  abs_bernCondExp_le σ.isBias σ.H_nonneg φ

/-- Cauchy–Schwarz for the conditional expectation. -/
theorem EH_mul_sq_le (φ ψ : (Fin σ.n → Bool) → ℝ) :
    σ.EH (fun x => φ x * ψ x) ^ 2 ≤ σ.EH (fun x => φ x ^ 2) * σ.EH (fun x => ψ x ^ 2) :=
  bernCondExp_mul_sq_le σ.isBias σ.H_nonneg φ ψ

/-- Cauchy–Schwarz against the constant one. -/
theorem EH_abs_sq_le (φ : (Fin σ.n → Bool) → ℝ) :
    σ.EH (fun x => |φ x|) ^ 2 ≤ σ.EH (fun x => φ x ^ 2) :=
  bernCondExp_abs_sq_le σ.isBias σ.H_nonneg φ

/-- AM-GM under `E_H`: `E_H[F X] ≤ E_H[F X²] / (2c) + c/2` for `0 ≤ F ≤ 1` and `c > 0`. -/
theorem EH_mul_le (hH : 0 < bernExp σ.p σ.H) {F X : (Fin σ.n → Bool) → ℝ}
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) {c : ℝ} (hc : 0 < c) :
    σ.EH (fun x => F x * X x) ≤ σ.EH (fun x => F x * X x ^ 2) / (2 * c) + c / 2 := by
  have h := σ.EH_mono (φ := fun x => F x * X x)
    (ψ := fun x => (2 * c)⁻¹ * (F x * X x ^ 2) + c / 2) fun x => by
      obtain ⟨h0, h1⟩ := hF x
      have e : (2 * c)⁻¹ * (F x * X x ^ 2) + c / 2 - F x * X x =
          (2 * c)⁻¹ * (F x * (X x - c) ^ 2 + (1 - F x) * c ^ 2) := by
        field_simp
        ring
      have := mul_nonneg (inv_nonneg.2 (mul_nonneg zero_le_two hc.le))
        (add_nonneg (mul_nonneg h0 (sq_nonneg (X x - c))) (mul_nonneg (sub_nonneg.2 h1)
          (sq_nonneg c)))
      linarith
  rwa [σ.EH_add, σ.EH_const_mul, σ.EH_const hH, ← div_eq_inv_mul] at h

/-- AM-GM at the scale `c`: `E_H[F X²] ≤ K c²` gives `E_H[F X] ≤ (|K| + 1) c`. -/
theorem EH_mul_le_of_EH_mul_sq_le (hH : 0 < bernExp σ.p σ.H)
    {F X : (Fin σ.n → Bool) → ℝ} (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) {c K : ℝ} (hc : 0 < c)
    (h : σ.EH (fun x => F x * X x ^ 2) ≤ K * c ^ 2) :
    σ.EH (fun x => F x * X x) ≤ (|K| + 1) * c := by
  have h2 : σ.EH (fun x => F x * X x ^ 2) / (2 * c) ≤ K * c / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith [σ.EH_mul_le hH (X := X) hF hc, mul_le_mul_of_nonneg_right (le_abs_self K) hc.le,
    mul_nonneg (abs_nonneg K) hc.le]

end Setup

end PosetLaws.Undecidability.IntegerTest
