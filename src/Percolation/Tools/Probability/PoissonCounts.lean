/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.PoissonConvolution
public import BernoulliCube.Rates
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Independent Poisson counts and their occupied coordinates

The real product weights agree with the singleton masses of `poissonMeasure` for
nonnegative rates. Their occupancy law is the Bernoulli law at the corresponding biases.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology

namespace ProbabilityTheory

variable {E : Type*} [Fintype E]

/-- Product Poisson probability weight of count vector `k : E → ℕ` at level `v` and rates `r`. -/
noncomputable def poissonWeight (v : ℝ) (r : E → ℝ) (k : E → ℕ) : ℝ :=
  ∏ e, Real.exp (-(v * r e)) * (v * r e) ^ (k e) / (k e).factorial

/-- Expectation under independent `Poisson(v * r e)` edge counts. -/
noncomputable def poissonExp (v : ℝ) (r : E → ℝ) (f : (E → ℕ) → ℝ) : ℝ :=
  ∑' k : E → ℕ, poissonWeight v r k * f k

/-- Open-edge configuration induced by Poisson counts `k : E → ℕ`. -/
def openOfCount (k : E → ℕ) : E → Bool :=
  fun e => decide (0 < k e)

omit [Fintype E] in
/-- Occupancy of a coordinate is equivalent to a strictly positive count. -/
@[simp]
theorem openOfCount_apply (k : E → ℕ) (e : E) : openOfCount k e = true ↔ 0 < k e := by
  simp [openOfCount]

/-- The weight is the product of the singleton masses of Mathlib's Poisson measures. -/
theorem poissonWeight_eq_prod_real_singleton {v : ℝ} (hv : 0 ≤ v) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (k : E → ℕ) :
    poissonWeight v r k = ∏ e, (poissonMeasure ⟨v * r e, mul_nonneg hv (hr e)⟩).real {k e} := by
  unfold poissonWeight
  exact prod_congr rfl fun e _ =>
    (poissonMeasure_real_singleton ⟨v * r e, mul_nonneg hv (hr e)⟩ (k e)).symm

/-- Expansion of a count expectation into a sum over configurations. -/
theorem poissonExp_def (v : ℝ) (r : E → ℝ) (f : (E → ℕ) → ℝ) :
    poissonExp v r f = ∑' k, poissonWeight v r k * f k := rfl

/-- Polynomial growth in the total number of atoms `∑ e, k e`. -/
def PolyGrowth (f : (E → ℕ) → ℝ) : Prop :=
  ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ k : E → ℕ, |f k| ≤ C * (1 + ∑ e, (k e : ℝ)) ^ d

/-- `poissonWeight v r k ≥ 0` whenever `v ≥ 0` and `r ≥ 0`. -/
theorem poissonWeight_nonneg {v : ℝ} (hv : 0 ≤ v) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (k : E → ℕ) :
    0 ≤ poissonWeight v r k :=
  Finset.prod_nonneg fun e _ =>
    div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (mul_nonneg hv (hr e)) _))
      (Nat.cast_nonneg _)

/-- Bounded functions have polynomial growth. -/
theorem polyGrowth_of_bdd {f : (E → ℕ) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ k, |f k| ≤ C) :
    PolyGrowth f :=
  ⟨C, 0, hC, fun k => by simpa using hf k⟩

/-- Polynomial growth is closed under addition, scalar multiplication, and multiplication. -/
theorem PolyGrowth.add {f g : (E → ℕ) → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth fun k => f k + g k := by
  obtain ⟨Cf, df, hCf, hfb⟩ := hf
  obtain ⟨Cg, dg, hCg, hgb⟩ := hg
  refine ⟨Cf + Cg, max df dg, add_nonneg hCf hCg, fun k => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ∑ e, (k e : ℝ) :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => Nat.cast_nonneg _)
  calc |f k + g k| ≤ |f k| + |g k| := abs_add_le _ _
    _ ≤ Cf * (1 + ∑ e, (k e : ℝ)) ^ df + Cg * (1 + ∑ e, (k e : ℝ)) ^ dg :=
        add_le_add (hfb k) (hgb k)
    _ ≤ Cf * (1 + ∑ e, (k e : ℝ)) ^ max df dg + Cg * (1 + ∑ e, (k e : ℝ)) ^ max df dg := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) hCf
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) hCg
    _ = (Cf + Cg) * (1 + ∑ e, (k e : ℝ)) ^ max df dg := by ring

/-- Multiplying by a constant preserves polynomial growth. -/
theorem PolyGrowth.const_mul {f : (E → ℕ) → ℝ} (hf : PolyGrowth f) (a : ℝ) :
    PolyGrowth fun k => a * f k := by
  obtain ⟨C, d, hC, hb⟩ := hf
  refine ⟨|a| * C, d, mul_nonneg (abs_nonneg _) hC, fun k => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb k) (abs_nonneg _)

/-- Products preserve polynomial growth. -/
theorem PolyGrowth.mul {f g : (E → ℕ) → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth fun k => f k * g k := by
  obtain ⟨Cf, df, hCf, hfb⟩ := hf
  obtain ⟨Cg, dg, hCg, hgb⟩ := hg
  refine ⟨Cf * Cg, df + dg, mul_nonneg hCf hCg, fun k => ?_⟩
  rw [abs_mul, pow_add]
  calc |f k| * |g k| ≤ (Cf * (1 + ∑ e, (k e : ℝ)) ^ df) * (Cg * (1 + ∑ e, (k e : ℝ)) ^ dg) :=
        mul_le_mul (hfb k) (hgb k) (abs_nonneg _) (mul_nonneg hCf (pow_nonneg (by positivity) _))
    _ = _ := by ring

private theorem hasSum_mul_real {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : ι × κ => f p.1 * g p.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm (f := f) (g := g)
    hf.summable.norm hg.summable.norm)

/-- Products of finitely many absolutely summable one-coordinate series, on `Fin n → ℕ`. -/
private theorem hasSum_fin_pi_prod (n : ℕ) :
    ∀ a : Fin n → ℕ → ℝ, (∀ i, Summable fun m => |a i m|) →
      HasSum (fun k : Fin n → ℕ => ∏ i, a i (k i)) (∏ i, ∑' m, a i m) := by
  induction n with
  | zero =>
    intro a _
    simp
  | succ n ih =>
    intro a ha
    have hA := ih (fun i => a i.succ) (fun i => ha i.succ)
    have h0 : HasSum (fun m : ℕ => a 0 m) (∑' m, a 0 m) :=
      (summable_abs_iff.mp (ha 0)).hasSum
    have hprod := hasSum_mul_real h0 hA
    have hfun : (fun k : Fin (n + 1) → ℕ => ∏ i, a i (k i)) ∘ Fin.consEquiv (fun _ => ℕ)
        = fun p : ℕ × (Fin n → ℕ) => a 0 p.1 * ∏ i, a i.succ (p.2 i) := by
      funext p
      simp [Fin.consEquiv_apply, Fin.prod_univ_succ]
    rw [← Equiv.hasSum_iff (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)), hfun, Fin.prod_univ_succ]
    exact hprod

/-- Products of absolutely summable one-coordinate series over a finite index type. -/
private theorem hasSum_fintype_pi_prod {α : Type*} [Fintype α] (a : α → ℕ → ℝ)
    (ha : ∀ i, Summable fun m => |a i m|) :
    HasSum (fun k : α → ℕ => ∏ i, a i (k i)) (∏ i, ∑' m, a i m) := by
  set e := Fintype.equivFin α
  have h := hasSum_fin_pi_prod (Fintype.card α) (fun j => a (e.symm j)) (fun j => ha _)
  have hT := (Equiv.hasSum_iff (Equiv.arrowCongr e (Equiv.refl ℕ))).mpr h
  have hfun : (fun k' : Fin (Fintype.card α) → ℕ => ∏ j, a (e.symm j) (k' j)) ∘
      (Equiv.arrowCongr e (Equiv.refl ℕ)) = fun k : α → ℕ => ∏ i, a i (k i) := by
    funext k
    exact Equiv.prod_comp e.symm (fun i => a i (k i))
  have hS : ∏ j, ∑' m, a (e.symm j) m = ∏ i, ∑' m, a i m :=
    Equiv.prod_comp e.symm (fun i => ∑' m, a i m)
  rw [hfun] at hT
  convert hT using 1
  exact hS.symm

/-- The one-coordinate Poisson weights `exp (-x) x ^ m / m!` have total mass `1`. -/
private theorem tsum_poisson_coord (x : ℝ) :
    ∑' m : ℕ, Real.exp (-x) * x ^ m / (m.factorial : ℝ) = 1 := by
  have hs : HasSum (fun m : ℕ => x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
    rw [← congrFun Real.exp_eq_exp_ℝ x] at h
    exact h
  have h2 := hs.mul_left (Real.exp (-x))
  have h3 : (fun m : ℕ => Real.exp (-x) * x ^ m / (m.factorial : ℝ)) =
      fun m : ℕ => Real.exp (-x) * (x ^ m / (m.factorial : ℝ)) := by
    funext m
    ring
  rw [h3, h2.tsum_eq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Absolute summability of the one-coordinate Poisson weights. -/
private theorem summable_abs_poisson_coord (x : ℝ) :
    Summable fun m : ℕ => |Real.exp (-x) * x ^ m / (m.factorial : ℝ)| := by
  have h : (fun m : ℕ => |Real.exp (-x) * x ^ m / (m.factorial : ℝ)|) =
      fun m : ℕ => Real.exp (-x) * (|x| ^ m / (m.factorial : ℝ)) := by
    funext m
    rw [abs_div, abs_mul, abs_pow, Nat.abs_cast, abs_of_pos (Real.exp_pos _), mul_div_assoc]
  rw [h]
  exact (Real.summable_pow_div_factorial |x|).mul_left _

/-- The total Poisson weight is `1`. -/
theorem hasSum_poissonWeight (v : ℝ) (r : E → ℝ) : HasSum (poissonWeight v r) 1 := by
  have h := hasSum_fintype_pi_prod
    (fun e m => Real.exp (-(v * r e)) * (v * r e) ^ m / (m.factorial : ℝ))
    (fun e => summable_abs_poisson_coord (v * r e))
  simp only [tsum_poisson_coord, Finset.prod_const_one] at h
  exact h

/-- A polynomial bound against `2 ^ n`: `(n + 1) ^ d ≤ K * 2 ^ n` for some constant `K`. -/
private theorem exists_pow_succ_le_two_pow (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ d ≤ K * 2 ^ n := by
  have hT : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ d / 2 ^ n) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_pow_const_div_const_pow_of_one_lt d (one_lt_two : (1 : ℝ) < 2)).comp
      (Filter.tendsto_add_atTop_nat 1)
    have h2 := h1.const_mul 2
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hT)
  refine ⟨|C|, abs_nonneg _, fun n => ?_⟩
  have hb : ‖((n : ℝ) + 1) ^ d / 2 ^ n‖ ≤ C := hC _ ⟨n, rfl⟩
  rw [Real.norm_eq_abs] at hb
  have hs : ((n : ℝ) + 1) ^ d / 2 ^ n ≤ |C| := (le_abs_self _).trans (hb.trans (le_abs_self C))
  calc ((n : ℝ) + 1) ^ d = ((n : ℝ) + 1) ^ d / 2 ^ n * 2 ^ n :=
        (div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)).symm
    _ ≤ |C| * 2 ^ n := mul_le_mul_of_nonneg_right hs (by positivity)

/-- Every polynomial-growth function is summable against `poissonWeight v r` (in norm). -/
theorem summable_poissonWeight_mul_of_polyGrowth {v : ℝ} (hv : 0 ≤ v) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) {f : (E → ℕ) → ℝ} (hf : PolyGrowth f) :
    Summable fun k : E → ℕ => poissonWeight v r k * f k := by
  obtain ⟨C, d, hC, hfb⟩ := hf
  obtain ⟨K, hK, hKb⟩ := exists_pow_succ_le_two_pow d
  have hgs : Summable fun k : E → ℕ =>
      (C * K * ∏ e, Real.exp (v * r e)) * poissonWeight (2 * v) r k :=
    (hasSum_poissonWeight (2 * v) r).summable.mul_left _
  refine Summable.of_norm_bounded hgs fun k => ?_
  change ‖poissonWeight v r k * f k‖ ≤ (C * K * ∏ e, Real.exp (v * r e)) * poissonWeight (2 * v) r k
  have hpw : 0 ≤ poissonWeight v r k := poissonWeight_nonneg hv hr k
  have hbound : (1 + ∑ e, (k e : ℝ)) ^ d ≤ K * ∏ e, (2 : ℝ) ^ (k e) := by
    have h1 := hKb (∑ e, k e)
    rw [Nat.cast_sum, ← Finset.prod_pow_eq_pow_sum] at h1
    rw [add_comm]
    exact h1
  have hkey : poissonWeight v r k * ∏ e, (2 : ℝ) ^ (k e) =
      (∏ e, Real.exp (v * r e)) * poissonWeight (2 * v) r k := by
    unfold poissonWeight
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    have h1 : Real.exp (v * r e) * Real.exp (-(2 * (v * r e))) = Real.exp (-(v * r e)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [show 2 * v * r e = 2 * (v * r e) by ring, mul_pow, ← h1]
    ring
  have hf_le : |f k| ≤ C * (K * ∏ e, (2 : ℝ) ^ (k e)) :=
    (hfb k).trans (mul_le_mul_of_nonneg_left hbound hC)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpw]
  calc poissonWeight v r k * |f k|
      ≤ poissonWeight v r k * (C * (K * ∏ e, (2 : ℝ) ^ (k e))) :=
        mul_le_mul_of_nonneg_left hf_le hpw
    _ = (C * K) * (poissonWeight v r k * ∏ e, (2 : ℝ) ^ (k e)) := by ring
    _ = (C * K * ∏ e, Real.exp (v * r e)) * poissonWeight (2 * v) r k := by
        rw [hkey]
        ring

/-- Expectation of a constant is that constant. -/
theorem poissonExp_const (v : ℝ) (r : E → ℝ) (c : ℝ) : poissonExp v r (fun _ => c) = c := by
  unfold poissonExp
  rw [tsum_mul_right, (hasSum_poissonWeight v r).tsum_eq, one_mul]

/-- Linearity and monotonicity of `poissonExp`. -/
theorem poissonExp_const_mul (v : ℝ) (r : E → ℝ) (a : ℝ) (f : (E → ℕ) → ℝ) :
    poissonExp v r (fun k => a * f k) = a * poissonExp v r f := by
  unfold poissonExp
  rw [← tsum_mul_left]
  refine tsum_congr fun k => by ring

/-- Expectation is additive on functions of polynomial growth. -/
theorem poissonExp_add {v : ℝ} (hv : 0 ≤ v) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {f g : (E → ℕ) → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    poissonExp v r (fun k => f k + g k) = poissonExp v r f + poissonExp v r g := by
  unfold poissonExp
  simp_rw [mul_add]
  exact (summable_poissonWeight_mul_of_polyGrowth hv hr hf).tsum_add
    (summable_poissonWeight_mul_of_polyGrowth hv hr hg)

/-- A finite sum of functions of polynomial growth has polynomial growth. -/
theorem PolyGrowth.finset_sum {ι : Type*} (s : Finset ι) {f : ι → (E → ℕ) → ℝ}
    (hf : ∀ i ∈ s, PolyGrowth (f i)) :
    PolyGrowth fun k => ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using polyGrowth_of_bdd (f := fun _ => (0 : ℝ)) le_rfl (fun _ => by simp)
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum := hfa.add hfs
    simpa [Finset.sum_insert ha] using hsum

/-- The count expectation commutes with finite sums of functions of polynomial growth. -/
theorem poissonExp_finset_sum {ι : Type*} (s : Finset ι) {v : ℝ} (hv : 0 ≤ v) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) {f : ι → (E → ℕ) → ℝ} (hf : ∀ i ∈ s, PolyGrowth (f i)) :
    poissonExp v r (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, poissonExp v r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [poissonExp]
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : PolyGrowth fun k => ∑ i ∈ s, f i k :=
      PolyGrowth.finset_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    calc poissonExp v r (fun k => ∑ i ∈ insert a s, f i k)
        = poissonExp v r (fun k => f a k + ∑ i ∈ s, f i k) := by
          simp_rw [Finset.sum_insert ha]
      _ = poissonExp v r (f a) + poissonExp v r (fun k => ∑ i ∈ s, f i k) :=
          poissonExp_add hv hr hfa hfs
      _ = poissonExp v r (f a) + ∑ i ∈ s, poissonExp v r (f i) := by
          rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
      _ = ∑ i ∈ insert a s, poissonExp v r (f i) :=
          (Finset.sum_insert (f := fun i => poissonExp v r (f i)) ha).symm

/-- Expectation preserves pointwise order on functions of polynomial growth. -/
theorem poissonExp_mono {v : ℝ} (hv : 0 ≤ v) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {f g : (E → ℕ) → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) (hfg : ∀ k, f k ≤ g k) :
    poissonExp v r f ≤ poissonExp v r g :=
  (summable_poissonWeight_mul_of_polyGrowth hv hr hf).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_left (hfg k) (poissonWeight_nonneg hv hr k))
    (summable_poissonWeight_mul_of_polyGrowth hv hr hg)

/-- The expectation of a nonnegative count functional is nonnegative. -/
theorem poissonExp_nonneg {v : ℝ} (hv : 0 ≤ v) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {f : (E → ℕ) → ℝ} (hf : ∀ k, 0 ≤ f k) : 0 ≤ poissonExp v r f :=
  tsum_nonneg fun k => mul_nonneg (poissonWeight_nonneg hv hr k) (hf k)

/-- The one-coordinate Poisson weight restricted to the event `decide (0 < n) = b` is summable
in absolute value. -/
private theorem summable_abs_poisson_indicator (x : ℝ) (b : Bool) :
    Summable fun n : ℕ => |Real.exp (-x) * x ^ n / (n.factorial : ℝ) *
      (if decide (0 < n) = b then (1 : ℝ) else 0)| := by
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_)
    (summable_abs_poisson_coord x)
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  split_ifs <;> simp

/-- Total one-coordinate mass of the Poisson weight on the event `decide (0 < n) = b`: it is
`1 - exp (-x)` for `b = true` (a positive count) and `exp (-x)` for `b = false`. -/
private theorem tsum_poisson_indicator (x : ℝ) (b : Bool) :
    ∑' n : ℕ, Real.exp (-x) * x ^ n / (n.factorial : ℝ) *
        (if decide (0 < n) = b then (1 : ℝ) else 0) =
      if b then 1 - Real.exp (-x) else Real.exp (-x) := by
  have hsum : Summable fun n : ℕ => Real.exp (-x) * x ^ n / (n.factorial : ℝ) :=
    summable_abs_iff.mp (summable_abs_poisson_coord x)
  cases b with
  | false =>
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [Nat.pos_of_ne_zero hn]
  | true =>
    have hg : (fun n : ℕ => Real.exp (-x) * x ^ n / (n.factorial : ℝ) *
        (if decide (0 < n) = true then (1 : ℝ) else 0)) =
        fun n : ℕ => Real.exp (-x) * x ^ n / (n.factorial : ℝ) -
          (if n = 0 then Real.exp (-x) else 0) := by
      funext n
      by_cases hn : n = 0
      · subst hn
        simp
      · simp [hn, Nat.pos_of_ne_zero hn]
    rw [hg, Summable.tsum_sub hsum (hasSum_ite_eq 0 (Real.exp (-x))).summable,
      tsum_poisson_coord, tsum_ite_eq]
    simp

/-- **Projection from Poisson counts to Bernoulli open edges**: `openOfCount k` has law
`rateBias (fun e => v * r e)`. -/
theorem poissonExp_comp_openOfCount [DecidableEq E] {v : ℝ} (hv : 0 ≤ v) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (F : (E → Bool) → ℝ) :
    poissonExp v r (fun k => F (openOfCount k)) = bernExp (rateBias fun e => v * r e) F := by
  have hind : ∀ (k : E → ℕ) (x : E → Bool), (if openOfCount k = x then (1 : ℝ) else 0) =
      ∏ e, (if decide (0 < k e) = x e then (1 : ℝ) else 0) := by
    intro k x
    rw [Finset.prod_boole]
    simp [openOfCount, funext_iff]
  have hsplit : ∀ k : E → ℕ,
      F (openOfCount k) = ∑ x, (if openOfCount k = x then (1 : ℝ) else 0) * F x := by
    intro k
    simp [ite_mul]
  have hx : ∀ x : E → Bool, ∑' k : E → ℕ,
      poissonWeight v r k * (if openOfCount k = x then (1 : ℝ) else 0) =
        ∏ e, (if x e then 1 - Real.exp (-(v * r e)) else Real.exp (-(v * r e))) := by
    intro x
    have h := hasSum_fintype_pi_prod
      (fun e n => Real.exp (-(v * r e)) * (v * r e) ^ n / (n.factorial : ℝ) *
        (if decide (0 < n) = x e then (1 : ℝ) else 0))
      (fun e => summable_abs_poisson_indicator (v * r e) (x e))
    have hfun : (fun k : E → ℕ => poissonWeight v r k * (if openOfCount k = x then (1 : ℝ) else 0))
        = fun k => ∏ e, (Real.exp (-(v * r e)) * (v * r e) ^ (k e) / ((k e).factorial : ℝ) *
          (if decide (0 < k e) = x e then (1 : ℝ) else 0)) := by
      funext k
      unfold poissonWeight
      rw [hind k x, Finset.prod_mul_distrib]
    rw [hfun]
    refine h.tsum_eq.trans ?_
    exact Finset.prod_congr rfl fun e _ => tsum_poisson_indicator (v * r e) (x e)
  have hsumm : ∀ x : E → Bool, Summable fun k : E → ℕ =>
      poissonWeight v r k * ((if openOfCount k = x then (1 : ℝ) else 0) * F x) := by
    intro x
    refine Summable.of_norm_bounded ((hasSum_poissonWeight v r).summable.mul_left |F x|)
      fun k => ?_
    have hw := poissonWeight_nonneg hv hr k
    rw [Real.norm_eq_abs]
    split_ifs
    · rw [one_mul, abs_mul, abs_of_nonneg hw]
      exact le_of_eq (mul_comm _ _)
    · rw [zero_mul, mul_zero, abs_zero]
      exact mul_nonneg (abs_nonneg _) hw
  unfold poissonExp bernExp
  simp_rw [hsplit, Finset.mul_sum]
  rw [Summable.tsum_finsetSum (f := fun x k => poissonWeight v r k *
    ((if openOfCount k = x then (1 : ℝ) else 0) * F x)) (s := Finset.univ) (fun x _ => hsumm x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hmul : ∀ k : E → ℕ, poissonWeight v r k * ((if openOfCount k = x then (1 : ℝ) else 0) * F x)
      = (poissonWeight v r k * (if openOfCount k = x then (1 : ℝ) else 0)) * F x :=
    fun k => by ring
  simp_rw [hmul]
  rw [tsum_mul_right, hx x]
  congr 1
  unfold bernWeight
  refine Finset.prod_congr rfl fun e _ => ?_
  cases hxe : x e <;> simp [rateBias_apply]

end ProbabilityTheory
