/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.ArrivalShift
public import Percolation.Tools.Probability.ExpProductDensity

/-!
# A score bound for events determined by a prefix

For an event determined on good sequences by the first `m` waits, the derivative
of its probability has absolute value at most `√m / (2 v)` at positive rate `v`.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- Cauchy–Schwarz `2 c |∫ g T| ≤ c ^ 2 ∫ g ^ 2 + ∫ T ^ 2`, from `∫ (c g ± T) ^ 2 ≥ 0`. -/
private theorem expProduct_cs_abstract {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g T : Ω → ℝ} (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hgT : Integrable (fun x => g x * T x) μ) (hT2 : Integrable (fun x => T x ^ 2) μ)
    {c : ℝ} :
    2 * c * |∫ x, g x * T x ∂μ| ≤ c ^ 2 * ∫ x, g x ^ 2 ∂μ + ∫ x, T x ^ 2 ∂μ := by
  have expand : ∀ σ : ℝ, ∫ x, (c * g x + σ * T x) ^ 2 ∂μ =
      c ^ 2 * ∫ x, g x ^ 2 ∂μ + 2 * c * σ * ∫ x, g x * T x ∂μ + σ ^ 2 * ∫ x, T x ^ 2 ∂μ := by
    intro σ
    have e : (fun x => (c * g x + σ * T x) ^ 2) =
        fun x => c ^ 2 * g x ^ 2 + 2 * c * σ * (g x * T x) + σ ^ 2 * T x ^ 2 := by
      funext x
      ring
    have i1 : Integrable (fun x => c ^ 2 * g x ^ 2 + 2 * c * σ * (g x * T x)) μ :=
      (hg2.const_mul (c ^ 2)).add (hgT.const_mul (2 * c * σ))
    have i2 : Integrable (fun x => σ ^ 2 * T x ^ 2) μ := hT2.const_mul (σ ^ 2)
    have i3 : Integrable (fun x => c ^ 2 * g x ^ 2) μ := hg2.const_mul (c ^ 2)
    have i4 : Integrable (fun x => 2 * c * σ * (g x * T x)) μ := hgT.const_mul (2 * c * σ)
    rw [e, integral_add i1 i2, integral_add i3 i4, integral_const_mul, integral_const_mul,
      integral_const_mul]
  have h1 : 0 ≤ ∫ x, (c * g x + 1 * T x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have h2 : 0 ≤ ∫ x, (c * g x + (-1) * T x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [expand] at h1 h2
  rcases le_total 0 (∫ x, g x * T x ∂μ) with hI | hI
  · rw [abs_of_nonneg hI]
    linarith
  · rw [abs_of_nonpos hI]
    linarith

/-- Score bound: `|∫_B T dμ| ≤ √n / (2 v)` for a centred `T` with `∫ T ^ 2 = n / v ^ 2`. -/
private theorem expProduct_indicator_cs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : Set Ω} (hB : MeasurableSet B) {T : Ω → ℝ}
    (hT : MemLp T 2 μ) (hT0 : ∫ x, T x ∂μ = 0) {n v : ℝ} (hn1 : 1 ≤ n) (hv : 0 < v)
    (hT2 : ∫ x, T x ^ 2 ∂μ = n / v ^ 2) :
    |∫ x, B.indicator T x ∂μ| ≤ √n / (2 * v) := by
  have hTi : Integrable T μ := hT.integrable one_le_two
  have hBi : Integrable (B.indicator T) μ := hTi.indicator hB
  have hI1 : ∫ x, B.indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real B :=
    integral_indicator_one hB
  set p := μ.real B with hp
  have hg2 : (fun x => (B.indicator (fun _ => (1 : ℝ)) x - p) ^ 2) =
      fun x => (1 - 2 * p) * B.indicator (fun _ => (1 : ℝ)) x + p ^ 2 := by
    funext x
    by_cases hx : x ∈ B
    · simp only [Set.indicator_of_mem hx]
      ring
    · simp only [Set.indicator_of_notMem hx]
      ring
  have hgT : (fun x => (B.indicator (fun _ => (1 : ℝ)) x - p) * T x) =
      fun x => B.indicator T x - p * T x := by
    funext x
    by_cases hx : x ∈ B
    · simp only [Set.indicator_of_mem hx]
      ring
    · simp only [Set.indicator_of_notMem hx]
      ring
  have hind1 : Integrable (B.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hB
  have hg2i : Integrable (fun x => (B.indicator (fun _ => (1 : ℝ)) x - p) ^ 2) μ := by
    rw [hg2]
    exact (hind1.const_mul (1 - 2 * p)).add (integrable_const _)
  have hgTi : Integrable (fun x => (B.indicator (fun _ => (1 : ℝ)) x - p) * T x) μ := by
    rw [hgT]
    exact hBi.sub (hTi.const_mul p)
  have hG : ∫ x, (B.indicator (fun _ => (1 : ℝ)) x - p) ^ 2 ∂μ = p - p ^ 2 := by
    rw [hg2, integral_add (hind1.const_mul (1 - 2 * p)) (integrable_const _), integral_const_mul,
      hI1, integral_const]
    simp only [probReal_univ, smul_eq_mul]
    ring
  have hGT : ∫ x, (B.indicator (fun _ => (1 : ℝ)) x - p) * T x ∂μ = ∫ x, B.indicator T x ∂μ := by
    rw [hgT, integral_sub hBi (hTi.const_mul p), integral_const_mul, hT0, mul_zero, sub_zero]
  have hcs := expProduct_cs_abstract (μ := μ) (g := fun x => B.indicator (fun _ => (1 : ℝ)) x - p)
    (T := T) hg2i hgTi hT.integrable_sq (c := 2 * √n / v)
  have hs2 : √n ^ 2 = n := Real.sq_sqrt (by linarith)
  have hs0 : 0 < √n := Real.sqrt_pos.2 (by linarith)
  rw [hGT, hG, hT2] at hcs
  set s := √n with hs
  set d := |∫ x, B.indicator T x ∂μ| with hd
  have hpq : p - p ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hq : (2 * s / v) ^ 2 * (p - p ^ 2) ≤ (2 * s / v) ^ 2 * (1 / 4) :=
    mul_le_mul_of_nonneg_left hpq (sq_nonneg _)
  have hn' : n = s ^ 2 := hs2.symm
  rw [hn'] at hcs
  have e4 : (2 * s / v) ^ 2 * (1 / 4) = s ^ 2 / v ^ 2 := by
    field_simp
    ring
  have key : 2 * (2 * s / v) * d ≤ 2 * (s ^ 2 / v ^ 2) := by
    linarith
  have key2 : 4 * s * d * v ≤ 2 * s ^ 2 := by
    have h := mul_le_mul_of_nonneg_right key (sq_nonneg v)
    have e1 : 2 * (2 * s / v) * d * v ^ 2 = 4 * s * d * v := by
      field_simp
      ring
    have e2 : 2 * (s ^ 2 / v ^ 2) * v ^ 2 = 2 * s ^ 2 := by
      field_simp
    linarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * v)]
  nlinarith [key2, hs0]

/-- The sequence obtained from `x : range m → ℝ` by padding with `1` beyond `m`. -/
private noncomputable def expProduct_ext (m : ℕ) (x : ↥(Finset.range m) → ℝ) : ℕ → ℝ :=
  fun k => if h : k ∈ Finset.range m then x ⟨k, h⟩ else 1

/-- The padded sequence of a positive family is a good inter-arrival sequence. -/
private theorem expProduct_ext_good (m : ℕ) (x : ↥(Finset.range m) → ℝ) (hx : ∀ i, 0 < x i) :
    GoodSeq (expProduct_ext m x) := by
  have hpos : ∀ k, 0 < expProduct_ext m x k := by
    intro k
    unfold expProduct_ext
    split_ifs
    · exact hx _
    · exact one_pos
  refine ⟨hpos, fun M => ⟨⌈M⌉₊ + m, ?_⟩⟩
  have hsub : Finset.Ico m (⌈M⌉₊ + m + 1) ⊆ Finset.range (⌈M⌉₊ + m + 1) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_range]
    omega
  have hone : ∀ k ∈ Finset.Ico m (⌈M⌉₊ + m + 1), expProduct_ext m x k = 1 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hnot : k ∉ Finset.range m := by
      rw [Finset.mem_range]
      omega
    simp [expProduct_ext, hnot]
  have hcard : ∑ k ∈ Finset.Ico m (⌈M⌉₊ + m + 1), expProduct_ext m x k = (⌈M⌉₊ : ℝ) + 1 := by
    rw [Finset.sum_congr rfl hone, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have h1 : ⌈M⌉₊ + m + 1 - m = ⌈M⌉₊ + 1 := by omega
    rw [h1]
    push_cast
    ring
  have hle : ∑ k ∈ Finset.Ico m (⌈M⌉₊ + m + 1), expProduct_ext m x k ≤
      ∑ k ∈ Finset.range (⌈M⌉₊ + m + 1), expProduct_ext m x k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => (hpos k).le
  have hM : M < (⌈M⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil M]
  change M < ∑ k ∈ Finset.range (⌈M⌉₊ + m + 1), expProduct_ext m x k
  linarith

/-- `expProduct_ext` is measurable as a map into sequences. -/
private theorem expProduct_ext_measurable (m : ℕ) : Measurable (expProduct_ext m) := by
  refine Measurable.of_eval fun k => ?_
  by_cases h : k ∈ Finset.range m
  · have e : (fun x : ↥(Finset.range m) → ℝ => expProduct_ext m x k) = fun x => x ⟨k, h⟩ := by
      funext x
      simp [expProduct_ext, h]
    rw [e]
    exact measurable_pi_apply _
  · have e : (fun x : ↥(Finset.range m) → ℝ => expProduct_ext m x k) = fun _ => 1 := by
      funext x
      simp [expProduct_ext, h]
    rw [e]
    exact measurable_const

/-- The set of positive families whose padding lies in `A`. -/
private theorem expProduct_measurableSet_B {m : ℕ} {A : Set (ℕ → ℝ)} (hAm : MeasurableSet A) :
    MeasurableSet {x : ↥(Finset.range m) → ℝ | (∀ i, 0 < x i) ∧ expProduct_ext m x ∈ A} := by
  have h1 : MeasurableSet {x : ↥(Finset.range m) → ℝ | ∀ i, 0 < x i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  exact h1.inter (hAm.preimage (expProduct_ext_measurable m))

/-- Membership of a good sequence in `A` is decided by its first `m` coordinates. -/
private theorem expProduct_mem_iff {m : ℕ} {A : Set (ℕ → ℝ)}
    (hdep : ∀ W₁ W₂, GoodSeq W₁ → GoodSeq W₂ → (∀ i < m, W₁ i = W₂ i) → (W₁ ∈ A ↔ W₂ ∈ A))
    {W : ℕ → ℝ} (hW : GoodSeq W) :
    W ∈ A ↔ ((∀ i : ↥(Finset.range m), 0 < (Finset.range m).restrict W i) ∧
      expProduct_ext m ((Finset.range m).restrict W) ∈ A) := by
  have hpos : ∀ i : ↥(Finset.range m), 0 < (Finset.range m).restrict W i := fun i => hW.1 _
  have hgood := expProduct_ext_good m ((Finset.range m).restrict W) hpos
  have hagree : ∀ i < m, W i = expProduct_ext m ((Finset.range m).restrict W) i := by
    intro i hi
    have h : i ∈ Finset.range m := Finset.mem_range.2 hi
    simp [expProduct_ext, h, Finset.restrict]
  have hiff := hdep W _ hW hgood hagree
  exact ⟨fun h => ⟨hpos, hiff.1 h⟩, fun h => hiff.2 h.2⟩

/-- Reduction of `expSeqLaw u` to the finite product on `range m`. -/
private theorem expProduct_real_expSeqLaw {m : ℕ} {A : Set (ℕ → ℝ)} (hAm : MeasurableSet A)
    (hdep : ∀ W₁ W₂, GoodSeq W₁ → GoodSeq W₂ → (∀ i < m, W₁ i = W₂ i) → (W₁ ∈ A ↔ W₂ ∈ A))
    {u : ℝ} (hu : 0 < u) :
    (expSeqLaw u).real A = (Measure.pi fun _ : ↥(Finset.range m) => expMeasure u).real
      {x : ↥(Finset.range m) → ℝ | (∀ i, 0 < x i) ∧ expProduct_ext m x ∈ A} := by
  have hBm := expProduct_measurableSet_B (m := m) hAm
  have hres : Measurable ((Finset.range m).restrict (π := fun _ : ℕ => ℝ)) :=
    Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)
  have : IsProbabilityMeasure (expMeasure u) := isProbabilityMeasure_expMeasure hu
  have hmap : (expSeqLaw u).map (Finset.range m).restrict =
      Measure.pi fun _ : ↥(Finset.range m) => expMeasure u :=
    Measure.infinitePi_map_restrict (fun _ : ℕ => expMeasure u)
  rw [← hmap, measureReal_def, measureReal_def, Measure.map_apply hres hBm]
  congr 1
  refine measure_congr ?_
  filter_upwards [ae_goodSeq hu] with W hW
  exact expProduct_mem_iff hdep hW

/-- The derivative of the score density at `v` and its bound `√card / (2 v)`. -/
private theorem expProduct_core {ι : Type*} [Fintype ι] (hk : 1 ≤ Fintype.card ι) {v : ℝ}
    (hv : 0 < v)
    [IsProbabilityMeasure (expMeasure v)] {B : Set (ι → ℝ)} (hB : MeasurableSet B) :
    HasDerivAt (fun u => ∫ x, B.indicator (expProductDensity u v) x
      ∂(Measure.pi fun _ : ι => expMeasure v))
      (∫ x, B.indicator (fun x => (Fintype.card ι : ℝ) / v - ∑ i, x i) x
        ∂(Measure.pi fun _ : ι => expMeasure v)) v ∧
    |∫ x, B.indicator (fun x => (Fintype.card ι : ℝ) / v - ∑ i, x i) x
        ∂(Measure.pi fun _ : ι => expMeasure v)| ≤ √(Fintype.card ι : ℝ) / (2 * v) := by
  refine ⟨expProduct_hasDerivAt_integral hv hB, ?_⟩
  have hSm : MemLp (fun x : ι → ℝ => ∑ i, x i) 2 (Measure.pi fun _ : ι => expMeasure v) :=
    memLp_finsetSum Finset.univ fun i _ => expProduct_memLp_coord hv i
  have hTm : MemLp (fun x : ι → ℝ => (Fintype.card ι : ℝ) / v - ∑ i, x i) 2
      (Measure.pi fun _ : ι => expMeasure v) :=
    (memLp_const _).sub hSm
  have hT0 : ∫ x, ((Fintype.card ι : ℝ) / v - ∑ i, x i)
      ∂(Measure.pi fun _ : ι => expMeasure v) = 0 := by
    rw [integral_sub (integrable_const _) (hSm.integrable one_le_two), integral_const,
      expProduct_integral_sum hv]
    simp
  have hk1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hk
  exact expProduct_indicator_cs hB hTm hT0 hk1 hv (expProduct_integral_sq_dev hv)

/-- **Score Cauchy–Schwarz derivative bound for `m` exponential waits**: if `m ≥ 1` and
`A : Set (ℕ → ℝ)` is measurable and depends on `W` only through the first `m` coordinates
`W 0, ..., W (m - 1)` on `GoodSeq W`, then `u ↦ (expSeqLaw u).real A` is differentiable at every
`v > 0` with derivative bounded in magnitude by `√m / (2 * v)`. -/
theorem expSeqLaw_prob_deriv_le {m : ℕ} (hm : 1 ≤ m) {A : Set (ℕ → ℝ)}
    (hAm : MeasurableSet A)
    (hdep : ∀ W₁ W₂, GoodSeq W₁ → GoodSeq W₂ → (∀ i < m, W₁ i = W₂ i) → (W₁ ∈ A ↔ W₂ ∈ A))
    {v : ℝ} (hv : 0 < v) :
    ∃ d : ℝ, HasDerivAt (fun u => (expSeqLaw u).real A) d v ∧
      |d| ≤ √(m : ℝ) / (2 * v) := by
  have : IsProbabilityMeasure (expMeasure v) := isProbabilityMeasure_expMeasure hv
  have hk : 1 ≤ Fintype.card ↥(Finset.range m) := by
    rw [Fintype.card_coe, Finset.card_range]
    exact hm
  obtain ⟨hderiv, hbound⟩ := expProduct_core hk hv (expProduct_measurableSet_B (m := m) hAm)
  refine ⟨_, hderiv.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhds (by linarith : v / 2 < v) (by linarith : v < 3 * v / 2)]
      with u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have : IsProbabilityMeasure (expMeasure u) := isProbabilityMeasure_expMeasure hu0
    rw [expProduct_real_expSeqLaw hAm hdep hu0,
      expProduct_real_density hu0 hv (expProduct_measurableSet_B (m := m) hAm)]
  · rw [Fintype.card_coe, Finset.card_range] at hbound ⊢
    exact hbound

end ProbabilityTheory
