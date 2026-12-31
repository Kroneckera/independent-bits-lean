/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.ArrivalCount
public import Percolation.Tools.Probability.MarkedPoisson.Marked

/-!
# Successive shifts of exponential waits

On positive sequences with unbounded arrival times the shifts compose and the
counts add. Such sequences have full measure for every positive rate.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- A good inter-arrival sequence: all waits are positive and the arrival times diverge. -/
def GoodSeq (W : ℕ → ℝ) : Prop :=
  (∀ k, 0 < W k) ∧ ∀ M : ℝ, ∃ n : ℕ, M < waitSum (n + 1) W

/-- The partial sums of the residual sequence: `T_{j+1}(shiftAfter L W) = T_{c+j+1}(W) - L`
where `c = countIn L W`. -/
theorem waitSum_shiftAfter (L : ℝ) (W : ℕ → ℝ) (j : ℕ) :
    waitSum (j + 1) (shiftAfter L W) = waitSum (countIn L W + j + 1) W - L := by
  induction j with
  | zero =>
    rw [waitSum_succ 0 (shiftAfter L W), waitSum_zero, zero_add]
    simp [shiftAfter]
  | succ m ih =>
    rw [waitSum_succ (m + 1) (shiftAfter L W), ih]
    have h1 : countIn L W + (m + 1) + 1 = (countIn L W + m + 1) + 1 := by omega
    have h2 : shiftAfter L W (m + 1) = W (countIn L W + m + 1) := by
      change W (countIn L W + 1 + m) = _
      congr 1
      omega
    rw [h2, h1, waitSum_succ (countIn L W + m + 1) W]
    ring

/-- `countIn L W` is the unique `n` with `T_n ≤ L < T_{n+1}`, for a good sequence and `L ≥ 0`. -/
theorem countIn_eq_iff {L : ℝ} {W : ℕ → ℝ} (hW : GoodSeq W) (hL : 0 ≤ L) (n : ℕ) :
    countIn L W = n ↔ waitSum n W ≤ L ∧ L < waitSum (n + 1) W := by
  obtain ⟨hpos, hdiv⟩ := hW
  have hex : ∃ m : ℕ, L < waitSum (m + 1) W := hdiv L
  constructor
  · intro hc
    have hdef : countIn L W = Nat.find hex := by
      unfold countIn
      rw [dite_eq_left hex]
    rw [hdef] at hc
    subst hc
    refine ⟨?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos'
    · rw [h0, waitSum_zero]
      exact hL
    · obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
      rw [hm]
      exact not_lt.1 (Nat.find_min hex (show m < Nat.find hex by omega))
  · rintro ⟨h1, h2⟩
    exact countIn_eq_of_mem hpos ⟨h1, h2⟩

/-- The arrival count of a good sequence at level `0` is zero. -/
theorem countIn_zero_of_goodSeq {W : ℕ → ℝ} (hW : GoodSeq W) : countIn 0 W = 0 :=
  (countIn_eq_iff hW le_rfl 0).2
    ⟨by simp [waitSum], by rw [waitSum_succ 0 W, waitSum_zero, zero_add]; exact hW.1 0⟩

/-- A good sequence stays good after the shift by `L ≥ 0`. -/
theorem goodSeq_shiftAfter {L : ℝ} {W : ℕ → ℝ} (hW : GoodSeq W) (hL : 0 ≤ L) :
    GoodSeq (shiftAfter L W) := by
  obtain ⟨hpos, hdiv⟩ := hW
  have hc := (countIn_eq_iff ⟨hpos, hdiv⟩ hL (countIn L W)).1 rfl
  refine ⟨fun k => ?_, fun M => ?_⟩
  · cases k with
    | zero =>
      change 0 < waitSum (countIn L W + 1) W - L
      linarith [hc.2]
    | succ j =>
      exact hpos _
  · obtain ⟨n, hn⟩ := hdiv (M + L)
    refine ⟨n, ?_⟩
    rw [waitSum_shiftAfter]
    have hmono : waitSum (n + 1) W ≤ waitSum (countIn L W + n + 1) W :=
      waitSum_mono_of_nonneg (fun k => (hpos k).le) (by omega)
    linarith

/-- **Additivity of the arrival count** on a good sequence:
`countIn (L₁ + L₂) W = countIn L₁ W + countIn L₂ (shiftAfter L₁ W)`. -/
theorem countIn_add_eq {L₁ L₂ : ℝ} {W : ℕ → ℝ} (hW : GoodSeq W) (h₁ : 0 ≤ L₁)
    (h₂ : 0 ≤ L₂) :
    countIn (L₁ + L₂) W = countIn L₁ W + countIn L₂ (shiftAfter L₁ W) := by
  have hV := goodSeq_shiftAfter hW h₁
  have hc₁ := (countIn_eq_iff hW h₁ (countIn L₁ W)).1 rfl
  have hc₂ := (countIn_eq_iff hV h₂ (countIn L₂ (shiftAfter L₁ W))).1 rfl
  have key : ∀ c₂ : ℕ, waitSum c₂ (shiftAfter L₁ W) ≤ L₂ →
      L₂ < waitSum (c₂ + 1) (shiftAfter L₁ W) →
      waitSum (countIn L₁ W + c₂) W ≤ L₁ + L₂ ∧
        L₁ + L₂ < waitSum (countIn L₁ W + c₂ + 1) W := by
    intro c₂ h1 h2
    rcases Nat.eq_zero_or_pos c₂ with h0 | hpos
    · subst h0
      rw [waitSum_shiftAfter] at h2
      refine ⟨?_, ?_⟩
      · rw [add_zero]
        linarith [hc₁.1]
      · linarith
    · obtain ⟨j, rfl⟩ : ∃ j, c₂ = j + 1 := ⟨c₂ - 1, by omega⟩
      rw [waitSum_shiftAfter] at h1 h2
      have e1 : countIn L₁ W + (j + 1) = countIn L₁ W + j + 1 := by omega
      rw [e1] at h2 ⊢
      refine ⟨?_, ?_⟩
      · linarith
      · linarith
  exact (countIn_eq_iff hW (add_nonneg h₁ h₂) _).2 (key _ hc₂.1 hc₂.2)

/-- **Composition of shifts** on a good sequence:
`shiftAfter L₂ (shiftAfter L₁ W) = shiftAfter (L₁ + L₂) W`. -/
theorem shiftAfter_add {L₁ L₂ : ℝ} {W : ℕ → ℝ} (hW : GoodSeq W) (h₁ : 0 ≤ L₁)
    (h₂ : 0 ≤ L₂) :
    shiftAfter L₂ (shiftAfter L₁ W) = shiftAfter (L₁ + L₂) W := by
  have hc := countIn_add_eq hW h₁ h₂
  funext k
  cases k with
  | zero =>
    change waitSum (countIn L₂ (shiftAfter L₁ W) + 1) (shiftAfter L₁ W) - L₂ =
      waitSum (countIn (L₁ + L₂) W + 1) W - (L₁ + L₂)
    rw [hc, waitSum_shiftAfter]
    ring
  | succ j =>
    change shiftAfter L₁ W (countIn L₂ (shiftAfter L₁ W) + 1 + j) =
      W (countIn (L₁ + L₂) W + 1 + j)
    rw [hc]
    have e1 : countIn L₂ (shiftAfter L₁ W) + 1 + j =
        (countIn L₂ (shiftAfter L₁ W) + j) + 1 := by omega
    rw [e1]
    change W (countIn L₁ W + 1 + (countIn L₂ (shiftAfter L₁ W) + j)) =
      W (countIn L₁ W + countIn L₂ (shiftAfter L₁ W) + 1 + j)
    congr 1
    omega

/-- The residual sequence after an arrival count of `0` at level `0` is the sequence itself. -/
theorem shiftAfter_zero_of_goodSeq {W : ℕ → ℝ} (hW : GoodSeq W) : shiftAfter 0 W = W := by
  funext k
  cases k with
  | zero =>
    change waitSum (countIn 0 W + 1) W - 0 = W 0
    rw [countIn_zero_of_goodSeq hW]
    simp [waitSum]
  | succ j =>
    change W (countIn 0 W + 1 + j) = W (j + 1)
    rw [countIn_zero_of_goodSeq hW]
    congr 1
    omega

/-- The arrival count is measurable in the sequence (on all sequences). -/
theorem measurable_countIn (L : ℝ) : Measurable fun W : ℕ → ℝ => countIn L W := by
  classical
  let q : (ℕ → ℝ) → ℕ → Prop := fun W N => L < waitSum (N + 1) W ∨
    ∀ n : ℕ, waitSum (n + 1) W ≤ L
  have hex : ∀ W : ℕ → ℝ, ∃ N, q W N := by
    intro W
    by_cases h : ∀ n : ℕ, waitSum (n + 1) W ≤ L
    · exact ⟨0, Or.inr h⟩
    · simp only [not_forall, not_le] at h
      obtain ⟨n, hn⟩ := h
      exact ⟨n, Or.inl hn⟩
  have hm : ∀ N, MeasurableSet {W : ℕ → ℝ | q W N} := by
    intro N
    change MeasurableSet ({W : ℕ → ℝ | L < waitSum (N + 1) W} ∪
      {W : ℕ → ℝ | ∀ n : ℕ, waitSum (n + 1) W ≤ L})
    refine MeasurableSet.union ?_ ?_
    · exact measurableSet_lt measurable_const (measurable_waitSum (N + 1))
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun n =>
        measurableSet_le (measurable_waitSum (n + 1)) measurable_const
  have hfind := measurable_find hex hm
  have heq : (fun W : ℕ → ℝ => countIn L W) = fun W => Nat.find (hex W) := by
    funext W
    unfold countIn
    split_ifs with h
    · symm
      rw [Nat.find_eq_iff (hex W)]
      refine ⟨Or.inl (Nat.find_spec h), fun m hm => not_or.2 ⟨Nat.find_min h hm, ?_⟩⟩
      intro hall
      exact absurd (hall _) (not_le.2 (Nat.find_spec h))
    · simp only [not_exists, not_lt] at h
      symm
      rw [Nat.find_eq_zero (hex W)]
      exact Or.inr h
  rw [heq]
  exact hfind

/-- The residual sequence `shiftAfter L` is measurable in the sequence. -/
theorem measurable_shiftAfter (L : ℝ) : Measurable fun W : ℕ → ℝ => shiftAfter L W := by
  refine measurable_pi_iff.2 fun k => ?_
  have h2 : Measurable fun W : ℕ → ℝ => (W, countIn L W) :=
    measurable_id.prodMk (measurable_countIn L)
  cases k with
  | zero =>
    have hj : Measurable fun p : (ℕ → ℝ) × ℕ => waitSum (p.2 + 1) p.1 :=
      measurable_from_prod_countable_left fun m => measurable_waitSum (m + 1)
    exact (hj.comp h2).sub_const L
  | succ j =>
    have hj : Measurable fun p : (ℕ → ℝ) × ℕ => p.1 (p.2 + 1 + j) :=
      measurable_from_prod_countable_left fun m => measurable_pi_apply (m + 1 + j)
    exact hj.comp h2

/-- The exponential tail: `expMeasure v (Ioi L) = exp (-(v L))` for `L ≥ 0`. -/
theorem expMeasure_Ioi_eq {v L : ℝ} (hv : 0 < v) (hL : 0 ≤ L) :
    expMeasure v (Set.Ioi L) = ENNReal.ofReal (Real.exp (-(v * L))) := by
  have hP : IsProbabilityMeasure (expMeasure v) := isProbabilityMeasure_expMeasure hv
  have hcdf := ofReal_cdf (expMeasure v) L
  rw [cdf_expMeasure_eq hv L, ite_eq_left hL] at hcdf
  have hvL : 0 ≤ v * L := mul_nonneg hv.le hL
  have hq : (0 : ℝ) ≤ 1 - Real.exp (-(v * L)) := by
    have : Real.exp (-(v * L)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← hcdf, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 hq]
  congr 1
  ring

/-- The arrival count at level `L ≥ 0` vanishes exactly when the first wait exceeds `L` or no
arrival at all lies within `L`; the second event is null. -/
private theorem measure_noArrival_zero {v : ℝ} (hv : 0 < v) {L : ℝ} (hL : 0 ≤ L) :
    expSeqLaw v {W : ℕ → ℝ | ∀ n : ℕ, waitSum (n + 1) W ≤ L} = 0 := by
  have hP : IsProbabilityMeasure (expMeasure v) := isProbabilityMeasure_expMeasure hv
  have hPP : IsProbabilityMeasure (expSeqLaw v) := by
    unfold expSeqLaw
    infer_instance
  have hset : {W : ℕ → ℝ | countIn L W = 0} = {W : ℕ → ℝ | L < W 0} ∪
      {W : ℕ → ℝ | ∀ n : ℕ, waitSum (n + 1) W ≤ L} := by
    ext W
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      by_cases hD : ∀ n : ℕ, waitSum (n + 1) W ≤ L
      · exact Or.inr hD
      · left
        simp only [not_forall, not_le] at hD
        have hex : ∃ m : ℕ, L < waitSum (m + 1) W := hD
        have hdef : countIn L W = Nat.find hex := by
          unfold countIn
          rw [dite_eq_left hex]
        rw [hdef] at h
        have hs := Nat.find_spec hex
        rw [h, waitSum_succ 0 W, waitSum_zero, zero_add] at hs
        exact hs
    · rintro (h | h)
      · have hex : ∃ m : ℕ, L < waitSum (m + 1) W := ⟨0, by
          rw [waitSum_succ 0 W, waitSum_zero, zero_add]; exact h⟩
        unfold countIn
        rw [dite_eq_left hex]
        refine Nat.find_eq_zero hex |>.2 ?_
        rw [waitSum_succ 0 W, waitSum_zero, zero_add]
        exact h
      · have hnone : ¬ ∃ m : ℕ, L < waitSum (m + 1) W := by
          rintro ⟨m, hm⟩
          exact absurd (h m) (not_le.2 hm)
        unfold countIn
        rw [dite_eq_right hnone]
  have hmeasD : MeasurableSet {W : ℕ → ℝ | ∀ n : ℕ, waitSum (n + 1) W ≤ L} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n =>
      measurableSet_le (measurable_waitSum (n + 1)) measurable_const
  have hmeasA : MeasurableSet {W : ℕ → ℝ | L < W 0} :=
    measurableSet_lt measurable_const (measurable_pi_apply 0)
  have hdisj : Disjoint {W : ℕ → ℝ | L < W 0} {W : ℕ → ℝ | ∀ n : ℕ, waitSum (n + 1) W ≤ L} := by
    refine Set.disjoint_left.2 fun W h1 h2 => ?_
    have h0 := h2 0
    rw [waitSum_succ 0 W, waitSum_zero, zero_add] at h0
    exact absurd h1 (not_lt.2 h0)
  -- the mass of `{countIn L = 0}` is `exp (-(v L))` by the one-step law
  have hzero : expSeqLaw v {W : ℕ → ℝ | countIn L W = 0} =
      ENNReal.ofReal (Real.exp (-(v * L))) := by
    have hlint := lintegral_countIn_shiftAfter (v := v) (L := L) hv hL
      (g := fun n _ => if n = 0 then (1 : ℝ≥0∞) else 0) (fun n => measurable_const)
    have hL1 : ∫⁻ W, (fun n _ => if n = 0 then (1 : ℝ≥0∞) else 0) (countIn L W) (shiftAfter L W)
        ∂expSeqLaw v = expSeqLaw v {W : ℕ → ℝ | countIn L W = 0} := by
      have hm : MeasurableSet {W : ℕ → ℝ | countIn L W = 0} :=
        measurable_countIn L (measurableSet_singleton 0)
      rw [← lintegral_indicator_one hm]
      refine lintegral_congr fun W => ?_
      by_cases h : countIn L W = 0 <;> simp [h, Set.indicator]
    rw [hL1] at hlint
    rw [hlint]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [hn]
  have hIoi : expSeqLaw v {W : ℕ → ℝ | L < W 0} = ENNReal.ofReal (Real.exp (-(v * L))) := by
    have hmap : (expSeqLaw v).map (fun W : ℕ → ℝ => W 0) = expMeasure v :=
      Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure v) 0
    rw [← expMeasure_Ioi_eq hv hL, ← hmap, Measure.map_apply (measurable_pi_apply 0)
      measurableSet_Ioi]
    rfl
  have hsum : expSeqLaw v {W : ℕ → ℝ | countIn L W = 0} =
      expSeqLaw v {W : ℕ → ℝ | L < W 0} +
        expSeqLaw v {W : ℕ → ℝ | ∀ n : ℕ, waitSum (n + 1) W ≤ L} := by
    rw [hset, measure_union hdisj hmeasD]
  rw [hzero, hIoi] at hsum
  have hle : ENNReal.ofReal (Real.exp (-(v * L))) +
      expSeqLaw v {W : ℕ → ℝ | ∀ n : ℕ, waitSum (n + 1) W ≤ L} ≤
        ENNReal.ofReal (Real.exp (-(v * L))) + 0 := by
    rw [add_zero]
    exact hsum.symm.le
  exact le_antisymm (ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top hle) zero_le

/-- **Almost surely the arrival times diverge**: for `v > 0`, `expSeqLaw v`-a.e. the sequence is
good, that is positive with `∑ W_i = ∞`. -/
theorem ae_goodSeq {v : ℝ} (hv : 0 < v) : ∀ᵐ W ∂expSeqLaw v, GoodSeq W := by
  have hdiv : ∀ᵐ W ∂expSeqLaw v, ∀ m : ℕ, ∃ n : ℕ, (m : ℝ) < waitSum (n + 1) W := by
    rw [ae_all_iff]
    intro m
    rw [ae_iff]
    have h0 := measure_noArrival_zero hv (Nat.cast_nonneg (α := ℝ) m)
    convert h0 using 2
    ext W
    simp only [Set.mem_ofPred_eq, not_exists, not_lt]
  filter_upwards [hdiv, ae_expSeqLaw_pos hv] with W hW hpos
  refine ⟨hpos, fun M => ?_⟩
  obtain ⟨n, hn⟩ := hW ⌈M⌉₊
  exact ⟨n, lt_of_le_of_lt (Nat.le_ceil M) hn⟩

/-! ### Independent uniform marks -/

/-- Infinite sequence of independent `Uniform(0, 1)` marks on `ℕ → ℝ`. -/
noncomputable def unitSeqLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- Prefix projection from `ℕ → ℝ` to `Fin K → ℝ`. -/
def restrictFin (K : ℕ) (W : ℕ → ℝ) : Fin K → ℝ :=
  fun i => W i.val
/-- Residual mark sequence after consuming the first `q` marks. -/
def shiftMarks (q : ℕ) (U : ℕ → ℝ) : ℕ → ℝ :=
  fun i => U (q + i)

/-- The sequence of unit marks has total mass one. -/
instance isProbabilityMeasure_unitSeqLaw : IsProbabilityMeasure unitSeqLaw := by
  unfold unitSeqLaw
  infer_instance

/-- Restricting a sequence reads the original coordinate. -/
@[simp]
theorem restrictFin_apply (n : ℕ) (W : ℕ → ℝ) (i : Fin n) : restrictFin n W i = W i := rfl

/-- Shifting marks skips the first `q` positions. -/
@[simp]
theorem shiftMarks_apply (q : ℕ) (U : ℕ → ℝ) (i : ℕ) : shiftMarks q U i = U (q + i) := rfl

/-- Splitting `unitSeqLaw` at index `q` yields independent `unitCubeMeas q` and `unitSeqLaw`. -/
theorem lintegral_shiftMarks (q : ℕ) {Ψ : (Fin q → ℝ) → (ℕ → ℝ) → ℝ≥0∞}
    (hΨ : Measurable (Function.uncurry Ψ)) :
    ∫⁻ U, Ψ (restrictFin q U) (shiftMarks q U) ∂unitSeqLaw =
      ∫⁻ u : Fin q → ℝ, ∫⁻ U', Ψ u U' ∂unitSeqLaw ∂unitCubeMeas q := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hμ₁ : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; simp⟩
  have : ∀ _ : ℕ, IsProbabilityMeasure μ₁ := fun _ => hμ₁
  have : ∀ _ : Fin q, IsProbabilityMeasure μ₁ := fun _ => hμ₁
  have hiid : iIndepFun (fun (i : ℕ) (U : ℕ → ℝ) => U i) unitSeqLaw :=
    iIndepFun_infinitePi (P := fun _ => μ₁) (X := fun _ => id) (fun _ => measurable_id)
  have hind : iIndep (fun i : ℕ => MeasurableSpace.comap (fun U : ℕ → ℝ => U i) inferInstance)
      unitSeqLaw :=
    (iIndepFun_iff_iIndep (fun _ => inferInstance) (fun i U => U i) unitSeqLaw).1 hiid
  have hle : ∀ i : ℕ, MeasurableSpace.comap (fun U : ℕ → ℝ => U i) inferInstance ≤
      MeasurableSpace.pi := fun i => (measurable_pi_apply i).comap_le
  have hdisj : Disjoint (Set.Iio q) (Set.Ici q) := Set.disjoint_left.2 fun _ h1 h2 =>
    not_lt.2 (Set.mem_Ici.1 h2) (Set.mem_Iio.1 h1)
  have hI := indep_iSup_of_disjoint hle hind hdisj
  have hX : Measurable[⨆ i ∈ Set.Iio q,
      MeasurableSpace.comap (fun U : ℕ → ℝ => U i) inferInstance] (restrictFin q) :=
    @Measurable.of_eval (ℕ → ℝ) (Fin q) (fun _ => ℝ)
      (⨆ i ∈ Set.Iio q, MeasurableSpace.comap (fun U : ℕ → ℝ => U i) inferInstance)
      (fun _ => inferInstance) _ fun i =>
      Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ Set.Iio q) =>
        MeasurableSpace.comap (fun U : ℕ → ℝ => U j) inferInstance) i.val i.isLt)
  have hY : Measurable[⨆ i ∈ Set.Ici q,
      MeasurableSpace.comap (fun U : ℕ → ℝ => U i) inferInstance] (shiftMarks q) :=
    @Measurable.of_eval (ℕ → ℝ) ℕ (fun _ => ℝ)
      (⨆ i ∈ Set.Ici q, MeasurableSpace.comap (fun U : ℕ → ℝ => U i) inferInstance)
      (fun _ => inferInstance) _ fun k =>
      Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ Set.Ici q) =>
        MeasurableSpace.comap (fun U : ℕ → ℝ => U j) inferInstance) (q + k) (Nat.le_add_right q k))
  have hindep : IndepFun (restrictFin q) (shiftMarks q) unitSeqLaw := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hI hX.comap_le) hY.comap_le
  have hm1 : Measurable (restrictFin q) := Measurable.of_eval fun i => measurable_pi_apply i.val
  have hm2 : Measurable (shiftMarks q) := Measurable.of_eval fun k => measurable_pi_apply (q + k)
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).1 hindep
  have hmap1 : unitSeqLaw.map (restrictFin q) = unitCubeMeas q := by
    unfold unitSeqLaw unitCubeMeas
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hm1 (MeasurableSet.univ_pi hs)]
    let S : Finset ℕ := Finset.range q
    let T : ℕ → Set ℝ := fun i => if h : i < q then s ⟨i, h⟩ else Set.univ
    have hpre : restrictFin q ⁻¹' Set.univ.pi s = Set.pi (↑S) T := by
      ext U
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, S, Finset.mem_range, T, restrictFin]
      constructor
      · intro h i hi; simp [hi, h ⟨i, hi⟩]
      · intro h j; simpa [j.isLt] using h j.val j.isLt
    rw [hpre, Measure.infinitePi_pi (fun _ => μ₁)]
    · refine Finset.prod_bij (fun (i : ℕ) (hi : i ∈ S) => (⟨i, Finset.mem_range.1 hi⟩ : Fin q))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Fin.val h)
        (fun j _ => ⟨j.val, Finset.mem_range.2 j.isLt, Fin.ext rfl⟩)
        (fun i hi => by simp [T, Finset.mem_range.1 hi, μ₁])
    · intro i hi; simp [T, Finset.mem_range.1 hi, hs]
  have hmap2 : unitSeqLaw.map (shiftMarks q) = unitSeqLaw :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => μ₁)
      (f := fun k => q + k) (add_right_injective q)
  rw [hmap1, hmap2] at hjoint
  calc ∫⁻ U, Ψ (restrictFin q U) (shiftMarks q U) ∂unitSeqLaw
      = ∫⁻ p, Function.uncurry Ψ p ∂(unitSeqLaw.map (fun U => (restrictFin q U, shiftMarks q U))) :=
        (lintegral_map hΨ (hm1.prodMk hm2)).symm
    _ = ∫⁻ p, Function.uncurry Ψ p ∂((unitCubeMeas q).prod unitSeqLaw) := by rw [hjoint]
    _ = ∫⁻ u, ∫⁻ U', Ψ u U' ∂unitSeqLaw ∂unitCubeMeas q := lintegral_prod _ hΨ.aemeasurable

/-- Combined single-road memorylessness with independent `Uniform(0, 1)` marks. -/
theorem lintegral_countIn_shiftAfter_marks {v L : ℝ} (hv : 0 < v) (hL : 0 ≤ L)
    (Φ : ∀ q : ℕ, (Fin q → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞)
    (hΦ : ∀ q : ℕ, Measurable (fun p : (Fin q → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) => Φ q p.1 p.2.1 p.2.2)) :
    ∫⁻ W, ∫⁻ U, Φ (countIn L W) (restrictFin (countIn L W) U) (shiftAfter L W)
        (shiftMarks (countIn L W) U) ∂unitSeqLaw ∂expSeqLaw v =
      ∑' q : ℕ, ENNReal.ofReal (Real.exp (-(v * L)) * (v * L) ^ q / q.factorial) *
        ∫⁻ u : Fin q → ℝ, ∫⁻ W', ∫⁻ U', Φ q u W' U' ∂unitSeqLaw ∂expSeqLaw v ∂unitCubeMeas q := by
  have : IsProbabilityMeasure (expMeasure v) := isProbabilityMeasure_expMeasure hv
  have : IsProbabilityMeasure (expSeqLaw v) := by unfold expSeqLaw; infer_instance
  let G : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun q W' =>
    ∫⁻ U, Φ q (restrictFin q U) W' (shiftMarks q U) ∂unitSeqLaw
  have hG : ∀ q : ℕ, Measurable (G q) := fun q => by
    have hm1 : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
        (restrictFin q p.2, (p.1, shiftMarks q p.2))) :=
      ((Measurable.of_eval fun i : Fin q => measurable_pi_apply i.val).comp
        measurable_snd).prodMk (measurable_fst.prodMk
          ((Measurable.of_eval fun k => measurable_pi_apply (q + k)).comp measurable_snd))
    have hm : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
        Φ q (restrictFin q p.2) p.1 (shiftMarks q p.2)) :=
      (hΦ q).comp hm1
    exact hm.lintegral_prod_right'
  have hstep := lintegral_countIn_shiftAfter hv hL hG
  change ∫⁻ W, G (countIn L W) (shiftAfter L W) ∂expSeqLaw v = _
  rw [hstep]
  refine tsum_congr fun q => ?_
  congr 1
  have hinner : ∀ W' : ℕ → ℝ, G q W' =
      ∫⁻ u : Fin q → ℝ, ∫⁻ U', Φ q u W' U' ∂unitSeqLaw ∂unitCubeMeas q := fun W' => by
    have hm : Measurable (Function.uncurry fun (u : Fin q → ℝ) (U' : ℕ → ℝ) => Φ q u W' U') :=
      (hΦ q).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact lintegral_shiftMarks q hm
  simp_rw [hinner]
  have hm3 : Measurable (fun p : (ℕ → ℝ) × (Fin q → ℝ) => ∫⁻ U', Φ q p.2 p.1 U' ∂unitSeqLaw) := by
    have hm : Measurable (fun r : ((ℕ → ℝ) × (Fin q → ℝ)) × (ℕ → ℝ) =>
        Φ q r.1.2 r.1.1 r.2) :=
      (hΦ q).comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact hm.lintegral_prod_right'
  exact lintegral_lintegral_swap hm3.aemeasurable

end ProbabilityTheory
