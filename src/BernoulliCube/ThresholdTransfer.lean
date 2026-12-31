/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ThresholdTransfer.Extremal
public import BernoulliCube.ThresholdTransfer.Integral

/-!
# From deterministic levels to a random threshold

If `S` admits a majorant of uniformly bounded variance at each level of a nonnegative function
`L`, one can pay for the variance of `S` in terms of the mean of `L`. The lower tail follows by
integrating a quadratic test; a single majorant at nine times the mean then controls the upper
tail. Both conclusions allow deterministic coordinates. See `GUIDE.md` §17.
-/

@[expose] public section

open Filter Finset MeasureTheory Topology

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
  {S L T : (ι → Bool) → ℝ} {c : ℝ}

/-- At every positive level `s`, a majorant of `S` agrees with it where `L ≤ s` and has
variance at most `c * s` under **every** product law. -/
def HasLevelMajorants (S L : (ι → Bool) → ℝ) (c : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → ∃ T : (ι → Bool) → ℝ, S ≤ T ∧ (∀ ω, L ω ≤ s → T ω = S ω) ∧
    ∀ q : ι → ℝ, IsBias q → bernCov q T T ≤ c * s

/-- Increasing either the threshold function or the variance allowance preserves the property. -/
theorem HasLevelMajorants.mono {L' : (ι → Bool) → ℝ} {c' : ℝ} (h : HasLevelMajorants S L c)
    (hL : L ≤ L') (hc : c ≤ c') : HasLevelMajorants S L' c' := by
  intro s hs
  obtain ⟨T, hST, he, hv⟩ := h s hs
  exact ⟨T, hST, fun ω hω => he ω ((hL ω).trans hω), fun q hq =>
    (hv q hq).trans (mul_le_mul_of_nonneg_right hc hs.le)⟩

open ThresholdTransfer

private theorem bernExp_kernel_nonpos (hp : IsBias p) (hc : 0 < c)
    (h : HasLevelMajorants S L c) {u : ℝ} (hu : 0 < u) :
    bernExp p (fun ω => kernel (bernExp p S - S ω) (√(c * L ω)) u) ≤ 0 := by
  obtain ⟨T, hST, he, hv⟩ := h (u ^ 2 / c) (by positivity)
  let Y := fun ω => bernExp p S - T ω
  have hmean : bernExp p Y ≤ 3 * u / 2 + u := by
    dsimp only [Y]
    rw [bernExp_sub, bernExp_const]
    exact (sub_nonpos.mpr (bernExp_mono hp hST)).trans (by positivity)
  have hvar (q : ι → ℝ) (hq : IsBias q) : bernCov q Y Y ≤ u ^ 2 := by
    simp only [Y, bernCov_sub_left, bernCov_sub_right, bernCov_const_left, bernCov_const_right,
      zero_sub, neg_neg]
    exact (hv q hq).trans_eq (mul_div_cancel₀ _ hc.ne')
  have hquad := bernExp_posPart_quad_le_zero hp hu.le hmean hvar
  have hd := div_nonpos_of_nonpos_of_nonneg hquad hu.le
  rw [← bernExp_div_const] at hd
  refine (bernExp_mono hp fun ω => kernel_le hu (sub_le_sub_left (hST ω) _) fun hlu => ?_).trans hd
  rw [he ω ((le_div_iff₀' hc).mpr ((Real.sqrt_le_iff.mp hlu).2))]

private theorem lower_tail_of_pos (hp : IsBias p) (hL : ∀ ω, 0 < L ω) (hc : 0 < c)
    (h : HasLevelMajorants S L c) :
    bernExp p (fun ω => max (bernExp p S - S ω) 0 ^ 2) ≤ 49 * c * bernExp p L := by
  let Y := fun ω => bernExp p S - S ω
  let r := fun ω => 2 * Y ω / 3
  let R := max 0 (univ.sup' univ_nonempty r)
  have hR : 0 ≤ R := le_max_left _ _
  let F := fun u ω => kernel (Y ω) (√(c * L ω)) u
  have hi (ω) := integral_kernel (Real.sqrt_pos.mpr (mul_pos hc (hL ω))) hR
    (show 2 * Y ω / 3 ≤ R from (le_sup' r (mem_univ ω)).trans (le_max_right _ _))
  have hint (ω) : IntervalIntegrable (fun u => F u ω) volume 0 R := (hi ω).1
  have hu : bernExp p (fun ω => ∫ u in 0..R, F u ω) ≤ 0 := by
    rw [bernExp_intervalIntegral p hint]
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_mono_on_of_le_Ioo hR (intervalIntegrable_bernExp p hint)
        (intervalIntegrable_const (c := (0 : ℝ))) fun u hu => bernExp_kernel_nonpos hp hc h hu.1
  have hl : bernExp p (fun ω => 81 / 8 * (max (Y ω) 0 ^ 2 / 49 - c * L ω)) ≤ 0 := by
    refine (bernExp_mono hp fun ω => ?_).trans hu
    simpa only [Real.sq_sqrt (mul_pos hc (hL ω)).le] using (hi ω).2
  rw [bernExp_const_mul, bernExp_sub, bernExp_div_const, bernExp_const_mul] at hl
  change bernExp p (fun ω => max (Y ω) 0 ^ 2) ≤ _
  linarith only [hl]

/-- The lower-tail second moment is at most `49 c E L`. -/
theorem bernExp_posPart_sub_sq_le_of_thresholdTransfer (hp : IsBias p) (hL : 0 ≤ L)
    (hc : 0 ≤ c) (h : HasLevelMajorants S L c) :
    bernExp p (fun ω => max (bernExp p S - S ω) 0 ^ 2) ≤ 49 * c * bernExp p L := by
  have ht : Tendsto (fun ε => 49 * (c + ε) * (bernExp p L + ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (49 * c * bernExp p L)) := by
    simpa only [ContinuousWithinAt, add_zero] using (show Continuous
      (fun ε : ℝ => 49 * (c + ε) * (bernExp p L + ε)) by fun_prop).continuousWithinAt
        (s := Set.Ioi 0) (x := 0)
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hm : HasLevelMajorants S (fun ω => L ω + ε) (c + ε) :=
    h.mono (fun _ => le_add_of_nonneg_right hε.le) (le_add_of_nonneg_right hε.le)
  have h' := lower_tail_of_pos hp (fun ω => add_pos_of_nonneg_of_pos (hL ω) hε)
    (add_pos_of_nonneg_of_pos hc hε) hm
  rwa [bernExp_add, bernExp_const] at h'

private theorem bernExp_on_small_event (hp : IsBias p) {A : Set (ι → Bool)}
    (hA : bernProb p A ≤ 1 / 9) {f : (ι → Bool) → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : bernExp p (fun ω => f ω ^ 2) ≤ b ^ 2) :
    bernExp p (fun ω => A.indicator 1 ω * f ω) ≤ b / 3 := by
  have hsq : bernExp p (fun ω => A.indicator 1 ω ^ 2) = bernProb p A := by
    rw [bernProb_def]
    exact bernExp_congr p fun x => by by_cases hx : x ∈ A <;> simp [hx]
  have hCS := bernExp_mul_le_sqrt_mul_sqrt hp (A.indicator 1) f
  rw [hsq] at hCS
  have h1 : √(bernProb p A) ≤ 1 / 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, hA.trans (by norm_num)⟩
  have h2 : √(bernExp p fun ω => f ω ^ 2) ≤ b := Real.sqrt_le_iff.mpr ⟨hb, hf⟩
  calc bernExp p (fun ω => A.indicator 1 ω * f ω)
      ≤ √(bernProb p A) * √(bernExp p fun ω => f ω ^ 2) := hCS
    _ ≤ 1 / 3 * b := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by norm_num)
    _ = b / 3 := by ring

private theorem mean_gap_sq_le (hp : IsBias p) (hST : S ≤ T) {A : Set (ι → Bool)}
    (he : ∀ ω ∉ A, T ω = S ω) (hA : bernProb p A ≤ 1 / 9) {v : ℝ} (hv : 0 ≤ v)
    (hl : bernExp p (fun ω => max (bernExp p S - S ω) 0 ^ 2) ≤ 49 * v)
    (ht : bernCov p T T ≤ 9 * v) : (bernExp p T - bernExp p S) ^ 2 ≤ 225 / 16 * v := by
  set d := bernExp p T - bernExp p S with hd
  have hd0 : 0 ≤ d := by rw [hd]; exact sub_nonneg.mpr (bernExp_mono hp hST)
  have hpt : ∀ ω, T ω - S ω ≤ d * A.indicator 1 ω + A.indicator 1 ω * max (bernExp p S - S ω) 0 +
      A.indicator 1 ω * (T ω - bernExp p T) := by
    intro ω
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, Pi.one_apply, one_mul, mul_one]
      linarith only [hd, le_max_left (bernExp p S - S ω) 0]
    · rw [Set.indicator_of_notMem hω, he ω hω]
      simp
  have hX : bernExp p (fun ω => A.indicator 1 ω * max (bernExp p S - S ω) 0) ≤ 7 * √v / 3 := by
    have h7 : (7 * √v) ^ 2 = 49 * v := by rw [mul_pow, Real.sq_sqrt hv]; norm_num
    exact bernExp_on_small_event hp hA (by positivity) (hl.trans_eq h7.symm)
  have hY : bernExp p (fun ω => A.indicator 1 ω * (T ω - bernExp p T)) ≤ 3 * √v / 3 := by
    have h9 : (3 * √v) ^ 2 = 9 * v := by rw [mul_pow, Real.sq_sqrt hv]; norm_num
    have hT2 : bernExp p (fun ω => (T ω - bernExp p T) ^ 2) ≤ (3 * √v) ^ 2 :=
      (le_of_eq (bernCov_self_eq_bernExp_sub_sq p T).symm).trans (ht.trans_eq h9.symm)
    exact bernExp_on_small_event hp hA (by positivity) hT2
  have hstep : d ≤ d * bernProb p A + 7 * √v / 3 + 3 * √v / 3 := by
    calc d = bernExp p (fun ω => T ω - S ω) := by rw [bernExp_sub, hd]
      _ ≤ bernExp p (fun ω => d * A.indicator 1 ω + A.indicator 1 ω * max (bernExp p S - S ω) 0 +
            A.indicator 1 ω * (T ω - bernExp p T)) := bernExp_mono hp hpt
      _ = d * bernProb p A + bernExp p (fun ω => A.indicator 1 ω * max (bernExp p S - S ω) 0) +
            bernExp p (fun ω => A.indicator 1 ω * (T ω - bernExp p T)) := by
          rw [bernExp_add, bernExp_add, bernExp_const_mul, bernProb_def]
      _ ≤ _ := add_le_add (add_le_add le_rfl hX) hY
  have hP : d * bernProb p A ≤ d * (1 / 9) := mul_le_mul_of_nonneg_left hA hd0
  have hd15 : d ≤ 15 / 4 * √v := by linarith only [hstep, hP]
  have hsv : √v * √v = v := Real.mul_self_sqrt hv
  calc d ^ 2 = d * d := sq d
    _ ≤ 15 / 4 * √v * (15 / 4 * √v) := mul_self_le_mul_self hd0 hd15
    _ = 225 / 16 * v := by linear_combination (225 / 16 : ℝ) * hsv

private theorem variance_split (hp : IsBias p) (hST : S ≤ T) :
    bernCov p S S ≤ bernExp p (fun ω => max (bernExp p S - S ω) 0 ^ 2) +
      (bernCov p T T + (bernExp p T - bernExp p S) ^ 2) := by
  rw [bernCov_self_eq_bernExp_sub_sq p S, ← bernExp_sub_sq_eq, ← bernExp_add]
  refine bernExp_mono hp fun ω => ?_
  rcases le_total (bernExp p S) (S ω) with h | h
  · exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_right (hST ω) _) 2).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  · rw [max_eq_left (sub_nonneg.mpr h), sub_sq_comm (S ω)]
    exact le_add_of_nonneg_right (sq_nonneg _)

private theorem variance_of_level (hp : IsBias p) (hL : 0 ≤ L) (hc : 0 ≤ c)
    (h : HasLevelMajorants S L c) {t : ℝ} (ht : bernExp p L < t) :
    bernCov p S S ≤ 1153 / 16 * c * t := by
  have ht0 : 0 < t := (bernExp_nonneg hp hL).trans_lt ht
  obtain ⟨T, hST, he, hv⟩ := h (9 * t) (by positivity)
  have hA : bernProb p {ω | 9 * t < L ω} ≤ 1 / 9 := by
    refine (bernProb_mono hp (A := {ω | 9 * t < L ω}) (B := {ω | 9 * t ≤ L ω})
      (fun ω (hω : 9 * t < L ω) => hω.le)).trans
      ((bernProb_le_bernExp_div hp hL (show 0 < 9 * t by positivity)).trans ?_)
    rw [div_le_iff₀ (by positivity)]
    linarith only [ht]
  have hl := (bernExp_posPart_sub_sq_le_of_thresholdTransfer hp hL hc h).trans
    (mul_le_mul_of_nonneg_left ht.le (show 0 ≤ 49 * c by positivity))
  rw [mul_assoc] at hl
  have ht' : bernCov p T T ≤ 9 * (c * t) := (hv p hp).trans_eq (by ring)
  have hd := mean_gap_sq_le hp hST (fun ω hω => he ω (not_lt.mp hω)) hA
    (mul_nonneg hc ht0.le) hl ht'
  exact (variance_split hp hST).trans ((add_le_add hl (add_le_add ht' hd)).trans_eq (by ring))

/-- Transfer the uniform variance bound for level majorants to the original function. -/
theorem HasLevelMajorants.bernCov_self_le (hp : IsBias p) (hL : 0 ≤ L) (hc : 0 ≤ c)
    (h : HasLevelMajorants S L c) : bernCov p S S ≤ 1153 / 16 * c * bernExp p L := by
  refine ge_of_tendsto (f := fun t => 1153 / 16 * c * t) (x := 𝓝[>] (bernExp p L))
    (continuous_const.mul continuous_id).continuousWithinAt ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using variance_of_level hp hL hc h ht

end BernoulliCube
