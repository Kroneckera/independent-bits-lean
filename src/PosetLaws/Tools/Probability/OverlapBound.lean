/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Probability.ConditionalAngle
public import PosetLaws.Tools.Probability.PenaltyProjection

/-!
# Two increasing events whose union is the intersection of two others

Let `P`, `Q`, `B`, `D` be increasing events of independent bits with biases in `(0, 1)`, with
`B ∪ D = P ∩ Q`, and let `P` and `Q` be nearly independent. Write `p`, `q`, `b`, `d` for their
probabilities. Then up to small errors
`(p q - b) (p q - d) ≤ (A b (p q - b) + C d (p q - d)) / 2` for all `A, C > 0` with
`A C ≥ 1 - p` and `A C ≥ 1 - q` (`exists_overlap_quadratic`). With the best choice of `A` this
says `(p q - b) (p q - d) ≤ (1 - min p q) b d`.

Proof: project the indicators of `B` and `D` with a large penalty `t` for the covariance with `P`
(`penaltyProj`). This gives increasing functions `r`, `z` with values in `[0, p]` that are nearly
independent of `P`. The event `B ∩ D` is not much smaller than their overlap `max (r z, r + z - p)`
allows (`exists_overlap`), and `P(B ∩ D) = b + d - P(P ∩ Q)`, so on `Q` the function `r + z - p` is
almost the maximum. This is a pointwise bound for `(1 - r / p) (1 - z / p)`. Its average over `Q`
is estimated with the lower bound for conditional correlations (`conditional_angle`).

Source: *Monotone Functions of Independent Bits*, the chapter on the question when positive
correlation is enough.
-/

@[expose] public section

namespace PosetLaws.Tools

open BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

/-- The clipped selector `min (1, e₊ / ε)` of `e = r + z - c - r z`. -/
private noncomputable def selector (ε c r z : ℝ) : ℝ := min 1 (max 0 (r + z - c - r * z) / ε)

private theorem selector_mem_Icc {ε : ℝ} (hε : 0 < ε) (c r z : ℝ) :
    selector ε c r z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg (le_max_left _ _) hε.le), min_le_left _ _⟩

/-- The selector is increasing, and its increments are at most those of `(r + z) / ε`. -/
private theorem selector_mono {ε c : ℝ} (hε : 0 < ε) {r z r' z' : ℝ} (hr : r ≤ r') (hz : z ≤ z')
    (hr0 : 0 ≤ r) (hz0 : 0 ≤ z) (hr1 : r' ≤ 1) (hz1 : z' ≤ 1) :
    selector ε c r z ≤ selector ε c r' z' ∧
      (r + z) / ε - selector ε c r z ≤ (r' + z') / ε - selector ε c r' z' := by
  have h1 : r + z - c - r * z ≤ r' + z' - c - r' * z' := by
    have := mul_le_mul (sub_le_sub_left hr 1) (sub_le_sub_left hz 1) (sub_nonneg.2 hz1)
      (sub_nonneg.2 (hr.trans hr1))
    linarith
  have h2 : r' + z' - c - r' * z' - (r + z - c - r * z) ≤ r' + z' - (r + z) := by
    linarith [mul_le_mul hr hz hz0 (hr0.trans hr)]
  have h3 : max 0 (r' + z' - c - r' * z') - max 0 (r + z - c - r * z) ≤ r' + z' - (r + z) := by
    rcases max_cases 0 (r' + z' - c - r' * z') with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [le_max_left 0 (r + z - c - r * z)]
    · linarith [le_max_right 0 (r + z - c - r * z)]
  have h4 : max 0 (r + z - c - r * z) / ε ≤ max 0 (r' + z' - c - r' * z') / ε :=
    div_le_div_of_nonneg_right (max_le_max le_rfl h1) hε.le
  refine ⟨min_le_min le_rfl h4, ?_⟩
  have h5 : max 0 (r' + z' - c - r' * z') / ε - max 0 (r + z - c - r * z) / ε ≤
      (r' + z') / ε - (r + z) / ε := by
    rw [← sub_div, ← sub_div]
    exact div_le_div_of_nonneg_right h3 hε.le
  unfold selector
  rcases min_cases 1 (max 0 (r + z - c - r * z) / ε) with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rcases min_cases 1 (max 0 (r' + z' - c - r' * z') / ε) with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;>
    rw [h, h6] <;> linarith

/-- Up to `ε` the selector finds the larger one of `r z` and `r + z - c`. -/
private theorem le_selector_mix {ε : ℝ} (hε : 0 < ε) (c r z : ℝ) :
    r + z - c + max 0 (r * z - r - z + c) - ε ≤ r * z + selector ε c r z * (r + z - c - r * z) ∧
      r * z ≤ r * z + selector ε c r z * (r + z - c - r * z) := by
  set e := r + z - c - r * z with he
  have hneg : r * z - r - z + c = -e := by rw [he]; ring
  rw [hneg]
  unfold selector
  rw [← he]
  rcases le_total e 0 with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonneg.2 h), zero_div, min_eq_right zero_le_one]
    constructor <;> linarith
  · rw [max_eq_right h, max_eq_left (neg_nonpos.2 h)]
    rcases le_total ε e with h2 | h2
    · rw [min_eq_left ((one_le_div hε).2 h2)]
      constructor <;> linarith
    · rw [min_eq_right ((div_le_one hε).2 h2)]
      have h3 : 0 ≤ e / ε * e := mul_nonneg (div_nonneg h hε.le) h
      constructor <;> linarith

/-- **The overlap bound.** Let `P`, `Q`, `B`, `D` be increasing events with `B ∪ D = P ∩ Q`, and
let `h` be the covariance of `P` and `Q`. For `t ≥ 1` and `ε > 0` there are increasing functions
`r`, `z` with values in `[0, P(P)]` whose integrals over `Q` are at most `P(B)`, `P(D)` and at least
these numbers minus `t h`, such that `r z ≤ r + z - P(P)` on `Q`, up to the error
`2 t h + ε + 1 / (2 ε t)` in the mean. -/
theorem exists_overlap (hp : FullSupport p) {P Q B D : Set (ι → Bool)} (hP : IsUpperSet P)
    (hQ : IsUpperSet Q) (hB : IsUpperSet B) (hD : IsUpperSet D) (hBD : B ∪ D = P ∩ Q) {t ε : ℝ}
    (ht : 1 ≤ t) (hε : 0 < ε) :
    ∃ r z : (ι → Bool) → ℝ, Monotone r ∧ Monotone z ∧
      (∀ x, r x ∈ Set.Icc 0 (bernProb p P)) ∧ (∀ x, z x ∈ Set.Icc 0 (bernProb p P)) ∧
      bernExp p (fun x => r x * Q.indicator 1 x) ∈
        Set.Icc (bernProb p B - t * bernCov p (P.indicator 1) (Q.indicator 1)) (bernProb p B) ∧
      bernExp p (fun x => z x * Q.indicator 1 x) ∈
        Set.Icc (bernProb p D - t * bernCov p (P.indicator 1) (Q.indicator 1)) (bernProb p D) ∧
      bernExp p (fun x => max 0 (r x * z x - r x - z x + bernProb p P) * Q.indicator 1 x) ≤
        2 * t * bernCov p (P.indicator 1) (Q.indicator 1) + ε + 1 / (2 * ε * t) := by
  have hb := hp.isBias
  have ht0 : 0 < t := one_pos.trans_le ht
  set I : Set (ι → Bool) → (ι → Bool) → ℝ := fun A => A.indicator 1 with hI
  have hI01 : ∀ A x, I A x = 0 ∨ I A x = 1 := fun A x => by
    by_cases hx : x ∈ A <;> simp [hI, hx]
  have hImul : ∀ {A A' : Set (ι → Bool)}, A ⊆ A' → ∀ x, I A x * I A' x = I A x :=
      fun {A A'} hA x => by
    by_cases hx : x ∈ A
    · simp [hI, hx, hA hx]
    · simp [hI, hx]
  have hBP : B ⊆ P := fun x hx => (hBD.subset (Or.inl hx)).1
  have hBQ : B ⊆ Q := fun x hx => (hBD.subset (Or.inl hx)).2
  have hDP : D ⊆ P := fun x hx => (hBD.subset (Or.inr hx)).1
  have hDQ : D ⊆ Q := fun x hx => (hBD.subset (Or.inr hx)).2
  set c := bernProb p P with hc
  set h := bernCov p (I P) (I Q) with hh
  have hPm : Monotone (I P) := hP.monotone_indicator_one
  have hQm : Monotone (I Q) := hQ.monotone_indicator_one
  have hh0 : 0 ≤ h := bernCov_nonneg hb hPm hQm
  -- one of the two projections
  have proj : ∀ {A : Set (ι → Bool)}, IsUpperSet A → A ⊆ P → A ⊆ Q →
      ∃ r : (ι → Bool) → ℝ, Monotone r ∧ (∀ x, r x ∈ Set.Icc 0 c) ∧
        (∀ V, Monotone V → 0 ≤ bernExp p fun x => (I A x - r x) * V x) ∧
        bernCov p (I P) r ≤ 1 / (4 * t) ∧
        bernExp p (fun x => r x * I Q x) ∈ Set.Icc (bernProb p A - t * h) (bernProb p A) := by
    intro A hA hAP hAQ
    have hAm : Monotone (I A) := hA.monotone_indicator_one
    have hmem := fun V (hV : Monotone V) =>
      bernExp_sub_penaltyProj_mul_mem hp hPm ht0.le hAm hV
    have h0 : ∀ x, 0 ≤ penaltyProj p (I P) t (I A) x := fun x => by
      simpa using le_penaltyProj hp hPm (c := 0) ht0.le
        (fun ω => by rcases hI01 A ω with h | h <;> simp [h]) x
    refine ⟨penaltyProj p (I P) t (I A), monotone_penaltyProj hp _ _ _, fun x => ⟨h0 x, ?_⟩,
      fun V hV => (hmem V hV).1, ?_, ?_⟩
    · have := penaltyProj_le hp hPm (b := 0) (c := 1) ht (u := I A) (fun ω => ?_) x
      · rwa [zero_add, one_mul] at this
      · by_cases hω : ω ∈ A
        · simp [hI, hω, hAP hω]
        · rcases hI01 P ω with h | h <;> simp [hI, hω] at h ⊢ <;> simp [h]
    · have h1 : t * bernCov p (I P) (penaltyProj p (I P) t (I A)) ≤ 1 / 4 := by
        rw [← bernExp_const p (1 / 4)]
        refine (bernExp_sub_penaltyProj_mul_comp hp (I P) t (I A) id).symm.trans_le
          (bernExp_mono hb fun x => ?_)
        dsimp only [id]
        have h2 : I A x ≤ 1 := by rcases hI01 A x with h | h <;> simp [h]
        linarith [mul_le_mul_of_nonneg_right h2 (h0 x),
          sq_nonneg (penaltyProj p (I P) t (I A) x - 1 / 2)]
      rw [le_div_iff₀ (by linarith)]
      linarith
    · have h1 := hmem (I Q) hQm
      have h2 : bernExp p (fun x => I A x * I Q x) = bernProb p A :=
        bernExp_congr p fun x => hImul hAQ x
      simp only [sub_mul, bernExp_sub, h2] at h1
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  obtain ⟨r, hrm, hr, hrV, hrP, hrQ⟩ := proj hB hBP hBQ
  obtain ⟨z, hzm, hz, hzV, hzP, hzQ⟩ := proj hD hDP hDQ
  refine ⟨r, z, hrm, hzm, hr, hz, hrQ, hzQ, ?_⟩
  have hc1 : c ≤ 1 := bernProb_le_one hb P
  -- the selector of the larger one of `r z` and `r + z - c`
  set W : (ι → Bool) → ℝ := fun x => selector ε c (r x) (z x) with hW
  have hW01 : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1 := fun x => selector_mem_Icc hε _ _ _
  have hWm := fun {x y : ι → Bool} (hxy : x ≤ y) => selector_mono (c := c) hε (hrm hxy) (hzm hxy)
    (hr x).1 (hz x).1 ((hr y).2.trans hc1) ((hz y).2.trans hc1)
  -- the selector is nearly uncorrelated with `P`
  have hWP : bernCov p (I P) W ≤ 1 / (2 * ε * t) := by
    have h1 := bernCov_le_bernCov_of_monotone_sub hb (A := W)
      (C := fun x => ε⁻¹ * (r x + z x)) (fun x y hxy => by
        have := (hWm hxy).2
        simp only [div_eq_inv_mul] at this
        exact this) hPm
    rw [bernCov_const_mul_left, bernCov_add_left, bernCov_comm p r, bernCov_comm p z] at h1
    rw [bernCov_comm]
    refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add hrP hzP) (inv_nonneg.2 hε.le)).trans_eq
      ?_)
    field_simp
    norm_num
  -- the two increasing tests
  have htest : ∀ {φ : (ι → Bool) → ℝ}, Monotone φ → (∀ x, φ x ≤ 2) →
      Monotone fun x => W x + 1 / 2 * ((1 - W x) * φ x) := fun {φ} hφ h2 x y hxy => by
    have h3 := (hWm hxy).1
    have h4 := mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 (h2 y))
    have h5 := mul_nonneg (sub_nonneg.2 (hW01 x).2) (sub_nonneg.2 (hφ hxy))
    simp only [hW] at h4 h5 ⊢
    linarith
  have hle2 : ∀ {A : Set (ι → Bool)} {φ : (ι → Bool) → ℝ}, (∀ x, φ x ∈ Set.Icc 0 c) →
      ∀ x, I A x + φ x ≤ 2 := fun {A φ} hφ x => by
    rcases hI01 A x with h | h <;> rw [h] <;> linarith [(hφ x).2]
  have hV₁ := hrV _ (htest (hD.monotone_indicator_one.add hzm) (hle2 hz))
  have hV₂ := hzV _ (htest (hB.monotone_indicator_one.add hrm) (hle2 hr))
  -- the pointwise inequality for `B ∩ D`
  have hpt : ∀ x, (r x + z x - c + max 0 (r x * z x - r x - z x + c)) * I Q x - ε +
      (I B x - r x) * (W x + 1 / 2 * ((1 - W x) * (I D x + z x))) +
      (I D x - z x) * (W x + 1 / 2 * ((1 - W x) * (I B x + r x))) - (I P x - c) * W x ≤
      I B x * I D x := fun x => by
    obtain ⟨h1, h2⟩ := le_selector_mix hε c (r x) (z x)
    have h3 : (r x + z x - c + max 0 (r x * z x - r x - z x + c)) * I Q x - ε ≤
        r x * z x + W x * (r x + z x - c - r x * z x) := by
      rcases hI01 Q x with h | h <;> rw [h]
      · linarith [mul_nonneg (hr x).1 (hz x).1]
      · linarith
    have h4 : (I B x + I D x - I P x - I B x * I D x) * W x ≤ 0 := by
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (hW01 x).1
      by_cases hxB : x ∈ B
      · by_cases hxD : x ∈ D <;> simp [hI, hxB, hxD, hBP hxB]
      · by_cases hxD : x ∈ D
        · simp [hI, hxB, hxD, hDP hxD]
        · rcases hI01 P x with h | h <;> simp [hI, hxB, hxD] at h ⊢ <;> simp [h]
    linarith
  have hE := bernExp_mono hb hpt
  rw [bernExp_sub, bernExp_add, bernExp_add, bernExp_sub, bernExp_const] at hE
  have hcovW : bernExp p (fun x => (I P x - c) * W x) = bernCov p (I P) W :=
    (bernCov_eq_bernExp_sub_mul p _ _).symm
  have hBDE : bernExp p (fun x => I B x * I D x) = bernProb p (B ∩ D) :=
    bernExp_indicator_mul_indicator p B D
  rw [hcovW, hBDE] at hE
  have hsplit : bernExp p (fun x => (r x + z x - c + max 0 (r x * z x - r x - z x + c)) * I Q x) =
      bernExp p (fun x => r x * I Q x) + bernExp p (fun x => z x * I Q x) - c * bernProb p Q +
        bernExp p fun x => max 0 (r x * z x - r x - z x + c) * I Q x := by
    rw [bernProb_def, ← bernExp_const_mul, ← bernExp_add, ← bernExp_sub, ← bernExp_add]
    exact bernExp_congr p fun x => by ring
  have hunion := bernProb_union_add_inter p B D
  have hPQ : h = bernProb p (P ∩ Q) - c * bernProb p Q := bernCov_indicator_one p P Q
  rw [hBD] at hunion
  rw [hsplit] at hE
  linarith [hrQ.1, hzQ.1]

/-! ### The average over `Q` -/

/-- The pointwise bound for `σ = (1 - β) (1 - δ)`: it exceeds
`(A β (1 - β) + C δ (1 - δ)) / 2` at most by `κ` plus a multiple of the positive part of
`σ - (1 - c) β δ`. -/
private theorem mul_one_sub_le {β δ c A C κ : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hA : 0 < A) (hC : 0 < C) (hAC : 1 - c ≤ A * C) (hκ : 0 < κ) :
    (1 - β) * (1 - δ) ≤ 1 / 2 * (A * (β * (1 - β)) + C * (δ * (1 - δ))) + κ +
      max 0 ((1 - β) * (1 - δ) - (1 - c) * (β * δ)) / (4 * κ) := by
  have hβ' := sub_nonneg.2 hβ.2
  have hδ' := sub_nonneg.2 hδ.2
  set s := (1 - β) * (1 - δ) with hs
  set K := 1 / 2 * (A * (β * (1 - β)) + C * (δ * (1 - δ))) with hK
  have hs0 : 0 ≤ s := mul_nonneg hβ' hδ'
  have hs1 : s ≤ 1 := (mul_le_of_le_one_left hδ' (by linarith [hβ.1])).trans (by linarith [hδ.1])
  have hβδ : 0 ≤ β * δ := mul_nonneg hβ.1 hδ.1
  have hK0 : 0 ≤ K := mul_nonneg (by norm_num) (add_nonneg
    (mul_nonneg hA.le (mul_nonneg hβ.1 hβ')) (mul_nonneg hC.le (mul_nonneg hδ.1 hδ')))
  have hξ0 : 0 ≤ max 0 (s - (1 - c) * (β * δ)) / (4 * κ) :=
    div_nonneg (le_max_left _ _) (by linarith)
  rcases le_total s K with h | h
  · linarith
  -- the arithmetic and the geometric mean
  have hK2 : (1 - c) * (β * δ) * s ≤ K ^ 2 := by
    have h1 : A * C * (β * δ * s) ≤ K ^ 2 := by
      have := sq_nonneg (A * (β * (1 - β)) - C * (δ * (1 - δ)))
      have e : K ^ 2 - A * C * (β * δ * s) =
          1 / 4 * (A * (β * (1 - β)) - C * (δ * (1 - δ))) ^ 2 := by
        rw [hK, hs]; ring
      linarith
    linarith [mul_le_mul_of_nonneg_right hAC (mul_nonneg hβδ hs0)]
  have hy : (s - K) ^ 2 ≤ max 0 (s - (1 - c) * (β * δ)) := by
    have h1 : (s - K) ^ 2 ≤ s * (s - (1 - c) * (β * δ)) := by
      linarith [mul_nonneg hK0 (sub_nonneg.2 h)]
    refine h1.trans ?_
    rcases le_total 0 (s - (1 - c) * (β * δ)) with h2 | h2
    · exact (mul_le_of_le_one_left h2 hs1).trans (le_max_right _ _)
    · exact (mul_nonpos_of_nonneg_of_nonpos hs0 h2).trans (le_max_left _ _)
  have h2 : s - K ≤ κ + (s - K) ^ 2 / (4 * κ) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith)]
    linarith [sq_nonneg (s - K - 2 * κ)]
  have h3 := div_le_div_of_nonneg_right hy (by linarith : 0 ≤ 4 * κ)
  linarith

/-- **The quadratic inequality of the overlap.** Let `P`, `Q`, `B`, `D` be increasing events of
independent bits with biases in `(0, 1)`, with `B ∪ D = P ∩ Q`; let `h` be the covariance of `P`
and `Q`, and let `A, C > 0` satisfy `A C ≥ 1 - P(P)` and `A C ≥ 1 - P(Q)`. For `t ≥ 1` and
`ε, κ > 0` there are numbers `R`, `Z` within `t h` of `P(B)` and `P(D)` such that
`(π - R) (π - Z) ≤ (A R (π - R) + C Z (π - Z)) / 2` for `π = P(P) P(Q)`, up to the error
`κ + (2 t h + ε + 1 / (2 ε t)) / (4 κ)`. -/
theorem exists_overlap_quadratic (hp : FullSupport p) {P Q B D : Set (ι → Bool)}
    (hP : IsUpperSet P) (hQ : IsUpperSet Q) (hB : IsUpperSet B) (hD : IsUpperSet D)
    (hBD : B ∪ D = P ∩ Q) (hP0 : 0 < bernProb p P) {A C : ℝ} (hA : 0 < A)
    (hC : 0 < C) (hACP : 1 - bernProb p P ≤ A * C) (hACQ : 1 - bernProb p Q ≤ A * C) {t ε κ : ℝ}
    (ht : 1 ≤ t) (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ R ∈ Set.Icc (bernProb p B - t * bernCov p (P.indicator 1) (Q.indicator 1)) (bernProb p B),
      ∃ Z ∈ Set.Icc (bernProb p D - t * bernCov p (P.indicator 1) (Q.indicator 1)) (bernProb p D),
      (bernProb p P * bernProb p Q - R) * (bernProb p P * bernProb p Q - Z) ≤
        1 / 2 * (A * (R * (bernProb p P * bernProb p Q - R)) +
          C * (Z * (bernProb p P * bernProb p Q - Z))) + (κ +
        (2 * t * bernCov p (P.indicator 1) (Q.indicator 1) + ε + 1 / (2 * ε * t)) / (4 * κ)) := by
  have hb := hp.isBias
  obtain ⟨r, z, hrm, hzm, hr, hz, hR, hZ, hX⟩ := exists_overlap hp hP hQ hB hD hBD ht hε
  refine ⟨_, hR, _, hZ, ?_⟩
  set c := bernProb p P
  set q := bernProb p Q with hq
  set M : ((ι → Bool) → ℝ) → ℝ := fun φ => bernExp p fun x => φ x * Q.indicator 1 x with hM
  set X := 2 * t * bernCov p (P.indicator 1) (Q.indicator 1) + ε + 1 / (2 * ε * t)
  have hc1 : c ≤ 1 := bernProb_le_one hb P
  have hq0 : 0 ≤ q := bernProb_nonneg hb Q
  have hq1 : q ≤ 1 := bernProb_le_one hb Q
  have hMadd : ∀ φ ψ : (ι → Bool) → ℝ, M (fun x => φ x + ψ x) = M φ + M ψ := fun φ ψ => by
    simp only [hM, add_mul, bernExp_add]
  have hMmul : ∀ (a : ℝ) (φ : (ι → Bool) → ℝ), M (fun x => a * φ x) = a * M φ := fun a φ => by
    simp only [hM, mul_assoc, bernExp_const_mul]
  have hM1 : ∀ a : ℝ, M (fun _ => a) = a * q := fun a => by
    simp only [hM, bernExp_const_mul]
    rfl
  have hMmono : ∀ {φ ψ : (ι → Bool) → ℝ}, (∀ x, φ x ≤ ψ x) → M φ ≤ M ψ := fun h =>
    bernExp_mono hb fun x => mul_le_mul_of_nonneg_right (h x)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
  have hMcongr : ∀ {φ ψ : (ι → Bool) → ℝ}, (∀ x, φ x = ψ x) → M φ = M ψ := fun h =>
    congrArg M (funext h)
  -- the normalized functions
  let β : (ι → Bool) → ℝ := fun x => c⁻¹ * r x
  let δ : (ι → Bool) → ℝ := fun x => c⁻¹ * z x
  have hci : 0 < c⁻¹ := inv_pos.2 hP0
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hP0.ne'
  have hnorm : ∀ {y : ℝ}, y ∈ Set.Icc 0 c → c⁻¹ * y ∈ Set.Icc (0 : ℝ) 1 := fun hy =>
    ⟨mul_nonneg hci.le hy.1, by
      rw [← inv_mul_cancel₀ hP0.ne']
      exact mul_le_mul_of_nonneg_left hy.2 hci.le⟩
  have hβm : Monotone β := fun x y hxy => mul_le_mul_of_nonneg_left (hrm hxy) hci.le
  have hδm : Monotone δ := fun x y hxy => mul_le_mul_of_nonneg_left (hzm hxy) hci.le
  have hang := conditional_angle hp hQ hA hC hACQ hβm hδm
  change 0 ≤ 2 * (q * M (fun x => β x * δ x) - M β * M δ) +
    A * (q * M (fun x => β x ^ 2) - M β ^ 2) + C * (q * M (fun x => δ x ^ 2) - M δ ^ 2) at hang
  -- the pointwise bound, averaged over `Q`
  have hξ : ∀ x, max 0 ((1 - β x) * (1 - δ x) - (1 - c) * (β x * δ x)) =
      c⁻¹ * max 0 (r x * z x - r x - z x + c) := fun x => by
    rw [mul_max_of_nonneg _ _ hci.le, mul_zero]
    congr 1
    simp only [β, δ]
    linear_combination (c⁻¹ * r x * z x - 1) * hcc
  have hpt : ∀ x, 1 + (-1 * β x + (-1 * δ x + β x * δ x)) ≤
      1 / 2 * A * β x + (-(1 / 2 * A) * β x ^ 2 + (1 / 2 * C * δ x + (-(1 / 2 * C) * δ x ^ 2 +
        (κ + c⁻¹ / (4 * κ) * max 0 (r x * z x - r x - z x + c))))) := fun x => by
    have h := mul_one_sub_le (hnorm (hr x)) (hnorm (hz x)) hA hC hACP hκ
    have h' := hξ x
    simp only [β, δ] at h' ⊢
    rw [h'] at h
    rw [div_mul_eq_mul_div c⁻¹]
    linarith
  have hav := hMmono hpt
  simp only [hMadd, hMmul, hM1] at hav
  have hXc : M (fun x => max 0 (r x * z x - r x - z x + c)) ≤ X := hX
  have hMβ : M β = c⁻¹ * M r := hMmul _ _
  have hMδ : M δ = c⁻¹ * M z := hMmul _ _
  have hRβ : M r = c * M β := by rw [hMβ, ← mul_assoc, hcc, one_mul]
  have hZδ : M z = c * M δ := by rw [hMδ, ← mul_assoc, hcc, one_mul]
  change (c * q - M r) * (c * q - M z) ≤
    1 / 2 * (A * (M r * (c * q - M r)) + C * (M z * (c * q - M z))) + (κ + X / (4 * κ))
  -- the variances cancel
  have hquad : (q - M β) * (q - M δ) ≤ 1 / 2 * (A * (M β * (q - M β)) + C * (M δ * (q - M δ))) +
      q * (κ * q + c⁻¹ / (4 * κ) * X) := by
    have h1 : c⁻¹ / (4 * κ) * M (fun x => max 0 (r x * z x - r x - z x + c)) ≤
        c⁻¹ / (4 * κ) * X := mul_le_mul_of_nonneg_left hXc (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (hav.trans (by linarith :
      _ ≤ 1 / 2 * A * M β + (-(1 / 2 * A) * M (fun x => β x ^ 2) + (1 / 2 * C * M δ +
        (-(1 / 2 * C) * M (fun x => δ x ^ 2) + (κ * q + c⁻¹ / (4 * κ) * X)))))) hq0
    linarith
  have hX0 : 0 ≤ X := (bernExp_nonneg hb fun x => mul_nonneg (le_max_left _ _)
    (Set.indicator_nonneg (fun _ _ => zero_le_one) x)).trans hXc
  have herr : c ^ 2 * (q * (κ * q + c⁻¹ / (4 * κ) * X)) ≤ κ + X / (4 * κ) := by
    have e : c ^ 2 * (q * (κ * q + c⁻¹ / (4 * κ) * X)) =
        (c * q) ^ 2 * κ + c * q * (X / (4 * κ)) := by
      field_simp
    have h1 : c * q ≤ 1 := (mul_le_of_le_one_left hq0 hc1).trans hq1
    have h2 : 0 ≤ c * q := mul_nonneg hP0.le hq0
    rw [e]
    exact add_le_add (mul_le_of_le_one_left hκ.le (pow_le_one₀ h2 h1))
      (mul_le_of_le_one_left (div_nonneg hX0 (by linarith)) h1)
  rw [hRβ, hZδ]
  linarith [mul_le_mul_of_nonneg_left hquad (sq_nonneg c)]

end PosetLaws.Tools
