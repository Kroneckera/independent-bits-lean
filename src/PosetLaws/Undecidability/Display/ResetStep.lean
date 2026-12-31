/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Display.TagPatterns
public import PosetLaws.Tools.Probability.IsotonicBounds

/-!
# One reset step of a payload bit in one tag direction

Outline: GUIDE.md §6.6, the display lemma.

Setting: a full-support Bernoulli cube, a monotone reading `T` of `d` near-fair tag bits
(`NearFair`), and a monotone bit `h`. With `m = E T_r`, the reset of `h` in direction `r`
towards `a` has success probability `m⁻¹ P(T_r h - (T_r - m))` if `a = true` and
`(P(T_r ∨ h - (T_r - m)) - m) / (1 - m)` if `a = false` (`resetField`), where `P` is the
isotonic projection; the first is `1` on `{h = 1}`, the second `0` on `{h = 0}`
(`resetField_true_eq_one`, `resetField_false_eq_zero`).

Statement in words: sampled as a fresh increasing bit `h'` on an extension of the cube, the
reset moves `h` in one direction only, and satisfies the one-step formula
`E[D h'] ≈ 2 E[D 1{T_r = b_r} h]` up to `64 δ` for every tag pattern `D` avoiding `r`
(`exists_reset_step`). The error comes from the covariance contraction of the projection
against the increasing and decreasing parts of `D` (`abs_bernExp_sub_isoProj_mul_patInd_le`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset BernoulliCube PosetLaws.Tools

variable {d : ℕ} {α : Type} [Fintype α] [DecidableEq α] {p : α → ℝ}
  {T : (α → Bool) → Fin d → Bool} {δ : ℝ}

/-! ### The contraction against a tag pattern -/

/-- The covariance contraction against a pattern of the other tags: for increasing `f`, the
residual of `f` against `P(f - (T_r - E T_r))` has mean at most `6 δ` against the pattern. -/
theorem abs_bernExp_sub_isoProj_mul_patInd_le (hp : FullSupport p) (hT : Monotone T)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) (hfair : NearFair p T δ) {f : (α → Bool) → ℝ}
    (hf : Monotone f) {r : Fin d} {S : Finset (Fin d)} (hr : r ∉ S) (c : Fin d → Bool) :
    |bernExp p (fun x => (f x - isoProj p (fun x => f x - (bitInd (T x r) - tagMean p T r)) x) *
      patInd T S c x)| ≤ 6 * δ := by
  have hg : Monotone fun x => bitInd (T x r) - tagMean p T r :=
    fun _ _ h => sub_le_sub_right (monotone_bitInd (hT h r)) _
  have hg0 : bernExp p (fun x => bitInd (T x r) - tagMean p T r) = 0 := by
    rw [bernExp_sub, bernExp_const, tagMean, sub_self]
  have hcov V : bernCov p (fun x => bitInd (T x r) - tagMean p T r) V =
      bernCov p (fun x => bitInd (T x r)) V := by
    rw [bernCov_sub_left, bernCov_const_left, sub_zero]
  have hW : Monotone fun x => patInd T (S.filter fun i => c i = true) c x - patInd T S c x := by
    have e : (fun x => patInd T (S.filter fun i => c i = true) c x - patInd T S c x) =
        fun x => patInd T (S.filter fun i => c i = true) c x *
          (1 - patInd T (S.filter fun i => c i = false) c x) :=
      funext fun x => by rw [patInd_eq_mul T S c x]; ring
    rw [e]
    exact (monotone_patInd_filter_true hT S c).mul
      (fun _ _ h => sub_le_sub_left (antitone_patInd_filter_false hT S c h) _)
      (patInd_nonneg T _ c) fun x => sub_nonneg.2 (patInd_le_one T _ c x)
  obtain ⟨-, h1, h2⟩ := contraction hp hf hg (monotone_patInd_filter_true hT S c)
  obtain ⟨-, h3, h4⟩ := contraction hp hf hg hW
  rw [hg0, zero_mul, sub_zero, hcov] at h2 h4
  rw [hg0, zero_mul, sub_zero] at h1 h3
  rw [bernCov_sub_right] at h4
  simp only [mul_sub, bernExp_sub] at h3 h4
  have c1 := abs_le.1 (abs_bernCov_bitInd_patInd_le hδ0 hδ hfair
    (S := S.filter fun i => c i = true) (fun h => hr (mem_filter.1 h).1) c)
  have c2 := abs_le.1 (abs_bernCov_bitInd_patInd_le hδ0 hδ hfair hr c)
  rw [abs_le]
  constructor <;> linarith

/-! ### The reset of a bit in one tag direction -/

/-- The data of the reset in direction `r`: `T_r h` if `a = true`, `T_r ∨ h` if `a = false`. -/
def resetTarget (T : (α → Bool) → Fin d → Bool) (r : Fin d) (a : Bool) (h : (α → Bool) → Bool)
    (x : α → Bool) : ℝ :=
  if a then bitInd (T x r) * bitInd (h x)
  else bitInd (T x r) + (1 - bitInd (T x r)) * bitInd (h x)

/-- The projection `P(resetTarget - (T_r - E T_r))`. -/
noncomputable def resetProj (p : α → ℝ) (T : (α → Bool) → Fin d → Bool) (r : Fin d) (a : Bool)
    (h : (α → Bool) → Bool) : (α → Bool) → ℝ :=
  isoProj p (fun x => resetTarget T r a h x - (bitInd (T x r) - tagMean p T r))

/-- The new success probability of the bit after the reset in direction `r` towards `a`. -/
noncomputable def resetField (p : α → ℝ) (T : (α → Bool) → Fin d → Bool) (r : Fin d) (a : Bool)
    (h : (α → Bool) → Bool) (x : α → Bool) : ℝ :=
  if a then resetProj p T r a h x / tagMean p T r
  else (resetProj p T r a h x - tagMean p T r) / (1 - tagMean p T r)

variable {h : (α → Bool) → Bool}

omit [Fintype α] [DecidableEq α] in
theorem monotone_resetTarget (hT : Monotone T) (hh : Monotone h) (r : Fin d) (a : Bool) :
    Monotone (resetTarget T r a h) := by
  intro x x' hx
  have h1 := monotone_bitInd (hT hx r)
  have h2 := monotone_bitInd (hh hx)
  cases a
  · simp only [resetTarget, Bool.false_eq_true, ↓reduceIte]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (bitInd_le_one (h x'))),
      mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (bitInd_le_one (T x r)))]
  · exact mul_le_mul h1 h2 (bitInd_nonneg _) (bitInd_nonneg _)

/-- The projection lies in `[0, m]` for `a = true` and in `[m, 1]` for `a = false`. -/
theorem resetProj_mem (hp : FullSupport p) (hT : Monotone T) (h : (α → Bool) → Bool)
    (r : Fin d) (a : Bool) (x : α → Bool) :
    (if a then 0 else tagMean p T r) ≤ resetProj p T r a h x ∧
      resetProj p T r a h x ≤ if a then tagMean p T r else 1 := by
  have hanti (c : ℝ) : Antitone fun z => c - bitInd (T z r) :=
    fun _ _ hz => sub_le_sub_left (monotone_bitInd (hT hz r)) _
  have hE (c : ℝ) : bernExp p (fun z => c - bitInd (T z r)) = c - tagMean p T r := by
    rw [bernExp_sub, bernExp_const, tagMean]
  unfold resetProj
  cases a <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have h1 := le_isoProj_of_le hp (m := tagMean p T r) (y := fun z =>
        resetTarget T r false h z - (bitInd (T z r) - tagMean p T r)) (fun z => by
        simp only [resetTarget, Bool.false_eq_true, ↓reduceIte]
        nlinarith [mul_nonneg (sub_nonneg.2 (bitInd_le_one (T z r))) (bitInd_nonneg (h z))]) x
    have h2 := isoProj_le_bernExp_of_antitone hp (hanti (tagMean p T r + 1)) (y := fun z =>
        resetTarget T r false h z - (bitInd (T z r) - tagMean p T r)) (fun z => by
        simp only [resetTarget, Bool.false_eq_true, ↓reduceIte]
        nlinarith [mul_le_mul_of_nonneg_left (bitInd_le_one (h z))
          (sub_nonneg.2 (bitInd_le_one (T z r)))]) x
    rw [hE] at h2
    exact ⟨h1, by linarith⟩
  · have h1 := bernExp_le_isoProj_of_antitone hp (hanti (tagMean p T r)) (y := fun z =>
        resetTarget T r true h z - (bitInd (T z r) - tagMean p T r)) (fun z => by
        simp only [resetTarget, ↓reduceIte]
        nlinarith [mul_nonneg (bitInd_nonneg (T z r)) (bitInd_nonneg (h z))]) x
    have h2 := isoProj_le_of_le hp (M := tagMean p T r) (y := fun z =>
        resetTarget T r true h z - (bitInd (T z r) - tagMean p T r)) (fun z => by
        simp only [resetTarget, ↓reduceIte]
        nlinarith [mul_le_mul_of_nonneg_left (bitInd_le_one (h z)) (bitInd_nonneg (T z r))]) x
    rw [hE, sub_self] at h1
    exact ⟨h1, h2⟩

theorem monotone_resetField (hp : FullSupport p) (hδ : δ ≤ 1 / 4) (hfair : NearFair p T δ)
    (r : Fin d) (a : Bool) : Monotone (resetField p T r a h) := by
  have hm := tagMean_mem hfair r
  have hP : Monotone (resetProj p T r a h) := monotone_isoProj hp _
  intro x x' hx
  cases a <;> simp only [resetField, Bool.false_eq_true, ↓reduceIte]
  · exact div_le_div_of_nonneg_right (by linarith [hP hx]) (by linarith)
  · exact div_le_div_of_nonneg_right (hP hx) (by linarith)

theorem resetField_mem (hp : FullSupport p) (hT : Monotone T) (hδ : δ ≤ 1 / 4)
    (hfair : NearFair p T δ) (h : (α → Bool) → Bool) (r : Fin d) (a : Bool) (x : α → Bool) :
    0 ≤ resetField p T r a h x ∧ resetField p T r a h x ≤ 1 := by
  have hm := tagMean_mem hfair r
  have hP := resetProj_mem hp hT h r a x
  cases a <;> simp only [resetField, Bool.false_eq_true, ↓reduceIte] at hP ⊢
  · exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  · exact ⟨div_nonneg hP.1 (by linarith), (div_le_one (by linarith)).2 hP.2⟩

/-- The reset towards `1` is `1` where the bit is already `1`. -/
theorem resetField_true_eq_one (hp : FullSupport p) (hδ : δ ≤ 1 / 4) (hfair : NearFair p T δ)
    (hh : Monotone h) (r : Fin d) {x : α → Bool} (hx : h x = true) :
    resetField p T r true h x = 1 := by
  have hm0 : 0 < tagMean p T r := by linarith [(tagMean_mem hfair r).1]
  simp only [resetField, ↓reduceIte]
  rw [resetProj, isoProj_eq_of_le_of_eq hp (M := tagMean p T r) (fun z => ?_) hh
    (fun z hz => ?_) hx, div_self hm0.ne']
  · simp only [resetTarget, ↓reduceIte]
    nlinarith [mul_le_mul_of_nonneg_left (bitInd_le_one (h z)) (bitInd_nonneg (T z r))]
  · simp only [resetTarget, ↓reduceIte, hz, bitInd_true]
    ring

/-- The reset towards `0` is `0` where the bit is already `0`. -/
theorem resetField_false_eq_zero (hp : FullSupport p) (hh : Monotone h) (r : Fin d)
    {x : α → Bool} (hx : h x = false) : resetField p T r false h x = 0 := by
  simp only [resetField, Bool.false_eq_true, ↓reduceIte]
  rw [resetProj, isoProj_eq_of_ge_of_eq hp (M := tagMean p T r) (fun z => ?_) hh
    (fun z hz => ?_) hx, sub_self, zero_div]
  · simp only [resetTarget, Bool.false_eq_true, ↓reduceIte]
    nlinarith [mul_nonneg (sub_nonneg.2 (bitInd_le_one (T z r))) (bitInd_nonneg (h z))]
  · simp only [resetTarget, Bool.false_eq_true, ↓reduceIte, hz, bitInd_false]
    ring

/-! ### The one-step formula -/

/-- Numeric core of a reset step: if `3/8 ≤ m`, `|2m - 1| ≤ δ`, `|A| ≤ 9δ` and `F ∈ [0, 5/4]`,
then `|m⁻¹ (F - A) - 2F| ≤ 64 δ`. -/
theorem abs_inv_mul_sub_sub_le {A F m : ℝ} (hδ0 : 0 ≤ δ) (hm : 3 / 8 ≤ m)
    (hm' : |2 * m - 1| ≤ δ) (hA : |A| ≤ 9 * δ) (hF : 0 ≤ F ∧ F ≤ 5 / 4) :
    |m⁻¹ * (F - A) - 2 * F| ≤ 64 * δ := by
  have hm0 : 0 < m := by linarith
  have e : m⁻¹ * (F - A) - 2 * F = (F * (1 - 2 * m) - A) / m := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
  obtain ⟨a1, a2⟩ := abs_le.1 hA
  obtain ⟨b1, b2⟩ := abs_le.1 hm'
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hF.1 (sub_nonneg.2 b2),
    mul_nonneg hF.1 (by linarith : 0 ≤ δ + (2 * m - 1)), mul_nonneg (sub_nonneg.2 hF.2) hδ0,
    mul_nonneg (sub_nonneg.2 hm) hδ0]

/-- The one-step formula for the reset towards `1`. -/
theorem abs_bernExp_patInd_mul_resetField_true_le (hp : FullSupport p) (hT : Monotone T)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) (hfair : NearFair p T δ) (hh : Monotone h) {r : Fin d}
    {S : Finset (Fin d)} (hr : r ∉ S) (c : Fin d → Bool) :
    |bernExp p (fun x => patInd T S c x * resetField p T r true h x) -
      2 * bernExp p (fun x => patInd T S c x * (bitInd (T x r) * bitInd (h x)))| ≤ 64 * δ := by
  have hA := abs_bernExp_sub_isoProj_mul_patInd_le hp hT hδ0 hδ hfair
    (monotone_resetTarget hT hh r true) hr c
  have e : bernExp p (fun x => patInd T S c x * resetField p T r true h x) =
      (tagMean p T r)⁻¹ * (bernExp p (fun x => patInd T S c x * (bitInd (T x r) * bitInd (h x))) -
        bernExp p (fun x => (resetTarget T r true h x - resetProj p T r true h x) *
          patInd T S c x)) := by
    rw [← bernExp_sub, ← bernExp_const_mul]
    exact bernExp_congr p fun x => by simp only [resetField, resetTarget, ↓reduceIte]; ring
  rw [e]
  exact abs_inv_mul_sub_sub_le hδ0 (by linarith [(tagMean_mem hfair r).1])
    (abs_two_mul_tagMean_sub_le hfair r) (hA.trans (by linarith))
    (bernExp_patInd_mul_mem hp.isBias hδ hfair S c fun x => ⟨mul_nonneg (bitInd_nonneg _)
      (bitInd_nonneg _), (mul_le_of_le_one_left (bitInd_nonneg _) (bitInd_le_one _)).trans
        (bitInd_le_one _)⟩)

/-- The one-step formula for the reset towards `0`. -/
theorem abs_bernExp_patInd_mul_resetField_false_le (hp : FullSupport p) (hT : Monotone T)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) (hfair : NearFair p T δ) (hh : Monotone h) {r : Fin d}
    {S : Finset (Fin d)} (hr : r ∉ S) (c : Fin d → Bool) :
    |bernExp p (fun x => patInd T S c x * resetField p T r false h x) -
      2 * bernExp p (fun x => patInd T S c x * ((1 - bitInd (T x r)) * bitInd (h x)))| ≤
        64 * δ := by
  have hm := tagMean_mem hfair r
  have hA : |bernExp p (fun x => (resetTarget T r false h x - resetProj p T r false h x) *
      patInd T S c x)| ≤ 6 * δ := abs_bernExp_sub_isoProj_mul_patInd_le hp hT hδ0 hδ hfair
    (monotone_resetTarget hT hh r false) hr c
  have hC : |bernExp p (fun x => (bitInd (T x r) - tagMean p T r) * patInd T S c x)| ≤
      3 * δ := by
    have := abs_bernCov_bitInd_patInd_le hδ0 hδ hfair hr c
    rwa [bernCov_eq_bernExp_sub_mul] at this
  have e : bernExp p (fun x => patInd T S c x * resetField p T r false h x) =
      (1 - tagMean p T r)⁻¹ *
        (bernExp p (fun x => patInd T S c x * ((1 - bitInd (T x r)) * bitInd (h x))) -
          (bernExp p (fun x => (resetTarget T r false h x - resetProj p T r false h x) *
            patInd T S c x) -
          bernExp p (fun x => (bitInd (T x r) - tagMean p T r) * patInd T S c x))) := by
    rw [← bernExp_sub, ← bernExp_sub, ← bernExp_const_mul]
    exact bernExp_congr p fun x => by
      simp only [resetField, resetTarget, Bool.false_eq_true, ↓reduceIte]
      ring
  rw [e]
  refine abs_inv_mul_sub_sub_le hδ0 (by linarith) ?_ ((abs_sub _ _).trans (by linarith))
    (bernExp_patInd_mul_mem hp.isBias hδ hfair S c fun x =>
      ⟨mul_nonneg (sub_nonneg.2 (bitInd_le_one _)) (bitInd_nonneg _),
        (mul_le_of_le_one_left (bitInd_nonneg _) (by linarith [bitInd_nonneg (T x r)])).trans
          (bitInd_le_one _)⟩)
  rw [show 2 * (1 - tagMean p T r) - 1 = -(2 * tagMean p T r - 1) by ring, abs_neg]
  exact abs_two_mul_tagMean_sub_le hfair r

/-- **One reset step.** The reset of the bit `h` in direction `r` towards `b r`, sampled as a
fresh bit `h'` on an extended cube: `h'` moves `h` in one direction only and satisfies the
one-step formula against every tag pattern avoiding `r`. -/
theorem exists_reset_step (hp : FullSupport p) (hT : Monotone T) (hh : Monotone h)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) (hfair : NearFair p T δ) (r : Fin d) (b : Fin d → Bool) :
    ∃ (k : ℕ) (q : Fin k → ℝ) (h' : (α ⊕ Fin k → Bool) → Bool),
      FullSupport (Sum.elim p q) ∧ IsCubeExt (Sum.elim p q) p (fun w i => w (Sum.inl i)) ∧
      Monotone h' ∧
      (b r = true → ∀ w, h (fun i => w (Sum.inl i)) = true → h' w = true) ∧
      (b r = false → ∀ w, h' w = true → h (fun i => w (Sum.inl i)) = true) ∧
      ∀ (S : Finset (Fin d)) (c : Fin d → Bool), r ∉ S →
        |bernExp (Sum.elim p q)
            (fun w => patInd T S c (fun i => w (Sum.inl i)) * bitInd (h' w)) -
          2 * bernExp p (fun x => patInd T S c x * patInd T {r} b x * bitInd (h x))| ≤
          64 * δ := by
  obtain ⟨k, q, B, hfs, hext, hB, hform, hone, hzero⟩ :=
    exists_sampleExt hp (monotone_resetField hp hδ hfair r (b r))
      (resetField_mem hp hT hδ hfair h r (b r))
  refine ⟨k, q, B, hfs, hext, hB, fun hb w hw => hone w ?_, fun hb w hw => ?_,
    fun S c hr => ?_⟩
  · rw [hb]
    exact resetField_true_eq_one hp hδ hfair hh r hw
  · by_contra h0
    rw [hzero w (by rw [hb]; exact resetField_false_eq_zero hp hh r (by simpa using h0))] at hw
    exact Bool.false_ne_true hw
  · rw [hform (patInd T S c)]
    rcases hbr : b r
    · simp only [patInd_singleton_of_false T hbr, mul_assoc]
      exact abs_bernExp_patInd_mul_resetField_false_le hp hT hδ0 hδ hfair hh hr c
    · simp only [patInd_singleton_of_true T hbr, mul_assoc]
      exact abs_bernExp_patInd_mul_resetField_true_le hp hT hδ0 hδ hfair hh hr c

end PosetLaws.Undecidability
