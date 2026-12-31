/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Statements
public import BernoulliCube.Increments
public import PosetLaws.Tools.Algebra.Sums
public import PosetLaws.Undecidability.Display.Reset
public import PosetLaws.Laws.Reading

/-!
# The display lemma, for `d` tag bits and `l` payload bits

Outline: GUIDE.md §6.6.

Statement in words (`exists_display_closure_explicit`): let `μ` be a law in the closure of the
finite image laws of `B (d + l)`, read as `d` tag bits followed by `l` payload bits. Suppose every
tag pattern has mass within `δ · 2⁻ᵈ` of the fair mass `2⁻ᵈ`, and that at the tag pattern `b` the
nominal mean `2ᵈ μ(tag = b, payload bit j = 1)` of each payload bit differs by at most `δ` from its
nominal mean at each tag neighbour of `b`. If `δ ≤ 1/8`, the nominal payload law `2ᵈ μ(b, ·)` at `b`
is within `C δ` of a law in the closure of the finite image laws of `B l`, coordinatewise, with
`C = displayConst d l = 44 · 8ᵈ · l (d + 1) + 1`. No condition on second or higher payload moments
at the neighbours is needed.

Route: for a finite full-support reading (`exists_display_finite`), reset each payload bit
successively in the tag directions by isotonic projections (`Display/Reset`); the final
bits agree with the payload at the centre up to `O(δ)` and are nearly independent of the tags,
so their unconditional law, a finite image law, is within `O(δ)` of the law at the centre
(`abs_display_estimate`). Closure laws follow by approximation with finite readings and
compactness of the simplex.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset BernoulliCube PosetLaws.Tools PosetLaws.Laws

/-! ### The finite display -/

/-- Two words give indicators of a word `y` that differ by at most the number of differing
bits. -/
theorem abs_ite_eq_sub_ite_eq_le {l : ℕ} (u v y : Fin l → Bool) :
    |(if u = y then (1 : ℝ) else 0) - (if v = y then 1 else 0)| ≤
      ∑ j, |bitInd (u j) - bitInd (v j)| := by
  by_cases huv : u = v
  · simp [huv]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 huv
  have h1 : |bitInd (u j) - bitInd (v j)| = 1 := by
    cases hu : u j <;> cases hv : v j <;> simp_all [bitInd]
  refine le_trans ?_ (h1.ge.trans (single_le_sum (f := fun k => |bitInd (u k) - bitInd (v k)|)
    (fun k _ => abs_nonneg _) (mem_univ j)))
  split_ifs <;> norm_num

/-- The final estimate on one cube: bits `G` that agree with the payload `F` at the centre and
are nearly uncorrelated with the tags have a law close to the nominal payload law at the
centre. -/
theorem abs_display_estimate {γ : Type} [Fintype γ] [DecidableEq γ] {d l : ℕ} {q : γ → ℝ}
    (hq : IsBias q) {T : (γ → Bool) → Fin d → Bool} {F G : (γ → Bool) → Fin l → Bool}
    (hT : Monotone T) (hG : Monotone G) {b : Fin d → Bool} {δ K : ℝ} (hδ0 : 0 ≤ δ)
    (hfair : NearFair q T δ)
    (hcov : ∀ j i, |bernCov q (fun w => bitInd (G w j)) (fun w => bitInd (T w i))| ≤ K * δ)
    (hagree : ∀ j, bernExp q (fun w => patInd T univ b w * |bitInd (G w j) - bitInd (F w j)|)
      ≤ K * δ) (y : Fin l → Bool) :
    |2 ^ d * bernExp q (fun w => patInd T univ b w * (if F w = y then 1 else 0)) -
      readingLaw q G y| ≤ (2 ^ d * l * K * (d + 1) + 1) * δ := by
  -- replacing the payload `F` by the bits `G` costs `l K δ`
  have h1 : |bernExp q (fun w => patInd T univ b w * (if F w = y then 1 else 0)) -
      bernExp q (fun w => patInd T univ b w * (if G w = y then 1 else 0))| ≤ l * (K * δ) := by
    rw [← bernExp_sub]
    refine (abs_bernExp_le hq (g := fun w => ∑ j, patInd T univ b w *
      |bitInd (G w j) - bitInd (F w j)|) fun w => ?_).trans ?_
    · rw [← mul_sub, abs_mul, abs_of_nonneg (patInd_nonneg T univ b w), ← mul_sum, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (abs_ite_eq_sub_ite_eq_le (G w) (F w) y)
        (patInd_nonneg T univ b w)
    · rw [bernExp_finset_sum]
      simpa using sum_le_sum fun j (_ : j ∈ univ) => hagree j
  -- the covariance of the pattern with the reading of `G` is bounded by the bit covariances
  have h2 : |bernCov q (fun w => if G w = y then 1 else 0) (patInd T univ b)| ≤
      l * (d * (K * δ)) := by
    rw [show patInd T univ b = fun x => if T x = b then 1 else 0 from funext (patInd_univ T b)]
    refine (abs_bernCov_ite_eq_le hq hG hT y b).trans ?_
    simpa using sum_le_sum fun j (_ : j ∈ univ) => sum_le_sum fun i (_ : i ∈ univ) =>
      (le_abs_self _).trans (hcov j i)
  have e := bernExp_mul_eq_bernCov_add q (fun w => if G w = y then 1 else 0) (patInd T univ b)
  have hL0 : 0 ≤ readingLaw q G y := bernExp_nonneg hq fun w => by split_ifs <;> norm_num
  have hL1 : readingLaw q G y ≤ 1 :=
    (bernExp_mono hq (g := fun _ => 1) fun w => by split_ifs <;> norm_num).trans_eq
      (bernExp_const q 1)
  have h3 := hfair b
  have hpow : (0 : ℝ) ≤ 2 ^ d := by positivity
  rw [abs_le] at h1 h2 h3 ⊢
  rw [readingLaw] at hL0 hL1 ⊢
  have e' := congrArg (2 ^ d * ·) e
  simp only [mul_comm (ite _ _ _) (patInd T univ b _)] at e'
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 hpow,
    mul_le_mul_of_nonneg_left h1.2 hpow, mul_le_mul_of_nonneg_left h2.1 hpow,
    mul_le_mul_of_nonneg_left h2.2 hpow, mul_nonneg (sub_nonneg.2 h3.2) hL0,
    mul_nonneg (neg_le_iff_add_nonneg.1 h3.1) hL0, mul_nonneg hδ0 (sub_nonneg.2 hL1)]

/-- The constant of the display lemma for `d` tags and `l` payload bits. -/
def displayConst (d l : ℕ) : ℕ := 44 * 8 ^ d * l * (d + 1) + 1

/-- **The finite display lemma**, for `d` tags and `l` payload bits. -/
theorem exists_display_finite {d l : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ] {p : γ → ℝ}
    {T : (γ → Bool) → Fin d → Bool} {F : (γ → Bool) → Fin l → Bool} {b : Fin d → Bool} {δ : ℝ}
    (hp : FullSupport p) (hT : Monotone T) (hF : Monotone F) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hfair : NearFair p T δ) (hnbr : ∀ j, NbrClose p T (fun x => F x j) b δ) :
    ∃ ν ∈ finiteImageLaws (Fin l → Bool), ∀ y,
      |2 ^ d * bernExp p (fun x => patInd T univ b x * (if F x = y then 1 else 0)) - ν y| ≤
        displayConst d l * δ := by
  obtain ⟨β, _, _, q, π, G, hq, hπ, hG, hcov, hagree⟩ :=
    exists_resetAll hp hT hF hδ0 hδ hfair hnbr
  refine ⟨readingLaw q G, readingLaw_mem_finiteImageLaws hq.isBias hG, fun y => ?_⟩
  have hest := abs_display_estimate (T := fun w => T (π w)) (F := fun w => F (π w))
    hq.isBias (hT.comp hπ.1) hG hδ0 (hfair.ext hπ) hcov hagree y
  have e : bernExp q (fun w => patInd (fun w => T (π w)) univ b w *
      (if F (π w) = y then 1 else 0)) =
      bernExp p (fun x => patInd T univ b x * (if F x = y then 1 else 0)) :=
    hπ.2 fun x => patInd T univ b x * (if F x = y then 1 else 0)
  rw [e] at hest
  refine hest.trans_eq ?_
  rw [displayConst, show (8 : ℕ) = 2 * 4 from rfl, mul_pow]
  push_cast
  ring

/-! ### The display for closure laws -/

section Closure

variable {d l n : ℕ} (p : Fin n → ℝ) (f : (Fin n → Bool) → Cube (d + l))

/-- The law of a reading of `d` tags followed by `l` payload bits, at a word. -/
theorem readingLaw_append (c : Cube d) (y : Cube l) :
    readingLaw p f (Fin.append c y) = bernExp p (fun x =>
      patInd (fun x i => f x (Fin.castAdd l i)) univ c x *
        (if (fun j => f x (Fin.natAdd d j)) = y then 1 else 0)) := by
  refine bernExp_congr p fun x => ?_
  have key : f x = Fin.append c y ↔
      (fun i => f x (Fin.castAdd l i)) = c ∧ (fun j => f x (Fin.natAdd d j)) = y := by
    constructor
    · rintro h
      simp [h]
    · rintro ⟨rfl, rfl⟩
      exact Fin.append_castAdd_natAdd.symm
  rw [patInd_univ]
  by_cases h1 : (fun i => f x (Fin.castAdd l i)) = c <;>
    by_cases h2 : (fun j => f x (Fin.natAdd d j)) = y <;> simp [key, h1, h2]

/-- The mass of a tag pattern under a reading. -/
theorem sum_readingLaw_append (c : Cube d) :
    ∑ y, readingLaw p f (Fin.append c y) =
      bernExp p (patInd (fun x i => f x (Fin.castAdd l i)) univ c) := by
  simp only [readingLaw_append]
  rw [← bernExp_finset_sum]
  exact bernExp_congr p fun x => by simp

/-- The mass of a tag pattern and a payload bit under a reading. -/
theorem sum_filter_readingLaw_append (c : Cube d) (j : Fin l) :
    ∑ y with y j = true, readingLaw p f (Fin.append c y) =
      bernExp p (fun x => patInd (fun x i => f x (Fin.castAdd l i)) univ c x *
        bitInd (f x (Fin.natAdd d j))) := by
  simp only [readingLaw_append]
  rw [← bernExp_finset_sum]
  refine bernExp_congr p fun x => ?_
  rw [← mul_sum, sum_ite_eq]
  simp [bitInd]

end Closure

/-- **The display lemma** for laws in the closure, with `d` tags followed by `l` payload bits. -/
theorem exists_display_closure_explicit {d l : ℕ} {μ : Cube (d + l) → ℝ}
    (hμ : μ ∈ closure (finiteImageLaws (Cube (d + l)))) {b : Cube d} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 8) (hfair : ∀ c : Cube d, |2 ^ d * ∑ y : Cube l, μ (Fin.append c y) - 1| ≤ δ)
    (hnbr : ∀ (i : Fin d) (j : Fin l), |2 ^ d * ∑ y with y j = true, μ (Fin.append b y) -
      2 ^ d * ∑ y with y j = true, μ (Fin.append (Function.update b i (!b i)) y)| ≤ δ) :
    ∃ ν ∈ closure (finiteImageLaws (Cube l)),
      ∀ y, |2 ^ d * μ (Fin.append b y) - ν y| ≤ displayConst d l * δ := by
  obtain ⟨C, hC, hCdef⟩ : ∃ C : ℝ, 0 ≤ C ∧ (displayConst d l : ℝ) = C :=
    ⟨_, Nat.cast_nonneg _, rfl⟩
  rw [hCdef]
  refine exists_forall_abs_sub_le_of_isCompact (isCompact_closure_finiteImageLaws (Cube l))
    (fun y => 2 ^ d * μ (Fin.append b y)) (C * δ) fun ε hε => ?_
  -- approximate `μ` within `η` by a finite reading `f`
  set M : ℝ := 2 ^ d * 2 ^ l with hMdef
  have hM : 0 ≤ M := by positivity
  have hR : 0 ≤ 2 ^ d + 2 * C * M := by positivity
  obtain ⟨η, hη, hηA⟩ := exists_pos_mul_lt (lt_min one_pos hε) (16 * M + (2 ^ d + 2 * C * M))
  have hA1 := hηA.trans_le (min_le_left _ _)
  have hA2 := hηA.trans_le (min_le_right _ _)
  obtain ⟨n, p, f, hp, hf, hnear⟩ := exists_reading_near hμ hη
  have hsum (c : Cube d) (s : Finset (Cube l)) : |2 ^ d * ∑ y ∈ s, μ (Fin.append c y) -
      2 ^ d * ∑ y ∈ s, readingLaw p f (Fin.append c y)| ≤ M * η := by
    have hs : (s.card : ℝ) ≤ 2 ^ l := by
      have := s.card_le_univ
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
      exact_mod_cast this
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), hMdef, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_sum_sub_sum_le_card_mul (fun y => (hnear _).le) s).trans
      (mul_le_mul_of_nonneg_right hs hη.le)) (by positivity)
  have hMη := mul_nonneg hM hη.le
  -- the reading satisfies the hypotheses of the finite display with `δ + 2 M η`
  have hfair' : NearFair p (fun x i => f x (Fin.castAdd l i)) (δ + 2 * M * η) := fun c => by
    rw [← sum_readingLaw_append p f c]
    have h1 := hfair c
    have h2 := hsum c univ
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hnbr' (j : Fin l) : NbrClose p (fun x i => f x (Fin.castAdd l i))
      (fun x => f x (Fin.natAdd d j)) b (δ + 2 * M * η) := fun i => by
    beta_reduce
    rw [← sum_filter_readingLaw_append p f b j, ← sum_filter_readingLaw_append p f _ j]
    have h1 := hnbr i j
    have h2 := hsum b (univ.filter fun y : Cube l => y j = true)
    have h3 := hsum (Function.update b i (!b i)) (univ.filter fun y : Cube l => y j = true)
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hδ4 : δ + 2 * M * η ≤ 1 / 4 := by linarith [mul_nonneg hR hη.le]
  obtain ⟨ν, hν, hνb⟩ := exists_display_finite (T := fun x i => f x (Fin.castAdd l i))
    (F := fun x j => f x (Fin.natAdd d j)) (b := b) (δ := δ + 2 * M * η) hp
    (fun _ _ h _ => hf h _) (fun _ _ h _ => hf h _) (add_nonneg hδ0 (by positivity)) hδ4
    hfair' hnbr'
  rw [hCdef] at hνb
  clear hCdef
  refine ⟨ν, subset_closure hν, fun y => ?_⟩
  have hy := hνb y
  rw [← readingLaw_append] at hy
  have h0 := hnear (Fin.append b y)
  rw [abs_lt] at h0
  rw [abs_le] at hy ⊢
  have hpow : (0 : ℝ) ≤ 2 ^ d := by positivity
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h0.1.le hpow,
    mul_le_mul_of_nonneg_left h0.2.le hpow, mul_nonneg hR hη.le]

/-- **The display lemma** with a constant that is only said to exist. -/
theorem exists_display_closure (d l : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ μ ∈ closure (finiteImageLaws (Cube (d + l))), ∀ (b : Cube d) (δ : ℝ), 0 ≤ δ → δ ≤ 1 / 8 →
      (∀ c : Cube d, |2 ^ d * ∑ y : Cube l, μ (Fin.append c y) - 1| ≤ δ) →
      (∀ (i : Fin d) (j : Fin l), |2 ^ d * ∑ y with y j = true, μ (Fin.append b y) -
        2 ^ d * ∑ y with y j = true, μ (Fin.append (Function.update b i (!b i)) y)| ≤ δ) →
      ∃ ν ∈ closure (finiteImageLaws (Cube l)),
        ∀ y, |2 ^ d * μ (Fin.append b y) - ν y| ≤ C * δ :=
  ⟨displayConst d l, Nat.cast_nonneg _, fun _ hμ _ _ hδ0 hδ hfair hnbr =>
    exists_display_closure_explicit hμ hδ0 hδ hfair hnbr⟩

end PosetLaws.Undecidability
