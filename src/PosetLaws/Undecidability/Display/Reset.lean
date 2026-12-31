/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Display.ResetStep

/-!
# Resetting payload bits one tag at a time

Outline: GUIDE.md §6.6, the display lemma.

Statement in words: on a full-support Bernoulli cube, let `T` be a monotone reading of `d`
near-fair tag bits (`NearFair`), and let `H` be a monotone bit with close neighbours at the
tag pattern `b` (`NbrClose`). Then, on an extension of the cube, there is a monotone bit `h`
that agrees with `H` on `{T = b}` except on a set of probability `O(δ)` and has covariance
`O(δ)` with every tag (`exists_resetBit`); the same holds simultaneously for several payload
bits (`exists_resetAll`). The constant is `44 · 4ᵈ`.

Route: reset the bit successively in the tag directions `r = 0, …, d-1` (`exists_reset_step`).
The invariant `ResetInv` at stage `r` collects the means against patterns of the tags not yet
reset (`ResetMeans`), the means against `T_i = 1` and the later centre pattern for the tags
already reset (`ResetCross`), and the agreement with `H` at the centre (`ResetAgree`); it is
carried from stage `r` to `r + 1` (`resetInv_succ`), the neighbour condition entering through
the fixed sign of each change. At stage `d` it gives the covariance bound
(`abs_bernCov_of_resetInv`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset BernoulliCube

variable {d : ℕ} {α : Type}

/-! ### The tags below and from a stage -/

/-- The tags `i < r`, already reset at stage `r`. -/
def tagsBelow (d r : ℕ) : Finset (Fin d) := univ.filter fun i => i.val < r

/-- The tags `i ≥ r`, not yet reset at stage `r`. -/
def tagsFrom (d r : ℕ) : Finset (Fin d) := univ.filter fun i => r ≤ i.val

@[simp] theorem mem_tagsBelow {r : ℕ} {i : Fin d} : i ∈ tagsBelow d r ↔ i.val < r := by
  simp [tagsBelow]

@[simp] theorem mem_tagsFrom {r : ℕ} {i : Fin d} : i ∈ tagsFrom d r ↔ r ≤ i.val := by
  simp [tagsFrom]

theorem tagsBelow_succ (r : Fin d) : tagsBelow d (r.val + 1) = insert r (tagsBelow d r.val) := by
  ext i; simp only [mem_tagsBelow, mem_insert, Fin.ext_iff]; omega

theorem tagsFrom_eq_insert (r : Fin d) : tagsFrom d r.val = insert r (tagsFrom d (r.val + 1)) := by
  ext i; simp only [mem_tagsFrom, mem_insert, Fin.ext_iff]; omega

theorem tagsFrom_union_tagsBelow (r : ℕ) : tagsFrom d r ∪ tagsBelow d r = univ := by
  ext i; simp only [mem_union, mem_tagsFrom, mem_tagsBelow, mem_univ, iff_true]; omega

/-! ### Patterns split at a stage -/

section Patterns

variable (T : (α → Bool) → Fin d → Bool)

/-- The pattern of the new reset tag `r` is dominated by the pattern of the later tags. -/
theorem patInd_tagsFrom_le (r : Fin d) (b : Fin d → Bool) (x : α → Bool) :
    patInd T (tagsFrom d r.val) (Function.update b r true) x ≤
      patInd T (tagsFrom d (r.val + 1)) b x :=
  patInd_le_patInd T fun h i hi => by
    have hi' := mem_tagsFrom.1 hi
    rw [h i (mem_tagsFrom.2 (by omega)), Function.update_of_ne (by rintro rfl; omega)]

/-- The full pattern splits into the tags not yet reset and the reset tags. -/
theorem patInd_univ_split (r : ℕ) {c b : Fin d → Bool} (hcb : ∀ i : Fin d, i.val < r → c i = b i)
    (x : α → Bool) :
    patInd T univ c x = patInd T (tagsFrom d r) c x * patInd T (tagsBelow d r) b x := by
  rw [← tagsFrom_union_tagsBelow r, patInd_union,
    patInd_congr T (S := tagsBelow d r) (c' := b) (fun i hi => hcb i (mem_tagsBelow.1 hi)) x]

/-- Splitting off the reset tag `j` from the pattern of the tags from `j`. -/
theorem patInd_insert_tagsFrom {i j : Fin d} (hij : i ≠ j) (b : Fin d → Bool) (x : α → Bool) :
    patInd T (insert i (tagsFrom d j.val)) (Function.update b i true) x =
      patInd T (insert i (tagsFrom d (j.val + 1))) (Function.update b i true) x *
        patInd T {j} b x := by
  have e : insert i (tagsFrom d j.val) = insert i (tagsFrom d (j.val + 1)) ∪ {j} := by
    rw [tagsFrom_eq_insert j]
    ext k
    simp only [mem_insert, mem_union, mem_singleton]
    tauto
  rw [e, patInd_union, patInd_congr T (S := {j}) (c' := b)
    (fun k hk => by rw [mem_singleton.1 hk, Function.update_of_ne hij.symm]) x]

end Patterns

/-! ### The invariant of the iteration -/

variable [Fintype α] [DecidableEq α] {p : α → ℝ} {T : (α → Bool) → Fin d → Bool} {δ : ℝ}

/-- Means against patterns of the tags not yet reset at stage `r`. -/
def ResetMeans (r : ℕ) (K : ℝ) (p : α → ℝ) (T : (α → Bool) → Fin d → Bool)
    (H h : (α → Bool) → Bool) (b : Fin d → Bool) (δ : ℝ) : Prop :=
  ∀ (S : Finset (Fin d)) (c : Fin d → Bool), (∀ i ∈ S, r ≤ i.val) →
    |bernExp p (fun x => patInd T S c x * bitInd (h x)) -
      2 ^ r * bernExp p (fun x => patInd T S c x * patInd T (tagsBelow d r) b x * bitInd (H x))|
      ≤ K * δ

/-- Means against `T_i = 1` and the centre on the tags not yet reset, for the tags `i` already
reset at stage `r`. -/
def ResetCross (r : ℕ) (K : ℝ) (p : α → ℝ) (T : (α → Bool) → Fin d → Bool)
    (H h : (α → Bool) → Bool) (b : Fin d → Bool) (δ : ℝ) : Prop :=
  ∀ i : Fin d, i.val < r →
    |bernExp p (fun x =>
        patInd T (insert i (tagsFrom d r)) (Function.update b i true) x * bitInd (h x)) -
      2 ^ r / 2 *
        bernExp p (fun x => patInd T univ (Function.update b i true) x * bitInd (H x))| ≤ K * δ

/-- Agreement with `H` on the centre `T = b`. -/
def ResetAgree (K : ℝ) (p : α → ℝ) (T : (α → Bool) → Fin d → Bool) (H h : (α → Bool) → Bool)
    (b : Fin d → Bool) (δ : ℝ) : Prop :=
  bernExp p (fun x => patInd T univ b x * |bitInd (h x) - bitInd (H x)|) ≤ K * δ

/-- The invariant at stage `r`. -/
def ResetInv (r : ℕ) (K : ℝ) (p : α → ℝ) (T : (α → Bool) → Fin d → Bool)
    (H h : (α → Bool) → Bool) (b : Fin d → Bool) (δ : ℝ) : Prop :=
  ResetMeans r K p T H h b δ ∧ ResetCross r K p T H h b δ ∧ ResetAgree K p T H h b δ

theorem ResetInv.ext {β : Type} [Fintype β] [DecidableEq β] {q : β → ℝ}
    {π : (β → Bool) → (α → Bool)} (hπ : IsCubeExt q p π) {r : ℕ} {K : ℝ}
    {H h : (α → Bool) → Bool} {b : Fin d → Bool} (hinv : ResetInv r K p T H h b δ) :
    ResetInv r K q (fun w => T (π w)) (fun w => H (π w)) (fun w => h (π w)) b δ := by
  obtain ⟨hm, hc, ha⟩ := hinv
  refine ⟨fun S c hS => ?_, fun i hi => ?_, ?_⟩
  · have := hm S c hS
    rwa [← hπ.2, ← hπ.2] at this
  · have := hc i hi
    rwa [← hπ.2, ← hπ.2] at this
  · rwa [ResetAgree, ← hπ.2] at ha

theorem resetInv_zero (p : α → ℝ) (T : (α → Bool) → Fin d → Bool) (H : (α → Bool) → Bool)
    (b : Fin d → Bool) (δ : ℝ) : ResetInv 0 0 p T H H b δ :=
  ⟨fun S c _ => by simp [tagsBelow, patInd_empty], fun i hi => absurd hi i.val.not_lt_zero,
    by simp [ResetAgree, bernExp_const]⟩

theorem ResetMeans.mono {r : ℕ} {K K' : ℝ} {H h : (α → Bool) → Bool} {b : Fin d → Bool}
    (hδ0 : 0 ≤ δ) (hKK' : K ≤ K') (hm : ResetMeans r K p T H h b δ) :
    ResetMeans r K' p T H h b δ :=
  fun S c hS => (hm S c hS).trans (mul_le_mul_of_nonneg_right hKK' hδ0)

/-! ### One stage of the iteration -/

section Succ

variable {H h h' : (α → Bool) → Bool} {b : Fin d → Bool} {r : Fin d} {K : ℝ}

/-- The one-step formula of the new bit against patterns avoiding `r`. -/
def StepFormula (p : α → ℝ) (T : (α → Bool) → Fin d → Bool) (h h' : (α → Bool) → Bool)
    (b : Fin d → Bool) (r : Fin d) (δ : ℝ) : Prop :=
  ∀ (S : Finset (Fin d)) (c : Fin d → Bool), r ∉ S →
    |bernExp p (fun x => patInd T S c x * bitInd (h' x)) -
      2 * bernExp p (fun x => patInd T S c x * patInd T {r} b x * bitInd (h x))| ≤ 64 * δ

/-- The bit moves in the direction `b r` only. -/
def FixedSign (h h' : (α → Bool) → Bool) (b : Fin d → Bool) (r : Fin d) : Prop :=
  (b r = true → ∀ x, h x = true → h' x = true) ∧ (b r = false → ∀ x, h' x = true → h x = true)

theorem resetMeans_succ (hinv : ResetMeans r.val K p T H h b δ)
    (hstep : StepFormula p T h h' b r δ) :
    ResetMeans (r.val + 1) (2 * K + 64) p T H h' b δ := by
  intro S c hS
  have hr : r ∉ S := fun hm => by have := hS r hm; omega
  have hP x : patInd T S c x * patInd T {r} b x =
      patInd T (insert r S) (Function.update c r (b r)) x :=
    (patInd_insert_update T hr c b x).symm
  have hB x : patInd T (insert r (tagsBelow d r.val)) b x =
      patInd T (tagsBelow d r.val) b x * patInd T {r} b x := by
    simpa using patInd_insert_update T (by simp) b b x
  have hIH := hinv (insert r S) (Function.update c r (b r)) fun i hi => by
    rcases mem_insert.1 hi with rfl | h1
    · exact le_rfl
    · have := hS i h1; omega
  have hs := hstep S c hr
  simp only [hP] at hs
  have e : bernExp p (fun x => patInd T S c x * patInd T (tagsBelow d (r.val + 1)) b x *
      bitInd (H x)) = bernExp p (fun x => patInd T (insert r S) (Function.update c r (b r)) x *
        patInd T (tagsBelow d r.val) b x * bitInd (H x)) :=
    bernExp_congr p fun x => by rw [tagsBelow_succ, hB, ← hP]; ring
  rw [e, pow_succ]
  rw [abs_le] at hs hIH ⊢
  constructor <;> linarith [hs.1, hs.2, hIH.1, hIH.2]

/-- The absolute difference of two bits ordered by an implication is the difference. -/
theorem abs_bitInd_sub_eq_of_imp {u v : Bool} (h : u = true → v = true) :
    |bitInd v - bitInd u| = bitInd v - bitInd u := by
  revert h
  cases u <;> cases v <;> norm_num [bitInd]

/-- The two means of the pattern of the tags `≥ r + 1` differ, after the reset, by at most
`(3 K + 65) δ`: both are compared with the nominal means of `H` at the centre and at its
neighbour in direction `r`. -/
theorem abs_bernExp_patInd_tagsFrom_sub_le (hnbr : NbrClose p T H b δ)
    (hinv : ResetMeans r.val K p T H h b δ)
    (hinv' : ResetMeans (r.val + 1) (2 * K + 64) p T H h' b δ) :
    |bernExp p (fun x => patInd T (tagsFrom d (r.val + 1)) b x * bitInd (h' x)) -
      bernExp p (fun x => patInd T (tagsFrom d (r.val + 1)) b x * bitInd (h x))| ≤
        (3 * K + 65) * δ := by
  have hA := hinv' (tagsFrom d (r.val + 1)) b fun i hi => mem_tagsFrom.1 hi
  have hX := hinv (tagsFrom d (r.val + 1)) b fun i hi => by have := mem_tagsFrom.1 hi; omega
  have hr : r ∉ tagsFrom d (r.val + 1) ∪ tagsBelow d r.val := by simp
  have hins : insert r (tagsFrom d (r.val + 1) ∪ tagsBelow d r.val) = univ := by
    ext i; simp only [mem_insert, mem_union, mem_tagsFrom, mem_tagsBelow, mem_univ, iff_true,
      Fin.ext_iff]; omega
  have e1 : bernExp p (fun x => patInd T (tagsFrom d (r.val + 1)) b x *
      patInd T (tagsBelow d (r.val + 1)) b x * bitInd (H x)) =
      bernExp p (fun x => patInd T univ b x * bitInd (H x)) :=
    bernExp_congr p fun x => by rw [← patInd_union, tagsFrom_union_tagsBelow]
  have e2 : bernExp p (fun x => patInd T (tagsFrom d (r.val + 1)) b x *
      patInd T (tagsBelow d r.val) b x * bitInd (H x)) =
      bernExp p (fun x => patInd T univ b x * bitInd (H x)) +
      bernExp p (fun x => patInd T univ (Function.update b r (!b r)) x * bitInd (H x)) := by
    rw [← bernExp_add]
    exact bernExp_congr p fun x => by rw [← patInd_union, patInd_split T hr b x, hins]; ring
  -- the neighbour condition, scaled from `2 ^ d` down to `2 ^ r`
  have hsm : |2 ^ r.val * (bernExp p (fun x => patInd T univ b x * bitInd (H x)) -
      bernExp p (fun x => patInd T univ (Function.update b r (!b r)) x * bitInd (H x)))| ≤ δ := by
    have h := hnbr r
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)] at h
    rw [abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) r.isLt.le)
      (abs_nonneg _)).trans h
  rw [e1, pow_succ] at hA
  rw [e2] at hX
  rw [abs_le] at hA hX hsm ⊢
  constructor <;> linarith [hA.1, hA.2, hX.1, hX.2, hsm.1, hsm.2]

/-- The fixed sign turns the change of mean on the later tags into an `L¹` bound. -/
theorem bernExp_patInd_mul_abs_sub_le (hnbr : NbrClose p T H b δ)
    (hinv : ResetMeans r.val K p T H h b δ)
    (hinv' : ResetMeans (r.val + 1) (2 * K + 64) p T H h' b δ) (hsign : FixedSign h h' b r) :
    bernExp p (fun x => patInd T (tagsFrom d (r.val + 1)) b x * |bitInd (h' x) - bitInd (h x)|)
      ≤ (3 * K + 65) * δ := by
  have hcore := abs_bernExp_patInd_tagsFrom_sub_le hnbr hinv hinv'
  rcases hbr : b r
  · rw [abs_sub_comm] at hcore
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans hcore)
    rw [← bernExp_sub]
    exact bernExp_congr p fun x => by
      rw [abs_sub_comm, abs_bitInd_sub_eq_of_imp (hsign.2 hbr x)]; ring
  · refine le_trans (le_of_eq ?_) ((le_abs_self _).trans hcore)
    rw [← bernExp_sub]
    exact bernExp_congr p fun x => by rw [abs_bitInd_sub_eq_of_imp (hsign.1 hbr x)]; ring

theorem resetCross_succ (hp : IsBias p) (hδ0 : 0 ≤ δ)
    (hinv : ResetMeans r.val K p T H h b δ) (hcross : ResetCross r.val K p T H h b δ)
    (hstep : StepFormula p T h h' b r δ)
    (habs : bernExp p (fun x =>
      patInd T (tagsFrom d (r.val + 1)) b x * |bitInd (h' x) - bitInd (h x)|) ≤ (3 * K + 65) * δ) :
    ResetCross (r.val + 1) (4 * K + 66) p T H h' b δ := by
  intro i hi
  rcases (show i.val < r.val ∨ i = r by rw [Fin.ext_iff]; omega) with hlt | rfl
  · -- the tag `i` lies below `r`: the one-step formula against the pattern at `i`
    have hne : i ≠ r := by rintro rfl; exact lt_irrefl _ hlt
    have hS := hstep (insert i (tagsFrom d (r.val + 1))) (Function.update b i true)
      (by simp [hne.symm])
    simp only [← patInd_insert_tagsFrom T hne b] at hS
    have hC := hcross i hlt
    rw [show (2 : ℝ) ^ (r.val + 1) / 2 = 2 * (2 ^ r.val / 2) by rw [pow_succ]; ring]
    rw [abs_le] at hS hC ⊢
    constructor <;> linarith [hS.1, hS.2, hC.1, hC.2]
  · -- the tag `i` is `r` itself: the means against the pattern from `r`, moved by `habs`
    rw [← tagsFrom_eq_insert]
    have hA : |bernExp p (fun x => patInd T (tagsFrom d i.val) (Function.update b i true) x *
        bitInd (h' x)) - bernExp p (fun x => patInd T (tagsFrom d i.val)
          (Function.update b i true) x * bitInd (h x))| ≤ (3 * K + 65) * δ := by
      rw [← bernExp_sub]
      refine (abs_bernExp_le hp fun x => ?_).trans habs
      rw [← mul_sub, abs_mul, abs_of_nonneg (patInd_nonneg _ _ _ _)]
      exact mul_le_mul_of_nonneg_right (patInd_tagsFrom_le T i b x) (abs_nonneg _)
    have hB := hinv (tagsFrom d i.val) (Function.update b i true) fun j hj => mem_tagsFrom.1 hj
    simp only [← patInd_univ_split T i.val (c := Function.update b i true) (b := b) fun j hj =>
      Function.update_of_ne (by rintro rfl; exact lt_irrefl _ hj) _ _] at hB
    rw [show (2 : ℝ) ^ (i.val + 1) / 2 = 2 ^ i.val by rw [pow_succ]; ring]
    rw [abs_le] at hA hB ⊢
    constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]

theorem resetAgree_succ (hp : IsBias p) (hδ0 : 0 ≤ δ) (hagree : ResetAgree K p T H h b δ)
    (habs : bernExp p (fun x =>
      patInd T (tagsFrom d (r.val + 1)) b x * |bitInd (h' x) - bitInd (h x)|) ≤ (3 * K + 65) * δ) :
    ResetAgree (4 * K + 66) p T H h' b δ := by
  have hpt x : patInd T univ b x * |bitInd (h' x) - bitInd (H x)| ≤
      patInd T univ b x * |bitInd (h x) - bitInd (H x)| +
        patInd T (tagsFrom d (r.val + 1)) b x * |bitInd (h' x) - bitInd (h x)| := by
    have h1 := mul_le_mul_of_nonneg_left (abs_sub_le (bitInd (h' x)) (bitInd (h x))
      (bitInd (H x))) (patInd_nonneg T univ b x)
    have h2 := mul_le_mul_of_nonneg_right (patInd_anti T (subset_univ (tagsFrom d (r.val + 1)))
      b x) (abs_nonneg (bitInd (h' x) - bitInd (h x)))
    linarith
  have := bernExp_mono hp hpt
  rw [bernExp_add] at this
  unfold ResetAgree at hagree ⊢
  linarith

/-- **The invariant passes from stage `r` to stage `r + 1`.** -/
theorem resetInv_succ (hp : IsBias p) (hK : 0 ≤ K) (hδ0 : 0 ≤ δ) (hnbr : NbrClose p T H b δ)
    (hinv : ResetInv r.val K p T H h b δ) (hsign : FixedSign h h' b r)
    (hstep : StepFormula p T h h' b r δ) : ResetInv (r.val + 1) (4 * K + 66) p T H h' b δ := by
  obtain ⟨h1, h2, h3⟩ := hinv
  have m1 := resetMeans_succ h1 hstep
  have habs := bernExp_patInd_mul_abs_sub_le hnbr h1 m1 hsign
  exact ⟨m1.mono hδ0 (by linarith), resetCross_succ hp hδ0 h1 h2 hstep habs,
    resetAgree_succ hp hδ0 h3 habs⟩

end Succ

/-! ### The last stage and the iteration -/

/-- At the last stage the bit has covariance `O(δ)` with every tag: with `U` and `V` the nominal
means of `H` at `b[i ↦ 1]` and at `b`, `cov(T_i, h) = (E[T_i h] - U/2) + (U - V)/2 +
V (1/2 - E T_i) - E T_i (E h - V)`. -/
theorem abs_bernCov_of_resetInv (hp : IsBias p) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hfair : NearFair p T δ) {H h : (α → Bool) → Bool} {b : Fin d → Bool}
    (hnbr : NbrClose p T H b δ) {K : ℝ} (hinv : ResetInv d K p T H h b δ) (i : Fin d) :
    |bernCov p (fun x => bitInd (h x)) (fun x => bitInd (T x i))| ≤ (2 * K + 4) * δ := by
  obtain ⟨hm, hc, -⟩ := hinv
  -- the mean of `h`, and its mean against `T_i`, at stage `d`
  have hE := hm ∅ b (by simp)
  simp only [patInd_empty, one_mul] at hE
  rw [show tagsBelow d d = univ by ext; simp] at hE
  have hX := hc i i.isLt
  rw [show tagsFrom d d = ∅ by ext; simp, insert_empty] at hX
  simp only [patInd_singleton_of_true T (c := Function.update b i true) (i := i) (by simp)] at hX
  -- the nominal means of `H` at `b` and at its neighbour `b[i ↦ 1]`
  have hUV : |2 ^ d * bernExp p (fun x => patInd T univ (Function.update b i true) x *
      bitInd (H x)) - 2 ^ d * bernExp p (fun x => patInd T univ b x * bitInd (H x))| ≤ δ := by
    rcases hbi : b i
    · simpa [abs_sub_comm, hbi] using hnbr i
    · simpa [← hbi] using hδ0
  have hV := bernExp_patInd_mul_mem hp (by linarith) hfair univ b (g := fun x => bitInd (H x))
    fun x => ⟨bitInd_nonneg _, bitInd_le_one _⟩
  have hV1 := mul_le_mul_of_nonneg_left (bernExp_mono hp fun x =>
    mul_le_of_le_one_right (patInd_nonneg T univ b x) (bitInd_le_one (H x))) (by positivity :
      (0 : ℝ) ≤ 2 ^ d)
  have hfb := (abs_le.1 (hfair b)).2
  obtain ⟨hm1, hm2⟩ := tagMean_mem hfair i
  have e : bernExp p (fun x => bitInd (T x i)) = tagMean p T i := rfl
  rw [bernCov_comm, eq_sub_of_add_eq (bernExp_mul_eq_bernCov_add p _ _).symm, e]
  set m := tagMean p T i
  set V := 2 ^ d * bernExp p (fun x => patInd T univ b x * bitInd (H x))
  set Eh := bernExp p (fun x => bitInd (h x))
  rw [abs_le] at hE hX hUV ⊢
  have hV0 : 0 ≤ V := mul_nonneg (by positivity) hV.1
  have hKδ : 0 ≤ K * δ := by linarith [hE.1, hE.2]
  have p1 := mul_nonneg (by linarith : 0 ≤ m) (by linarith [hE.2] : 0 ≤ K * δ - (Eh - V))
  have p2 := mul_nonneg (by linarith : 0 ≤ m) (by linarith [hE.1] : 0 ≤ K * δ + (Eh - V))
  have p3 := mul_nonneg (by linarith : 0 ≤ 1 - m) hKδ
  have p4 := mul_nonneg hV0 (by linarith : 0 ≤ δ / 2 - (1 / 2 - m))
  have p5 := mul_nonneg hV0 (by linarith : 0 ≤ δ / 2 + (1 / 2 - m))
  have p6 := mul_nonneg (by linarith : 0 ≤ 1 + δ - V) hδ0
  have p7 := mul_nonneg hδ0 (by linarith : 0 ≤ 1 / 4 - δ)
  constructor <;> linarith [hX.1, hX.2, hUV.1, hUV.2]

/-- The invariant at every stage `r ≤ d`, on an extension of the cube, with the constant
`22 (4ʳ - 1)`. -/
theorem exists_resetInv : ∀ r ≤ d, ∀ (γ : Type) [Fintype γ] [DecidableEq γ] (p : γ → ℝ)
    (T : (γ → Bool) → Fin d → Bool) (H : (γ → Bool) → Bool) (b : Fin d → Bool) (δ : ℝ),
    FullSupport p → Monotone T → Monotone H → 0 ≤ δ → δ ≤ 1 / 4 → NearFair p T δ →
    NbrClose p T H b δ →
      ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (q : β → ℝ)
        (π : (β → Bool) → (γ → Bool)) (h : (β → Bool) → Bool),
        FullSupport q ∧ IsCubeExt q p π ∧ Monotone h ∧
          ResetInv r (22 * (4 ^ r - 1)) q (fun w => T (π w)) (fun w => H (π w)) h b δ := by
  intro r
  induction r with
  | zero =>
    intro _ γ _ _ p T H b δ hp _ hH _ _ _ _
    refine ⟨γ, inferInstance, inferInstance, p, id, H, hp, IsCubeExt.refl p, hH, ?_⟩
    simpa using resetInv_zero p T H b δ
  | succ r ih =>
    intro hr γ _ _ p T H b δ hp hT hH hδ0 hδ hfair hnbr
    have hK : (0 : ℝ) ≤ 22 * (4 ^ r - 1) := by
      linarith [one_le_pow₀ (M₀ := ℝ) (n := r) (by norm_num : (1 : ℝ) ≤ 4)]
    obtain ⟨β, _, _, q, π, h, hq, hπ, hh, hinv⟩ :=
      ih (Nat.le_of_succ_le hr) γ p T H b δ hp hT hH hδ0 hδ hfair hnbr
    have hT' : Monotone fun w => T (π w) := hT.comp hπ.1
    obtain ⟨k, q', h', hq', hext, hh', hs1, hs0, hstep⟩ :=
      exists_reset_step hq hT' hh hδ0 hδ (hfair.ext hπ) ⟨r, hr⟩ b
    refine ⟨β ⊕ Fin k, inferInstance, inferInstance, Sum.elim q q',
      fun w => π (fun i => w (Sum.inl i)), h', hq', hπ.comp hext, hh', ?_⟩
    rw [show (22 : ℝ) * (4 ^ (r + 1) - 1) = 4 * (22 * (4 ^ r - 1)) + 66 by ring]
    refine resetInv_succ (r := ⟨r, hr⟩) hq'.isBias hK hδ0 ((hnbr.ext hπ).ext hext)
      (hinv.ext hext) ⟨hs1, hs0⟩ fun S c hS => ?_
    have hs := hstep S c hS
    rwa [← hext.2] at hs

/-- **Resetting one payload bit.** -/
theorem exists_resetBit {γ : Type} [Fintype γ] [DecidableEq γ] {p : γ → ℝ}
    {T : (γ → Bool) → Fin d → Bool} {H : (γ → Bool) → Bool} {b : Fin d → Bool} {δ : ℝ}
    (hp : FullSupport p) (hT : Monotone T) (hH : Monotone H) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hfair : NearFair p T δ) (hnbr : NbrClose p T H b δ) :
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (q : β → ℝ)
      (π : (β → Bool) → (γ → Bool)) (h : (β → Bool) → Bool),
      FullSupport q ∧ IsCubeExt q p π ∧ Monotone h ∧
      (∀ i, |bernCov q (fun w => bitInd (h w)) (fun w => bitInd (T (π w) i))| ≤
        44 * 4 ^ d * δ) ∧
      bernExp q (fun w => patInd T univ b (π w) * |bitInd (h w) - bitInd (H (π w))|) ≤
        44 * 4 ^ d * δ := by
  obtain ⟨β, _, _, q, π, h, hq, hπ, hh, hinv⟩ :=
    exists_resetInv d le_rfl γ p T H b δ hp hT hH hδ0 hδ hfair hnbr
  have h4 : (0 : ℝ) < 4 ^ d := by positivity
  exact ⟨β, inferInstance, inferInstance, q, π, h, hq, hπ, hh, fun i =>
    (abs_bernCov_of_resetInv hq.isBias hδ0 hδ (hfair.ext hπ) (hnbr.ext hπ) hinv i).trans
      (mul_le_mul_of_nonneg_right (by linarith) hδ0),
    hinv.2.2.trans (mul_le_mul_of_nonneg_right (by linarith) hδ0)⟩

/-- **Resetting all payload bits.** -/
theorem exists_resetAll {l : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ] {p : γ → ℝ}
    {T : (γ → Bool) → Fin d → Bool} {F : (γ → Bool) → Fin l → Bool} {b : Fin d → Bool} {δ : ℝ}
    (hp : FullSupport p) (hT : Monotone T) (hF : Monotone F) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hfair : NearFair p T δ) (hnbr : ∀ j, NbrClose p T (fun x => F x j) b δ) :
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (q : β → ℝ)
      (π : (β → Bool) → (γ → Bool)) (G : (β → Bool) → Fin l → Bool),
      FullSupport q ∧ IsCubeExt q p π ∧ Monotone G ∧
      (∀ j i, |bernCov q (fun w => bitInd (G w j)) (fun w => bitInd (T (π w) i))| ≤
        44 * 4 ^ d * δ) ∧
      ∀ j, bernExp q (fun w => patInd T univ b (π w) * |bitInd (G w j) - bitInd (F (π w) j)|)
        ≤ 44 * 4 ^ d * δ := by
  -- reset the payload bits `j < m` one after the other
  have key : ∀ m ≤ l, ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (q : β → ℝ)
      (π : (β → Bool) → (γ → Bool)) (G : (β → Bool) → Fin l → Bool),
      FullSupport q ∧ IsCubeExt q p π ∧ Monotone G ∧ ∀ j : Fin l, j.val < m →
        (∀ i, |bernCov q (fun w => bitInd (G w j)) (fun w => bitInd (T (π w) i))| ≤
          44 * 4 ^ d * δ) ∧
        bernExp q (fun w => patInd T univ b (π w) * |bitInd (G w j) - bitInd (F (π w) j)|) ≤
          44 * 4 ^ d * δ := by
    intro m
    induction m with
    | zero =>
      exact fun _ => ⟨γ, inferInstance, inferInstance, p, id, F, hp, IsCubeExt.refl p, hF,
        fun j hj => absurd hj j.val.not_lt_zero⟩
    | succ m ih =>
      intro hm
      obtain ⟨β, _, _, q, π, G, hq, hπ, hG, hprop⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨β', _, _, q', π', h, hq', hπ', hh, hcov, hagree⟩ :=
        exists_resetBit (T := fun w => T (π w)) (H := fun w => F (π w) ⟨m, hm⟩) hq (hT.comp hπ.1)
          (fun _ _ hw => hF (hπ.1 hw) _) hδ0 hδ (hfair.ext hπ) ((hnbr ⟨m, hm⟩).ext hπ)
      refine ⟨β', inferInstance, inferInstance, q', fun w => π (π' w),
        fun w j => if j.val = m then h w else G (π' w) j, hq', hπ.comp hπ', fun w w' hw j => ?_,
        fun j hj => ?_⟩
      · by_cases hj : j.val = m
        · simpa [hj] using hh hw
        · simpa [hj] using hG (hπ'.1 hw) j
      · by_cases hjm : j.val = m
        · obtain rfl : j = ⟨m, hm⟩ := Fin.ext hjm
          simpa using ⟨hcov, hagree⟩
        · obtain ⟨hc, ha⟩ := hprop j (by omega)
          simp only [hjm, ite_false]
          refine ⟨fun i => ?_, ?_⟩
          · rw [hπ'.bernCov_eq (fun x => bitInd (G x j)) (fun x => bitInd (T (π x) i))]
            exact hc i
          · rwa [hπ'.2 (fun x => patInd T univ b (π x) * |bitInd (G x j) - bitInd (F (π x) j)|)]
  obtain ⟨β, _, _, q, π, G, hq, hπ, hG, hprop⟩ := key l le_rfl
  exact ⟨β, inferInstance, inferInstance, q, π, G, hq, hπ, hG, fun j i => (hprop j j.isLt).1 i,
    fun j => (hprop j j.isLt).2⟩

end PosetLaws.Undecidability
