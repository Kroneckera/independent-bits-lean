/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Extension

/-!
# Tag patterns and near-fair tags on a Bernoulli cube

Outline: GUIDE.md §6.6, the display lemma.

For a monotone reading `T` of `d` tag bits of a Bernoulli cube, `patInd T S c` is the indicator
that `T` agrees with `c` on the tags in `S`. The tags are near-fair (`NearFair`) when every full
tag pattern has probability within `δ · 2⁻ᵈ` of `2⁻ᵈ`; a bit `H` has close neighbours at the
pattern `b` (`NbrClose`) when its nominal mean `2ᵈ P(T = b, H = 1)` differs by at most `δ` from
its nominal mean at each tag neighbour of `b`.

Statement in words: under near fairness every partial pattern on a set `S` of tags has
probability within `δ · 2^{-|S|}` of `2^{-|S|}` (`abs_two_pow_card_mul_bernExp_patInd_sub_le`),
each tag has mean within `δ / 2` of `1 / 2` (`tagMean_mem`), and a tag has covariance at most
`3δ` with every pattern of the other tags (`abs_bernCov_bitInd_patInd_le`). A pattern is the
product of an increasing and a decreasing pattern (`patInd_eq_mul`). Both conditions pass to
extensions of the cube (`NearFair.ext`, `NbrClose.ext`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset BernoulliCube

variable {d : ℕ} {α : Type}

/-! ### Tag patterns -/

/-- The indicator that the tag reading `T` agrees with `c` on the tags in `S`. -/
def patInd (T : (α → Bool) → Fin d → Bool) (S : Finset (Fin d)) (c : Fin d → Bool)
    (x : α → Bool) : ℝ :=
  if ∀ i ∈ S, T x i = c i then 1 else 0

section Patterns

variable (T : (α → Bool) → Fin d → Bool)

theorem patInd_nonneg (S : Finset (Fin d)) (c : Fin d → Bool) (x : α → Bool) :
    0 ≤ patInd T S c x := by
  unfold patInd; split_ifs <;> norm_num

theorem patInd_le_one (S : Finset (Fin d)) (c : Fin d → Bool) (x : α → Bool) :
    patInd T S c x ≤ 1 := by
  unfold patInd; split_ifs <;> norm_num

/-- A pattern indicator grows with its condition. -/
theorem patInd_le_patInd {S S' : Finset (Fin d)} {c c' : Fin d → Bool} {x x' : α → Bool}
    (h : (∀ i ∈ S, T x i = c i) → ∀ i ∈ S', T x' i = c' i) :
    patInd T S c x ≤ patInd T S' c' x' := by
  unfold patInd; split_ifs <;> simp_all

theorem patInd_anti {S S' : Finset (Fin d)} (h : S ⊆ S') (c : Fin d → Bool) (x : α → Bool) :
    patInd T S' c x ≤ patInd T S c x :=
  patInd_le_patInd T fun h' i hi => h' i (h hi)

theorem patInd_congr {S : Finset (Fin d)} {c c' : Fin d → Bool} (h : ∀ i ∈ S, c i = c' i)
    (x : α → Bool) : patInd T S c x = patInd T S c' x :=
  le_antisymm (patInd_le_patInd T fun h' i hi => (h' i hi).trans (h i hi))
    (patInd_le_patInd T fun h' i hi => (h' i hi).trans (h i hi).symm)

theorem patInd_empty (c : Fin d → Bool) (x : α → Bool) : patInd T ∅ c x = 1 := by
  simp [patInd]

theorem patInd_univ (c : Fin d → Bool) (x : α → Bool) :
    patInd T univ c x = if T x = c then 1 else 0 := by
  simp [patInd, funext_iff]

theorem patInd_union (S S' : Finset (Fin d)) (c : Fin d → Bool) (x : α → Bool) :
    patInd T (S ∪ S') c x = patInd T S c x * patInd T S' c x := by
  unfold patInd
  simp only [mem_union, or_imp, forall_and]
  split_ifs <;> simp_all

theorem patInd_singleton_of_true {i : Fin d} {c : Fin d → Bool} (hc : c i = true)
    (x : α → Bool) : patInd T {i} c x = bitInd (T x i) := by
  simp [patInd, bitInd, hc]

theorem patInd_singleton_of_false {i : Fin d} {c : Fin d → Bool} (hc : c i = false)
    (x : α → Bool) : patInd T {i} c x = 1 - bitInd (T x i) := by
  cases h : T x i <;> simp [patInd, bitInd, hc, h]

/-- Adding a tag to a pattern multiplies by the indicator at that tag. -/
theorem patInd_insert_update {S : Finset (Fin d)} {r : Fin d} (hr : r ∉ S) (c b : Fin d → Bool)
    (x : α → Bool) :
    patInd T (insert r S) (Function.update c r (b r)) x = patInd T S c x * patInd T {r} b x := by
  rw [insert_eq, union_comm, patInd_union,
    patInd_congr T (c' := c) fun i hi => Function.update_of_ne (by rintro rfl; exact hr hi) _ _,
    patInd_congr T (S := {r}) (c' := b) fun i hi => by
      rw [mem_singleton.1 hi, Function.update_self]]

/-- Splitting a pattern according to the value of one more tag. -/
theorem patInd_split {S : Finset (Fin d)} {i : Fin d} (hi : i ∉ S) (c : Fin d → Bool)
    (x : α → Bool) :
    patInd T S c x =
      patInd T (insert i S) c x + patInd T (insert i S) (Function.update c i (!c i)) x := by
  have h1 := patInd_insert_update T hi c c x
  have h2 := patInd_insert_update T hi c (Function.update c i (!c i)) x
  rw [Function.update_eq_self] at h1
  rw [Function.update_self] at h2
  suffices patInd T {i} c x + patInd T {i} (Function.update c i (!c i)) x = 1 by
    rw [h1, h2, ← mul_add, this, mul_one]
  cases hT : T x i <;> cases hc : c i <;> simp [patInd, hT, hc]

/-- A pattern is the product of its part on the tags where `c` is `true` (increasing in `T`) and
its part on the tags where `c` is `false` (decreasing in `T`). -/
theorem patInd_eq_mul (S : Finset (Fin d)) (c : Fin d → Bool) (x : α → Bool) :
    patInd T S c x =
      patInd T (S.filter fun i => c i = true) c x *
        patInd T (S.filter fun i => c i = false) c x := by
  rw [← patInd_union]
  congr 1
  ext i
  cases h : c i <;> simp [h]

variable {T}

theorem monotone_patInd_filter_true (hT : Monotone T) (S : Finset (Fin d)) (c : Fin d → Bool) :
    Monotone (patInd T (S.filter fun i => c i = true) c) := fun _ _ hx =>
  patInd_le_patInd T fun h i hi => by
    have := hT hx i
    rw [h i hi, (mem_filter.1 hi).2] at this
    rw [(mem_filter.1 hi).2]
    exact Bool.eq_true_of_true_le this

theorem antitone_patInd_filter_false (hT : Monotone T) (S : Finset (Fin d)) (c : Fin d → Bool) :
    Antitone (patInd T (S.filter fun i => c i = false) c) := fun _ _ hx =>
  patInd_le_patInd T fun h i hi => by
    have := hT hx i
    rw [h i hi, (mem_filter.1 hi).2] at this
    rw [(mem_filter.1 hi).2]
    exact Bool.eq_false_of_le_false this

end Patterns

/-! ### Near-fair tags -/

variable [Fintype α] [DecidableEq α]

/-- The tag law is within `δ · 2⁻ᵈ` of the fair law on every full tag pattern. -/
def NearFair (p : α → ℝ) (T : (α → Bool) → Fin d → Bool) (δ : ℝ) : Prop :=
  ∀ c : Fin d → Bool, |2 ^ d * bernExp p (patInd T univ c) - 1| ≤ δ

/-- The nominal mean of `H` at the pattern `b` is within `δ` of its nominal mean at each tag
neighbour of `b`. -/
def NbrClose (p : α → ℝ) (T : (α → Bool) → Fin d → Bool) (H : (α → Bool) → Bool)
    (b : Fin d → Bool) (δ : ℝ) : Prop :=
  ∀ i : Fin d, |2 ^ d * bernExp p (fun x => patInd T univ b x * bitInd (H x)) -
    2 ^ d * bernExp p (fun x => patInd T univ (Function.update b i (!b i)) x * bitInd (H x))| ≤ δ

/-- The mean of the tag `r`. -/
noncomputable def tagMean (p : α → ℝ) (T : (α → Bool) → Fin d → Bool) (r : Fin d) : ℝ :=
  bernExp p (fun x => bitInd (T x r))

variable {p : α → ℝ} {T : (α → Bool) → Fin d → Bool} {δ : ℝ}

/-- Every partial tag pattern has nearly its fair probability. -/
theorem abs_two_pow_card_mul_bernExp_patInd_sub_le (hfair : NearFair p T δ)
    (S : Finset (Fin d)) (c : Fin d → Bool) :
    |2 ^ S.card * bernExp p (patInd T S c) - 1| ≤ δ := by
  -- downward induction on the complement of `S`, from `univ` (the fair law)
  obtain ⟨U, hU⟩ : ∃ U, univ \ S = U := ⟨_, rfl⟩
  induction U using Finset.induction_on generalizing S c with
  | empty =>
    rw [sdiff_eq_empty_iff_subset, univ_subset_iff] at hU
    subst hU
    simpa using hfair c
  | @insert j U hj ih =>
    have hjS : j ∉ S := (mem_sdiff.1 (hU ▸ mem_insert_self j U)).2
    have hU' : univ \ insert j S = U := by rw [sdiff_insert, hU, erase_insert hj]
    have hA := ih (insert j S) c hU'
    have hB := ih (insert j S) (Function.update c j (!c j)) hU'
    rw [card_insert_of_notMem hjS, pow_succ] at hA hB
    rw [bernExp_congr p (patInd_split T hjS c), bernExp_add]
    rw [abs_le] at hA hB ⊢
    constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]

theorem abs_two_mul_tagMean_sub_le (hfair : NearFair p T δ) (r : Fin d) :
    |2 * tagMean p T r - 1| ≤ δ := by
  simpa [tagMean, bernExp_congr p (patInd_singleton_of_true T (i := r) (c := fun _ => true) rfl)]
    using
    abs_two_pow_card_mul_bernExp_patInd_sub_le hfair {r} (fun _ => true)

theorem tagMean_mem (hfair : NearFair p T δ) (r : Fin d) :
    (1 - δ) / 2 ≤ tagMean p T r ∧ tagMean p T r ≤ (1 + δ) / 2 := by
  have h := abs_le.mp (abs_two_mul_tagMean_sub_le hfair r)
  constructor <;> linarith [h.1, h.2]

/-- A pattern has expectation in `[0, 5/4]` against any `[0, 1]`-valued function. -/
theorem bernExp_patInd_mul_mem (hp : IsBias p) (hδ : δ ≤ 1 / 4) (hfair : NearFair p T δ)
    (S : Finset (Fin d)) (c : Fin d → Bool) {g : (α → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    0 ≤ bernExp p (fun x => patInd T S c x * g x) ∧
      bernExp p (fun x => patInd T S c x * g x) ≤ 5 / 4 := by
  have hpat := (abs_le.mp (abs_two_pow_card_mul_bernExp_patInd_sub_le hfair S c)).2
  have hD := bernExp_nonneg hp (patInd_nonneg T S c)
  have hpow : bernExp p (patInd T S c) ≤ 2 ^ S.card * bernExp p (patInd T S c) :=
    le_mul_of_one_le_left hD (one_le_pow₀ (by norm_num))
  refine ⟨bernExp_nonneg hp fun x => mul_nonneg (patInd_nonneg T S c x) (hg x).1,
    (bernExp_mono hp fun x => mul_le_of_le_one_right (patInd_nonneg T S c x) (hg x).2).trans ?_⟩
  linarith

/-- Numeric core: if `2 K u ≈ 1`, `2 v ≈ 1` and `K w ≈ 1` up to `δ ≤ 1/4`, with `K ≥ 1`, then
`|u - v w| ≤ 3 δ`. -/
theorem abs_sub_mul_le_of_bounds {u v w K : ℝ} (hK : 1 ≤ K) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hu : |K * 2 * u - 1| ≤ δ) (hv : |2 * v - 1| ≤ δ) (hw : |K * w - 1| ≤ δ) :
    |u - v * w| ≤ 3 * δ := by
  have hBC : |(2 * v - 1) * (K * w - 1)| ≤ δ * δ := by
    rw [abs_mul]
    exact mul_le_mul hv hw (abs_nonneg _) hδ0
  have hN : |(u - v * w) * (K * 2)| ≤ 3 * δ + δ * δ := by
    rw [show (u - v * w) * (K * 2) = (K * 2 * u - 1) - (2 * v - 1) - (K * w - 1) -
      (2 * v - 1) * (K * w - 1) by ring]
    rw [abs_le] at hu hv hw hBC ⊢
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2, hw.1, hw.2, hBC.1, hBC.2]
  rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ K * 2)] at hN
  nlinarith [mul_nonneg (abs_nonneg (u - v * w)) (sub_nonneg.2 hK),
    mul_le_mul_of_nonneg_left hδ hδ0]

/-- A tag has small covariance with every pattern of the other tags. -/
theorem abs_bernCov_bitInd_patInd_le (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hfair : NearFair p T δ) {r : Fin d} {S : Finset (Fin d)} (hr : r ∉ S) (c : Fin d → Bool) :
    |bernCov p (fun x => bitInd (T x r)) (patInd T S c)| ≤ 3 * δ := by
  have e : bernExp p (fun x => bitInd (T x r) * patInd T S c x) =
      bernExp p (patInd T (insert r S) (Function.update c r true)) :=
    bernExp_congr p fun x => by
      rw [patInd_insert_update T hr c (fun _ => true),
        patInd_singleton_of_true T (i := r) (c := fun _ => true) rfl, mul_comm]
  have h1 := abs_two_pow_card_mul_bernExp_patInd_sub_le hfair (insert r S)
    (Function.update c r true)
  rw [card_insert_of_notMem hr, pow_succ] at h1
  rw [eq_sub_of_add_eq (bernExp_mul_eq_bernCov_add p _ _).symm, e]
  exact abs_sub_mul_le_of_bounds (one_le_pow₀ (by norm_num)) hδ0 hδ h1
    (abs_two_mul_tagMean_sub_le hfair r) (abs_two_pow_card_mul_bernExp_patInd_sub_le hfair S c)

/-! ### Extensions of the cube -/

section Ext

variable {β : Type} [Fintype β] [DecidableEq β] {q : β → ℝ} {π : (β → Bool) → (α → Bool)}

theorem NearFair.ext (hπ : IsCubeExt q p π) (h : NearFair p T δ) :
    NearFair q (fun w => T (π w)) δ := by
  intro c
  have := h c
  rwa [← hπ.2] at this

theorem NbrClose.ext (hπ : IsCubeExt q p π) {H : (α → Bool) → Bool} {b : Fin d → Bool}
    (h : NbrClose p T H b δ) : NbrClose q (fun w => T (π w)) (fun w => H (π w)) b δ := by
  intro i
  have := h i
  rwa [← hπ.2, ← hπ.2] at this

end Ext

end PosetLaws.Undecidability
