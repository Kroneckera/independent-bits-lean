/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ChainLaw
public import BernoulliCube.Covariance
public import BernoulliCube.Pinned
public import BernoulliCube.Product

/-!
# Extensions of Bernoulli cubes and sampling of increasing fields

`IsCubeExt q p π` says that `π` maps the Bernoulli cube `(κ → Bool, q)` monotonically to
`(ι → Bool, p)` and preserves expectations, so that every function of the old word keeps its law
on the new cube. Such extensions compose and preserve covariances. See `GUIDE.md`, section 5.

*Pinning* (`exists_fullSupport_isCubeExt`): feeding a fair bit to every coordinate of bias `0` or
`1` and setting its value (`pin`) shows that every Bernoulli product is the image of a full-support
product, so increasing functions may be assumed to live on a full-support product.

*Sampling* (`exists_sample`): a `[0, 1]`-valued increasing function `h` is the success
probability of a bit `B x z` increasing in the old word `x` and in fresh coordinates `z` of a
full-support product: the event of prescribed probability `h x` from a nested family
(`exists_threshold_events`). On the cube `ι ⊕ Fin k` this gives `E[φ · B] = E[φ · h]` for every
function `φ` of the old word, with the bit `1` where `h = 1` and `0` where `h = 0`
(`exists_sampleExt`). A finite family `hᵢ` is sampled on separate blocks of fresh coordinates; the
bits are conditionally independent, and all bits of a set `S` succeed with probability
`E ∏_{i ∈ S} hᵢ` (`exists_sample_family`).

*Squarefree moments* (`exists_upperSet_indicator_moments`): for nonnegative increasing functions
`f i` there are an extension of cubes from a full-support product, upper sets `S i` and constants
`r i ≥ 0` with `E[∏_{i ∈ s} r i · 1_{S i}] = E[∏_{i ∈ s} f i]` for every `s`. The proof pins the
deterministic coordinates, divides each function by a bound `r i` of its values and samples the
quotients.
-/

@[expose] public section

namespace BernoulliCube

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Extensions of cubes -/

/-- `π` maps the Bernoulli cube `(κ → Bool, q)` monotonically to `(ι → Bool, p)`, preserving
expectations. -/
def IsCubeExt {κ : Type*} [Fintype κ] [DecidableEq κ] (q : κ → ℝ) (p : ι → ℝ)
    (π : (κ → Bool) → (ι → Bool)) : Prop :=
  Monotone π ∧ ∀ φ : (ι → Bool) → ℝ, bernExp q (fun w => φ (π w)) = bernExp p φ

/-- The identity is an extension of cubes. -/
theorem IsCubeExt.refl (p : ι → ℝ) : IsCubeExt p p id :=
  ⟨monotone_id, fun _ => rfl⟩

/-- Extensions of cubes compose. -/
theorem IsCubeExt.comp {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    {p : ι → ℝ} {q : κ → ℝ} {r : μ → ℝ} {π : (κ → Bool) → (ι → Bool)}
    {π' : (μ → Bool) → (κ → Bool)} (h : IsCubeExt q p π) (h' : IsCubeExt r q π') :
    IsCubeExt r p (fun w => π (π' w)) :=
  ⟨h.1.comp h'.1, fun φ => (h'.2 fun w => φ (π w)).trans (h.2 φ)⟩

/-- Extensions of cubes preserve covariances. -/
theorem IsCubeExt.bernCov_eq {κ : Type*} [Fintype κ] [DecidableEq κ] {p : ι → ℝ} {q : κ → ℝ}
    {π : (κ → Bool) → (ι → Bool)} (h : IsCubeExt q p π) (φ ψ : (ι → Bool) → ℝ) :
    bernCov q (fun w => φ (π w)) (fun w => ψ (π w)) = bernCov p φ ψ := by
  rw [bernCov, h.2 φ, h.2 ψ, h.2 fun x => φ x * ψ x, bernCov]

/-! ### Deterministic coordinates -/

/-- **Pinning.** Every Bernoulli product is the monotone image of a full-support product on the
same coordinates: deterministic coordinates get a fair bit and are pinned to their value. -/
theorem exists_fullSupport_isCubeExt {p : ι → ℝ} (hp : IsBias p) :
    ∃ q : ι → ℝ, FullSupport q ∧ ∃ π : (ι → Bool) → (ι → Bool), IsCubeExt q p π := by
  refine ⟨fun i => if p i = 0 ∨ p i = 1 then 1 / 2 else p i, fun i => ?_, pin p, monotone_pin p,
    fun φ => ?_⟩
  · dsimp only
    split_ifs with hi
    · norm_num
    · obtain ⟨h0, h1⟩ := not_or.1 hi
      exact ⟨(hp i).1.lt_of_ne' h0, (hp i).2.lt_of_ne h1⟩
  · -- the pinned word does not read the deterministic coordinates
    have hdep : DependsOn (fun x => φ (pin p x)) {i | ¬(p i = 0 ∨ p i = 1)} := fun x y h =>
      congrArg φ <| funext fun i => by
        by_cases h0 : p i = 0
        · simp [pin, h0]
        by_cases h1 : p i = 1
        · simp [pin, h1]
        simp [pin, h0, h1, h i (by simp [h0, h1])]
    rw [← bernExp_comp_pin p φ]
    exact bernExp_congr_bias hdep fun i hi => ite_eq_right hi

/-! ### Sampling an increasing field as a bit -/

omit [Fintype ι] [DecidableEq ι] in
/-- **Sampling a field.** A `[0, 1]`-valued increasing function `h` is the conditional success
probability of a bit `B x z` that is increasing in the old word `x` and the fresh word `z`, under
a full-support product on finitely many fresh coordinates. -/
theorem exists_sample [Finite ι] {h : (ι → Bool) → ℝ} (hh : Monotone h)
    (h01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    ∃ (k : ℕ) (q : Fin k → ℝ) (B : (ι → Bool) → (Fin k → Bool) → Bool), FullSupport q ∧
      (∀ x x' z z', x ≤ x' → z ≤ z' → B x z ≤ B x' z') ∧
      ∀ x, bernExp q (fun z => if B x z then 1 else 0) = h x := by
  classical
  cases nonempty_fintype ι
  -- nested events whose probabilities are the values of `h` in `(0, 1)`
  obtain ⟨q, B, hq, hB, hBu, hBS, hB0, hB1⟩ := exists_threshold_events
    ((univ.image h).filter fun v => 0 < v ∧ v < 1) fun v hv => (mem_filter.1 hv).2
  refine ⟨_, q, fun x z => decide (z ∈ B (h x)), hq, fun x x' z z' hx hz => ?_, fun x => ?_⟩
  · exact Bool.le_iff_imp.2 fun hxz =>
      decide_eq_true (hBu _ hz (hB (hh hx) (of_decide_eq_true hxz)))
  · simp only [decide_eq_true_eq]
    rw [bernExp_ite_one, Set.ofPred_mem_eq]
    rcases (h01 x).1.eq_or_lt with h0 | h0
    · rw [← h0, hB0 0 le_rfl, bernProb_empty]
    rcases (h01 x).2.eq_or_lt with h1 | h1
    · rw [h1, hB1 1 le_rfl, bernProb_univ]
    · exact hBS _ (mem_filter.2 ⟨mem_image_of_mem h (mem_univ x), h0, h1⟩)

/-- **Sampling extension.** An increasing `[0, 1]`-valued function is the conditional success
probability of an increasing bit on an extended cube. -/
theorem exists_sampleExt {p : ι → ℝ} (hp : FullSupport p) {h : (ι → Bool) → ℝ}
    (hh : Monotone h) (h01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    ∃ (k : ℕ) (q : Fin k → ℝ) (B : (ι ⊕ Fin k → Bool) → Bool),
      FullSupport (Sum.elim p q) ∧
      IsCubeExt (Sum.elim p q) p (fun w i => w (Sum.inl i)) ∧ Monotone B ∧
      (∀ φ : (ι → Bool) → ℝ,
        bernExp (Sum.elim p q) (fun w => φ (fun i => w (Sum.inl i)) * bitInd (B w)) =
          bernExp p (fun x => φ x * h x)) ∧
      (∀ w, h (fun i => w (Sum.inl i)) = 1 → B w = true) ∧
      (∀ w, h (fun i => w (Sum.inl i)) = 0 → B w = false) := by
  obtain ⟨k, q, B, hq, hB, hE⟩ := exists_sample hh h01
  refine ⟨k, q, fun w => B (fun i => w (Sum.inl i)) (fun j => w (Sum.inr j)),
    hp.sumElim hq, ⟨fun w w' hww' i => hww' (Sum.inl i), fun φ => bernExp_comp_inl p q φ⟩,
    fun w w' hww' => hB _ _ _ _ (fun i => hww' (Sum.inl i)) (fun j => hww' (Sum.inr j)),
    fun φ => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [bernExp_sumElim]
    refine bernExp_congr p fun x => ?_
    rw [← hE x, ← bernExp_const_mul]
    rfl
  -- the bit is a.s. `1` (resp. `0`); full support makes it so everywhere
  · have h0 := eq_zero_of_bernExp_eq_zero hq
      (f := fun z => 1 - (if B (fun i => w (Sum.inl i)) z then (1 : ℝ) else 0))
      (fun z => by split_ifs <;> norm_num)
      (by rw [bernExp_sub, bernExp_const, hE, hw, sub_self]) (fun j => w (Sum.inr j))
    by_contra hne
    simp [Bool.not_eq_true _ ▸ hne] at h0
  · have h0 := eq_zero_of_bernExp_eq_zero hq
      (f := fun z => if B (fun i => w (Sum.inl i)) z then (1 : ℝ) else 0)
      (fun z => by split_ifs <;> norm_num) ((hE _).trans hw) (fun j => w (Sum.inr j))
    by_contra hne
    simp [Bool.not_eq_false _ ▸ hne] at h0

/-- **Sampling a family of fields.** Increasing `[0, 1]`-valued functions `h i` are sampled by
increasing bits `B i` on the cube extended by one fresh full-support block per function: the
probability that the bits of a set `S` all succeed is `E ∏_{i ∈ S} h i`. -/
theorem exists_sample_family {κ : Type*} [Fintype κ] [DecidableEq κ] {p : ι → ℝ}
    {h : κ → (ι → Bool) → ℝ} (hh : ∀ i, Monotone (h i))
    (h01 : ∀ i x, 0 ≤ h i x ∧ h i x ≤ 1) :
    ∃ (k : κ → ℕ) (q : (Σ i, Fin (k i)) → ℝ)
      (B : κ → (ι ⊕ (Σ i, Fin (k i)) → Bool) → Bool),
      FullSupport q ∧ (∀ i, Monotone (B i)) ∧
      ∀ S : Finset κ,
        bernExp (Sum.elim p q) (fun w => ∏ i ∈ S, bitInd (B i w)) =
          bernExp p (fun x => ∏ i ∈ S, h i x) := by
  choose k q B hq hB hE using fun i => exists_sample (hh i) (h01 i)
  refine ⟨k, fun s => q s.1 s.2,
    fun i w => B i (fun j => w (Sum.inl j)) fun b => w (Sum.inr ⟨i, b⟩), fun s => hq s.1 s.2,
    fun i w w' hw => hB i _ _ _ _ (fun j => hw (Sum.inl j)) fun b => hw (Sum.inr ⟨i, b⟩),
    fun S => ?_⟩
  rw [bernExp_sumElim]
  refine bernExp_congr p fun x => ?_
  have key := bernExp_prod_sigma (fun s : Σ i, Fin (k i) => q s.1 s.2)
    fun i z => if i ∈ S then bitInd (B i x z) else 1
  simp only [Fintype.prod_ite_mem] at key
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [key, ← Fintype.prod_ite_mem S fun i => h i x]
  refine prod_congr rfl fun i _ => ?_
  split_ifs
  · exact hE i x
  · exact bernExp_const _ 1

/-! ### Multiples of increasing indicators -/

/-- The set where an increasing Boolean function is `true` is an upper set. -/
theorem _root_.Monotone.isUpperSet_setOf_eq_true {α : Type*} [Preorder α] {B : α → Bool}
    (hB : Monotone B) : IsUpperSet {w | B w = true} := fun _ _ hab ha =>
  Bool.le_iff_imp.1 (ha ▸ hB hab) rfl

/-- A multiple of the indicator of the event that a bit succeeds is the multiple of the bit. -/
theorem indicator_setOf_eq_true_apply {α : Type*} (B : α → Bool) (r : ℝ) (w : α) :
    {w | B w = true}.indicator (fun _ => r) w = r * bitInd (B w) := by
  cases h : B w <;> simp [Set.indicator, h]

/-- **Squarefree moments of nonnegative increasing functions are moments of multiples of
increasing indicators.** For a finite family of nonnegative increasing functions `f i` on a
Bernoulli product `p`, there are a full-support product `q` on the cube extended by fresh
coordinates, an extension of cubes `π` to the old cube, upper sets `S i` and constants
`r i ≥ 0` such that `E_q[∏_{i ∈ s} r i · 1_{S i}] = E_p[∏_{i ∈ s} f i]` for every `s`. -/
theorem exists_upperSet_indicator_moments {κ : Type*} [Fintype κ] [DecidableEq κ]
    {p : ι → ℝ} (hp : IsBias p) {f : κ → (ι → Bool) → ℝ} (hf : ∀ i, Monotone (f i))
    (hf0 : ∀ i x, 0 ≤ f i x) :
    ∃ (k : κ → ℕ) (q : ι ⊕ (Σ i, Fin (k i)) → ℝ)
      (π : (ι ⊕ (Σ i, Fin (k i)) → Bool) → ι → Bool)
      (S : κ → Set (ι ⊕ (Σ i, Fin (k i)) → Bool)) (r : κ → ℝ),
      FullSupport q ∧ IsCubeExt q p π ∧ (∀ i, IsUpperSet (S i)) ∧ (∀ i, 0 ≤ r i) ∧
      ∀ s : Finset κ, bernExp q (fun w => ∏ i ∈ s, (S i).indicator (fun _ => r i) w) =
        bernExp p (fun x => ∏ i ∈ s, f i x) := by
  obtain ⟨q₀, hq₀, π₀, hπ₀⟩ := exists_fullSupport_isCubeExt hp
  -- each function is at most the sum of its values
  set r : κ → ℝ := fun i => ∑ x, f i x
  have hr : ∀ i, 0 ≤ r i := fun i => sum_nonneg fun x _ => hf0 i x
  have hfr : ∀ i x, f i x ≤ r i := fun i x =>
    single_le_sum (f := f i) (fun y _ => hf0 i y) (mem_univ x)
  -- the conditional success probabilities, on the pinned full-support cube
  set h : κ → (ι → Bool) → ℝ := fun i x => f i (π₀ x) / r i
  have hh : ∀ i, Monotone (h i) := fun i => ((hf i).comp hπ₀.1).div_const (hr i)
  have h01 : ∀ i x, 0 ≤ h i x ∧ h i x ≤ 1 := fun i x =>
    ⟨div_nonneg (hf0 i _) (hr i), div_le_one_of_le₀ (hfr i _) (hr i)⟩
  have hrh : ∀ i x, r i * h i x = f i (π₀ x) := fun i x =>
    mul_div_cancel_of_imp' fun h0 => le_antisymm (h0 ▸ hfr i _) (hf0 i _)
  obtain ⟨k, qf, B, hqf, hB, hE⟩ := exists_sample_family (p := q₀) hh h01
  refine ⟨k, Sum.elim q₀ qf, fun w => π₀ fun j => w (Sum.inl j), fun i => {w | B i w = true},
    r, hq₀.sumElim hqf,
    hπ₀.comp ⟨fun w w' hw j => hw (Sum.inl j), bernExp_comp_inl q₀ qf⟩,
    fun i => (hB i).isUpperSet_setOf_eq_true, hr, fun s => ?_⟩
  calc bernExp (Sum.elim q₀ qf)
        (fun w => ∏ i ∈ s, {w | B i w = true}.indicator (fun _ => r i) w)
      = (∏ i ∈ s, r i) * bernExp (Sum.elim q₀ qf) (fun w => ∏ i ∈ s, bitInd (B i w)) := by
        rw [← bernExp_const_mul]
        exact bernExp_congr _ fun w => by
          simp only [indicator_setOf_eq_true_apply, prod_mul_distrib]
    _ = (∏ i ∈ s, r i) * bernExp q₀ (fun x => ∏ i ∈ s, h i x) := by rw [hE]
    _ = bernExp q₀ (fun x => ∏ i ∈ s, f i (π₀ x)) := by
        rw [← bernExp_const_mul]
        exact bernExp_congr _ fun x => by
          rw [← prod_mul_distrib]
          exact prod_congr rfl fun i _ => hrh i x
    _ = bernExp p (fun x => ∏ i ∈ s, f i x) := hπ₀.2 fun x => ∏ i ∈ s, f i x

end BernoulliCube
