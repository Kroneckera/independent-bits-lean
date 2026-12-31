/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import Mathlib.Tactic.Positivity.Basic

/-!
# Functions with increments bounded by an increasing function

`IncrementLE f a` says that `|f y - f x| ≤ a y - a x` for `x ≤ y`: along the order, `f` changes at
most as much as `a`. Then `a`, `a + f` and `a - f` are increasing, so `f` is a difference of
increasing functions with a prescribed bound. The relation is stable under sums, products of
functions bounded by one (`IncrementLE.mul`: the bounds add, so a product of `k` factors costs `k`
bounds) and Lipschitz functions of several variables (`IncrementLE.comp`).

*Newman's inequality* (`IncrementLE.abs_bernCov_le`): on a Bernoulli cube the covariance of two
functions is at most the covariance of the bounds of their increments. Consequences:

* *Two patterns* (`abs_bernCov_ite_eq_le`): for monotone readings `G`, `T` of the cube by bit
  vectors, `|Cov(1[G = y], 1[T = c])|` is at most the sum of the covariances of all pairs of single
  bits `Gⱼ`, `Tᵢ`.
* *Products*: the covariance of a product of increasing `[0, 1]`-valued functions with an increasing
  function is at most the sum of the covariances (`bernCov_finset_prod_le`), and so is that of
  `1 - ∏ i, (1 - f i)` (`bernCov_one_sub_finset_prod_le`).
* *Many factors*: if increasing functions with values in `[0, 1]` have pairwise covariances at most
  `κ`, then the mean of the product of `m` of them exceeds the product of the means by at most
  `m (m - 1) κ / 2` (`bernExp_prod_sub_prod_bernExp_mem`). In general the mean of a product of
  almost uncorrelated functions is almost the product of the means
  (`abs_bernExp_finset_prod_sub_le`).

See `GUIDE.md`, section 3.
-/

@[expose] public section

namespace BernoulliCube

open Finset

/-- The increments of `f` along the order are at most those of `a`. -/
def IncrementLE {α : Type*} [Preorder α] (f a : α → ℝ) : Prop :=
  ∀ ⦃x y⦄, x ≤ y → |f y - f x| ≤ a y - a x

section Preorder

variable {α : Type*} [Preorder α] {f g a b : α → ℝ}

/-- An increasing function bounds its own increments. -/
theorem _root_.Monotone.incrementLE (hf : Monotone f) : IncrementLE f f := fun _ _ h =>
  (abs_of_nonneg (sub_nonneg.2 (hf h))).le

/-- The increments of a constant are zero. -/
theorem incrementLE_const (c : ℝ) : IncrementLE (fun _ : α => c) fun _ => 0 := fun _ _ _ => by
  simp

/-- **Patterns**: along the order, the indicator of one word changes at most as much as the number
of ones. -/
theorem incrementLE_ite_eq {J : Type*} [Fintype J] (y : J → Bool) :
    IncrementLE (fun x : J → Bool => if x = y then 1 else 0) fun x => ∑ j, bitInd (x j) :=
  fun x x' h => by
    rcases eq_or_ne x x' with rfl | hne
    · simp
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hne
    have h₁ : 1 ≤ bitInd (x' j₀) - bitInd (x j₀) := by
      have h := h j₀
      revert h hj₀
      cases x j₀ <;> cases x' j₀ <;> simp [Bool.le_iff_imp]
    have h₂ : bitInd (x' j₀) - bitInd (x j₀) ≤ ∑ j, (bitInd (x' j) - bitInd (x j)) :=
      single_le_sum (f := fun j => bitInd (x' j) - bitInd (x j))
        (fun j _ => sub_nonneg.2 (monotone_bitInd (h j))) (mem_univ j₀)
    rw [← sum_sub_distrib]
    refine le_trans ?_ (h₁.trans h₂)
    dsimp only
    split_ifs <;> simp

namespace IncrementLE

/-- A bound for the increments is increasing. -/
theorem monotone (h : IncrementLE f a) : Monotone a := fun _ _ hxy =>
  sub_nonneg.1 ((abs_nonneg _).trans (h hxy))

/-- A bound for the increments plus the function is increasing. -/
theorem monotone_add (h : IncrementLE f a) : Monotone fun x => a x + f x := fun _ _ hxy => by
  linarith [(abs_le.1 (h hxy)).1]

/-- A bound for the increments minus the function is increasing. -/
theorem monotone_sub (h : IncrementLE f a) : Monotone fun x => a x - f x := fun _ _ hxy => by
  linarith [(abs_le.1 (h hxy)).2]

/-- A bound may be replaced by one with larger increments. -/
theorem mono (h : IncrementLE f a) (hab : Monotone fun x => b x - a x) : IncrementLE f b :=
  fun _ _ hxy => (h hxy).trans (by linarith [hab hxy])

/-- Increments along an increasing map. -/
theorem comp_monotone (h : IncrementLE f a) {β : Type*} [Preorder β] {G : β → α}
    (hG : Monotone G) : IncrementLE (fun x => f (G x)) fun x => a (G x) :=
  fun _ _ hxy => h (hG hxy)

/-- The increments of the negative. -/
protected theorem neg (h : IncrementLE f a) : IncrementLE (fun x => -f x) a := fun _ _ hxy => by
  rw [neg_sub_neg, abs_sub_comm]
  exact h hxy

/-- Reflection at a constant keeps the increments. -/
theorem const_sub (h : IncrementLE f a) (c : ℝ) : IncrementLE (fun x => c - f x) a :=
  fun _ _ hxy => by
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact h hxy

/-- The bounds of two functions add under sums. -/
protected theorem add (hf : IncrementLE f a) (hg : IncrementLE g b) :
    IncrementLE (fun x => f x + g x) fun x => a x + b x := fun x y hxy =>
  calc |f y + g y - (f x + g x)| = |(f y - f x) + (g y - g x)| := by ring_nf
    _ ≤ (a y - a x) + (b y - b x) := (abs_add_le _ _).trans (add_le_add (hf hxy) (hg hxy))
    _ = a y + b y - (a x + b x) := by ring

/-- The bounds of two functions add under differences. -/
protected theorem sub (hf : IncrementLE f a) (hg : IncrementLE g b) :
    IncrementLE (fun x => f x - g x) fun x => a x + b x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- The increments of a multiple. -/
theorem const_mul (hf : IncrementLE f a) (c : ℝ) :
    IncrementLE (fun x => c * f x) fun x => |c| * a x := fun x y hxy => by
  rw [← mul_sub, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hf hxy) (abs_nonneg c)

/-- The bounds of finitely many functions add up under sums. -/
theorem finset_sum {I : Type*} {f a : I → α → ℝ} {s : Finset I}
    (h : ∀ i ∈ s, IncrementLE (f i) (a i)) :
    IncrementLE (fun x => ∑ i ∈ s, f i x) fun x => ∑ i ∈ s, a i x := fun x y hxy => by
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => h i hi hxy)

/-- **Products**: the bounds of two functions with values in `[-1, 1]` add. -/
protected theorem mul (hf : IncrementLE f a) (hg : IncrementLE g b) (hf1 : ∀ x, |f x| ≤ 1)
    (hg1 : ∀ x, |g x| ≤ 1) : IncrementLE (fun x => f x * g x) fun x => a x + b x :=
  fun x y hxy =>
  calc |f y * g y - f x * g x| = |(f y - f x) * g y + f x * (g y - g x)| := by ring_nf
    _ ≤ |f y - f x| * |g y| + |f x| * |g y - g x| := by
        simpa only [abs_mul] using abs_add_le ((f y - f x) * g y) (f x * (g y - g x))
    _ ≤ (a y - a x) + (b y - b x) :=
        add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hg1 y)).trans (hf hxy))
          ((mul_le_of_le_one_left (abs_nonneg _) (hf1 x)).trans (hg hxy))
    _ = a y + b y - (a x + b x) := by ring

/-- The bounds of finitely many functions with values in `[-1, 1]` add up under products. -/
theorem finset_prod {I : Type*} {f a : I → α → ℝ} {s : Finset I}
    (h : ∀ i ∈ s, IncrementLE (f i) (a i)) (h1 : ∀ i ∈ s, ∀ x, |f i x| ≤ 1) :
    IncrementLE (fun x => ∏ i ∈ s, f i x) fun x => ∑ i ∈ s, a i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using incrementLE_const (α := α) 1
  | insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    refine (h i (mem_insert_self i s)).mul (ih (fun j hj => h j (mem_insert_of_mem hj))
      fun j hj => h1 j (mem_insert_of_mem hj)) (h1 i (mem_insert_self i s)) fun x => ?_
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun j hj => h1 j (mem_insert_of_mem hj) x

/-- **Lipschitz functions of several variables**: `Φ` has the constant `c i` in the coordinate `i`
on the points `x` with coordinates in `D`. -/
theorem comp {I : Type*} [Fintype I] {f a : I → α → ℝ} (h : ∀ i, IncrementLE (f i) (a i))
    {D : Set ℝ} (hD : ∀ i x, f i x ∈ D) {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) {Φ : (I → ℝ) → ℝ}
    (hΦ : ∀ u v, (∀ i, u i ∈ D) → (∀ i, v i ∈ D) → |Φ u - Φ v| ≤ ∑ i, c i * |u i - v i|) :
    IncrementLE (fun x => Φ fun i => f i x) fun x => ∑ i, c i * a i x := fun x y hxy => by
  refine (hΦ _ _ (fun i => hD i y) fun i => hD i x).trans ?_
  rw [← sum_sub_distrib]
  exact sum_le_sum fun i _ => by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (h i hxy) (hc i)

/-- The absolute value has no larger increments. -/
protected theorem abs (h : IncrementLE f a) : IncrementLE (fun x => |f x|) a := fun _ _ hxy =>
  (abs_abs_sub_abs_le_abs_sub _ _).trans (h hxy)

/-- The bounds of two functions add under maxima. -/
protected theorem max (hf : IncrementLE f a) (hg : IncrementLE g b) :
    IncrementLE (fun x => max (f x) (g x)) fun x => a x + b x := fun x y hxy =>
  (abs_max_sub_max_le_max _ _ _ _).trans <| max_le
    (by linarith [hf hxy, (abs_nonneg _).trans (hg hxy)])
    (by linarith [hg hxy, (abs_nonneg _).trans (hf hxy)])

/-- The bounds of two functions add under minima. -/
protected theorem min (hf : IncrementLE f a) (hg : IncrementLE g b) :
    IncrementLE (fun x => min (f x) (g x)) fun x => a x + b x := fun x y hxy =>
  (abs_min_sub_min_le_max _ _ _ _).trans <| max_le
    (by linarith [hf hxy, (abs_nonneg _).trans (hg hxy)])
    (by linarith [hg hxy, (abs_nonneg _).trans (hf hxy)])

end IncrementLE

end Preorder

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {f g a b W : (ι → Bool) → ℝ}

namespace IncrementLE

/-- **Newman's inequality**: the covariance of two functions is at most that of the bounds of their
increments. -/
theorem abs_bernCov_le (hp : IsBias p) (hf : IncrementLE f a) (hg : IncrementLE g b) :
    |bernCov p f g| ≤ bernCov p a b := by
  -- Harris' inequality for the increasing functions `a ± f` and `b ± g`
  have h₁ := bernCov_nonneg hp hf.monotone_add hg.monotone_add
  have h₂ := bernCov_nonneg hp hf.monotone_sub hg.monotone_sub
  have h₃ := bernCov_nonneg hp hf.monotone_add hg.monotone_sub
  have h₄ := bernCov_nonneg hp hf.monotone_sub hg.monotone_add
  simp only [bernCov_add_left, bernCov_add_right, bernCov_sub_left, bernCov_sub_right]
    at h₁ h₂ h₃ h₄
  rw [abs_le]
  constructor <;> linarith

/-- The covariance with an increasing function is at most that of the bound of the increments. -/
theorem abs_bernCov_le_of_monotone (hp : IsBias p) (hf : IncrementLE f a) (hW : Monotone W) :
    |bernCov p f W| ≤ bernCov p a W :=
  hf.abs_bernCov_le hp hW.incrementLE

end IncrementLE

/-- **Covariance of two patterns** of monotone bit readings: bounded by the sum of the
covariances of the single bits. -/
theorem abs_bernCov_ite_eq_le {J I : Type*} [Fintype J] [Fintype I] (hp : IsBias p)
    {G : (ι → Bool) → J → Bool} {T : (ι → Bool) → I → Bool} (hG : Monotone G) (hT : Monotone T)
    (y : J → Bool) (c : I → Bool) :
    |bernCov p (fun x => if G x = y then 1 else 0) (fun x => if T x = c then 1 else 0)| ≤
      ∑ j, ∑ i, bernCov p (fun x => bitInd (G x j)) (fun x => bitInd (T x i)) := by
  simp only [← bernCov_finset_sum_right, ← bernCov_finset_sum_left]
  exact ((incrementLE_ite_eq y).comp_monotone hG).abs_bernCov_le hp
    ((incrementLE_ite_eq c).comp_monotone hT)

/-! ### Products and unions of increasing functions against an increasing function -/

/-- The covariance of a product of increasing `[0, 1]`-valued functions with an increasing function
is at most the sum of the covariances. -/
theorem bernCov_finset_prod_le (hp : IsBias p) {I : Type*} {s : Finset I}
    {f : I → (ι → Bool) → ℝ} (hf : ∀ i ∈ s, Monotone (f i))
    (h01 : ∀ i ∈ s, ∀ x, f i x ∈ Set.Icc (0 : ℝ) 1) (hW : Monotone W) :
    bernCov p (fun x => ∏ i ∈ s, f i x) W ≤ ∑ i ∈ s, bernCov p (f i) W := by
  have h := (IncrementLE.finset_prod (fun i hi => (hf i hi).incrementLE) fun i hi x =>
    abs_le.2 ⟨by linarith [(h01 i hi x).1], (h01 i hi x).2⟩).abs_bernCov_le_of_monotone hp hW
  rw [bernCov_finset_sum_left] at h
  exact (le_abs_self _).trans h

/-- The same for the complement of the product of the complements. -/
theorem bernCov_one_sub_finset_prod_le (hp : IsBias p) {I : Type*} {s : Finset I}
    {f : I → (ι → Bool) → ℝ} (hf : ∀ i ∈ s, Monotone (f i))
    (h01 : ∀ i ∈ s, ∀ x, f i x ∈ Set.Icc (0 : ℝ) 1) (hW : Monotone W) :
    bernCov p (fun x => 1 - ∏ i ∈ s, (1 - f i x)) W ≤ ∑ i ∈ s, bernCov p (f i) W := by
  have h := ((IncrementLE.finset_prod (fun i hi => (hf i hi).incrementLE.const_sub 1)
    fun i hi x => abs_le.2 ⟨by linarith [(h01 i hi x).2], by linarith [(h01 i hi x).1]⟩).const_sub
      1).abs_bernCov_le_of_monotone hp hW
  rw [bernCov_finset_sum_left] at h
  exact (le_abs_self _).trans h

/-- **Many factors.** Let `Y 0, …, Y (m - 1)` be increasing functions with values in `[0, 1]` whose
pairwise covariances are at most `κ`. Then `0 ≤ E[∏ Y i] - ∏ E[Y i] ≤ m (m - 1) / 2 * κ`. -/
theorem bernExp_prod_sub_prod_bernExp_mem (hp : IsBias p) {Y : ℕ → (ι → Bool) → ℝ} {κ : ℝ} (m : ℕ)
    (hY : ∀ i < m, Monotone (Y i)) (hY01 : ∀ i < m, ∀ x, 0 ≤ Y i x ∧ Y i x ≤ 1)
    (hκ : ∀ j < m, ∀ i < j, bernCov p (Y i) (Y j) ≤ κ) :
    bernExp p (fun x => ∏ i ∈ range m, Y i x) - ∏ i ∈ range m, bernExp p (Y i) ∈
      Set.Icc 0 (m * (m - 1) / 2 * κ) := by
  induction m with
  | zero => simp [bernExp_const]
  | succ m ih =>
    obtain ⟨h₀, h₁⟩ := ih (fun i hi => hY i (hi.trans m.lt_succ_self))
      (fun i hi => hY01 i (hi.trans m.lt_succ_self)) fun j hj => hκ j (hj.trans m.lt_succ_self)
    have hmem {j : ℕ} (hj : j ∈ range m) : j < m + 1 := (mem_range.1 hj).trans m.lt_succ_self
    have hYm := hY m m.lt_succ_self
    -- the covariance of the product of the first `m` factors with the last one
    have hc₀ : 0 ≤ bernCov p (fun x => ∏ i ∈ range m, Y i x) (Y m) :=
      bernCov_nonneg hp (.finsetProd (fun j hj => hY j (hmem hj))
        fun j hj x => (hY01 j (hmem hj) x).1) hYm
    have hc₁ : bernCov p (fun x => ∏ i ∈ range m, Y i x) (Y m) ≤ m * κ :=
      (bernCov_finset_prod_le hp (fun j hj => hY j (hmem hj)) (fun j hj => hY01 j (hmem hj))
        hYm).trans ((sum_le_card_nsmul _ _ κ fun j hj =>
          hκ m m.lt_succ_self j (mem_range.1 hj)).trans_eq (by simp))
    have hE₀ : 0 ≤ bernExp p (Y m) := bernExp_nonneg hp fun x => (hY01 m m.lt_succ_self x).1
    have hE₁ : bernExp p (Y m) ≤ 1 :=
      (bernExp_mono hp fun x => (hY01 m m.lt_succ_self x).2).trans_eq (bernExp_const p 1)
    simp only [prod_range_succ]
    rw [bernExp_mul_eq_bernCov_add, add_sub_assoc, ← sub_mul]
    set u := bernExp p (fun x => ∏ i ∈ range m, Y i x) - ∏ i ∈ range m, bernExp p (Y i)
    refine ⟨add_nonneg hc₀ (mul_nonneg h₀ hE₀), ?_⟩
    calc bernCov p (fun x => ∏ i ∈ range m, Y i x) (Y m) + u * bernExp p (Y m)
        ≤ m * κ + m * (m - 1) / 2 * κ := add_le_add hc₁ ((mul_le_of_le_one_right h₀ hE₁).trans h₁)
      _ = (m + 1 : ℕ) * ((m + 1 : ℕ) - 1) / 2 * κ := by
          push_cast
          ring

/-- **Almost independent factors**: if the bounds `a i` of the increments of the functions `f i`
have pair covariances at most `κ` and the mean of `f i` is `q i` up to `κ`, then the mean of the
product is the product of the `q i` up to `κ` times the square of the number of factors. -/
theorem abs_bernExp_finset_prod_sub_le (hp : IsBias p) {I : Type*} {s : Finset I}
    {f a : I → (ι → Bool) → ℝ} {q : I → ℝ} {κ : ℝ} (hf : ∀ i ∈ s, IncrementLE (f i) (a i))
    (hf1 : ∀ i ∈ s, ∀ x, |f i x| ≤ 1)
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → bernCov p (a i) (a j) ≤ κ) (hq1 : ∀ i ∈ s, |q i| ≤ 1)
    (hq : ∀ i ∈ s, |bernExp p (f i) - q i| ≤ κ) :
    |bernExp p (fun x => ∏ i ∈ s, f i x) - ∏ i ∈ s, q i| ≤ s.card ^ 2 * κ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bernExp_const]
  | insert i s hi ih =>
    simp only [forall_mem_insert] at hf hf1 ha hq1 hq
    have ih := ih hf.2 hf1.2 (fun j hj k hk => (ha.2 j hj).2 k hk) hq1.2 hq.2
    have h1 : ∀ x, |∏ j ∈ s, f j x| ≤ 1 := fun x => by
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun j hj => hf1.2 j hj x
    have hc : |bernCov p (f i) fun x => ∏ j ∈ s, f j x| ≤ s.card * κ := by
      refine (hf.1.abs_bernCov_le hp (.finset_prod hf.2 hf1.2)).trans ?_
      rw [bernCov_finset_sum_right, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun j hj => ha.1.2 j hj (ne_of_mem_of_not_mem hj hi).symm
    have hE : |bernExp p fun x => ∏ j ∈ s, f j x| ≤ 1 :=
      (abs_bernExp_le hp h1).trans_eq (bernExp_const p 1)
    have h2 := mul_le_mul hq.1 hE (abs_nonneg _) ((abs_nonneg _).trans hq.1)
    have h3 := mul_le_mul hq1.1 ih (abs_nonneg _) zero_le_one
    rw [← abs_mul] at h2 h3
    simp only [prod_insert hi, bernExp_mul_eq_bernCov_add, card_insert_of_notMem hi,
      Nat.cast_add_one]
    calc _ = |bernCov p (f i) (fun x => ∏ j ∈ s, f j x) +
          (bernExp p (f i) - q i) * bernExp p (fun x => ∏ j ∈ s, f j x) +
          q i * (bernExp p (fun x => ∏ j ∈ s, f j x) - ∏ j ∈ s, q j)| := by ring_nf
      _ ≤ s.card * κ + κ * 1 + 1 * (s.card ^ 2 * κ) :=
        (abs_add_three _ _ _).trans (add_le_add (add_le_add hc h2) h3)
      _ ≤ (s.card + 1) ^ 2 * κ := by linarith [(abs_nonneg _).trans hc]

end Cube

end BernoulliCube
