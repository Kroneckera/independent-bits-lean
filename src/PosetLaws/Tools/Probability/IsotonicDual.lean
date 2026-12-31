/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Basic
public import PosetLaws.Tools.Probability.IsotonicScan
public import Mathlib.Algebra.Order.Group.Indicator

/-!
# A dual test on the tied levels of an increasing function

Tool on Mathlib and BernoulliCube. Outline: GUIDE.md §6.5,
the probabilistic toolbox of the display construction.

Statement in words: let `H` be increasing on the cube `ι → Bool`, `U` an up-set, and `μ` a
Bernoulli product. The dual test `w x` is the probability that `x` is kept by the rank scan of
the interval `[x ⊓ Y, x ⊔ Y]`, `Y` a sample of `μ`. Then `w` is decreasing on each level of
`H`, `E w = P(U)`, `E[f w] ≤ E[f 1_U]` for increasing `f`, `E[H w] = E[H 1_U]`, and
`E[g w] ≥ E g · P(U)` for increasing `g`. Averaging over the pair `(x, Y)` through its meet and
join (`μ x μ y = μ (x ⊓ y) μ (x ⊔ y)`) turns the per-interval counts of kept rows into these
expectations; a threshold (layer-cake) argument passes from up-sets to increasing functions.
-/

@[expose] public section

namespace PosetLaws.Tools

open Finset Function BernoulliCube

/-! ### Thresholds -/

/-- Layer cake: a weight of total zero with nonnegative mass on every upper threshold set of `u`
pairs nonnegatively with `u`. -/
theorem sum_mul_nonneg_of_threshold {α : Type*} [Fintype α] (a u : α → ℝ)
    (h0 : ∑ x, a x = 0) (h : ∀ t : ℝ, 0 ≤ ∑ x, {x | t ≤ u x}.indicator a x) :
    0 ≤ ∑ x, a x * u x := by
  have main : ∀ S : Finset ℝ, ∀ v : α → ℝ, (∀ x, v x ∈ S) →
      (∀ t : ℝ, 0 ≤ ∑ x, {x | t ≤ v x}.indicator a x) → 0 ≤ ∑ x, a x * v x := by
    intro S
    induction S using Finset.induction_on_max with
    | empty =>
      intro v hv _
      exact (Finset.sum_eq_zero fun x _ => (Finset.notMem_empty _ (hv x)).elim).ge
    | insert M s hs ih =>
      intro v hv h'
      rcases s.eq_empty_or_nonempty with hse | hne
      · have hconst : ∀ x, v x = M := fun x => by simpa [hse] using hv x
        simp [hconst, ← Finset.sum_mul, h0]
      · -- truncate `v` at the maximum `m` of `s`: the truncation takes values in `s`
        set m := s.max' hne
        have hmM : m < M := hs m (s.max'_mem hne)
        have hmem : ∀ x, v x = M ∨ v x ∈ s := fun x => Finset.mem_insert.1 (hv x)
        have hwS : ∀ x, min (v x) m ∈ s := fun x => by
          rcases hmem x with h1 | h1
          · simpa [h1, min_eq_right hmM.le] using s.max'_mem hne
          · have hle : v x ≤ m := s.le_max' _ h1
            rw [min_eq_left hle]
            exact h1
        have hyp : ∀ t : ℝ, 0 ≤ ∑ x, {x | t ≤ min (v x) m}.indicator a x := by
          intro t
          by_cases htm : t ≤ m
          · have e : ∀ x, {x | t ≤ min (v x) m}.indicator a x = {x | t ≤ v x}.indicator a x :=
              fun x => by simp [le_min_iff, htm]
            simpa only [e] using h' t
          · have e : ∀ x, {x | t ≤ min (v x) m}.indicator a x = 0 :=
              fun x => by simp [le_min_iff, htm]
            simp only [e, Finset.sum_const_zero, le_refl]
        have hsum : ∑ x, a x * v x = ∑ x, a x * min (v x) m +
            (M - m) * ∑ x, {x | M ≤ v x}.indicator a x := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rcases hmem x with h1 | h1
          · rw [h1, min_eq_right hmM.le,
              Set.indicator_of_mem (show x ∈ {x | M ≤ v x} from h1.symm.le)]
            ring
          · have hle : v x ≤ m := s.le_max' _ h1
            have hn : x ∉ {x | M ≤ v x} := fun hh => absurd hh (not_le.2 (hs _ h1))
            rw [min_eq_left hle, Set.indicator_of_notMem hn]
            ring
        have hnn : 0 ≤ ∑ x, a x * min (v x) m := ih (fun x => min (v x) m) hwS hyp
        have hpos : 0 ≤ (M - m) * ∑ x, {x | M ≤ v x}.indicator a x :=
          mul_nonneg (sub_nonneg.2 hmM.le) (h' M)
        rw [hsum]
        exact add_nonneg hnn hpos
  exact main (Finset.univ.image u) u (fun x => Finset.mem_image_of_mem u (Finset.mem_univ x)) h

theorem sum_mul_eq_zero_of_threshold {α : Type*} [Fintype α] (a u : α → ℝ)
    (h0 : ∑ x, a x = 0) (h : ∀ t : ℝ, ∑ x, {x | t ≤ u x}.indicator a x = 0) :
    ∑ x, a x * u x = 0 := by
  have h1 := sum_mul_nonneg_of_threshold a u h0 (fun t => (h t).ge)
  have h2 : 0 ≤ ∑ x, (fun x => -a x) x * u x := by
    refine sum_mul_nonneg_of_threshold (fun x => -a x) u
      (by rw [Finset.sum_neg_distrib, h0, neg_zero]) (fun t => ?_)
    have e : ∀ x, {x | t ≤ u x}.indicator (fun x => -a x) x = -{x | t ≤ u x}.indicator a x :=
      fun x => by by_cases hx : t ≤ u x <;> simp [hx]
    simp only [e, Finset.sum_neg_distrib, h t, neg_zero, le_refl]
  simp only [neg_mul, Finset.sum_neg_distrib] at h2
  linarith

theorem sum_indicator_one_eq_ncard {α : Type*} [Fintype α] (A : Set α) :
    ∑ x, A.indicator (1 : α → ℝ) x = A.ncard := by
  classical
  simp [Set.indicator_apply, Finset.sum_boole, Set.ncard_eq_toFinset_card']

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Pairs of words through their meet and join -/

omit [Fintype ι] [DecidableEq ι] in
theorem inf_sup_sup_inf_compl (x y : ι → Bool) : x ⊓ y ⊔ (x ⊔ y) ⊓ xᶜ = y := by
  funext i
  have key : ∀ p q : Bool, p ⊓ q ⊔ (p ⊔ q) ⊓ pᶜ = q := by decide
  exact key (x i) (y i)

omit [Fintype ι] [DecidableEq ι] in
theorem inf_sup_inf_compl_of_mem_Icc {b c x : ι → Bool} (hbx : b ≤ x) (hxc : x ≤ c) :
    x ⊓ (b ⊔ c ⊓ xᶜ) = b := by
  funext i
  have key : ∀ p q r : Bool, p ≤ q → q ≤ r → q ⊓ (p ⊔ r ⊓ qᶜ) = p := by decide
  exact key (b i) (x i) (c i) (hbx i) (hxc i)

omit [Fintype ι] [DecidableEq ι] in
theorem sup_sup_inf_compl_of_mem_Icc {b c x : ι → Bool} (hbx : b ≤ x) (hxc : x ≤ c) :
    x ⊔ (b ⊔ c ⊓ xᶜ) = c := by
  funext i
  have key : ∀ p q r : Bool, p ≤ q → q ≤ r → q ⊔ (p ⊔ r ⊓ qᶜ) = r := by decide
  exact key (b i) (x i) (c i) (hbx i) (hxc i)

/-- A pair `(x, y)` is the triple `(x, x ⊓ y, x ⊔ y)` with `b ≤ x ≤ c`; `y` is the reflection
`b ⊔ c ⊓ xᶜ` of `x` in `[b, c]`. -/
theorem sum_sum_eq_sum_sum_sum_Icc (F : (ι → Bool) → (ι → Bool) → ℝ) :
    ∑ x, ∑ y, F x y =
      ∑ x, ∑ b, ∑ c, if b ≤ x ∧ x ≤ c then F x (b ⊔ c ⊓ xᶜ) else 0 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  have hR : ∑ b, ∑ c, (if b ≤ x ∧ x ≤ c then F x (b ⊔ c ⊓ xᶜ) else 0) =
      ∑ p ∈ (univ ×ˢ univ : Finset ((ι → Bool) × (ι → Bool))).filter
        (fun p => p.1 ≤ x ∧ x ≤ p.2), F x (p.1 ⊔ p.2 ⊓ xᶜ) := by
    rw [Finset.sum_filter, Finset.sum_product]
  rw [hR]
  refine Finset.sum_nbij' (fun y => (x ⊓ y, x ⊔ y)) (fun p => p.1 ⊔ p.2 ⊓ xᶜ) ?_ ?_ ?_ ?_ ?_
  · exact fun y _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, inf_le_left, le_sup_left⟩
  · exact fun _ _ => Finset.mem_univ _
  · exact fun y _ => inf_sup_sup_inf_compl x y
  · rintro ⟨b, c⟩ hp
    have hp' : b ≤ x ∧ x ≤ c := (Finset.mem_filter.1 hp).2
    change (x ⊓ (b ⊔ c ⊓ xᶜ), x ⊔ (b ⊔ c ⊓ xᶜ)) = (b, c)
    rw [inf_sup_inf_compl_of_mem_Icc hp'.1 hp'.2, sup_sup_inf_compl_of_mem_Icc hp'.1 hp'.2]
  · exact fun y _ => congrArg (F x) (inf_sup_sup_inf_compl x y).symm

/-! ### The dual test and its antitonicity -/

/-- The dual test: the probability that `x` is kept by the rank scan of `[x ⊓ Y, x ⊔ Y]`. -/
noncomputable def dualTest (p : ι → ℝ) (U : Set (ι → Bool)) (H : (ι → Bool) → ℝ)
    (x : ι → Bool) : ℝ :=
  ∑ y, bernWeight p y * (scanKept U H (x ⊓ y) (x ⊔ y)).indicator 1 x

variable {p : ι → ℝ} {U : Set (ι → Bool)} {H : (ι → Bool) → ℝ}

theorem dualTest_update_le (hp : IsBias p) (hH : Monotone H) {x : ι → Bool} {j : ι}
    (hx : x j = false) (htie : H (update x j true) = H x) :
    dualTest p U H (update x j true) ≤ dualTest p U H x := by
  unfold dualTest
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (bernWeight_nonneg hp y)
  have key : update x j true ∈ scanKept U H (update x j true ⊓ y) (update x j true ⊔ y) →
      x ∈ scanKept U H (x ⊓ y) (x ⊔ y) := by
    by_cases hyj : y j = true
    · have e1 : update x j true ⊓ y = update (x ⊓ y) j true := by
        ext i; by_cases hi : i = j <;> simp [hi, hyj]
      have e2 : update x j true ⊔ y = x ⊔ y := by
        ext i; by_cases hi : i = j <;> simp [hi, hx, hyj]
      rw [e1, e2]
      exact mem_scanKept_of_update_bot hH (b := x ⊓ y) (c := x ⊔ y)
        (by simp [hx, hyj]) inf_le_left le_sup_left hx htie
    · have hyj' : y j = false := by simpa using hyj
      have e1 : update x j true ⊓ y = x ⊓ y := by
        ext i; by_cases hi : i = j <;> simp [hi, hx, hyj']
      have e2 : update x j true ⊔ y = update (x ⊔ y) j true := by
        ext i; by_cases hi : i = j <;> simp [hi, hyj']
      rw [e1, e2]
      exact mem_scanKept_of_update_top hH (b := x ⊓ y) (c := x ⊔ y) (by simp [hx, hyj'])
        inf_le_left le_sup_left hx htie
  by_cases h1 : update x j true ∈ scanKept U H (update x j true ⊓ y) (update x j true ⊔ y)
  · simp [Set.indicator_of_mem h1, Set.indicator_of_mem (key h1)]
  · simp only [Set.indicator_of_notMem h1]
    exact Set.indicator_nonneg (fun _ _ => by simp) x

/-- The dual test is decreasing on each level of `H`. -/
theorem dualTest_antitone_of_eq (hp : IsBias p) (hH : Monotone H) {x x' : ι → Bool}
    (hxx' : x ≤ x') (h : H x = H x') : dualTest p U H x' ≤ dualTest p U H x := by
  suffices key : ∀ n : ℕ, ∀ x : ι → Bool,
      (Finset.univ.filter fun i => x' i = true ∧ x i = false).card = n →
        x ≤ x' → H x = H x' → dualTest p U H x' ≤ dualTest p U H x from key _ x rfl hxx' h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hcard hle hHe
    by_cases hne : (Finset.univ.filter fun i => x' i = true ∧ x i = false).Nonempty
    · obtain ⟨j, hj⟩ := hne
      have hj' := (Finset.mem_filter.1 hj).2
      have hx1x' : update x j true ≤ x' := update_le_iff.2 ⟨hj'.1.ge, fun i _ => hle i⟩
      have hEq : H (update x j true) = H x :=
        le_antisymm ((hH hx1x').trans_eq hHe.symm) (hH (le_update_self_iff.2 le_top))
      have hsub : (Finset.univ.filter fun i => x' i = true ∧ update x j true i = false) ⊂
          (Finset.univ.filter fun i => x' i = true ∧ x i = false) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j, hj, by simp⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          refine ⟨hi.1, ?_⟩
          rcases eq_or_ne i j with rfl | hij
          · simp at hi
          · rw [Function.update_of_ne hij] at hi
            exact hi.2
      have hlt := Finset.card_lt_card hsub
      have := ih _ (hcard ▸ hlt) (update x j true) rfl hx1x' (hEq.trans hHe)
      exact this.trans (dualTest_update_le hp hH hj'.2 hEq)
    · have hxeq : x' = x := funext fun i => by
        have key : ∀ a b : Bool, a ≤ b → ¬ (b = true ∧ a = false) → b = a := by decide
        exact key _ _ (hle i) fun hh => hne ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hh⟩⟩
      simp only [hxeq, le_refl]

/-! ### Averaging over the pair -/

/-- Averaging over the pair `(x, y)` through `(x ⊓ y, x ⊔ y)`: the weight of a pair is the
weight of its meet and join, and a pair with meet `b` and join `c` has `x` in `[b, c]`. -/
theorem sum_sum_bernWeight_mul (p : ι → ℝ)
    (F : (ι → Bool) → (ι → Bool) → (ι → Bool) → ℝ) :
    ∑ x, ∑ y, bernWeight p x * bernWeight p y * F x (x ⊓ y) (x ⊔ y) =
      ∑ b, ∑ c, bernWeight p b * bernWeight p c *
        ∑ x, if b ≤ x ∧ x ≤ c then F x b c else 0 := by
  refine (sum_sum_eq_sum_sum_sum_Icc
    (fun x y => bernWeight p x * bernWeight p y * F x (x ⊓ y) (x ⊔ y))).trans ?_
  refine Eq.trans (Finset.sum_comm) ?_
  refine Eq.trans (Finset.sum_congr rfl fun b _ => Finset.sum_comm) ?_
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : b ≤ x ∧ x ≤ c
  · obtain ⟨h1, h2⟩ := h
    simp only [h1, h2, and_self, ↓reduceIte]
    rw [bernWeight_mul_bernWeight p x (b ⊔ c ⊓ xᶜ), inf_sup_inf_compl_of_mem_Icc h1 h2,
      sup_sup_inf_compl_of_mem_Icc h1 h2]
  · simp [h]

/-- The dual test integrates through the kept rows of all intervals. -/
theorem bernExp_mul_dualTest (p : ι → ℝ) (U : Set (ι → Bool)) (H : (ι → Bool) → ℝ)
    (φ : (ι → Bool) → ℝ) :
    bernExp p (fun x => φ x * dualTest p U H x) =
      ∑ b, ∑ c, bernWeight p b * bernWeight p c * ∑ x, (scanKept U H b c).indicator φ x := by
  classical
  have hsub : ∀ b c, scanKept U H b c ⊆ Set.Icc b c := fun b c x hx =>
    greedyKept_subset _ _ _ _ hx
  have h1 : bernExp p (fun x => φ x * dualTest p U H x) =
      ∑ x, ∑ y, bernWeight p x * bernWeight p y *
        (scanKept U H (x ⊓ y) (x ⊔ y)).indicator φ x := by
    unfold bernExp dualTest
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.mul_sum, Set.indicator_apply, Pi.one_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  refine h1.trans ((sum_sum_bernWeight_mul p
    (fun x m j => (scanKept U H m j).indicator φ x)).trans ?_)
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : b ≤ x ∧ x ≤ c
  · simp [h]
  · simp [h, Set.indicator_of_notMem (fun hx => h (hsub b c hx))]

theorem bernExp_mul_indicator (p : ι → ℝ) (U : Set (ι → Bool)) (φ : (ι → Bool) → ℝ) :
    bernExp p (fun x => φ x * U.indicator 1 x) =
      ∑ b, ∑ c, bernWeight p b * bernWeight p c * ∑ x, (U ∩ Set.Icc b c).indicator φ x := by
  have h1 : bernExp p (fun x => φ x * U.indicator 1 x) =
      ∑ x, ∑ y, bernWeight p x * bernWeight p y * (φ x * U.indicator 1 x) := by
    unfold bernExp
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum, ← Finset.sum_mul, sum_bernWeight, one_mul]
  refine h1.trans ((sum_sum_bernWeight_mul p (fun x _ _ => φ x * U.indicator 1 x)).trans ?_)
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : b ≤ x ∧ x ≤ c <;> by_cases hU : x ∈ U <;>
    simp [Set.mem_inter_iff, Set.mem_Icc, h, hU]

theorem bernExp_mul_bernExp_indicator (p : ι → ℝ) (U : Set (ι → Bool)) (φ : (ι → Bool) → ℝ) :
    bernExp p φ * bernExp p (U.indicator 1) =
      ∑ b, ∑ c, bernWeight p b * bernWeight p c *
        ∑ x, {x | x ∈ Set.Icc b c ∧ b ⊔ c ⊓ xᶜ ∈ U}.indicator φ x := by
  have h1 : bernExp p φ * bernExp p (U.indicator 1) =
      ∑ x, ∑ y, bernWeight p x * bernWeight p y *
        (φ x * U.indicator 1 (x ⊓ y ⊔ (x ⊔ y) ⊓ xᶜ)) := by
    unfold bernExp
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [inf_sup_sup_inf_compl]
    ring
  refine h1.trans ((sum_sum_bernWeight_mul p
    (fun x m j => φ x * U.indicator 1 (m ⊔ j ⊓ xᶜ))).trans ?_)
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : b ≤ x ∧ x ≤ c <;> by_cases hU : b ⊔ c ⊓ xᶜ ∈ U <;>
    simp [Set.mem_Icc, h, hU]

theorem sum_indicator_bernWeight_mul (p : ι → ℝ) (S : Set (ι → Bool)) (A : (ι → Bool) → ℝ) :
    ∑ x, S.indicator (fun x => bernWeight p x * A x) x =
      bernExp p (fun x => S.indicator 1 x * A x) := by
  unfold bernExp
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ S <;> simp [hx]

/-! ### The dual test on up-sets -/

theorem bernExp_indicator_mul_dualTest_le (hp : IsBias p) (U : Set (ι → Bool))
    (H : (ι → Bool) → ℝ) {G : Set (ι → Bool)} (hG : IsUpperSet G) :
    bernExp p (fun x => G.indicator 1 x * dualTest p U H x) ≤
      bernExp p (fun x => G.indicator 1 x * U.indicator 1 x) := by
  rw [bernExp_mul_dualTest, bernExp_mul_indicator]
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (bernWeight_nonneg hp b) (bernWeight_nonneg hp c))
  rw [Set.indicator_indicator, Set.indicator_indicator, sum_indicator_one_eq_ncard,
    sum_indicator_one_eq_ncard]
  exact_mod_cast ncard_scanKept_inter_le U H hG b c

theorem bernExp_indicator_mul_dualTest_eq (p : ι → ℝ) (U : Set (ι → Bool))
    (H : (ι → Bool) → ℝ) {T : Set (ι → Bool)} (hT : IsUpperSet T)
    (hTi : ∀ x z, x ∈ T → scanKey H z < scanKey H x → z ∈ T) :
    bernExp p (fun x => T.indicator 1 x * dualTest p U H x) =
      bernExp p (fun x => T.indicator 1 x * U.indicator 1 x) := by
  rw [bernExp_mul_dualTest, bernExp_mul_indicator]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  rw [Set.indicator_indicator, Set.indicator_indicator, sum_indicator_one_eq_ncard,
    sum_indicator_one_eq_ncard]
  exact_mod_cast le_antisymm (ncard_scanKept_inter_le U H hT b c)
    (ncard_le_ncard_scanKept_inter U H b c hTi)

theorem le_bernExp_indicator_mul_dualTest (hp : IsBias p) (hU : IsUpperSet U)
    (H : (ι → Bool) → ℝ) {G : Set (ι → Bool)} (hG : IsUpperSet G) :
    bernExp p (G.indicator 1) * bernExp p (U.indicator 1) ≤
      bernExp p (fun x => G.indicator 1 x * dualTest p U H x) := by
  rw [bernExp_mul_bernExp_indicator, bernExp_mul_dualTest]
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (bernWeight_nonneg hp b) (bernWeight_nonneg hp c))
  rw [Set.indicator_indicator, Set.indicator_indicator, sum_indicator_one_eq_ncard,
    sum_indicator_one_eq_ncard]
  exact_mod_cast ncard_le_ncard_scanKept_inter_refl hU H hG b c

/-! ### The dual test -/

/-- The dual test has the mean of `1_U`. -/
theorem bernExp_dualTest (p : ι → ℝ) (U : Set (ι → Bool)) (H : (ι → Bool) → ℝ) :
    bernExp p (dualTest p U H) = bernExp p (U.indicator 1) := by
  have h := bernExp_indicator_mul_dualTest_eq p U H (T := Set.univ) isUpperSet_univ
    (fun _ _ _ _ => Set.mem_univ _)
  simpa using h

/-- The dual test is dominated by `1_U` against increasing functions. -/
theorem bernExp_mul_dualTest_le (hp : IsBias p) (U : Set (ι → Bool)) (H : (ι → Bool) → ℝ)
    {f : (ι → Bool) → ℝ} (hf : Monotone f) :
    bernExp p (fun x => f x * dualTest p U H x) ≤ bernExp p (fun x => f x * U.indicator 1 x) := by
  have h := sum_mul_nonneg_of_threshold
    (fun x => bernWeight p x * (U.indicator 1 x - dualTest p U H x)) f ?_ ?_
  · unfold bernExp
    have e : ∑ x, bernWeight p x * (U.indicator 1 x - dualTest p U H x) * f x =
        ∑ x, bernWeight p x * (f x * U.indicator 1 x) -
          ∑ x, bernWeight p x * (f x * dualTest p U H x) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    linarith
  · have h1 := bernExp_dualTest p U H
    unfold bernExp at h1
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  · intro t
    rw [sum_indicator_bernWeight_mul]
    have hG : IsUpperSet {x | t ≤ f x} := fun x y hxy hx => le_trans hx (hf hxy)
    have h1 := bernExp_indicator_mul_dualTest_le hp U H hG
    simp only [mul_sub]
    rw [bernExp_sub]
    linarith

/-- The dual test has the moment of `1_U` against `H`. -/
theorem bernExp_mul_dualTest_eq (p : ι → ℝ) (U : Set (ι → Bool)) (hH : Monotone H) :
    bernExp p (fun x => H x * dualTest p U H x) = bernExp p (fun x => H x * U.indicator 1 x) := by
  have h := sum_mul_eq_zero_of_threshold
    (fun x => bernWeight p x * (U.indicator 1 x - dualTest p U H x)) H ?_ ?_
  · unfold bernExp
    have e : ∑ x, bernWeight p x * (U.indicator 1 x - dualTest p U H x) * H x =
        ∑ x, bernWeight p x * (H x * U.indicator 1 x) -
          ∑ x, bernWeight p x * (H x * dualTest p U H x) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    linarith
  · have h1 := bernExp_dualTest p U H
    unfold bernExp at h1
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  · intro t
    rw [sum_indicator_bernWeight_mul]
    have hT : IsUpperSet {x | t ≤ H x} := fun x y hxy hx => le_trans hx (hH hxy)
    have h1 := bernExp_indicator_mul_dualTest_eq p U H hT
      (fun x z hx hzx => le_trans hx (le_of_scanKey_lt hzx))
    simp only [mul_sub]
    rw [bernExp_sub]
    linarith

/-- The dual test is at least independent of increasing functions. -/
theorem le_bernExp_mul_dualTest (hp : IsBias p) (hU : IsUpperSet U) (H : (ι → Bool) → ℝ)
    {g : (ι → Bool) → ℝ} (hg : Monotone g) :
    bernExp p g * bernExp p (U.indicator 1) ≤ bernExp p (fun x => g x * dualTest p U H x) := by
  set P := bernExp p (U.indicator 1)
  have h := sum_mul_nonneg_of_threshold (fun x => bernWeight p x * (dualTest p U H x - P)) g ?_ ?_
  · unfold bernExp
    have e : ∑ x, bernWeight p x * (dualTest p U H x - P) * g x =
        ∑ x, bernWeight p x * (g x * dualTest p U H x) - (∑ x, bernWeight p x * g x) * P := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    linarith
  · have h1 := bernExp_dualTest p U H
    have h2 := sum_bernWeight p
    have hP : P = ∑ x, bernWeight p x * U.indicator 1 x := rfl
    unfold bernExp at h1
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h2, one_mul]
    linarith
  · intro t
    rw [sum_indicator_bernWeight_mul]
    have hG : IsUpperSet {x | t ≤ g x} := fun x y hxy hx => le_trans hx (hg hxy)
    have h1 := le_bernExp_indicator_mul_dualTest hp hU H hG
    have e : bernExp p (fun x => {x | t ≤ g x}.indicator 1 x * (dualTest p U H x - P)) =
        bernExp p (fun x => {x | t ≤ g x}.indicator 1 x * dualTest p U H x) -
          bernExp p ({x | t ≤ g x}.indicator 1) * P := by
      unfold bernExp
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    linarith

end PosetLaws.Tools
