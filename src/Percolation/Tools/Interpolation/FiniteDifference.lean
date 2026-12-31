/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Functions on integer boxes with small high differences

Outline: `GUIDE.md` §1.14.

A function on an integer interval around `0` whose values at the nodes `0, …, k - 1` and whose
`k`-th forward differences are bounded by `E` is bounded by `(1 + 2|x|) ^ k * E` at every point `x`
of the interval. In several coordinates it is enough to bound the function at the nodes
`{0, …, k - 1}^ι` and its pure `k`-th differences in each coordinate; the bound is the product of
the bounds of the coordinates.

* `fwdDiff_iter_comp_of_map_add`: iterated differences of `f ∘ φ`, where `φ (t + h) = φ t + h'`.
* `fwdDiff_iter_neg_apply`: differences for the step `-h`; `norm_fwdDiff_iter_le`: the `k`-th
  difference is at most `2 ^ k` times a bound of the function.
* `norm_le_of_norm_fwdDiff_iter_le`: the bound on an interval `[a, b]` of integers that contains
  the nodes.
* `norm_le_prod_of_norm_fwdDiff_iter_le`: the bound on a box of `ι → ℤ`, one coordinate at a time.
* `prod_one_add_two_mul_abs_pow_le`: on the cube of radius `r` the constant of the last bound is at
  most `(1 + 2r) ^ (k * |ι|)`.
-/

@[expose] public section

open Finset fwdDiff

/-- Iterated forward differences of a composition with a map `φ` that takes the step `h` to the
step `h'`, for instance an additive map or the change of one coordinate. -/
theorem fwdDiff_iter_comp_of_map_add {M N G : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [AddCommGroup G] {φ : M → N} {h : M} {h' : N} (hφ : ∀ t, φ (t + h) = φ t + h') (f : N → G)
    (n : ℕ) : Δ_[h]^[n] (f ∘ φ) = Δ_[h']^[n] f ∘ φ := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have hstep : Δ_[h] (f ∘ φ) = Δ_[h'] f ∘ φ := funext fun t => by
      simp only [fwdDiff, Function.comp_apply, hφ]
    rw [Function.iterate_succ_apply, hstep, ih, Function.iterate_succ_apply]

/-- The differences for the step `-h` are the differences for the step `h` at a shifted point. -/
theorem fwdDiff_iter_neg_apply {M G : Type*} [AddCommGroup M] [AddCommGroup G] (h : M)
    (f : M → G) (k : ℕ) (z : M) : Δ_[-h]^[k] f z = (-1 : ℤ) ^ k • Δ_[h]^[k] f (z - k • h) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have h1 : Δ_[-h] f = (-1 : ℤ) • fun y => Δ_[h] f (y + -h) := by
      ext y
      simp [fwdDiff]
    rw [Function.iterate_succ_apply, h1, ih, fwdDiff_iter_const_smul, Pi.smul_apply,
      fwdDiff_iter_comp_add, smul_smul, ← pow_succ, Function.iterate_succ_apply, succ_nsmul,
      ← sub_eq_add_neg, sub_sub]

variable {G : Type*} [SeminormedAddCommGroup G]

/-- The `k`-th difference at `y` is at most `2 ^ k` times a bound at the points `y + i h`,
`i ≤ k`. -/
theorem norm_fwdDiff_iter_le {M : Type*} [AddCommMonoid M] (f : M → G) {h y : M} {k : ℕ} {C : ℝ}
    (hC : ∀ i ≤ k, ‖f (y + i • h)‖ ≤ C) : ‖Δ_[h]^[k] f y‖ ≤ 2 ^ k * C := by
  induction k generalizing y with
  | zero => simpa using hC 0 le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', fwdDiff]
    have h1 := ih fun i hi => hC i (hi.trans k.le_succ)
    have h2 := ih (y := y + h) fun i hi => by
      simpa only [succ_nsmul', add_assoc] using hC (i + 1) (Nat.succ_le_succ hi)
    calc _ ≤ 2 ^ k * C + 2 ^ k * C := (norm_sub_le _ _).trans (add_le_add h2 h1)
      _ = 2 ^ (k + 1) * C := by ring

/-- A function whose steps between `0` and `x` are bounded by `B` moves by at most `|x| B` on the
way from `0` to `x`. -/
theorem norm_le_add_abs_mul_of_norm_fwdDiff_le {f : ℤ → G} {B : ℝ} {x : ℤ}
    (h : ∀ y, min 0 x ≤ y → y < max 0 x → ‖Δ_[1] f y‖ ≤ B) : ‖f x‖ ≤ ‖f 0‖ + |(x : ℝ)| * B := by
  have hpos : ∀ n : ℕ, (n : ℤ) ≤ max 0 x → ‖f n‖ ≤ ‖f 0‖ + n * B := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      have h1 := h n ((min_le_left _ _).trans n.cast_nonneg) (by lia)
      have h2 : f (n + 1) = f n + Δ_[1] f n := by simp only [fwdDiff, add_sub_cancel]
      calc ‖f (n + 1)‖ ≤ ‖f n‖ + ‖Δ_[1] f n‖ := h2 ▸ norm_add_le _ _
        _ ≤ ‖f 0‖ + n * B + B := add_le_add (ih (by lia)) h1
        _ = ‖f 0‖ + (n + 1) * B := by ring
  have hneg : ∀ n : ℕ, min 0 x ≤ -(n : ℤ) → ‖f (-n)‖ ≤ ‖f 0‖ + n * B := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      have h1 := h (-n - 1) (by lia) (by lia)
      have h2 : f (-(n + 1 : ℤ)) = f (-n) - Δ_[1] f (-n - 1) := by
        simp only [fwdDiff, sub_add_cancel, neg_add', sub_sub_cancel]
      calc ‖f (-(n + 1 : ℤ))‖ ≤ ‖f (-n)‖ + ‖Δ_[1] f (-n - 1)‖ := h2 ▸ norm_sub_le _ _
        _ ≤ ‖f 0‖ + n * B + B := add_le_add (ih (by lia)) h1
        _ = ‖f 0‖ + (n + 1) * B := by ring
  rcases le_total 0 x with hx | hx
  · lift x to ℕ using hx
    simpa using hpos x (le_max_right _ _)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = -n := ⟨x.natAbs, by lia⟩
    simpa using hneg n (min_le_right _ _)

/-- **High differences control a function on an interval of integers.** Let `a ≤ 0` and let the
nodes `0, …, k - 1` lie in `[a, b]`. If `f` is bounded by `E` at the nodes, and its `k`-th forward
differences with stencil in `[a, b]` are bounded by `E`, then `‖f x‖ ≤ (1 + 2|x|) ^ k * E` on
`[a, b]`. -/
theorem norm_le_of_norm_fwdDiff_iter_le {f : ℤ → G} {k : ℕ} {a b : ℤ} {E : ℝ} (ha : a ≤ 0)
    (hb : (k : ℤ) ≤ b + 1) (hnodes : ∀ x ∈ Set.Ico 0 (k : ℤ), ‖f x‖ ≤ E)
    (hdiff : ∀ x, a ≤ x → x + k ≤ b → ‖Δ_[1]^[k] f x‖ ≤ E) {x : ℤ} (hx : x ∈ Set.Icc a b) :
    ‖f x‖ ≤ (1 + 2 * |(x : ℝ)|) ^ k * E := by
  induction k generalizing f b E x with
  | zero => simpa using hdiff x hx.1 (by simpa using hx.2)
  | succ k ih =>
    push_cast at hb hnodes hdiff
    have h0 : ‖f 0‖ ≤ E := hnodes 0 ⟨le_rfl, by positivity⟩
    have hE : 0 ≤ E := (norm_nonneg _).trans h0
    -- the first difference satisfies the hypotheses with `k - 1`, `b - 1` and `2 E`
    have hstep : ∀ y ∈ Set.Icc a (b - 1),
        ‖Δ_[1] f y‖ ≤ (1 + 2 * |(y : ℝ)|) ^ k * (2 * E) := fun y hy => by
      refine ih (by lia) (fun z hz => ?_) (fun z hz hzb => ?_) hy
      · have h1 := hnodes (z + 1) ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have h2 := hnodes z ⟨hz.1, by linarith [hz.2]⟩
        exact (norm_sub_le _ _).trans (by linarith)
      · rw [← Function.iterate_succ_apply]
        exact (hdiff z hz (by linarith)).trans (by linarith)
    have hmove : ‖f x‖ ≤ ‖f 0‖ + |(x : ℝ)| * ((1 + 2 * |(x : ℝ)|) ^ k * (2 * E)) := by
      refine norm_le_add_abs_mul_of_norm_fwdDiff_le fun y hy hy' => ?_
      have hxa := hx.1
      have hxb := hx.2
      have hyx : |(y : ℝ)| ≤ |(x : ℝ)| := by
        exact_mod_cast (show |y| ≤ |x| by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; lia)
      refine (hstep y ⟨by lia, by lia⟩).trans ?_
      gcongr
    have hone : (1 : ℝ) ≤ (1 + 2 * |(x : ℝ)|) ^ k :=
      one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    calc ‖f x‖ ≤ 1 * E + |(x : ℝ)| * ((1 + 2 * |(x : ℝ)|) ^ k * (2 * E)) := by linarith
      _ ≤ (1 + 2 * |(x : ℝ)|) ^ k * E + |(x : ℝ)| * ((1 + 2 * |(x : ℝ)|) ^ k * (2 * E)) := by
          gcongr
      _ = (1 + 2 * |(x : ℝ)|) ^ (k + 1) * E := by ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Pure high differences control a function on a box.** Let the box `[a, b]` of `ι → ℤ` contain
the nodes `{0, …, k - 1}^ι` and `0`. If `f` is bounded by `E` at the nodes, and in each coordinate
its pure `k`-th forward differences with stencil in the box are bounded by `E`, then
`‖f x‖ ≤ (∏ i, (1 + 2|x i|) ^ k) * E` on the box. -/
theorem norm_le_prod_of_norm_fwdDiff_iter_le {f : (ι → ℤ) → G} {k : ℕ} {a b : ι → ℤ} {E : ℝ}
    (ha : a ≤ 0) (hb : ∀ i, (k : ℤ) ≤ b i + 1)
    (hnodes : ∀ x : ι → ℤ, (∀ i, x i ∈ Set.Ico 0 (k : ℤ)) → ‖f x‖ ≤ E)
    (hdiff : ∀ i, ∀ x ∈ Set.Icc a b, x i + k ≤ b i → ‖Δ_[Pi.single i 1]^[k] f x‖ ≤ E)
    {x : ι → ℤ} (hx : x ∈ Set.Icc a b) :
    ‖f x‖ ≤ (∏ i, (1 + 2 * |(x i : ℝ)|) ^ k) * E := by
  have hE : 0 ≤ E := by
    obtain rfl | hk := k.eq_zero_or_pos
    · obtain h | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
      · exact (norm_nonneg _).trans (hnodes x h.elim)
      · exact (norm_nonneg _).trans (hdiff i x hx (by simpa using hx.2 i))
    · exact (norm_nonneg _).trans (hnodes 0 fun _ => ⟨le_rfl, Int.natCast_pos.2 hk⟩)
  -- the coordinates outside `s` are still at nodes
  suffices h : ∀ s : Finset ι, ∀ x ∈ Set.Icc a b, (∀ i ∉ s, x i ∈ Set.Ico 0 (k : ℤ)) →
      ‖f x‖ ≤ (∏ i ∈ s, (1 + 2 * |(x i : ℝ)|) ^ k) * E from h univ x hx (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun x _ h => by simpa using hnodes x fun i => h i (notMem_empty i)
  | insert i s his ih =>
    intro x hx hnode
    have hone : 1 ≤ ∏ j ∈ s, (1 + 2 * |(x j : ℝ)|) ^ k :=
      one_le_prod₀ fun j _ => one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    have hmem : ∀ t ∈ Set.Icc (a i) (b i), Function.update x i t ∈ Set.Icc a b := fun t ht =>
      ⟨le_update_iff.2 ⟨ht.1, fun j _ => hx.1 j⟩, update_le_iff.2 ⟨ht.2, fun j _ => hx.2 j⟩⟩
    have hmap : ∀ t : ℤ, Function.update x i (t + 1) = Function.update x i t + Pi.single i 1 :=
      fun t => funext fun j => by
        obtain rfl | hj := eq_or_ne j i
        · simp
        · simp [hj]
    have key := norm_le_of_norm_fwdDiff_iter_le (f := f ∘ Function.update x i) (k := k)
      (E := (∏ j ∈ s, (1 + 2 * |(x j : ℝ)|) ^ k) * E) (ha i) (hb i) (fun t ht => ?_)
      (fun t hta htb => ?_) (x := x i) ⟨hx.1 i, hx.2 i⟩
    · rw [prod_insert his, mul_assoc]
      simpa using key
    · refine (ih _ (hmem t ⟨(ha i).trans ht.1, by linarith [ht.2, hb i]⟩) fun j hj => ?_).trans_eq
        ?_
      · obtain rfl | hji := eq_or_ne j i
        · simpa using ht
        · simpa [hji] using hnode j (by simp [hji, hj])
      · congr 1
        exact prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hj his)]
    · rw [fwdDiff_iter_comp_of_map_add hmap]
      refine (hdiff i _ (hmem t ⟨hta, by linarith [k.cast_nonneg (α := ℤ)]⟩) ?_).trans
        (le_mul_of_one_le_left hE hone)
      simpa using htb

omit [DecidableEq ι] in
/-- On the cube of radius `r` the product `∏ i, (1 + 2|x i|) ^ k` is at most
`(1 + 2r) ^ (k * |ι|)`. -/
theorem prod_one_add_two_mul_abs_pow_le {x : ι → ℤ} {r : ℝ} (hx : ∀ i, |(x i : ℝ)| ≤ r) (k : ℕ) :
    ∏ i, (1 + 2 * |(x i : ℝ)|) ^ k ≤ (1 + 2 * r) ^ (k * Fintype.card ι) := by
  calc ∏ i, (1 + 2 * |(x i : ℝ)|) ^ k ≤ ∏ _i : ι, (1 + 2 * r) ^ k := by
        gcongr with i
        exact hx i
    _ = (1 + 2 * r) ^ (k * Fintype.card ι) := by rw [prod_const, card_univ, pow_mul]
