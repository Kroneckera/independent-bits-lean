/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Increments
public import Mathlib.Analysis.Convex.Combination

/-!
# Lipschitz functions over a convex set of functions

`LipschitzOver 𝒞 M f` says that `f` has values in `[-1, 1]` and that its increments along the order
are at most `M` times those of one member of the set `𝒞`. For a convex set `𝒞` the class is stable
under products (`LipschitzOver.mul`, `LipschitzOver.finset_prod`: the constants add, so a product of
`k` factors costs `k` constants) and under Lipschitz functions of several variables
(`LipschitzOver.comp`). See `GUIDE.md`, section 3.
-/

@[expose] public section

namespace BernoulliCube

open Finset

variable {α : Type*} [Preorder α]

/-- `f` has values in `[-1, 1]`, and its increments are at most `M` times those of a member of
`𝒞`. -/
structure LipschitzOver (𝒞 : Set (α → ℝ)) (M : ℝ) (f : α → ℝ) : Prop where
  abs_le_one : ∀ x, |f x| ≤ 1
  nonneg : 0 ≤ M
  exists_mem : ∃ V ∈ 𝒞, IncrementLE f fun x => M * V x

namespace LipschitzOver

variable {𝒞 𝒞' : Set (α → ℝ)} {M M' : ℝ} {f g V W : α → ℝ}

/-- Constants have the constant zero. -/
theorem const (h : 𝒞.Nonempty) {c : ℝ} (hc : |c| ≤ 1) : LipschitzOver 𝒞 0 fun _ => c :=
  let ⟨V, hV⟩ := h
  ⟨fun _ => hc, le_rfl, V, hV, by simpa only [zero_mul] using incrementLE_const c⟩

/-- An increasing member of `𝒞` with values in `[0, 1]` has the constant one. -/
theorem of_mem (hV : V ∈ 𝒞) (hm : Monotone V) (h01 : ∀ x, V x ∈ Set.Icc (0 : ℝ) 1) :
    LipschitzOver 𝒞 1 V :=
  ⟨fun x => abs_le.2 ⟨by linarith [(h01 x).1], (h01 x).2⟩, zero_le_one, V, hV,
    by simpa only [one_mul] using hm.incrementLE⟩

/-- A larger set of functions. -/
theorem mono_set (hf : LipschitzOver 𝒞 M f) (h : 𝒞 ⊆ 𝒞') : LipschitzOver 𝒞' M f :=
  let ⟨V, hV, hfV⟩ := hf.exists_mem
  ⟨hf.abs_le_one, hf.nonneg, V, h hV, hfV⟩

/-- A larger constant; the members of `𝒞` are increasing. -/
theorem mono (hf : LipschitzOver 𝒞 M f) (h𝒞 : ∀ V ∈ 𝒞, Monotone V) (hM : M ≤ M') :
    LipschitzOver 𝒞 M' f := by
  obtain ⟨V, hV, hfV⟩ := hf.exists_mem
  refine ⟨hf.abs_le_one, hf.nonneg.trans hM, V, hV, hfV.mono fun x y hxy => ?_⟩
  linarith [mul_le_mul_of_nonneg_left (h𝒞 V hV hxy) (sub_nonneg.2 hM)]

/-- The negative of a function has the same constant. -/
protected theorem neg (hf : LipschitzOver 𝒞 M f) : LipschitzOver 𝒞 M fun x => -f x :=
  let ⟨V, hV, hfV⟩ := hf.exists_mem
  ⟨fun x => (abs_neg _).trans_le (hf.abs_le_one x), hf.nonneg, V, hV, hfV.neg⟩

/-- The absolute value of a function has the same constant. -/
protected theorem abs (hf : LipschitzOver 𝒞 M f) : LipschitzOver 𝒞 M fun x => |f x| :=
  let ⟨V, hV, hfV⟩ := hf.exists_mem
  ⟨fun x => (abs_abs _).trans_le (hf.abs_le_one x), hf.nonneg, V, hV, hfV.abs⟩

/-- The complement of a function with values in `[0, 1]`. -/
theorem one_sub (hf : LipschitzOver 𝒞 M f) (h0 : ∀ x, 0 ≤ f x) :
    LipschitzOver 𝒞 M fun x => 1 - f x :=
  let ⟨V, hV, hfV⟩ := hf.exists_mem
  ⟨fun x => abs_le.2 ⟨by linarith [(abs_le.1 (hf.abs_le_one x)).2], by linarith [h0 x]⟩, hf.nonneg,
    V, hV, hfV.const_sub 1⟩

/-- Increments bounded by a nonnegative combination of members of `𝒞`: the constant is the total
weight. -/
theorem of_sum (h𝒞 : Convex ℝ 𝒞) (h0 : 𝒞.Nonempty) {I : Type*} {s : Finset I} {c : I → ℝ}
    {X : I → α → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) (hX : ∀ i ∈ s, X i ∈ 𝒞) (hf1 : ∀ x, |f x| ≤ 1)
    (hf : IncrementLE f fun x => ∑ i ∈ s, c i * X i x) : LipschitzOver 𝒞 (∑ i ∈ s, c i) f := by
  rcases (sum_nonneg hc).eq_or_lt with h | h
  · obtain ⟨V, hV⟩ := h0
    refine ⟨hf1, sum_nonneg hc, V, hV, ?_⟩
    convert hf using 2 with x
    rw [← h, zero_mul, sum_eq_zero fun i hi => by
      rw [(sum_eq_zero_iff_of_nonneg hc).1 h.symm i hi, zero_mul]]
  · refine ⟨hf1, h.le, s.centerMass c X, h𝒞.centerMass_mem hc h hX, ?_⟩
    simpa [centerMass, mul_inv_cancel_left₀ h.ne'] using hf

/-- Increments bounded by a combination of two members of `𝒞`: the constant is the total weight. -/
theorem of_add (h𝒞 : Convex ℝ 𝒞) (hV : V ∈ 𝒞) (hW : W ∈ 𝒞) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hf1 : ∀ x, |f x| ≤ 1) (hf : IncrementLE f fun x => M * V x + M' * W x) :
    LipschitzOver 𝒞 (M + M') f := by
  simpa using of_sum h𝒞 ⟨V, hV⟩ (s := univ) (c := ![M, M']) (X := ![V, W])
    (by simp [Fin.forall_fin_two, hM, hM']) (by simp [Fin.forall_fin_two, hV, hW]) hf1
    (by simpa using hf)

/-- The difference of two increasing members of `𝒞` with values in `[0, 1]`. -/
theorem sub_of_mem (h𝒞 : Convex ℝ 𝒞) (hV : V ∈ 𝒞) (hW : W ∈ 𝒞) (hVm : Monotone V)
    (hWm : Monotone W) (hV01 : ∀ x, V x ∈ Set.Icc (0 : ℝ) 1)
    (hW01 : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1) : LipschitzOver 𝒞 2 fun x => V x - W x := by
  rw [← one_add_one_eq_two]
  refine of_add h𝒞 hV hW zero_le_one zero_le_one (fun x => abs_le.2 ⟨?_, ?_⟩) ?_
  · linarith [(hV01 x).1, (hW01 x).2]
  · linarith [(hV01 x).2, (hW01 x).1]
  · simpa only [one_mul] using hVm.incrementLE.sub hWm.incrementLE

/-- **Products**: the constants add. -/
protected theorem mul (h𝒞 : Convex ℝ 𝒞) (hf : LipschitzOver 𝒞 M f) (hg : LipschitzOver 𝒞 M' g) :
    LipschitzOver 𝒞 (M + M') fun x => f x * g x := by
  obtain ⟨V, hV, hfV⟩ := hf.exists_mem
  obtain ⟨W, hW, hgW⟩ := hg.exists_mem
  refine of_add h𝒞 hV hW hf.nonneg hg.nonneg (fun x => ?_)
    (hfV.mul hgW hf.abs_le_one hg.abs_le_one)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf.abs_le_one x)).trans (hg.abs_le_one x)

/-- **Products** of finitely many functions: the constants add. -/
theorem finset_prod (h𝒞 : Convex ℝ 𝒞) (h0 : 𝒞.Nonempty) {I : Type*} {s : Finset I}
    {f : I → α → ℝ} {M : I → ℝ} (hf : ∀ i ∈ s, LipschitzOver 𝒞 (M i) (f i)) :
    LipschitzOver 𝒞 (∑ i ∈ s, M i) fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const h0 (c := 1) (by simp)
  | insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    exact (hf i (mem_insert_self i s)).mul h𝒞 (ih fun j hj => hf j (mem_insert_of_mem hj))

/-- **Lipschitz functions of several variables** with values in a set `D`. -/
theorem comp (h𝒞 : Convex ℝ 𝒞) (h0 : 𝒞.Nonempty) {I : Type*} [Fintype I] {f : I → α → ℝ}
    {M c : I → ℝ} (hf : ∀ i, LipschitzOver 𝒞 (M i) (f i)) {D : Set ℝ} (hD : ∀ i x, f i x ∈ D)
    (hc : ∀ i, 0 ≤ c i) {Φ : (I → ℝ) → ℝ}
    (hΦ : ∀ u v, (∀ i, u i ∈ D) → (∀ i, v i ∈ D) → |Φ u - Φ v| ≤ ∑ i, c i * |u i - v i|)
    (hΦ1 : ∀ u, (∀ i, u i ∈ D) → |Φ u| ≤ 1) :
    LipschitzOver 𝒞 (∑ i, c i * M i) fun x => Φ fun i => f i x := by
  choose V hV hinc using fun i => (hf i).exists_mem
  refine of_sum h𝒞 h0 (fun i _ => mul_nonneg (hc i) (hf i).nonneg) (fun i _ => hV i)
    (fun x => hΦ1 _ fun i => hD i x) ?_
  simpa only [mul_assoc] using IncrementLE.comp hinc hD hc hΦ

end LipschitzOver

end BernoulliCube
