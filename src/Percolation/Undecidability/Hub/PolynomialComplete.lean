/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.RateCalculus
public import Percolation.Undecidability.Hub.Polynomial

/-!
# Completeness of the polynomial test for hub networks

`exists_eval_hubPolynomial_neg`: if an equation in `b ≥ 1` unknowns is solvable in positive
integers, then its polynomial is negative at the law of a hub network with `n ≥ 4 b` terminals.

For a solution `k` the network has `kᵢ` equal stars with arms of the probability `τ / kᵢ` on the
register `i`, and no other edges (`exists_starRegisters`). As `τ → 0`, the exposure `t` is
`τ (1 + O(τ))`, the parameters `sᵢ` are `1 / kᵢ + O(τ)`, and all errors of the registers are `O(τ)`.
So all residuals tend to `0`.
-/

@[expose] public section

open Asymptotics Filter Finset
open scoped Percolation.Partitions Topology
open PosetLaws

namespace Percolation

/-- **Equal stars on the registers**: for `0 ≤ τ ≤ 1` and positive numbers `kᵢ` some hub law has the
law of `kᵢ` equal stars with arms of the probability `τ / kᵢ` on the register `i`, and no register
is joined to another terminal. -/
theorem exists_starRegisters {n b : ℕ} (hn : 4 * b ≤ n) {k : ℕ → ℕ} (hk : ∀ i, 0 < k i) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : ∃ μ ∈ hubLaws (Fin n), ∀ i < b, leak n (4 * i) 4 μ = 0 ∧
      ∀ l : List (ℕ × ℕ), (∀ e ∈ l, e.1 < 4 ∧ e.2 < 4) → connReading μ (shiftPairs (4 * i) l) =
        connReading (starFamilyLaw fun (_ : Fin (k i)) (_ : Fin 4) => τ / k i) l := by
  let f : Fin b → Fin 4 → Fin n := fun i a => ⟨4 * i + a, by omega⟩
  have hf : Function.Injective fun p : Σ _ : Fin b, Fin 4 => f p.1 p.2 := by
    rintro ⟨i, a⟩ ⟨j, c⟩ h
    have h' : 4 * (i : ℕ) + a = 4 * j + c := congrArg Fin.val h
    obtain rfl : i = j := Fin.ext (by omega)
    obtain rfl : a = c := Fin.ext (by omega)
    rfl
  let ρ : (i : Fin b) → Setoid (Fin 4) → ℝ := fun i =>
    starFamilyLaw fun (_ : Fin (k i)) (_ : Fin 4) => τ / k i
  refine ⟨jointLaw f ρ, jointLaw_mem_hubLaws _ fun i => starFamilyLaw_mem_hubLaws _ fun _ _ =>
    unitInterval.div_mem hτ.1 (Nat.cast_nonneg _) (hτ.2.trans (Nat.one_le_cast.2 (hk i))),
      fun i hi => ⟨?_, fun l hl => ?_⟩⟩
  · refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := mem_leakPairs.1 he
    refine lawProb_jointLaw_eq_zero _ hf fun π hπ => ⟨⟨e.1, by omega⟩, ⟨e.2, by omega⟩,
      hπ e (List.mem_singleton_self e) (by omega) (by omega), ?_, ?_⟩
    · rw [ne_eq, Fin.mk.injEq]
      omega
    · rintro j ⟨a, ha⟩ ⟨c, hc⟩
      have ha' : 4 * (j : ℕ) + a = e.1 := congrArg Fin.val ha
      have hc' : 4 * (j : ℕ) + c = e.2 := congrArg Fin.val hc
      omega
  · rw [connReading_shiftPairs (by omega) hl]
    have h₁ : lawComap (fun a : Fin 4 => (⟨4 * i + a, by omega⟩ : Fin n)) (jointLaw f ρ) =
        ρ ⟨i, hi⟩ := lawComap_jointLaw hf (fun _ => sum_starFamilyLaw _) ⟨i, hi⟩
    rw [h₁]

namespace HubPolynomial

/-! ### Rates -/

/-- `f = a + O(τ)` as `τ → 0+`. -/
def Near (f : ℝ → ℝ) (a : ℝ) : Prop :=
  (fun τ => f τ - a) =O[𝓝[>] 0] id

private theorem tendsto_id_zero : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem Near.mul {f f' : ℝ → ℝ} {a a' : ℝ} (h : Near f a) (h' : Near f' a') :
    Near (fun τ => f τ * f' τ) (a * a') :=
  h.mul_sub_mul h' tendsto_id_zero

private theorem Near.pow {f : ℝ → ℝ} {a : ℝ} (h : Near f a) (m : ℕ) :
    Near (fun τ => f τ ^ m) (a ^ m) :=
  h.pow_sub_pow tendsto_id_zero m

private theorem Near.inv {f : ℝ → ℝ} {a : ℝ} (h : Near f a) (ha : a ≠ 0) :
    Near (fun τ => (f τ)⁻¹) a⁻¹ :=
  h.inv_sub_inv ha tendsto_id_zero

private theorem Near.sub {f f' : ℝ → ℝ} {a a' : ℝ} (h : Near f a) (h' : Near f' a') :
    Near (fun τ => f τ - f' τ) (a - a') :=
  (IsBigO.sub h h').congr_left fun τ => by ring

private theorem near_const (a : ℝ) : Near (fun _ => a) a :=
  (isBigO_zero _ _).congr_left fun _ => (sub_self a).symm

private theorem Near.tendsto {f : ℝ → ℝ} {a : ℝ} (h : Near f a) : Tendsto f (𝓝[>] 0) (𝓝 a) :=
  h.tendsto_of_sub tendsto_id_zero

private theorem Near.congr {f f' : ℝ → ℝ} {a : ℝ} (h : Near f a) (hf : ∀ τ, 0 < τ → f τ = f' τ) :
    Near f' a :=
  IsBigO.congr' h (by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [hf τ hτ]) EventuallyEq.rfl

/-- A reading `P` with an error `O(τ ^ (m + 1))` against `a τ ^ m`, divided by `τ ^ m`. -/
private theorem near_div_pow {p : ℝ → ℝ} {a K t₁ : ℝ} {m : ℕ} (ht₁ : 0 < t₁)
    (h : ∀ τ, 0 < τ → τ < t₁ → |p τ - τ ^ m * a| ≤ K * τ ^ (m + 1)) :
    Near (fun τ => p τ / τ ^ m) a := by
  refine IsBigO.of_bound K ?_
  filter_upwards [Ioo_mem_nhdsGT ht₁] with τ ⟨h0, ht⟩
  have hm : 0 < τ ^ m := pow_pos h0 m
  have e : p τ / τ ^ m - a = (p τ - τ ^ m * a) / τ ^ m := by
    rw [sub_div, mul_div_cancel_left₀ _ hm.ne']
  rw [e, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hm.le, div_le_iff₀ hm, id,
    Real.norm_of_nonneg h0.le]
  calc _ ≤ K * τ ^ (m + 1) := h τ h0 ht
    _ = K * τ * τ ^ m := by ring

/-- The fourth power of an `O(τ)` function divided by the cube of `τ (1 + O(τ))` tends to `0`. -/
private theorem tendsto_errorResidual {ρ θ : ℝ → ℝ} (hρ : Near ρ 0) (hθ : Near θ 1) :
    Tendsto (fun τ => ρ τ ^ 4 / (τ * θ τ) ^ 3) (𝓝[>] 0) (𝓝 0) := by
  have hρ' : ρ =O[𝓝[>] 0] (id : ℝ → ℝ) := hρ.congr_left fun τ => sub_zero _
  have h₂ : (fun τ => ρ τ ^ 4 / τ ^ 3) =O[𝓝[>] 0] (id : ℝ → ℝ) := by
    refine ((hρ'.pow 4).mul (isBigO_refl (fun τ : ℝ => (τ ^ 3)⁻¹) _)).congr' ?_ ?_
    · exact Eventually.of_forall fun τ => (div_eq_mul_inv _ _).symm
    · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      simp only [id]
      field_simp
  have h₃ := (h₂.trans_tendsto tendsto_id_zero).mul ((hθ.pow 3).inv (by simp)).tendsto
  rw [zero_mul] at h₃
  refine h₃.congr fun τ => ?_
  rw [mul_pow, div_mul_eq_div_div, div_eq_mul_inv (ρ τ ^ 4 / τ ^ 3)]

/-! ### The readings of equal stars -/

/-- **The readings of equal stars**: as `τ → 0`, the readings `ζ τ` are those of `kᵢ` equal stars
with arms of the probability `τ / kᵢ` on the register `i`, up to relative errors `O(τ)`, without
leaks. -/
structure StarReadings (n b : ℕ) (k : ℕ → ℕ) (ζ : ℝ → List (ℕ × ℕ) → ℝ) : Prop where
  /-- The numbers are positive. -/
  pos (i : ℕ) : 0 < k i
  /-- There is a register. -/
  one_le : 1 ≤ b
  /-- The block probabilities. -/
  block (i : ℕ) : i < b → ∀ l ∈ hubBlocks,
    Near (fun τ => ζ τ (shiftPairs (4 * i) (starPairs l)) / τ ^ l.length)
      ((k i : ℝ)⁻¹ ^ (l.length - 1))
  /-- The covariances. -/
  cov (i : ℕ) : i < b → Near (fun τ => (ζ τ (shiftPairs (4 * i) [(0, 1), (2, 3)]) -
    ζ τ (shiftPairs (4 * i) [(0, 1)]) * ζ τ (shiftPairs (4 * i) [(2, 3)])) / τ ^ 5)
      (8 * (k i : ℝ)⁻¹ ^ 3 * (1 - (k i : ℝ)⁻¹))
  /-- The leaks. -/
  leak (i : ℕ) : i < b →
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ((leakPairs n (4 * i) 4).map fun e => ζ τ [e]).sum = 0

/-- Networks with the readings of equal stars exist. -/
private theorem exists_starReadings {n b : ℕ} (hn : 4 * b ≤ n) (hb : 1 ≤ b) {k : ℕ → ℕ}
    (hk : ∀ i, 0 < k i) : ∃ μ : ℝ → Setoid (Fin n) → ℝ,
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, μ τ ∈ hubLaws (Fin n)) ∧
        StarReadings n b k fun τ => connReading (μ τ) := by
  obtain ⟨K, t₁, ht₁, hwit⟩ := exists_register_witness
  choose! μ hμ hreg using fun (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) =>
    exists_starRegisters hn hk hτ
  have ht₁' : 0 < min t₁ 1 := lt_min ht₁ one_pos
  have hsmall {τ : ℝ} (h₁ : 0 < τ) (h₂ : τ < min t₁ 1) : τ < t₁ ∧ τ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨h₂.trans_le (min_le_left _ _), h₁.le, h₂.le.trans (min_le_right _ _)⟩
  refine ⟨μ, hμ, hk, hb, fun i hi l hl => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨hcard, B, hlB, hmem⟩ := of_mem_hubBlocks l hl
    obtain ⟨hne, hlt⟩ := lt_of_mem_hubBlocks l hl
    refine near_div_pow (K := K) ht₁' fun τ h₁ h₂ => ?_
    obtain ⟨hτ₁, hτ⟩ := hsmall h₁ h₂
    have h₃ := (hwit (k i) (hk i) τ h₁ hτ₁).1 B (by omega)
    rw [blockProb_def, ← hlB, one_div, ← connEvent_starPairs hne hlt hmem] at h₃
    rw [((hreg τ hτ) i hi).2 _ (lt_of_mem_starPairs l hl)]
    exact h₃
  · refine near_div_pow (K := K) ht₁' fun τ h₁ h₂ => ?_
    obtain ⟨hτ₁, hτ⟩ := hsmall h₁ h₂
    have h₃ := (hwit (k i) (hk i) τ h₁ hτ₁).2
    rw [((hreg τ hτ) i hi).2 _ (by simp), ((hreg τ hτ) i hi).2 _ (by simp),
      ((hreg τ hτ) i hi).2 _ (by simp), connReading_hub_pair, connReading_hub_01,
      connReading_hub_23]
    rw [pairCov_def, one_div] at h₃
    convert h₃ using 2
    ring
  · filter_upwards [Ioo_mem_nhdsGT ht₁'] with τ ⟨h₁, h₂⟩
    exact (hreg τ (hsmall h₁ h₂).2 i hi).1

/-! ### The limits of the residuals -/

section Limits

variable {n b g : ℕ} {k : ℕ → ℕ} {ζ : ℝ → List (ℕ × ℕ) → ℝ} {P : PolyList ℕ}

/-- The exposure divided by `τ`. -/
noncomputable def ratio (ζ : ℝ → List (ℕ × ℕ) → ℝ) (τ : ℝ) : ℝ :=
  exposureForm.eval (ζ τ) / τ

/-- The exposure is `τ` times its ratio. -/
private theorem eval_exposureForm {τ : ℝ} (hτ : 0 < τ) :
    exposureForm.eval (ζ τ) = τ * ratio ζ τ :=
  (mul_div_cancel₀ _ hτ.ne').symm

/-- The exposure in terms of the readings. -/
private theorem eval_exposureForm_eq (τ : ℝ) : exposureForm.eval (ζ τ) =
    ζ τ (shiftPairs (4 * 0) [(0, 1)]) ^ 2 / ζ τ (shiftPairs 0 (starPairs [0, 1, 2])) := by
  rw [exposureForm, RatForm.eval_div, RatForm.eval_pow, massForm, RatForm.eval_var,
    RatForm.eval_var]

namespace StarReadings

variable (h : StarReadings n b k ζ)
include h

private theorem cast_pos (i : ℕ) : (0 : ℝ) < k i :=
  Nat.cast_pos.2 (h.pos i)

/-- The masses `zᵢ`. -/
private theorem mass {i : ℕ} (hi : i < b) :
    Near (fun τ => ζ τ (shiftPairs (4 * i) [(0, 1)]) / τ ^ 2) (k i : ℝ)⁻¹ := by
  have h₁ := h.block i hi [0, 1] (by simp [hubBlocks])
  rwa [show ([0, 1] : List ℕ).length = 2 from rfl, pow_one] at h₁

/-- The exposure is `τ (1 + O(τ))`. -/
private theorem near_ratio : Near (ratio ζ) 1 := by
  have hc : Near (fun τ => ζ τ (shiftPairs 0 (starPairs [0, 1, 2])) / τ ^ 3)
      ((k 0 : ℝ)⁻¹ ^ 2) := h.block 0 h.one_le [0, 1, 2] (by simp [hubBlocks])
  have hk := h.cast_pos 0
  have h₁ := ((h.mass h.one_le).pow 2).mul (hc.inv (by positivity))
  rw [mul_inv_cancel₀ (by positivity)] at h₁
  refine h₁.congr fun τ hτ => ?_
  have hτ' : τ ≠ 0 := hτ.ne'
  rw [ratio, eval_exposureForm_eq, inv_div]
  field_simp

/-- The parameters `sᵢ`. -/
private theorem slope {i : ℕ} (hi : i < b) :
    Near (fun τ => (slopeForm i).eval (ζ τ)) (k i : ℝ)⁻¹ := by
  have h₁ := (h.mass hi).mul ((h.near_ratio.pow 2).inv (by simp))
  rw [one_pow, inv_one, mul_one] at h₁
  refine h₁.congr fun τ hτ => ?_
  rw [slopeForm, RatForm.eval_div, RatForm.eval_pow, massForm, RatForm.eval_var,
    eval_exposureForm hτ, mul_pow, div_mul_eq_div_div, div_eq_mul_inv _ (ratio ζ τ ^ 2)]

/-- The numbers `wᵢ`. -/
private theorem count {i : ℕ} (hi : i < b) :
    Near (fun τ => (countForm i).eval (ζ τ)) (k i) := by
  have h₁ := (h.slope hi).inv (inv_ne_zero (h.cast_pos i).ne')
  rw [inv_inv] at h₁
  refine h₁.congr fun τ _ => ?_
  rw [slopeForm, countForm, RatForm.eval_div, RatForm.eval_div, inv_div]

/-- All divisors are eventually different from zero. -/
private theorem eventually_ne : ∀ᶠ τ in 𝓝[>] (0 : ℝ), exposureForm.Defined (ζ τ) ∧
    exposureForm.eval (ζ τ) ≠ 0 ∧ ∀ i < b, ζ τ (shiftPairs (4 * i) [(0, 1)]) ≠ 0 := by
  have h₁ : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ i ∈ Set.Iio b,
      0 < ζ τ (shiftPairs (4 * i) [(0, 1)]) / τ ^ 2 :=
    (Set.finite_Iio b).eventually_all.2 fun i hi =>
      (h.mass hi).tendsto.eventually (lt_mem_nhds (inv_pos.2 (h.cast_pos i)))
  filter_upwards [self_mem_nhdsWithin, h₁,
    h.near_ratio.tendsto.eventually (lt_mem_nhds one_pos)] with τ (h₂ : 0 < τ) h₄ h₅
  have h₆ : exposureForm.eval (ζ τ) ≠ 0 := by
    rw [eval_exposureForm h₂]
    positivity
  refine ⟨?_, h₆, fun i hi h₇ => ?_⟩
  · rw [exposureForm, RatForm.defined_div, RatForm.eval_var]
    refine ⟨(RatForm.defined_pow two_ne_zero).2 (RatForm.defined_var _),
      RatForm.defined_var _, fun h₇ => h₆ ?_⟩
    rw [eval_exposureForm_eq, h₇, div_zero]
  · have := h₄ i hi
    rw [h₇, zero_div] at this
    exact lt_irrefl _ this

omit h in
private theorem defined_div_pow {τ : ℝ} (h₁ : exposureForm.Defined (ζ τ))
    (h₂ : exposureForm.eval (ζ τ) ≠ 0) (m : ℕ) {ρ : RatForm (List (ℕ × ℕ))}
    (hρ : ρ.Defined (ζ τ)) : (ρ / exposureForm ^ m).Defined (ζ τ) := by
  rw [RatForm.defined_div, RatForm.eval_pow]
  exact ⟨hρ, h₁.pow m, pow_ne_zero _ h₂⟩

private theorem defined_slope (i : ℕ) : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (slopeForm i).Defined (ζ τ) := by
  filter_upwards [h.eventually_ne] with τ ⟨h₁, h₂, _⟩
  exact defined_div_pow h₁ h₂ 2 (RatForm.defined_var _)

private theorem defined_count :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ i < b, (countForm i).Defined (ζ τ) := by
  filter_upwards [h.eventually_ne] with τ ⟨h₁, _, h₃⟩ i hi
  rw [countForm, RatForm.defined_div, massForm, RatForm.eval_var]
  exact ⟨h₁.pow 2, RatForm.defined_var _, h₃ i hi⟩

/-- An error `O(τ)` gives a residual that vanishes. -/
private theorem vanishes_errorResidual {ρ : RatForm (List (ℕ × ℕ))}
    (hd : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ρ.Defined (ζ τ)) (hρ : Near (fun τ => ρ.eval (ζ τ)) 0) :
    (errorResidual ρ).Vanishes (𝓝[>] 0) ζ := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hd, h.eventually_ne] with τ h₁ ⟨h₂, h₃, _⟩
    exact defined_div_pow h₂ h₃ 3 (h₁.pow 4)
  · refine (tendsto_errorResidual hρ h.near_ratio).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [errorResidual, RatForm.eval_div, RatForm.eval_pow, RatForm.eval_pow, eval_exposureForm hτ]

/-- The scale test. -/
private theorem vanishes_scale (g N : ℕ) : (hubScaleResidual b g N).Vanishes (𝓝[>] 0) ζ := by
  have hsum : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ((List.range b).map countForm).sum.Defined (ζ τ) :=
    h.defined_count.mono fun τ h₁ => RatForm.defined_list_sum.2 (by simpa using h₁)
  refine ⟨?_, ?_⟩
  · filter_upwards [hsum, h.eventually_ne] with τ h₁ ⟨h₂, _⟩
    rw [hubScaleResidual, RatForm.defined_mul, RatForm.defined_mul]
    exact ⟨⟨RatForm.defined_const _, h₂⟩,
      (RatForm.defined_add.2 ⟨RatForm.defined_one, h₁⟩).pow _⟩
  · have h₁ : Tendsto (fun τ => 1 + ∑ i ∈ range b, (countForm i).eval (ζ τ)) (𝓝[>] 0)
        (𝓝 (1 + ∑ i ∈ range b, (k i : ℝ))) := tendsto_const_nhds.add
      (tendsto_finsetSum _ fun i hi => (h.count (mem_range.1 hi)).tendsto)
    have h₂ := (((tendsto_id_zero.mul h.near_ratio.tendsto).const_mul
      ((hubScale g N ^ 4 : ℕ) : ℝ)).mul (h₁.pow (4 * (g + 5))))
    rw [zero_mul, mul_zero, zero_mul] at h₂
    refine h₂.congr' ?_
    filter_upwards [hsum, self_mem_nhdsWithin, h.defined_count] with τ h₃ hτ h₄
    rw [hubScaleResidual, RatForm.eval_mul, RatForm.eval_mul, RatForm.eval_const,
      RatForm.eval_pow, RatForm.eval_add RatForm.defined_one h₃, RatForm.eval_one,
      RatForm.eval_sum_range h₄, eval_exposureForm hτ]
    simp only [id, Rat.cast_natCast]

/-- The equation. -/
private theorem vanishes_equation (hP : P.UsesOnly {i | i < b}) (hg : P.degree ≤ g)
    (h₀ : P.eval (fun i => (k i : ℝ)) = 0) :
    (.const 2 * PolyList.comp b g P countForm : RatForm _).Vanishes (𝓝[>] 0) ζ := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.defined_count] with τ h₁
    rw [RatForm.defined_mul, PolyList.defined_comp]
    exact ⟨RatForm.defined_const _, h₁⟩
  · have h₁ : Tendsto (fun τ => P.eval fun i => if i < b then (countForm i).eval (ζ τ) else k i)
        (𝓝[>] 0) (𝓝 (P.eval fun i => (k i : ℝ))) := by
      refine ((PolyList.continuous_eval P).tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
      by_cases hi : i < b
      · simpa only [hi, ite_true] using (h.count hi).tendsto
      · simpa only [hi, ite_false] using tendsto_const_nhds
    have h₂ := h₁.const_mul 2
    rw [h₀, mul_zero] at h₂
    refine h₂.congr' ?_
    filter_upwards [h.defined_count] with τ h₃
    rw [RatForm.eval_mul, RatForm.eval_const, PolyList.eval_comp hP hg h₃, Rat.cast_ofNat]
    exact congrArg _ (hP.eval_congr fun i hi => by simp only [ite_eq_left (show i < b from hi)])

/-- The leaks. -/
private theorem vanishes_leak {i : ℕ} (hi : i < b) :
    (errorResidual (leakError n i)).Vanishes (𝓝[>] 0) ζ := by
  refine h.vanishes_errorResidual ?_ ?_
  · filter_upwards [h.eventually_ne] with τ ⟨h₁, h₂, _⟩
    refine defined_div_pow h₁ h₂ 5 ?_
    rw [RatForm.Defined, PolyList.eval_const, Int.cast_one]
    exact one_ne_zero
  · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [h.leak i hi] with τ hτ
    have h₁ : PolyList.eval ((leakPairs n (4 * i) 4).flatMap fun e => PolyList.var [e]) (ζ τ) =
        0 := by
      refine Eq.trans ?_ hτ
      simp [PolyList.eval_flatMap]
    rw [leakError, RatForm.eval_div, RatForm.eval_def, h₁, zero_div, zero_div, sub_self]

/-- The covariances. -/
private theorem vanishes_cov {i : ℕ} (hi : i < b) :
    (errorResidual (covError i)).Vanishes (𝓝[>] 0) ζ := by
  have hd : ∀ {τ : ℝ}, (slopeForm i).Defined (ζ τ) →
      (RatForm.const 8 * slopeForm i ^ 3 * (1 - slopeForm i)).Defined (ζ τ) := fun h₁ => by
    simp only [RatForm.defined_mul, RatForm.defined_const, true_and, RatForm.defined_sub,
      RatForm.defined_one]
    exact ⟨h₁.pow 3, h₁⟩
  refine h.vanishes_errorResidual ?_ ?_
  · filter_upwards [h.eventually_ne, h.defined_slope i] with τ ⟨h₁, h₂, _⟩ h₃
    rw [covError, RatForm.defined_sub]
    exact ⟨defined_div_pow h₁ h₂ 5 (by simp [massForm]), hd h₃⟩
  · have h₁ := ((h.cov i hi).mul ((h.near_ratio.pow 5).inv (by simp))).sub
      (((near_const 8).mul ((h.slope hi).pow 3)).mul ((near_const 1).sub (h.slope hi)))
    rw [one_pow, inv_one, mul_one, sub_self] at h₁
    refine IsBigO.congr' h₁ ?_ EventuallyEq.rfl
    filter_upwards [h.eventually_ne, h.defined_slope i, self_mem_nhdsWithin] with τ
      ⟨h₂, h₃, _⟩ h₄ hτ
    rw [covError, RatForm.eval_sub (defined_div_pow h₂ h₃ 5 (by simp [massForm])) (hd h₄),
      RatForm.eval_div, RatForm.eval_pow, eval_exposureForm hτ,
      RatForm.eval_sub (RatForm.defined_var _) (by simp [massForm]), RatForm.eval_mul,
      RatForm.eval_mul, RatForm.eval_mul, RatForm.eval_pow,
      RatForm.eval_sub RatForm.defined_one h₄, RatForm.eval_const, RatForm.eval_one, massForm,
      RatForm.eval_var, RatForm.eval_var, RatForm.eval_var, Rat.cast_ofNat, mul_pow,
      div_mul_eq_div_div, div_eq_mul_inv _ (ratio ζ τ ^ 5)]

/-- The block probabilities. -/
private theorem vanishes_block {i : ℕ} (hi : i < b) {l : List ℕ} (hl : l ∈ hubBlocks) :
    (errorResidual (blockError i l)).Vanishes (𝓝[>] 0) ζ := by
  refine h.vanishes_errorResidual ?_ ?_
  · filter_upwards [h.eventually_ne, h.defined_slope i] with τ ⟨h₁, h₂, _⟩ h₃
    rw [blockError, RatForm.defined_sub]
    exact ⟨defined_div_pow h₁ h₂ _ (RatForm.defined_var _), h₃.pow _⟩
  · have h₁ := ((h.block i hi l hl).mul ((h.near_ratio.pow l.length).inv (by simp))).sub
      ((h.slope hi).pow (l.length - 1))
    rw [one_pow, inv_one, mul_one, sub_self] at h₁
    refine IsBigO.congr' h₁ ?_ EventuallyEq.rfl
    filter_upwards [h.eventually_ne, h.defined_slope i, self_mem_nhdsWithin] with τ
      ⟨h₂, h₃, _⟩ h₄ hτ
    rw [blockError, RatForm.eval_sub (defined_div_pow h₂ h₃ _ (RatForm.defined_var _)) (h₄.pow _),
      RatForm.eval_div, RatForm.eval_pow, RatForm.eval_pow, RatForm.eval_var,
      eval_exposureForm hτ, mul_pow, div_mul_eq_div_div,
      div_eq_mul_inv _ (ratio ζ τ ^ l.length)]

end StarReadings

end Limits

end HubPolynomial

/-! ### Completeness -/

open HubPolynomial in
/-- **Completeness of the polynomial test**: if an equation in `b ≥ 1` unknowns is solvable in
positive integers, then its polynomial is negative at the law of a hub network with `n ≥ 4 b`
terminals. -/
theorem exists_eval_hubPolynomial_neg {n b g : ℕ} {P : PolyList ℕ} (hn : 4 * b ≤ n) (hb : 1 ≤ b)
    (hP : P.UsesOnly {i | i < b}) (hg : P.degree ≤ g) (hsol : P.HasPosRoot) :
    ∃ μ ∈ hubLaws (Fin n), (hubPolynomial n b g P).eval (connReading μ) < 0 := by
  obtain ⟨k, hk, h₀⟩ := (PolyList.hasPosRoot_iff ℝ).1 hsol
  obtain ⟨μ, hμ, h⟩ := exists_starReadings hn hb hk
  have hvan : ∀ ρ ∈ hubResiduals n b g P, ρ.Vanishes (𝓝[>] 0) fun τ => connReading (μ τ) := by
    simp only [hubResiduals, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true, List.forall_mem_flatMap, List.mem_range,
      List.forall_mem_map]
    exact ⟨⟨h.vanishes_scale _ _, h.vanishes_equation hP hg h₀⟩, fun i hi =>
      ⟨h.vanishes_leak hi, h.vanishes_cov hi, fun l hl => h.vanishes_block hi hl⟩⟩
  obtain ⟨τ, h₁, hτ⟩ := ((eventually_acceptsWithin one_pos hvan).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  exact ⟨μ τ, hμ τ ⟨hτ.1.le, hτ.2.le⟩, eval_testPoly_neg_iff.2 h₁⟩

end Percolation
