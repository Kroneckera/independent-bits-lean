/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Extension
public import PosetLaws.Sahi.CrossedTailFit
public import PosetLaws.Sahi.Tilt

/-!
# Sahi's inequality if one function lives on the union of the two other events

Statements in words, for independent bits with any biases in `[0, 1]`:
* let `B, C` be increasing events, and let `f ≥ 0` be increasing with `f = 0` outside `B ∪ C`. Then
  `E₃(f, B, C) ≥ 0` (`sahiThree_nonneg_of_eq_zero`), in particular `E₃(A, B, C) ≥ 0` for increasing
  events with `A ⊆ B ∪ C` (`sahiThree_indicator_nonneg_of_subset_union`);
* for all increasing events, `E₃(A, B, C) ≥ -P(A \ (B ∪ C)) (P(B ∩ C) - P(B) P(C))`
  (`neg_mul_le_sahiThree_indicator`).

The proof. Normalize: `Y = β 1_B`, `Z = γ 1_C` and `X` have mean one, `a = E[Y Z] > 1`. Let `Q`
and `R` be the two fits of `Sahi/CrossedTailFit`, `u = a - Q ≥ 0` and `v = a - R ≥ 0`. Four terms
have a nonnegative mean with the weight `X`: `1_C (Y - Q)` times an increasing function of `R`,
`1_B (Z - R)` times an increasing function of `Q`, and the errors `Q - (Y - Y Z + a)` and
`R - (Z - Y Z + a)` times any nonnegative functions of `Q` and of `R`. With the factors
`slope` and `level` their sum is at most a multiple of `2 Y Z - Y - Z - (a - 1)` at every point of
`B ∪ C` (`pointwise_both`, `pointwise_left`).
The mathematics is in *Monotone Functions of Independent Bits*, the chapter on three functions.
-/

@[expose] public section

namespace PosetLaws.Sahi

open Finset BernoulliCube PosetLaws.Tools PosetLaws.Laws

/-! ### The factors -/

/-- The factor `h(u) = c / max u c`: it is `1` up to `c` and `c / u` afterwards. -/
private noncomputable def cut (c u : ℝ) : ℝ := c / max u c

/-- The factor of the first kind, times `2 β γ - β - γ + 2 a`; here `r = (2 β - 1) / β`, and
`c = (a - 1) / r` is the point where `cut` begins to fall. -/
private noncomputable def slope (β γ a u : ℝ) : ℝ :=
  a + (2 * β - 1) / β * (β * (γ - 1) - (β * (γ - 1) - u) * cut (β / (2 * β - 1) * (a - 1)) u)

/-- The factor of the second kind, times `2 β γ - β - γ + 2 a`. -/
private noncomputable def level (β γ a u : ℝ) : ℝ :=
  a + (2 * β - 1) / β * (γ - a) * cut (β / (2 * β - 1) * (a - 1)) u

section Factors

variable {β γ a u v : ℝ}

private theorem cut_nonneg {c : ℝ} (hc : 0 < c) (u : ℝ) : 0 ≤ cut c u :=
  div_nonneg hc.le (hc.le.trans (le_max_right _ _))

private theorem cut_le_one {c : ℝ} (hc : 0 < c) (u : ℝ) : cut c u ≤ 1 :=
  div_le_one_of_le₀ (le_max_right _ _) (hc.le.trans (le_max_right _ _))

private theorem cut_antitone {c : ℝ} (hc : 0 < c) : Antitone (cut c) := fun _ _ h =>
  div_le_div_of_nonneg_left hc.le (hc.trans_le (le_max_right _ _)) (max_le_max_right c h)

/-- `u h(u) = min u c`. -/
private theorem mul_cut {c : ℝ} (hc : 0 < c) (u : ℝ) : u * cut c u = min u c := by
  rw [cut, mul_div_assoc', div_eq_iff (hc.trans_le (le_max_right _ _)).ne', min_mul_max]

private theorem rate_pos (hβ : 1 < β) : 0 < (2 * β - 1) / β := div_pos (by linarith) (by linarith)

private theorem break_pos (ha : 1 < a) (hβ : 1 < β) : 0 < β / (2 * β - 1) * (a - 1) :=
  mul_pos (div_pos (by linarith) (by linarith)) (by linarith)

/-- `slope = a + r (β (γ - 1) (1 - h(u)) + min u c)`. -/
private theorem slope_eq (ha : 1 < a) (hβ : 1 < β) (γ u : ℝ) :
    slope β γ a u = a + (2 * β - 1) / β * (β * (γ - 1) *
      (1 - cut (β / (2 * β - 1) * (a - 1)) u) + min u (β / (2 * β - 1) * (a - 1))) := by
  rw [slope, ← mul_cut (break_pos ha hβ)]
  ring

private theorem monotone_slope (ha : 1 < a) (hβ : 1 < β) (hγ : 1 < γ) : Monotone (slope β γ a) :=
  fun u u' h => by
    have hc := break_pos ha hβ
    rw [slope_eq ha hβ, slope_eq ha hβ]
    refine add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add ?_ (min_le_min_right _ h))
      (rate_pos hβ).le) _
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (cut_antitone hc h) _)
      (mul_nonneg (by linarith) (by linarith))

private theorem le_slope (ha : 1 < a) (hβ : 1 < β) (hγ : 1 < γ) (hu : 0 ≤ u) :
    a ≤ slope β γ a u := by
  have hc := break_pos ha hβ
  rw [slope_eq ha hβ]
  exact le_add_of_nonneg_right (mul_nonneg (rate_pos hβ).le (add_nonneg
    (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_nonneg.2 (cut_le_one hc u)))
    (le_min hu hc.le)))

private theorem slope_le (ha : 1 < a) (hβ : 1 < β) (hγ : 1 < γ) (u : ℝ) :
    slope β γ a u ≤ 2 * β * γ - β - γ + 2 * a := by
  have hc := break_pos ha hβ
  have h0 : 0 ≤ β * (γ - 1) := mul_nonneg (by linarith) (by linarith)
  have h1 : β * (γ - 1) * (1 - cut (β / (2 * β - 1) * (a - 1)) u) ≤ β * (γ - 1) * 1 :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (cut_nonneg hc u)) h0
  have h2 := mul_le_mul_of_nonneg_left (add_le_add h1 (min_le_right u
    (β / (2 * β - 1) * (a - 1)))) (rate_pos hβ).le
  rw [slope_eq ha hβ]
  have hβ0 : β ≠ 0 := by linarith
  have hβ1 : 2 * β - 1 ≠ 0 := by linarith
  have e : (2 * β - 1) / β * (β * (γ - 1) * 1 + β / (2 * β - 1) * (a - 1)) =
      (2 * β - 1) * (γ - 1) + (a - 1) := by
    field_simp
  rw [e] at h2
  linarith

/-- `r γ ≤ 2 β γ - β - γ + a`. -/
private theorem rate_mul_le (ha : 1 < a) (hβ : 1 < β) (hγ : 1 < γ) :
    (2 * β - 1) / β * γ ≤ 2 * β * γ - β - γ + a := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  have h1 : 0 ≤ (β - 1) * (2 * β * γ - β - γ) := mul_nonneg (by linarith) (by
    linarith [mul_pos (sub_pos.2 hβ) (sub_pos.2 hγ), mul_pos (sub_pos.2 hβ) (by linarith : 0 < γ)])
  have h2 := mul_le_mul_of_nonneg_right ha.le (by linarith : 0 ≤ β)
  linarith

private theorem level_le (ha : 1 < a) (hβ : 1 < β) (hγ : a ≤ γ) (u : ℝ) :
    level β γ a u ≤ 2 * β * γ - β - γ + 2 * a := by
  have hr := rate_pos hβ
  have h1 := rate_mul_le ha hβ (ha.trans_le hγ)
  have h2 := mul_le_mul_of_nonneg_left (cut_le_one (break_pos ha hβ) u)
    (mul_nonneg hr.le (sub_nonneg.2 hγ))
  have h3 := mul_pos hr (by linarith : 0 < a)
  rw [level]
  linarith

/-- The two factors of one function balance: the sum does not depend on `h(u)`. -/
private theorem slope_add_level (hβ : 1 < β) (γ a u : ℝ) :
    slope β γ a u * (γ - a) + level β γ a u * (β * (γ - 1) - u) =
      a * (γ - a + β * (γ - 1) - u) + (γ - a) * ((2 * β - 1) * (γ - 1)) := by
  have hβ0 : β ≠ 0 := by linarith
  have e : (2 * β - 1) * (γ - 1) = (2 * β - 1) / β * (β * (γ - 1)) := by field_simp
  rw [slope, level, e]
  ring

/-- **At a point of both events.** -/
private theorem pointwise_both (ha : 1 < a) (hβ : 1 < β) (hγ : 1 < γ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (2 * β * γ - β - γ + 2 * a) * (β + γ - a - 1) ≤
      slope γ β a v * (β - a + u) + slope β γ a u * (γ - a + v) +
        level β γ a u * (β * (γ - 1) - u) + level γ β a v * (γ * (β - 1) - v) := by
  have h1 := slope_add_level hβ γ a u
  have h2 := slope_add_level hγ β a v
  have h3 := mul_le_mul_of_nonneg_right (le_slope ha hγ hβ hv) hu
  have h4 := mul_le_mul_of_nonneg_right (le_slope ha hβ hγ hu) hv
  linarith

/-- **At a point of the first event only.** -/
private theorem pointwise_left (ha : 1 < a) (hβ : a ≤ β) (hγ : 1 < γ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    slope β γ a u * (a - v) + level β γ a u * (β + u) + level γ β a v * v ≤
      (2 * β * γ - β - γ + 2 * a) * (1 + u) := by
  have hβ1 := ha.trans_le hβ
  have hβ0 : β ≠ 0 := by linarith
  -- the terms with `v`
  have h1 := mul_le_mul_of_nonneg_right (le_slope ha hβ1 hγ hu) hv
  have h2 : level γ β a v * v ≤ a * v + (β - a) * (a - 1) := by
    have hγ0 : γ ≠ 0 := by linarith
    have hγ1 : 2 * γ - 1 ≠ 0 := by linarith
    have h3 : v * cut (γ / (2 * γ - 1) * (a - 1)) v ≤ γ / (2 * γ - 1) * (a - 1) :=
      (mul_cut (break_pos ha hγ) v).trans_le (min_le_right _ _)
    have h4 := mul_le_mul_of_nonneg_left h3
      (mul_nonneg (rate_pos hγ).le (sub_nonneg.2 hβ))
    have e : (2 * γ - 1) / γ * (β - a) * (γ / (2 * γ - 1) * (a - 1)) = (β - a) * (a - 1) := by
      field_simp
    rw [e] at h4
    rw [level]
    linarith
  -- the terms with `u`
  set c := β / (2 * β - 1) * (a - 1) with hc
  have hc0 : 0 < c := break_pos ha hβ1
  set r := (2 * β - 1) / β with hr
  have hrβ : r * β = 2 * β - 1 := div_mul_cancel₀ _ hβ0
  have hrc : r * c = a - 1 := by
    have : 2 * β - 1 ≠ 0 := by linarith
    rw [hr, hc]
    field_simp
  have key : (2 * β - 1) * γ * (a - 1) * (1 - cut c u) ≤
      u * (2 * β * γ - β - γ + a - r * γ * cut c u) := by
    rcases le_total u c with h | h
    · have h1 : cut c u = 1 := by rw [cut, max_eq_right h, div_self hc0.ne']
      rw [h1, sub_self, mul_zero, mul_one]
      exact mul_nonneg hu (sub_nonneg.2 (rate_mul_le ha hβ1 hγ))
    · have hu0 : 0 < u := hc0.trans_le h
      have h1 : cut c u = c / u := by rw [cut, max_eq_left h]
      have h2 : 0 ≤ (β - 1) * (γ - 1) := mul_nonneg (by linarith) (by linarith)
      have h3 : 0 ≤ β * γ * (u - (a - 1)) ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
      have h4 : 0 ≤ u ^ 2 * (β * γ - β - γ + a) := mul_nonneg (sq_nonneg _) (by linarith)
      have h5 : (2 * β - 1) * c = β * (a - 1) := by rw [← hrβ, mul_right_comm, hrc, mul_comm]
      rw [h1, ← sub_nonneg]
      have e : u * (2 * β * γ - β - γ + a - r * γ * (c / u)) -
          (2 * β - 1) * γ * (a - 1) * (1 - c / u) =
          (u ^ 2 * (β * γ - β - γ + a) + β * γ * (u - (a - 1)) ^ 2) / u := by
        field_simp
        linear_combination -u * γ * hrc + γ * (a - 1) * h5
      rw [e]
      exact div_nonneg (add_nonneg h4 h3) hu
  have e1 : slope β γ a u = a + ((2 * β - 1) * (γ - 1) * (1 - cut c u) + r * (u * cut c u)) := by
    rw [slope, ← hr, ← hc, ← hrβ]
    ring
  have e2 : level β γ a u * (β + u) = a * (β + u) + (2 * β - 1) * (γ - a) * cut c u +
      r * (γ - a) * (u * cut c u) := by
    rw [level, ← hr, ← hc, ← hrβ]
    ring
  rw [e2]
  rw [e1] at h1 ⊢
  linarith

end Factors

/-! ### The mean -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {f : (ι → Bool) → ℝ}
  {A B C : Set (ι → Bool)}

/-- The four tests: for biases in `(0, 1)`, functions `X`, `Y = β 1_B`, `Z = γ 1_C` of mean one, `X`
increasing and zero outside `B ∪ C`, and `E[Y Z] > 1`, one has `E₃(X, Y, Z) ≥ 0`. -/
private theorem sahiThree_nonneg_of_fullSupport (hp : FullSupport p) {X Y Z : (ι → Bool) → ℝ}
    (hB : IsUpperSet B) (hC : IsUpperSet C) (hX : Monotone X) (hX0 : 0 ≤ X)
    (hXBC : ∀ x ∉ B ∪ C, X x = 0) {β γ : ℝ} (hβ0 : 0 ≤ β) (hγ0 : 0 ≤ γ)
    (hYdef : Y = fun x => β * B.indicator 1 x) (hZdef : Z = fun x => γ * C.indicator 1 x)
    (hEX : bernExp p X = 1) (hEY : bernExp p Y = 1) (hEZ : bernExp p Z = 1)
    (ha : 1 < bernExp p (fun x => Y x * Z x)) :
    0 ≤ 2 * bernExp p (fun x => X x * Y x * Z x) + 1 - (bernExp p (fun x => Y x * Z x) +
      bernExp p (fun x => X x * Z x) + bernExp p fun x => X x * Y x) := by
  have hB1 := hB.monotone_indicator_one (M := ℝ)
  have hC1 := hC.monotone_indicator_one (M := ℝ)
  have hB0 : ∀ x, 0 ≤ B.indicator (1 : (ι → Bool) → ℝ) x :=
    Set.indicator_nonneg fun _ _ => zero_le_one
  have hC0 : ∀ x, 0 ≤ C.indicator (1 : (ι → Bool) → ℝ) x :=
    Set.indicator_nonneg fun _ _ => zero_le_one
  have hY : Monotone Y := hYdef ▸ hB1.const_mul hβ0
  have hZ : Monotone Z := hZdef ▸ hC1.const_mul hγ0
  have hY0 : ∀ x, 0 ≤ Y x := fun x => hYdef ▸ mul_nonneg hβ0 (hB0 x)
  have hZ0 : ∀ x, 0 ≤ Z x := fun x => hZdef ▸ mul_nonneg hγ0 (hC0 x)
  have hYB : ∀ x ∈ B, Y x = β := fun x hx => by simp [hYdef, hx]
  have hYB' : ∀ x ∉ B, Y x = 0 := fun x hx => by simp [hYdef, hx]
  have hZC : ∀ x ∈ C, Z x = γ := fun x hx => by simp [hZdef, hx]
  have hZC' : ∀ x ∉ C, Z x = 0 := fun x hx => by simp [hZdef, hx]
  set a := bernExp p fun x => Y x * Z x with hadef
  have haZ : bernExp p (fun x => Z x * Y x) = a := bernExp_congr p fun x => mul_comm _ _
  -- the mean of `Y Z` is at most `β` and at most `γ`
  have haβ : a ≤ β := by
    calc a ≤ bernExp p fun x => β * Z x := bernExp_mono hp.isBias fun x =>
          mul_le_mul_of_nonneg_right (by
            by_cases hx : x ∈ B
            · exact (hYB x hx).le
            · exact (hYB' x hx).trans_le hβ0) (hZ0 x)
      _ = β := by rw [bernExp_const_mul, hEZ, mul_one]
  have haγ : a ≤ γ := by
    calc a ≤ bernExp p fun x => γ * Y x := bernExp_mono hp.isBias fun x => by
          rw [mul_comm γ]
          exact mul_le_mul_of_nonneg_left (by
            by_cases hx : x ∈ C
            · exact (hZC x hx).le
            · exact (hZC' x hx).trans_le hγ0) (hY0 x)
      _ = γ := by rw [bernExp_const_mul, hEY, mul_one]
  have hβ1 := ha.trans_le haβ
  have hγ1 := ha.trans_le haγ
  -- the fits `Q = a - u` and `R = a - v`
  set Q := crossFit p Y Z with hQdef
  set R := crossFit p Z Y with hRdef
  have hQa : ∀ x, 0 ≤ a - Q x := fun x =>
    sub_nonneg.2 (crossFit_mem_Icc hp hY hZ hY0 hZ0 hEZ x).2
  have hRa : ∀ x, 0 ≤ a - R x := fun x =>
    sub_nonneg.2 (haZ ▸ (crossFit_mem_Icc hp hZ hY hZ0 hY0 hEY x).2)
  have hQm : Monotone Q := monotone_crossFit hp Y Z
  have hRm : Monotone R := monotone_crossFit hp Z Y
  set Δ := 2 * β * γ - β - γ + 2 * a with hΔ
  have hΔ' : 2 * γ * β - γ - β + 2 * a = Δ := by rw [hΔ]; ring
  have hΔ0 : 0 < Δ := by
    have h1 := le_slope ha hβ1 hγ1 le_rfl
    linarith [slope_le ha hβ1 hγ1 0]
  -- the four tests
  have t1 := bernExp_mul_crossFit_le hp
    (T := fun x => X x * (Δ - slope γ β a (a - R x)) * C.indicator 1 x) hY hZ hY0 hZ0
    ((hX.mul (fun x y hxy => sub_le_sub_left
      (monotone_slope ha hγ1 hβ1 (sub_le_sub_left (hRm hxy) a)) Δ) hX0
      fun x => sub_nonneg.2 (hΔ' ▸ slope_le ha hγ1 hβ1 _)).mul hC1
      (fun x => mul_nonneg (hX0 x) (sub_nonneg.2 (hΔ' ▸ slope_le ha hγ1 hβ1 _))) hC0)
  have t2 := bernExp_mul_crossFit_le hp
    (T := fun x => X x * (Δ - slope β γ a (a - Q x)) * B.indicator 1 x) hZ hY hZ0 hY0
    ((hX.mul (fun x y hxy => sub_le_sub_left
      (monotone_slope ha hβ1 hγ1 (sub_le_sub_left (hQm hxy) a)) Δ) hX0
      fun x => sub_nonneg.2 (slope_le ha hβ1 hγ1 _)).mul hB1
      (fun x => mul_nonneg (hX0 x) (sub_nonneg.2 (slope_le ha hβ1 hγ1 _))) hB0)
  have t3 := bernExp_sub_isoProj_mul_le_of_levels hp (fun x => Y x - Y x * Z x + a)
    (v := fun x => X x * (Δ - level β γ a (a - Q x))) fun x y hxy hQ => by
      change Q x = Q y at hQ
      rw [hQ]
      exact mul_le_mul_of_nonneg_right (hX hxy) (sub_nonneg.2 (level_le ha hβ1 haγ _))
  have t4 := bernExp_sub_isoProj_mul_le_of_levels hp
    (fun x => Z x - Z x * Y x + bernExp p fun x => Z x * Y x)
    (v := fun x => X x * (Δ - level γ β a (a - R x))) fun x y hxy hR => by
      change R x = R y at hR
      rw [hR]
      exact mul_le_mul_of_nonneg_right (hX hxy) (sub_nonneg.2 (hΔ' ▸ level_le ha hγ1 haβ _))
  change bernExp p (fun x => _ * Q x) ≤ _ at t1
  change bernExp p (fun x => _ * R x) ≤ _ at t2
  change bernExp p (fun x => (Y x - Y x * Z x + a - Q x) * _) ≤ 0 at t3
  change bernExp p (fun x => (Z x - Z x * Y x + bernExp p (fun x => Z x * Y x) - R x) * _) ≤ 0 at t4
  rw [haZ] at t4
  rw [← sub_nonneg, ← bernExp_sub] at t1 t2
  rw [← neg_nonneg, ← bernExp_neg] at t3 t4
  have hsum := add_nonneg (add_nonneg t1 t2) (add_nonneg t3 t4)
  rw [← bernExp_add, ← bernExp_add, ← bernExp_add] at hsum
  -- at every point the sum of the four terms is at most a multiple of the wanted function
  have h1 := hsum.trans (bernExp_mono hp.isBias
    (g := fun x => Δ * (2 * (X x * Y x * Z x) - X x * Y x - X x * Z x - (a - 1) * X x))
    fun x => ?_)
  · simp only [bernExp_const_mul, bernExp_sub, hEX] at h1
    have h2 := (mul_nonneg_iff_of_pos_left hΔ0).1 h1
    linarith
  by_cases hxB : x ∈ B <;> by_cases hxC : x ∈ C
  · have key := pointwise_both ha hβ1 hγ1 (hQa x) (hRa x)
    rw [← hΔ] at key
    have := mul_le_mul_of_nonneg_left key (hX0 x)
    simp only [hYB x hxB, hZC x hxC, Set.indicator_of_mem hxB, Set.indicator_of_mem hxC,
      Pi.one_apply]
    linarith
  · have key := pointwise_left ha haβ hγ1 (hQa x) (hRa x)
    rw [← hΔ] at key
    have := mul_le_mul_of_nonneg_left key (hX0 x)
    simp only [hYB x hxB, hZC' x hxC, Set.indicator_of_mem hxB, Set.indicator_of_notMem hxC,
      Pi.one_apply]
    linarith
  · have key := pointwise_left ha haγ hβ1 (hRa x) (hQa x)
    rw [hΔ'] at key
    have := mul_le_mul_of_nonneg_left key (hX0 x)
    simp only [hYB' x hxB, hZC x hxC, Set.indicator_of_notMem hxB, Set.indicator_of_mem hxC,
      Pi.one_apply]
    linarith
  · simp [hXBC x fun h => h.elim hxB hxC]

/-- The case of biases in `(0, 1)`: normalize the three functions. -/
private theorem sahiThree_nonneg_of_eq_zero_of_fullSupport (hp : FullSupport p) (hB : IsUpperSet B)
    (hC : IsUpperSet C) (hf : Monotone f) (hf0 : 0 ≤ f) (hfBC : ∀ x ∉ B ∪ C, f x = 0) :
    0 ≤ sahiThree (bernWeight p) f (B.indicator 1) (C.indicator 1) := by
  have hp' := hp.isBias
  have hw : 0 ≤ bernWeight p := bernWeight_nonneg hp'
  have hB1 := hB.monotone_indicator_one (M := ℝ)
  have hC1 := hC.monotone_indicator_one (M := ℝ)
  have hB0 : 0 ≤ B.indicator (1 : (ι → Bool) → ℝ) := Set.indicator_nonneg fun _ _ => zero_le_one
  have hC0 : 0 ≤ C.indicator (1 : (ι → Bool) → ℝ) := Set.indicator_nonneg fun _ _ => zero_le_one
  -- a function with mean zero
  rcases (mean_nonneg hw hf0).eq_or_lt with h1 | h1
  · exact (sahiThree_eq_zero_of_mean_eq_zero hw hf0 h1.symm _ _).ge
  rcases (mean_nonneg hw hB0).eq_or_lt with h2 | h2
  · rw [sahiThree_swap_left]
    exact (sahiThree_eq_zero_of_mean_eq_zero hw hB0 h2.symm _ _).ge
  rcases (mean_nonneg hw hC0).eq_or_lt with h3 | h3
  · rw [sahiThree_swap_right, sahiThree_swap_left]
    exact (sahiThree_eq_zero_of_mean_eq_zero hw hC0 h3.symm _ _).ge
  -- two events that are not correlated
  have hcov : 0 ≤ cov (bernWeight p) (B.indicator 1) (C.indicator 1) := bernCov_nonneg hp' hB1 hC1
  rcases hcov.eq_or_lt with h4 | h4
  · rw [sahiThree_eq_cov_mul, ← h4, mul_zero, sub_zero]
    exact add_nonneg (bernCov_nonneg hp' (hf.mul hB1 hf0 hB0) hC1)
      (bernCov_nonneg hp' (hf.mul hC1 hf0 hC0) hB1)
  set m := mean (bernWeight p) f
  set b := mean (bernWeight p) (B.indicator 1)
  set c := mean (bernWeight p) (C.indicator 1)
  have hbc : 0 < b * c := mul_pos h2 h3
  have key := sahiThree_nonneg_of_fullSupport hp hB hC (X := m⁻¹ • f) (Y := b⁻¹ • B.indicator 1)
    (Z := c⁻¹ • C.indicator 1)
    (fun x y hxy => mul_le_mul_of_nonneg_left (hf hxy) (inv_nonneg.2 h1.le))
    (smul_nonneg (inv_nonneg.2 h1.le) hf0) (fun x hx => by simp [hfBC x hx])
    (inv_nonneg.2 h2.le) (inv_nonneg.2 h3.le) rfl rfl
    ((mean_smul _ _ _).trans (inv_mul_cancel₀ h1.ne'))
    ((mean_smul _ _ _).trans (inv_mul_cancel₀ h2.ne'))
    ((mean_smul _ _ _).trans (inv_mul_cancel₀ h3.ne')) (by
      change 1 < mean (bernWeight p) (b⁻¹ • B.indicator 1 * c⁻¹ • C.indicator 1)
      rw [smul_mul_smul_comm, mean_smul, ← mul_inv, ← div_eq_inv_mul, one_lt_div hbc]
      exact sub_pos.1 h4)
  have h5 := sahiThree_of_mean_eq_one (μ := bernWeight p)
    ((mean_smul _ _ f).trans (inv_mul_cancel₀ h1.ne'))
    ((mean_smul _ _ (B.indicator 1)).trans (inv_mul_cancel₀ h2.ne'))
    ((mean_smul _ _ (C.indicator 1)).trans (inv_mul_cancel₀ h3.ne'))
  change 0 ≤ 2 * mean (bernWeight p) (m⁻¹ • f * b⁻¹ • B.indicator 1 * c⁻¹ • C.indicator 1) + 1 -
    (mean (bernWeight p) (b⁻¹ • B.indicator 1 * c⁻¹ • C.indicator 1) +
      mean (bernWeight p) (m⁻¹ • f * c⁻¹ • C.indicator 1) +
      mean (bernWeight p) (m⁻¹ • f * b⁻¹ • B.indicator 1)) at key
  rw [← h5, sahiThree_smul_smul_smul] at key
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 key

/-- **A function that lives on the union of two events**: let `B, C` be increasing events of
independent bits, and let `f ≥ 0` be increasing with `f = 0` outside `B ∪ C`. Then
`E₃(f, B, C) ≥ 0`. -/
theorem sahiThree_nonneg_of_eq_zero (hp : IsBias p) (hB : IsUpperSet B) (hC : IsUpperSet C)
    (hf : Monotone f) (hf0 : 0 ≤ f) (hfBC : ∀ x ∉ B ∪ C, f x = 0) :
    0 ≤ sahiThree (bernWeight p) f (B.indicator 1) (C.indicator 1) := by
  obtain ⟨q, hq, π, hπ⟩ := exists_fullSupport_isCubeExt hp
  have hind : ∀ S : Set (ι → Bool), S.indicator (1 : (ι → Bool) → ℝ) ∘ π =
      (π ⁻¹' S).indicator 1 := fun _ => rfl
  rw [← sahiThree_comp_of_isCubeExt hπ, hind, hind]
  exact sahiThree_nonneg_of_eq_zero_of_fullSupport hq (hB.preimage hπ.1) (hC.preimage hπ.1)
    (hf.comp hπ.1) (fun x => hf0 (π x)) fun x hx => hfBC (π x) hx

/-- **One event covered by the other two**: `E₃(A, B, C) ≥ 0` for increasing events of independent
bits with `A ⊆ B ∪ C`. -/
theorem sahiThree_indicator_nonneg_of_subset_union (hp : IsBias p) (hA : IsUpperSet A)
    (hB : IsUpperSet B) (hC : IsUpperSet C) (h : A ⊆ B ∪ C) :
    0 ≤ sahiThree (bernWeight p) (A.indicator 1) (B.indicator 1) (C.indicator 1) :=
  sahiThree_nonneg_of_eq_zero hp hB hC hA.monotone_indicator_one
    (Set.indicator_nonneg fun _ _ => zero_le_one) fun _ hx =>
      Set.indicator_of_notMem (fun hx' => hx (h hx')) _

/-- **The price of the points of `A` outside `B ∪ C`**: for all increasing events of independent
bits, `E₃(A, B, C) ≥ -P(A \ (B ∪ C)) (P(B ∩ C) - P(B) P(C))`. -/
theorem neg_mul_le_sahiThree_indicator (hp : IsBias p) (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hC : IsUpperSet C) :
    -(bernProb p (A \ (B ∪ C)) * (bernProb p (B ∩ C) - bernProb p B * bernProb p C)) ≤
      sahiThree (bernWeight p) (A.indicator 1) (B.indicator 1) (C.indicator 1) := by
  have h1 := sahiThree_indicator_nonneg_of_subset_union hp (hA.inter (hB.union hC)) hB hC
    Set.inter_subset_right
  have h2 : A.indicator (1 : (ι → Bool) → ℝ) =
      (A ∩ (B ∪ C)).indicator 1 + (A \ (B ∪ C)).indicator 1 := by
    funext x
    by_cases hx : x ∈ A <;> by_cases hx' : x ∈ B ∪ C <;> simp only [Pi.add_apply,
      Set.indicator, Set.mem_inter_iff, Set.mem_sdiff, hx, hx'] <;> simp
  have h3 : ∀ D ⊆ B ∪ C, (A \ (B ∪ C)).indicator (1 : (ι → Bool) → ℝ) * D.indicator 1 = 0 :=
    fun D hD => by
      rw [← Set.inter_indicator_one,
        (Set.disjoint_sdiff_left.mono_right hD).inter_eq, Set.indicator_empty]
      rfl
  have h0 : mean (bernWeight p) 0 = 0 := by simp [mean]
  have h4 : sahiThree (bernWeight p) ((A \ (B ∪ C)).indicator 1) (B.indicator 1) (C.indicator 1) =
      -(bernProb p (A \ (B ∪ C)) * (bernProb p (B ∩ C) - bernProb p B * bernProb p C)) := by
    rw [sahiThree, h3 B Set.subset_union_left, h3 C Set.subset_union_right, zero_mul, h0,
      ← Set.inter_indicator_one]
    change 2 * 0 - 0 * _ - 0 * _ - bernProb p (B ∩ C) * bernProb p (A \ (B ∪ C)) +
      bernProb p (A \ (B ∪ C)) * bernProb p B * bernProb p C = _
    ring
  rw [h2, sahiThree_add_left, h4]
  linarith

end PosetLaws.Sahi
