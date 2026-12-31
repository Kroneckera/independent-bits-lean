/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import PosetLaws.Sahi.CrossedTailFit

/-!
# The crossed-tail symmetric bound

Outline: GUIDE.md §12.

Statement in words (`crossedTail_le_of_isUpperSet_indicator`): on a full-support Bernoulli cube let
`X, Y, Z` be multiples of indicators of up-sets, each of mean one, and put `a = E[Y Z]`,
`b = E[X Z]`, `c = E[X Y]`, `d = E[X Y Z]`, `A = a + b + c`. Then
`3 - d² A / (a b c) ≤ (A + 3)(2d + 1 - A)`.

Proof, with the fits `Q, R` of `Y` against `Z` and of `Z` against `Y` (`crossFit`):
* *crossing* (`bernExp_mul_crossFit_mul_crossFit_le`): the pointwise identity
  `Q R = H R + I Q + min(Q, q) min(R, t) - H I` for the high tails `H = (Q - q)₊`,
  `I = (R - t)₊` (`mul_eq_max_sub_mul_add`) tests `R` against the increasing `X H` and `Q`
  against `X I`, so `E[X Q R] ≤ E[X Z H] + E[X Y I] + q t`;
* *one tilt* (`crossedTail_tilt_le`): bound (1), the crossing, estimate (3) for `H` and its
  mirror for `I`, with `q ≤ d / b` and `t ≤ d / c`, give
  `a (A - 2d) ≤ 2d - b - c + d² / (b c) + λ_X`, where the remainder `λ_X` is a signed sum of four
  moments `E[U W · crossFit p V W]`;
* *the cyclic sum* (`crossedTail_of_tilt_le`): summing over the three cyclic choices of the
  tilt, each moment of the remainders occurs once with each sign, and the three bounds add up
  to the claim.
-/

@[expose] public section

namespace PosetLaws.Sahi

open BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

/-! ### Crossing the high tails -/

/-- The pointwise identity `Q R = H R + I Q + min(Q, q) min(R, t) - H I` for the high tails
`H = (Q - q)₊` and `I = (R - t)₊`. -/
theorem mul_eq_max_sub_mul_add (Q R q t : ℝ) :
    Q * R = max (Q - q) 0 * R + max (R - t) 0 * Q + min Q q * min R t -
      max (Q - q) 0 * max (R - t) 0 := by
  have hQ : Q = max (Q - q) 0 + min Q q := by
    rcases le_total Q q with h | h
    · have e1 : max (Q - q) 0 = 0 := max_eq_right (by linarith)
      have e2 : min Q q = Q := min_eq_left h
      linarith
    · have e1 : max (Q - q) 0 = Q - q := max_eq_left (by linarith)
      have e2 : min Q q = q := min_eq_right h
      linarith
  have hR : R = max (R - t) 0 + min R t := by
    rcases le_total R t with h | h
    · have e1 : max (R - t) 0 = 0 := max_eq_right (by linarith)
      have e2 : min R t = R := min_eq_left h
      linarith
    · have e1 : max (R - t) 0 = R - t := max_eq_left (by linarith)
      have e2 : min R t = t := min_eq_right h
      linarith
  generalize max (Q - q) 0 = H at hQ ⊢
  generalize max (R - t) 0 = I at hR ⊢
  generalize min Q q = m1 at hQ ⊢
  generalize min R t = m2 at hR ⊢
  rw [hQ, hR]
  ring

/-- **Crossing.** For cutoffs `q, t ≥ 0`, `E[X Q R] ≤ E[X Z (Q - q)₊] + E[X Y (R - t)₊] + q t`. -/
theorem bernExp_mul_crossFit_mul_crossFit_le (hp : FullSupport p) {X Y Z : (ι → Bool) → ℝ}
    (hX : Monotone X) (hY : Monotone Y) (hZ : Monotone Z) (hX0 : ∀ x, 0 ≤ X x)
    (hY0 : ∀ x, 0 ≤ Y x) (hZ0 : ∀ x, 0 ≤ Z x) (hEX : bernExp p X = 1) (hEY : bernExp p Y = 1)
    (hEZ : bernExp p Z = 1) {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) :
    bernExp p (fun x => X x * crossFit p Y Z x * crossFit p Z Y x) ≤
      bernExp p (fun x => X x * Z x * max (crossFit p Y Z x - q) 0) +
        bernExp p (fun x => X x * Y x * max (crossFit p Z Y x - t) 0) + q * t := by
  set Q := crossFit p Y Z with hQ_def
  set R := crossFit p Z Y with hR_def
  have hQ := crossFit_mem_Icc hp hY hZ hY0 hZ0 hEZ
  have hR := crossFit_mem_Icc hp hZ hY hZ0 hY0 hEY
  -- the pointwise identity, tilted by `X`
  have e : bernExp p (fun x => X x * Q x * R x) =
      bernExp p (fun x => X x * max (Q x - q) 0 * R x) +
        bernExp p (fun x => X x * max (R x - t) 0 * Q x) +
        bernExp p (fun x => X x * (min (Q x) q * min (R x) t)) -
        bernExp p (fun x => X x * max (Q x - q) 0 * max (R x - t) 0) := by
    have hfun : (fun x => X x * Q x * R x) = fun x =>
        (X x * max (Q x - q) 0 * R x + X x * max (R x - t) 0 * Q x +
          X x * (min (Q x) q * min (R x) t)) - X x * max (Q x - q) 0 * max (R x - t) 0 :=
      funext fun x => by
        rw [show X x * Q x * R x = X x * (Q x * R x) by ring,
          mul_eq_max_sub_mul_add (Q x) (R x) q t]
        ring
    rw [hfun]
    simp only [bernExp_sub, bernExp_add]
  -- test `R` against the increasing `X H`
  have hH : bernExp p (fun x => X x * max (Q x - q) 0 * R x) ≤
      bernExp p (fun x => X x * Z x * max (Q x - q) 0) := by
    have hQm : Monotone Q := monotone_crossFit hp Y Z
    have hHm : Monotone (fun x => max (Q x - q) 0) := fun s₁ s₂ hs =>
      max_le_max (sub_le_sub_right (hQm hs) q) le_rfl
    have hT : Monotone (fun x => X x * max (Q x - q) 0) :=
      hX.mul hHm hX0 fun x => le_max_right _ _
    have h := bernExp_mul_crossFit_le hp hZ hY hZ0 hY0 hT
    have e' : bernExp p (fun x => X x * max (Q x - q) 0 * Z x) =
        bernExp p (fun x => X x * Z x * max (Q x - q) 0) :=
      bernExp_congr p fun x => by ring
    exact le_trans h (le_of_eq e')
  -- test `Q` against the increasing `X I`
  have hI : bernExp p (fun x => X x * max (R x - t) 0 * Q x) ≤
      bernExp p (fun x => X x * Y x * max (R x - t) 0) := by
    have hRm : Monotone R := monotone_crossFit hp Z Y
    have hIm : Monotone (fun x => max (R x - t) 0) := fun s₁ s₂ hs =>
      max_le_max (sub_le_sub_right (hRm hs) t) le_rfl
    have hT : Monotone (fun x => X x * max (R x - t) 0) :=
      hX.mul hIm hX0 fun x => le_max_right _ _
    have h := bernExp_mul_crossFit_le hp hY hZ hY0 hZ0 hT
    have e' : bernExp p (fun x => X x * max (R x - t) 0 * Y x) =
        bernExp p (fun x => X x * Y x * max (R x - t) 0) :=
      bernExp_congr p fun x => by ring
    exact le_trans h (le_of_eq e')
  have hm : bernExp p (fun x => X x * (min (Q x) q * min (R x) t)) ≤ q * t := by
    have hpt : ∀ x, X x * (min (Q x) q * min (R x) t) ≤ X x * (q * t) := fun x =>
      mul_le_mul_of_nonneg_left
        (mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min (hR x).1 ht) hq) (hX0 x)
    have e' : bernExp p (fun x => X x * (q * t)) = q * t := by
      have h1 : bernExp p (fun x => X x * (q * t)) = bernExp p (fun x => q * t * X x) :=
        bernExp_congr p fun x => by ring
      rw [h1, bernExp_const_mul, hEX, mul_one]
    exact le_trans (bernExp_mono hp.isBias hpt) (le_of_eq e')
  have hHI : 0 ≤ bernExp p (fun x => X x * max (Q x - q) 0 * max (R x - t) 0) := by
    exact bernExp_nonneg hp.isBias fun x =>
      mul_nonneg (mul_nonneg (hX0 x) (le_max_right _ _)) (le_max_right _ _)
  linarith

/-- **The bound for one tilt.** For `X, Y, Z` increasing, nonnegative, of mean one, with `Y`
and `Z` multiples of indicators of upper sets, and `a = E[Y Z]`, `b = E[X Z]`, `c = E[X Y]`,
`d = E[X Y Z]`:
`a (a + b + c - 2d) ≤ 2d - b - c + d² / (b c) + E[X Z Q] + E[X Y R] - E[Y Z Q'] - E[Z Y R']`,
where `Q, R, Q', R'` are the fits of `Y` against `Z`, `Z` against `Y`, `X` against `Z` and `X`
against `Y`. -/
theorem crossedTail_tilt_le (hp : FullSupport p) {X Y Z : (ι → Bool) → ℝ}
    (hX : Monotone X) (hY : Monotone Y) (hZ : Monotone Z) (hX0 : ∀ x, 0 ≤ X x)
    (hY0 : ∀ x, 0 ≤ Y x) (hZ0 : ∀ x, 0 ≤ Z x) (hEX : bernExp p X = 1) (hEY : bernExp p Y = 1)
    (hEZ : bernExp p Z = 1)
    (hYi : ∃ (S : Set (ι → Bool)) (r : ℝ), IsUpperSet S ∧ Y = S.indicator fun _ => r)
    (hZi : ∃ (S : Set (ι → Bool)) (r : ℝ), IsUpperSet S ∧ Z = S.indicator fun _ => r)
    {a b c d : ℝ} (ha : bernExp p (fun x => Y x * Z x) = a)
    (hb : bernExp p (fun x => X x * Z x) = b) (hc : bernExp p (fun x => X x * Y x) = c)
    (hd : bernExp p (fun x => X x * Y x * Z x) = d) :
    a * (a + b + c - 2 * d) ≤ 2 * d - b - c + d ^ 2 / (b * c) +
      (bernExp p (fun x => X x * Z x * crossFit p Y Z x) +
        bernExp p (fun x => X x * Y x * crossFit p Z Y x) -
        bernExp p (fun x => Y x * Z x * crossFit p X Z x) -
        bernExp p (fun x => Z x * Y x * crossFit p X Y x)) := by
  -- Harris: `1 ≤ b, c`
  have hb1 : 1 ≤ b := by
    have h := bernExp_mul_bernExp_le_bernExp_mul hp.isBias hX hZ
    rw [hEX, hEZ, one_mul] at h
    exact h.trans_eq hb
  have hc1 : 1 ≤ c := by
    have h := bernExp_mul_bernExp_le_bernExp_mul hp.isBias hX hY
    rw [hEX, hEY, one_mul] at h
    exact h.trans_eq hc
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  -- the cutoffs and their range
  set q := bernExp p (fun x => Y x * Z x * crossFit p X Z x) / b with hq_def
  set t := bernExp p (fun x => Z x * Y x * crossFit p X Y x) / c with ht_def
  have hq : 0 ≤ q ∧ q ≤ d / b := by
    have hYZ : Monotone (fun x => Y x * Z x) := hY.mul hZ hY0 hZ0
    have hlo : 0 ≤ bernExp p (fun x => Y x * Z x * crossFit p X Z x) :=
      bernExp_nonneg hp.isBias fun x =>
        mul_nonneg (mul_nonneg (hY0 x) (hZ0 x)) (crossFit_mem_Icc hp hX hZ hX0 hZ0 hEZ x).1
    have hup0 := bernExp_mul_crossFit_le hp hX hZ hX0 hZ0 hYZ
    have hup : bernExp p (fun x => Y x * Z x * crossFit p X Z x) ≤ d := by
      have e : bernExp p (fun x => Y x * Z x * X x) = d := by
        rw [← hd]
        exact bernExp_congr p fun x => by ring
      linarith
    exact ⟨div_nonneg hlo hb0.le, by rw [hq_def]; gcongr⟩
  have ht : 0 ≤ t ∧ t ≤ d / c := by
    have hZY : Monotone (fun x => Z x * Y x) := hZ.mul hY hZ0 hY0
    have hlo : 0 ≤ bernExp p (fun x => Z x * Y x * crossFit p X Y x) :=
      bernExp_nonneg hp.isBias fun x =>
        mul_nonneg (mul_nonneg (hZ0 x) (hY0 x)) (crossFit_mem_Icc hp hX hY hX0 hY0 hEY x).1
    have hup0 := bernExp_mul_crossFit_le hp hX hY hX0 hY0 hZY
    have hup : bernExp p (fun x => Z x * Y x * crossFit p X Y x) ≤ d := by
      have e : bernExp p (fun x => Z x * Y x * X x) = d := by
        rw [← hd]
        exact bernExp_congr p fun x => by ring
      linarith
    exact ⟨div_nonneg hlo hc0.le, by rw [ht_def]; gcongr⟩
  have hqt : q * t ≤ d ^ 2 / (b * c) := by
    have hd0 : 0 ≤ d / b := hq.1.trans hq.2
    have hm := mul_le_mul hq.2 ht.2 ht.1 hd0
    have e : d / b * (d / c) = d ^ 2 / (b * c) := by
      field_simp
    linarith
  -- bound (1), crossing, and the two tails (3)
  have h1 := mul_le_bernExp_mul_crossFit_mul_crossFit hp hX hY hZ hX0 hY0 hZ0 hEX hEY hEZ
    ha hb hc hd
  have h2 := bernExp_mul_crossFit_mul_crossFit_le hp hX hY hZ hX0 hY0 hZ0 hEX hEY hEZ
    hq.1 ht.1
  have h3 := bernExp_mul_max_crossFit_sub_le hp hX hY hZ hX0 hY0 hZ0 hEY hEZ hYi hb hb0 hd
  have hd' : bernExp p (fun x => X x * Z x * Y x) = d := by
    rw [← hd]
    exact bernExp_congr p fun x => by ring
  have h4 := bernExp_mul_max_crossFit_sub_le hp hX hZ hY hX0 hZ0 hY0 hEZ hEY hZi hc hc0 hd'
  linarith

/-! ### The cyclic sum -/

/-- The algebra of the cyclic sum: the three tilt bounds, whose remainders cancel, give
`3 - d² A / (a b c) ≤ (A + 3)(2d + 1 - A)` with `A = a + b + c`. -/
theorem crossedTail_of_tilt_le {a b c d u v w : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : a * (a + b + c - 2 * d) ≤ 2 * d - b - c + d ^ 2 / (b * c) + u)
    (h₂ : b * (b + c + a - 2 * d) ≤ 2 * d - c - a + d ^ 2 / (c * a) + v)
    (h₃ : c * (c + a + b - 2 * d) ≤ 2 * d - a - b + d ^ 2 / (a * b) + w)
    (huvw : u + v + w = 0) :
    3 - d ^ 2 * (a + b + c) / (a * b * c) ≤ (a + b + c + 3) * (2 * d + 1 - (a + b + c)) := by
  have key : d ^ 2 / (b * c) + d ^ 2 / (c * a) + d ^ 2 / (a * b) =
      d ^ 2 * (a + b + c) / (a * b * c) := by
    field_simp
  linarith

/-- **The crossed-tail symmetric bound** for positive multiples of indicators of up-sets on a
full-support Bernoulli product. -/
theorem crossedTail_le_of_isUpperSet_indicator (hp : FullSupport p) {X Y Z : (ι → Bool) → ℝ}
    (hXi : ∃ (S : Set (ι → Bool)) (r : ℝ), IsUpperSet S ∧ X = S.indicator fun _ => r)
    (hYi : ∃ (S : Set (ι → Bool)) (r : ℝ), IsUpperSet S ∧ Y = S.indicator fun _ => r)
    (hZi : ∃ (S : Set (ι → Bool)) (r : ℝ), IsUpperSet S ∧ Z = S.indicator fun _ => r)
    (hEX : bernExp p X = 1) (hEY : bernExp p Y = 1) (hEZ : bernExp p Z = 1) :
    3 - bernExp p (X * Y * Z) ^ 2 *
          (bernExp p (Y * Z) + bernExp p (X * Z) + bernExp p (X * Y)) /
        (bernExp p (Y * Z) * bernExp p (X * Z) * bernExp p (X * Y)) ≤
      (bernExp p (Y * Z) + bernExp p (X * Z) + bernExp p (X * Y) + 3) *
        (2 * bernExp p (X * Y * Z) + 1 -
          (bernExp p (Y * Z) + bernExp p (X * Z) + bernExp p (X * Y))) := by
  obtain ⟨hX, hX0⟩ := monotone_and_nonneg_of_isUpperSet_indicator hp.isBias hXi (hEX ▸ one_pos)
  obtain ⟨hY, hY0⟩ := monotone_and_nonneg_of_isUpperSet_indicator hp.isBias hYi (hEY ▸ one_pos)
  obtain ⟨hZ, hZ0⟩ := monotone_and_nonneg_of_isUpperSet_indicator hp.isBias hZi (hEZ ▸ one_pos)
  -- the moments, by Harris all at least one
  have one_le : ∀ {F G : (ι → Bool) → ℝ}, Monotone F → Monotone G → bernExp p F = 1 →
      bernExp p G = 1 → 1 ≤ bernExp p (fun x => F x * G x) := by
    intro F G hF hG hEF hEG
    have h := bernExp_mul_bernExp_le_bernExp_mul hp.isBias hF hG
    rw [hEF, hEG, one_mul] at h
    exact h
  set a := bernExp p (fun x => Y x * Z x) with ha
  set b := bernExp p (fun x => X x * Z x) with hb
  set c := bernExp p (fun x => X x * Y x) with hc
  set d := bernExp p (fun x => X x * Y x * Z x) with hd
  have ha0 : 0 < a := by linarith [one_le hY hZ hEY hEZ]
  have hb0 : 0 < b := by linarith [one_le hX hZ hEX hEZ]
  have hc0 : 0 < c := by linarith [one_le hX hY hEX hEY]
  have e : ∀ {F G : (ι → Bool) → ℝ}, bernExp p (fun x => G x * F x) =
      bernExp p (fun x => F x * G x) := fun {F G} => bernExp_congr p fun x => mul_comm _ _
  have h₁ := crossedTail_tilt_le hp hX hY hZ hX0 hY0 hZ0 hEX hEY hEZ hYi hZi ha.symm hb.symm hc.symm
    hd.symm
  have h₂ := crossedTail_tilt_le hp hY hZ hX hY0 hZ0 hX0 hEY hEZ hEX hZi hXi
    (a := b) (b := c) (c := a) (d := d) (e.trans hb.symm) (e.trans hc.symm) ha.symm
    (by rw [hd]; exact bernExp_congr p fun x => by ring)
  have h₃ := crossedTail_tilt_le hp hZ hX hY hZ0 hX0 hY0 hEZ hEX hEY hXi hYi
    (a := c) (b := a) (c := b) (d := d) hc.symm (e.trans ha.symm) (e.trans hb.symm)
    (by rw [hd]; exact bernExp_congr p fun x => by ring)
  exact crossedTail_of_tilt_le ha0 hb0 hc0 h₁ h₂ h₃ (by ring)

end PosetLaws.Sahi
