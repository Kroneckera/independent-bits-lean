/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Probability.IsotonicBounds

/-!
# The crossed tail: fits on one source

Outline: GUIDE.md §12.

Setting: `X, Y, Z` nonnegative increasing functions of mean one on a full-support Bernoulli cube,
`a = E[Y Z]`, `b = E[X Z]`, `c = E[X Y]`, `d = E[X Y Z]`, and `P = isoProj p` the
least-squares projection onto the increasing functions.

The *fit of `Y` against `Z`* is `crossFit p Y Z = P(Y - Y Z + E[Y Z])`. Statements in words:
* the fit has values in `[0, E[Y Z]]` (`crossFit_mem_Icc`): below by comparison with the
  decreasing data `E[Y Z] - Y Z` of mean `0` (`bernExp_le_isoProj_of_antitone`); above since
  every up-set `U` has `E[(Y - Y Z) 1_U] ≤ 0`, by Harris' inequality for `Y 1_U` and `Z`;
* against an increasing test `T`, `E[T Q] ≤ E[T Y]` (`bernExp_mul_crossFit_le`), and
  `E[X Q] ≥ c - d + a` (`le_bernExp_mul_crossFit`): the covariance contraction with `f = Y`,
  `g = Y Z - a`;
* **bound (1)**: with `R` the fit of `Z` against `Y`, `a (a + b + c - 2d) ≤ E[X Q R]`
  (`mul_le_bernExp_mul_crossFit_mul_crossFit`), from `(a - Q)(a - R) ≥ 0`;
* **estimate (2)**: if `Y` is a multiple of the indicator of an up-set, then with the cutoff
  `q = E[Y Z Q'] / b`, `Q'` the fit of `X` against `Z`, `b E[(q - Q)₊] ≤ d - b`
  (`mul_bernExp_max_sub_crossFit_le`). The proof cuts `Y` to the down-set `L = {Q ≤ q}` and
  projects, `J = P(Y 1_L)`; then `0 ≤ J ≤ P(L) Y`, and `E[J X Z]` is priced from above by the
  contraction and from below through the fit `Q'`, against the calibration of `Q` on `L`;
* **estimate (3)**: the high tail `(Q - q)₊` has
  `E[X Z (Q - q)₊] ≤ E[X Z Q] - E[Y Z Q'] + d - b` (`bernExp_mul_max_crossFit_sub_le`), from (2)
  and Harris' inequality for `X Z` and `(q - Q)₊`.
-/

@[expose] public section

namespace PosetLaws.Sahi

open BernoulliCube PosetLaws.Tools

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

/-- The extraction fit of `Y` against `Z`: the isotonic projection of `Y - Y Z + E[Y Z]`. -/
noncomputable def crossFit (p : ι → ℝ) (Y Z : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  isoProj p (fun x => Y x - Y x * Z x + bernExp p (fun x => Y x * Z x))

/-- Unfolding the fit. -/
theorem crossFit_def (p : ι → ℝ) (Y Z : (ι → Bool) → ℝ) :
    crossFit p Y Z = isoProj p (fun x => Y x - Y x * Z x + bernExp p (fun x => Y x * Z x)) :=
  rfl

/-- The fit is the projection of `Y` minus the centred product `Y Z - E[Y Z]`. -/
theorem crossFit_eq_isoProj_sub (p : ι → ℝ) (Y Z : (ι → Bool) → ℝ) :
    crossFit p Y Z =
      isoProj p (fun x => Y x - (Y x * Z x - bernExp p (fun x => Y x * Z x))) := by
  rw [crossFit_def]
  congr 1
  funext x
  ring

/-- The fit is increasing. -/
theorem monotone_crossFit (hp : FullSupport p) (Y Z : (ι → Bool) → ℝ) :
    Monotone (crossFit p Y Z) :=
  monotone_isoProj hp _

/-- The fit lies in `[0, E[Y Z]]`. -/
theorem crossFit_mem_Icc (hp : FullSupport p) {Y Z : (ι → Bool) → ℝ} (hY : Monotone Y)
    (hZ : Monotone Z) (hY0 : ∀ x, 0 ≤ Y x) (hZ0 : ∀ x, 0 ≤ Z x) (hEZ : bernExp p Z = 1)
    (x : ι → Bool) :
    0 ≤ crossFit p Y Z x ∧ crossFit p Y Z x ≤ bernExp p (fun x => Y x * Z x) := by
  have hYZ : Monotone (fun x => Y x * Z x) := hY.mul hZ hY0 hZ0
  rw [crossFit_def]
  constructor
  · have hanti : Antitone (fun y => bernExp p (fun x => Y x * Z x) - Y y * Z y) :=
      fun s t hst => sub_le_sub_left (hYZ hst) _
    have h := bernExp_le_isoProj_of_antitone hp hanti
      (y := fun y => Y y - Y y * Z y + bernExp p (fun x => Y x * Z x))
      (fun y => by linarith [hY0 y]) x
    simpa only [bernExp_sub, bernExp_const, sub_self] using h
  · have key : ∀ U : Set (ι → Bool), IsUpperSet U →
        bernExp p (fun x => (Y x - Y x * Z x + bernExp p (fun x => Y x * Z x) -
          bernExp p (fun x => Y x * Z x)) * U.indicator 1 x) ≤ 0 := by
      intro U hU
      have hI : Monotone (U.indicator (1 : (ι → Bool) → ℝ)) :=
        hU.monotone_indicator_one
      have hfU : Monotone (fun x => Y x * U.indicator (1 : (ι → Bool) → ℝ) x) :=
        hY.mul hI hY0 (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
      have e : bernExp p (fun x => (Y x - Y x * Z x + bernExp p (fun x => Y x * Z x) -
          bernExp p (fun x => Y x * Z x)) * U.indicator 1 x) =
          bernExp p (fun x => Y x * U.indicator 1 x) -
            bernExp p (fun x => Y x * Z x * U.indicator 1 x) := by
        rw [← bernExp_sub]
        exact bernExp_congr p fun x => by ring
      have hh := bernCov_nonneg hp.isBias hfU hZ
      rw [bernCov, hEZ, mul_one] at hh
      have e2 : bernExp p (fun x => Y x * U.indicator 1 x * Z x) =
          bernExp p (fun x => Y x * Z x * U.indicator 1 x) :=
        bernExp_congr p fun x => by ring
      rw [e]
      linarith
    exact isoProj_le_of_forall_isUpperSet hp
      (y := fun y => Y y - Y y * Z y + bernExp p (fun x => Y x * Z x))
      (M := bernExp p (fun x => Y x * Z x)) key x

/-- Against an increasing test the fit is below its source: `E[T Q] ≤ E[T Y]`. -/
theorem bernExp_mul_crossFit_le (hp : FullSupport p) {Y Z T : (ι → Bool) → ℝ}
    (hY : Monotone Y) (hZ : Monotone Z) (hY0 : ∀ x, 0 ≤ Y x) (hZ0 : ∀ x, 0 ≤ Z x)
    (hT : Monotone T) :
    bernExp p (fun x => T x * crossFit p Y Z x) ≤ bernExp p (fun x => T x * Y x) := by
  have hg : Monotone (fun x => Y x * Z x - bernExp p (fun x => Y x * Z x)) :=
    fun s t hst => sub_le_sub_right (hY.mul hZ hY0 hZ0 hst) _
  have hE : bernExp p (fun x => Y x * Z x - bernExp p (fun x => Y x * Z x)) = 0 := by
    simp only [bernExp_sub, bernExp_const, sub_self]
  have hc := (contraction hp hY hg hT).2.1
  rw [hE, zero_mul, sub_zero] at hc
  have e : bernExp p (fun x => (Y x - isoProj p (fun x => Y x - (Y x * Z x -
      bernExp p (fun x => Y x * Z x))) x) * T x) =
      bernExp p (fun x => T x * Y x) -
        bernExp p (fun x => T x * isoProj p (fun x => Y x - (Y x * Z x -
          bernExp p (fun x => Y x * Z x))) x) := by
    rw [← bernExp_sub]
    exact bernExp_congr p fun x => by ring
  rw [crossFit_eq_isoProj_sub]
  linarith

/-- The tilted moment of the fit: `E[X Y] - E[X Y Z] + E[Y Z] ≤ E[X Q]` for increasing `X` of
mean one. -/
theorem le_bernExp_mul_crossFit (hp : FullSupport p) {X Y Z : (ι → Bool) → ℝ}
    (hX : Monotone X) (hY : Monotone Y) (hZ : Monotone Z) (hY0 : ∀ x, 0 ≤ Y x)
    (hZ0 : ∀ x, 0 ≤ Z x) (hEX : bernExp p X = 1) :
    bernExp p (fun x => X x * Y x) - bernExp p (fun x => X x * Y x * Z x) +
        bernExp p (fun x => Y x * Z x) ≤ bernExp p (fun x => X x * crossFit p Y Z x) := by
  have hg : Monotone (fun x => Y x * Z x - bernExp p (fun x => Y x * Z x)) :=
    fun s t hst => sub_le_sub_right (hY.mul hZ hY0 hZ0 hst) _
  have hE : bernExp p (fun x => Y x * Z x - bernExp p (fun x => Y x * Z x)) = 0 := by
    simp only [bernExp_sub, bernExp_const, sub_self]
  have h1 : bernExp p (fun x => (Y x * Z x - bernExp p (fun x => Y x * Z x)) * X x) =
      bernExp p (fun x => X x * Y x * Z x) - bernExp p (fun x => Y x * Z x) * bernExp p X := by
    rw [← bernExp_const_mul, ← bernExp_sub]
    exact bernExp_congr p fun x => by ring
  rw [hEX, mul_one] at h1
  have hcov : bernCov p (fun x => Y x * Z x - bernExp p (fun x => Y x * Z x)) X =
      bernExp p (fun x => X x * Y x * Z x) - bernExp p (fun x => Y x * Z x) := by
    rw [bernCov, hE, zero_mul, sub_zero]
    exact h1
  have hc := (contraction hp hY hg hX).2.2
  rw [hE, zero_mul, sub_zero, hcov] at hc
  have e : bernExp p (fun x => (Y x - isoProj p (fun x => Y x - (Y x * Z x -
      bernExp p (fun x => Y x * Z x))) x) * X x) =
      bernExp p (fun x => X x * Y x) -
        bernExp p (fun x => X x * isoProj p (fun x => Y x - (Y x * Z x -
          bernExp p (fun x => Y x * Z x))) x) := by
    rw [← bernExp_sub]
    exact bernExp_congr p fun x => by ring
  rw [crossFit_eq_isoProj_sub]
  linarith

/-- **Bound (1).** With `a = E[Y Z]`, `b = E[X Z]`, `c = E[X Y]`, `d = E[X Y Z]`,
`a (a + b + c - 2d) ≤ E[X Q R]` for the fits `Q` of `Y` against `Z` and `R` of `Z` against
`Y`. -/
theorem mul_le_bernExp_mul_crossFit_mul_crossFit (hp : FullSupport p)
    {X Y Z : (ι → Bool) → ℝ} (hX : Monotone X) (hY : Monotone Y) (hZ : Monotone Z)
    (hX0 : ∀ x, 0 ≤ X x) (hY0 : ∀ x, 0 ≤ Y x) (hZ0 : ∀ x, 0 ≤ Z x) (hEX : bernExp p X = 1)
    (hEY : bernExp p Y = 1) (hEZ : bernExp p Z = 1) {a b c d : ℝ}
    (ha : bernExp p (fun x => Y x * Z x) = a) (hb : bernExp p (fun x => X x * Z x) = b)
    (hc : bernExp p (fun x => X x * Y x) = c) (hd : bernExp p (fun x => X x * Y x * Z x) = d) :
    a * (a + b + c - 2 * d) ≤
      bernExp p (fun x => X x * crossFit p Y Z x * crossFit p Z Y x) := by
  have eZY : bernExp p (fun x => Z x * Y x) = a := by
    rw [← ha]
    exact bernExp_congr p fun x => by ring
  have hQ := crossFit_mem_Icc hp hY hZ hY0 hZ0 hEZ
  have hR := crossFit_mem_Icc hp hZ hY hZ0 hY0 hEY
  rw [ha] at hQ
  rw [eZY] at hR
  have hQX := le_bernExp_mul_crossFit hp hX hY hZ hY0 hZ0 hEX
  have hRX := le_bernExp_mul_crossFit hp hX hZ hY hZ0 hY0 hEX
  have hXZY : bernExp p (fun x => X x * Z x * Y x) = d := by
    rw [← hd]
    exact bernExp_congr p fun x => by ring
  rw [hc, hd, ha] at hQX
  rw [hb, hXZY, eZY] at hRX
  -- `(a - Q)(a - R) ≥ 0`, tilted by `X ≥ 0`
  have hpt : a * bernExp p (fun x => X x * crossFit p Y Z x) +
      a * bernExp p (fun x => X x * crossFit p Z Y x) - a ^ 2 ≤
        bernExp p (fun x => X x * crossFit p Y Z x * crossFit p Z Y x) := by
    have hpt0 : ∀ x, 0 ≤ X x * (a - crossFit p Y Z x) * (a - crossFit p Z Y x) := by
      intro x
      exact mul_nonneg (mul_nonneg (hX0 x) (by linarith [(hQ x).2]))
        (by linarith [(hR x).2])
    have hI := bernExp_nonneg hp.isBias hpt0
    have e : bernExp p (fun x => X x * (a - crossFit p Y Z x) * (a - crossFit p Z Y x)) =
        a ^ 2 * bernExp p X - a * bernExp p (fun x => X x * crossFit p Y Z x) -
          a * bernExp p (fun x => X x * crossFit p Z Y x) +
          bernExp p (fun x => X x * crossFit p Y Z x * crossFit p Z Y x) := by
      have hf : (fun x => X x * (a - crossFit p Y Z x) * (a - crossFit p Z Y x)) =
          fun x => (a ^ 2 * X x - a * (X x * crossFit p Y Z x) -
            a * (X x * crossFit p Z Y x)) + X x * crossFit p Y Z x * crossFit p Z Y x :=
        funext fun x => by ring
      rw [hf]
      simp only [bernExp_add, bernExp_sub, bernExp_const_mul]
    rw [hEX, mul_one] at e
    linarith
  have ha0 : 0 ≤ a := by
    rw [← ha]
    exact bernExp_nonneg hp.isBias fun x => mul_nonneg (hY0 x) (hZ0 x)
  nlinarith

/-- **Estimate (2).** With `b = E[X Z]`, `d = E[X Y Z]` and the cutoff
`q = E[Y Z Q'] / b`, `Q'` the fit of `X` against `Z`, the fit `Q` of `Y` against `Z` has
`b E[(q - Q)₊] ≤ d - b`, when `Y` is a multiple of the indicator of an upper set. -/
theorem mul_bernExp_max_sub_crossFit_le (hp : FullSupport p) {X Y Z : (ι → Bool) → ℝ}
    (hX : Monotone X) (hY : Monotone Y) (hZ : Monotone Z) (hX0 : ∀ x, 0 ≤ X x)
    (hY0 : ∀ x, 0 ≤ Y x) (hZ0 : ∀ x, 0 ≤ Z x) (hEY : bernExp p Y = 1) (hEZ : bernExp p Z = 1)
    (hYi : ∃ (S : Set (ι → Bool)) (r : ℝ), IsUpperSet S ∧ Y = S.indicator fun _ => r)
    {b d : ℝ} (hb : bernExp p (fun x => X x * Z x) = b) (hb0 : 0 < b)
    (hd : bernExp p (fun x => X x * Y x * Z x) = d) :
    b * bernExp p (fun x =>
        max (bernExp p (fun x => Y x * Z x * crossFit p X Z x) / b - crossFit p Y Z x) 0) ≤
      d - b := by
  set Q := crossFit p Y Z with hQ_def
  set Q' := crossFit p X Z with hQ'_def
  set q := bernExp p (fun x => Y x * Z x * Q' x) / b with hq_def
  set a := bernExp p (fun x => Y x * Z x) with ha_def
  set L : Set (ι → Bool) := {x | Q x ≤ q} with hL_def
  have hL : IsLowerSet L := fun x y hyx hx => le_trans (monotone_crossFit hp Y Z hyx) hx
  set l := bernProb p L with hl_def
  set J := isoProj p (fun z => Y z * L.indicator 1 z) with hJ_def
  have hJm : Monotone J := monotone_isoProj hp _
  -- the cut fit lies between `0` and `l Y`
  have hJ : ∀ x, 0 ≤ J x ∧ J x ≤ l * Y x := by
    intro x
    have hind0 : ∀ z, 0 ≤ Y z * L.indicator 1 z := fun z =>
      mul_nonneg (hY0 z) (Set.indicator_nonneg (fun _ _ => zero_le_one) z)
    refine ⟨le_isoProj_of_le hp hind0 x, ?_⟩
    obtain ⟨S, r, hS, hYS⟩ := hYi
    by_cases hx : x ∈ S
    · have hYx : Y x = r := by
        rw [hYS]
        exact Set.indicator_of_mem hx _
      have hr0 : 0 ≤ r := by
        have := hY0 x
        rw [hYx] at this
        exact this
      have hyr : ∀ z, Y z ≤ r := fun z => by
        rw [hYS]
        by_cases hz : z ∈ S
        · rw [Set.indicator_of_mem hz]
        · rw [Set.indicator_of_notMem hz]
          exact hr0
      have h1 := isoProj_mul_indicator_le_mul hp hr0 hyr hL x
      rw [← hl_def] at h1
      rw [hYx, mul_comm]
      exact h1
    · have hYx : Y x = 0 := by
        rw [hYS]
        exact Set.indicator_of_notMem hx _
      have h2 := isoProj_mul_indicator_le hp hY hY0 L x
      rw [hYx] at h2 ⊢
      linarith
  -- variation against `Z`: `E[Y 1_L Z] ≤ E[J Z]`
  have h2b : bernExp p (fun x => Y x * L.indicator 1 x * Z x) ≤
      bernExp p (fun x => J x * Z x) := by
    have h : bernExp p (fun x => (Y x * L.indicator 1 x - J x) * Z x) ≤ 0 :=
      bernExp_sub_isoProj_mul_le hp (fun z => Y z * L.indicator 1 z) hZ
    have e : bernExp p (fun x => (Y x * L.indicator 1 x - J x) * Z x) =
        bernExp p (fun x => Y x * L.indicator 1 x * Z x) - bernExp p (fun x => J x * Z x) := by
      rw [← bernExp_sub]
      exact bernExp_congr p fun x => by ring
    linarith
  -- contraction with `f = Y`, `g = Y 1_{Lᶜ}` against `X Z`
  have h2c : bernExp p (fun x => J x * Z x * X x) ≤
      d - (1 - bernExp p (fun x => Y x * L.indicator 1 x)) * b := by
    have hVm : Monotone (fun x => X x * Z x) := fun s t hst =>
      mul_le_mul (hX hst) (hZ hst) (hZ0 s) (hX0 t)
    have h := bernExp_isoProj_mul_indicator_mul_le hp hY hY0 hL hVm
    have e1 : bernExp p (fun x => J x * Z x * X x) = bernExp p (fun x => J x * (X x * Z x)) :=
      bernExp_congr p fun x => by ring
    have e2 : bernExp p (fun x => Y x * (X x * Z x)) = d := by
      rw [← hd]
      exact bernExp_congr p fun x => by ring
    have h' : bernExp p (fun x => J x * (X x * Z x)) ≤
        bernExp p (fun x => Y x * (X x * Z x)) -
          (bernExp p Y - bernExp p (fun x => Y x * L.indicator 1 x)) *
            bernExp p (fun x => X x * Z x) := h
    rw [hb, hEY, e2] at h'
    rw [e1]
    linarith
  -- the fit `Q'` of `X` is below `X` against the increasing test `J Z`
  have h2d : bernExp p (fun x => J x * Z x * Q' x) ≤ bernExp p (fun x => J x * Z x * X x) := by
    have hTm : Monotone (fun x => J x * Z x) := fun s t hst =>
      mul_le_mul (hJm hst) (hZ hst) (hZ0 s) (hJ t).1
    exact bernExp_mul_crossFit_le hp hX hZ hX0 hZ0 hTm
  -- the loss on `l Y - J`, using `0 ≤ Q' ≤ b`
  have h2e : l * bernExp p (fun x => Y x * Z x * Q' x) -
      b * (l * a - bernExp p (fun x => J x * Z x)) ≤
        bernExp p (fun x => J x * Z x * Q' x) := by
    have hQ'bnd : ∀ x, 0 ≤ Q' x ∧ Q' x ≤ b := fun x => by
      have h := crossFit_mem_Icc hp hX hZ hX0 hZ0 hEZ x
      rw [hb] at h
      exact h
    have hnn : 0 ≤ bernExp p (fun x => (l * Y x - J x) * Z x * (b - Q' x)) :=
      bernExp_nonneg hp.isBias fun x =>
        mul_nonneg (mul_nonneg (sub_nonneg.2 (hJ x).2) (hZ0 x)) (sub_nonneg.2 (hQ'bnd x).2)
    have e0 : ∀ x, (l * Y x - J x) * Z x * (b - Q' x) =
        (b * l) * (Y x * Z x) - b * (J x * Z x) - l * (Y x * Z x * Q' x) + J x * Z x * Q' x :=
      fun x => by ring
    rw [bernExp_congr p e0, bernExp_add, bernExp_sub, bernExp_sub, bernExp_const_mul,
      bernExp_const_mul, bernExp_const_mul, ← ha_def] at hnn
    linarith
  -- calibration of `Q` on the level set `L`
  have h2f : bernExp p (fun x => Q x * L.indicator 1 x) =
      bernExp p (fun x => Y x * L.indicator 1 x) -
        bernExp p (fun x => Y x * L.indicator 1 x * Z x) + a * l := by
    have hind : ∀ x, L.indicator (1 : (ι → Bool) → ℝ) x =
        if Q x ≤ q then 1 else 0 := fun x => by
      simp only [hL_def, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    have hA : bernExp p (fun x => Q x * L.indicator 1 x) =
        bernExp p (fun x => (Y x - Y x * Z x + a) * L.indicator 1 x) := by
      have h := bernExp_isoProj_mul_comp hp (fun x => Y x - Y x * Z x + a)
        (fun s => if s ≤ q then (1 : ℝ) else 0)
      refine Eq.trans (bernExp_congr p fun x => ?_) (h.trans (bernExp_congr p fun x => ?_))
      · rw [hind x]
        rfl
      · rw [hind x]
        rfl
    have hB : bernExp p (fun x => (Y x - Y x * Z x + a) * L.indicator 1 x) =
        bernExp p (fun x => Y x * L.indicator 1 x) -
          bernExp p (fun x => Y x * L.indicator 1 x * Z x) + a * l := by
      have e : ∀ x, (Y x - Y x * Z x + a) * L.indicator (1 : (ι → Bool) → ℝ) x =
          (Y x * L.indicator 1 x - Y x * L.indicator 1 x * Z x) + a * L.indicator 1 x :=
        fun x => by ring
      rw [bernExp_congr p e, bernExp_add, bernExp_sub, bernExp_const_mul, hl_def, bernProb_def]
    rw [hA, hB]
  -- the lower tail is the defect of `Q` on `L`
  have h2g : bernExp p (fun x => max (q - Q x) 0) =
      q * l - bernExp p (fun x => Q x * L.indicator 1 x) := by
    have e : ∀ x, max (q - Q x) 0 = q * L.indicator 1 x - Q x * L.indicator 1 x := by
      intro x
      simp only [hL_def, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      split_ifs with hx
      · rw [max_eq_left (show (0 : ℝ) ≤ q - Q x by linarith)]
        ring
      · rw [max_eq_right (show q - Q x ≤ 0 by linarith)]
        ring
    rw [bernExp_congr p e, bernExp_sub, bernExp_const_mul, hl_def, bernProb_def]
  have hqb : q * b = bernExp p (fun x => Y x * Z x * Q' x) := by
    rw [hq_def]
    field_simp
  have h2b' := mul_le_mul_of_nonneg_left h2b hb0.le
  rw [← hqb] at h2e
  rw [h2g, h2f]
  nlinarith

/-- **Estimate (3).** The high tail `H = (Q - q)₊` of the fit `Q` of `Y` against `Z`, above
the cutoff `q = E[Y Z Q'] / b`, has `E[X Z H] ≤ E[X Z Q] - E[Y Z Q'] + d - b`. -/
theorem bernExp_mul_max_crossFit_sub_le (hp : FullSupport p) {X Y Z : (ι → Bool) → ℝ}
    (hX : Monotone X) (hY : Monotone Y) (hZ : Monotone Z) (hX0 : ∀ x, 0 ≤ X x)
    (hY0 : ∀ x, 0 ≤ Y x) (hZ0 : ∀ x, 0 ≤ Z x) (hEY : bernExp p Y = 1) (hEZ : bernExp p Z = 1)
    (hYi : ∃ (S : Set (ι → Bool)) (r : ℝ), IsUpperSet S ∧ Y = S.indicator fun _ => r)
    {b d : ℝ} (hb : bernExp p (fun x => X x * Z x) = b) (hb0 : 0 < b)
    (hd : bernExp p (fun x => X x * Y x * Z x) = d) :
    bernExp p (fun x => X x * Z x *
        max (crossFit p Y Z x - bernExp p (fun x => Y x * Z x * crossFit p X Z x) / b) 0) ≤
      bernExp p (fun x => X x * Z x * crossFit p Y Z x) -
        bernExp p (fun x => Y x * Z x * crossFit p X Z x) + d - b := by
  have h2 := mul_bernExp_max_sub_crossFit_le hp hX hY hZ hX0 hY0 hZ0 hEY hEZ hYi hb hb0 hd
  set Q := crossFit p Y Z with hQ_def
  set q := bernExp p (fun x => Y x * Z x * crossFit p X Z x) / b with hq_def
  -- `(Q - q)₊ = Q - q + (q - Q)₊`
  have e1 : bernExp p (fun x => X x * Z x * max (Q x - q) 0) =
      bernExp p (fun x => X x * Z x * Q x) - q * b +
        bernExp p (fun x => X x * Z x * max (q - Q x) 0) := by
    have hfun : ∀ x, X x * Z x * max (Q x - q) 0 =
        (X x * Z x * Q x - q * (X x * Z x)) + X x * Z x * max (q - Q x) 0 := by
      intro x
      rcases le_total (Q x) q with h | h
      · have e1 : max (Q x - q) 0 = 0 := max_eq_right (by linarith)
        have e2 : max (q - Q x) 0 = q - Q x := max_eq_left (by linarith)
        rw [e1, e2]; ring
      · have e1 : max (Q x - q) 0 = Q x - q := max_eq_left (by linarith)
        have e2 : max (q - Q x) 0 = 0 := max_eq_right (by linarith)
        rw [e1, e2]; ring
    rw [bernExp_congr p hfun]
    simp only [bernExp_add, bernExp_sub, bernExp_const_mul, hb]
  -- Harris: `X Z` is increasing and `(q - Q)₊` decreasing
  have e2 : bernExp p (fun x => X x * Z x * max (q - Q x) 0) ≤
      b * bernExp p (fun x => max (q - Q x) 0) := by
    have hXZ : Monotone (fun x => X x * Z x) := hX.mul hZ hX0 hZ0
    have hg : Antitone (fun x => max (q - Q x) 0) := fun s₁ s₂ hs =>
      max_le_max (sub_le_sub_left (monotone_crossFit hp Y Z hs) q) le_rfl
    have hc := bernCov_nonpos hp.isBias hXZ hg
    simp only [bernCov] at hc
    rw [hb] at hc
    linarith
  have hqb : q * b = bernExp p (fun x => Y x * Z x * crossFit p X Z x) := by
    rw [hq_def]
    field_simp
  linarith

end PosetLaws.Sahi
