/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Extension
public import PosetLaws.Sahi.CrossedTailReduction
public import PosetLaws.Sahi.Tilt

/-!
# A violation of Sahi's inequality has to pay

Let `X, Y, Z ≥ 0` be increasing functions of independent bits with mean one, any biases in
`[0, 1]`, and `E₃ = E₃(X, Y, Z)`. Statements in words:
* `(1 - E₃) E[Y Z] ≤ E[X Y Z]` (`one_sub_sahiThree_mul_mean_le`; by symmetry the same holds for the
  other two pairs);
* **the curve**: for `s = E[Y Z] + E[X Z] + E[X Y]` and `d = E[X Y Z]` one has
  `s² ≤ (2 s + 3) d`; for functions `f, g, h ≥ 0` with positive means this says
  `d ≥ s² / (2 s + 3)` for the normalized moments (`sq_div_le_normalized`) and
  `E₃(f, g, h) ≥ -(s - 3) / (2 s + 3) · E f E g E h` (`neg_div_mul_le_sahiThree`);
* **one pair pays a third**: `E₃(f, g, h) ≥ -(1/3) E f Cov(g, h)` for `f, g, h ≥ 0`
  (`neg_third_mul_cov_le_sahiThree`);
* `E₃(f, g, h) > -(19/100) E f E g E h` for positive means (`neg_mul_lt_sahiThree`).

The first statement rests on the fits of `Sahi/CrossedTailFit`, the last one also on the
crossed-tail bound (`crossedTail_le_of_monotone`).

See `GUIDE.md` §12.
-/

@[expose] public section

namespace PosetLaws.Sahi

open BernoulliCube PosetLaws.Laws

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {X Y Z f g h : (ι → Bool) → ℝ}

/-- For biases in `(0, 1)`: `a (a + b + c - 2 d) ≤ d` with `a = E[Y Z]`, `b = E[X Z]`,
`c = E[X Y]`, `d = E[X Y Z]`. -/
private theorem payment_of_fullSupport (hp : FullSupport p) (hX : Monotone X) (hY : Monotone Y)
    (hZ : Monotone Z) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hZ0 : 0 ≤ Z) (hEX : bernExp p X = 1)
    (hEY : bernExp p Y = 1) (hEZ : bernExp p Z = 1) :
    bernExp p (Y * Z) * (bernExp p (Y * Z) + bernExp p (X * Z) + bernExp p (X * Y) -
      2 * bernExp p (X * Y * Z)) ≤ bernExp p (X * Y * Z) := by
  -- both fits have the cap `a`, so their product is large on average
  have h1 := mul_le_bernExp_mul_crossFit_mul_crossFit hp hX hY hZ hX0 hY0 hZ0 hEX hEY hEZ
    rfl rfl rfl rfl
  -- contract twice
  have hQ0 := fun x => (crossFit_mem_Icc hp hY hZ hY0 hZ0 hEZ x).1
  have h2 := bernExp_mul_crossFit_le hp (T := fun x => X x * crossFit p Y Z x) hZ hY hZ0 hY0
    (hX.mul (monotone_crossFit hp Y Z) hX0 hQ0)
  have h3 := bernExp_mul_crossFit_le hp (T := fun x => X x * Z x) hY hZ hY0 hZ0
    (hX.mul hZ hX0 hZ0)
  have e1 : bernExp p (fun x => X x * crossFit p Y Z x * Z x) =
      bernExp p fun x => X x * Z x * crossFit p Y Z x := bernExp_congr p fun x => by ring
  have e2 : bernExp p (fun x => X x * Z x * Y x) = bernExp p (X * Y * Z) :=
    bernExp_congr p fun x => by simp only [Pi.mul_apply]; ring
  exact h1.trans (h2.trans (e1.trans_le (h3.trans_eq e2)))

/-- **A violation has to pay**: for nonnegative increasing functions of independent bits with mean
one, `(1 - E₃(X, Y, Z)) E[Y Z] ≤ E[X Y Z]`. -/
theorem one_sub_sahiThree_mul_mean_le (hp : IsBias p) (hX : Monotone X) (hY : Monotone Y)
    (hZ : Monotone Z) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hZ0 : 0 ≤ Z) (hEX : bernExp p X = 1)
    (hEY : bernExp p Y = 1) (hEZ : bernExp p Z = 1) :
    (1 - sahiThree (bernWeight p) X Y Z) * bernExp p (Y * Z) ≤ bernExp p (X * Y * Z) := by
  -- a bit with a certain value is replaced by a fair bit that the functions ignore
  obtain ⟨q, hq, π, hπ⟩ := exists_fullSupport_isCubeExt hp
  have hE : ∀ u : (ι → Bool) → ℝ, bernExp q (u ∘ π) = bernExp p u := hπ.2
  have key := payment_of_fullSupport hq (hX.comp hπ.1) (hY.comp hπ.1) (hZ.comp hπ.1)
    (fun x => hX0 (π x)) (fun x => hY0 (π x)) (fun x => hZ0 (π x)) ((hE X).trans hEX)
    ((hE Y).trans hEY) ((hE Z).trans hEZ)
  simp only [← Pi.mul_comp, hE] at key
  have h3 : sahiThree (bernWeight p) X Y Z = 2 * bernExp p (X * Y * Z) + 1 -
    (bernExp p (Y * Z) + bernExp p (X * Z) + bernExp p (X * Y)) :=
      sahiThree_of_mean_eq_one hEX hEY hEZ
  rw [h3]
  linarith

/-- The three moment inequalities of a normalized triple: with `a = E[Y Z]`, `b = E[X Z]`,
`c = E[X Y]`, `d = E[X Y Z]` and `E₃ = 2 d + 1 - (a + b + c)`, each of `(1 - E₃) a`, `(1 - E₃) b`
and `(1 - E₃) c` is at most `d`. -/
private theorem payments (hp : IsBias p) (hX : Monotone X) (hY : Monotone Y)
    (hZ : Monotone Z) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hZ0 : 0 ≤ Z) (hEX : bernExp p X = 1)
    (hEY : bernExp p Y = 1) (hEZ : bernExp p Z = 1) :
    (1 - sahiThree (bernWeight p) X Y Z) * bernExp p (Y * Z) ≤ bernExp p (X * Y * Z) ∧
    (1 - sahiThree (bernWeight p) X Y Z) * bernExp p (X * Z) ≤ bernExp p (X * Y * Z) ∧
    (1 - sahiThree (bernWeight p) X Y Z) * bernExp p (X * Y) ≤ bernExp p (X * Y * Z) := by
  refine ⟨one_sub_sahiThree_mul_mean_le hp hX hY hZ hX0 hY0 hZ0 hEX hEY hEZ, ?_, ?_⟩
  · have := one_sub_sahiThree_mul_mean_le hp hY hX hZ hY0 hX0 hZ0 hEY hEX hEZ
    rwa [sahiThree_swap_left, mul_comm Y X] at this
  · have := one_sub_sahiThree_mul_mean_le hp hZ hX hY hZ0 hX0 hY0 hEZ hEX hEY
    rwa [sahiThree_swap_left, sahiThree_swap_right, mul_assoc, mul_comm Z] at this

/-- **The curve**, for functions of mean one: `s² ≤ (2 s + 3) d` for
`s = E[Y Z] + E[X Z] + E[X Y]` and `d = E[X Y Z]`. -/
theorem sq_le_mul_of_mean_eq_one (hp : IsBias p) (hX : Monotone X) (hY : Monotone Y)
    (hZ : Monotone Z) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hZ0 : 0 ≤ Z) (hEX : bernExp p X = 1)
    (hEY : bernExp p Y = 1) (hEZ : bernExp p Z = 1) :
    (bernExp p (Y * Z) + bernExp p (X * Z) + bernExp p (X * Y)) ^ 2 ≤
      (2 * (bernExp p (Y * Z) + bernExp p (X * Z) + bernExp p (X * Y)) + 3) *
        bernExp p (X * Y * Z) := by
  obtain ⟨h1, h2, h3⟩ := payments hp hX hY hZ hX0 hY0 hZ0 hEX hEY hEZ
  have h4 : sahiThree (bernWeight p) X Y Z = 2 * bernExp p (X * Y * Z) + 1 -
    (bernExp p (Y * Z) + bernExp p (X * Z) + bernExp p (X * Y)) :=
      sahiThree_of_mean_eq_one hEX hEY hEZ
  rw [h4] at h1 h2 h3
  linarith

/-- The algebra behind the constant `1/3`: three payments for the value `v = 2 d + 1 - (a + b + c)`
give `v ≥ -(a - 1) / 3`. -/
private theorem neg_third_mul_sub_one_le {a b c d v : ℝ} (ha : 1 ≤ a)
    (hv : v = 2 * d + 1 - (a + b + c)) (h1 : (1 - v) * a ≤ d) (h2 : (1 - v) * b ≤ d)
    (h3 : (1 - v) * c ≤ d) : -(1 / 3) * (a - 1) ≤ v := by
  obtain h | h := le_total 0 v
  · linarith
  -- the three payments, with the weights `-2 v`, `1` and `1`
  have h4 : 0 ≤ (1 - v) * (a - 1 + (2 * a + 1) * v) := by
    have := mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 h1)
    linear_combination 2 * this + h2 + h3 - (1 - v) * hv
  have h5 := nonneg_of_mul_nonneg_right h4 (by linarith)
  linarith [mul_nonneg (sub_nonneg.2 ha) (neg_nonneg.2 h)]

/-- **One pair pays a third**, for functions of mean one. -/
private theorem neg_third_mul_cov_le_of_mean_eq_one (hp : IsBias p) (hX : Monotone X)
    (hY : Monotone Y) (hZ : Monotone Z) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hZ0 : 0 ≤ Z)
    (hEX : bernExp p X = 1) (hEY : bernExp p Y = 1) (hEZ : bernExp p Z = 1) :
    -(1 / 3) * bernCov p Y Z ≤ sahiThree (bernWeight p) X Y Z := by
  obtain ⟨h1, h2, h3⟩ := payments hp hX hY hZ hX0 hY0 hZ0 hEX hEY hEZ
  have h4 : bernCov p Y Z = bernExp p (Y * Z) - 1 := by
    rw [← cov_bernWeight, cov, mean_bernWeight, mean_bernWeight, mean_bernWeight, hEY, hEZ, one_mul]
  have h5 : 0 ≤ bernCov p Y Z := bernCov_nonneg hp hY hZ
  rw [h4] at h5 ⊢
  exact neg_third_mul_sub_one_le (sub_nonneg.1 h5) (sahiThree_of_mean_eq_one hEX hEY hEZ) h1 h2 h3

/-! ### Functions with positive means -/

/-- A nonnegative increasing function with positive mean, divided by its mean. -/
private theorem normalize (hf : Monotone f) (hf0 : 0 ≤ f) (hEf : 0 < bernExp p f) :
    Monotone ((bernExp p f)⁻¹ • f) ∧ 0 ≤ (bernExp p f)⁻¹ • f ∧
      bernExp p ((bernExp p f)⁻¹ • f) = 1 :=
  ⟨fun _ _ hxy => mul_le_mul_of_nonneg_left (hf hxy) (inv_nonneg.2 hEf.le),
    smul_nonneg (inv_nonneg.2 hEf.le) hf0,
    (bernExp_const_mul p _ f).trans (inv_mul_cancel₀ hEf.ne')⟩

/-- The sum `s = E[g h] / (E g E h) + E[f h] / (E f E h) + E[f g] / (E f E g)` of the normalized
pair moments. -/
noncomputable def pairMoments (p : ι → ℝ) (f g h : (ι → Bool) → ℝ) : ℝ :=
  bernExp p (g * h) / (bernExp p g * bernExp p h) +
    bernExp p (f * h) / (bernExp p f * bernExp p h) +
    bernExp p (f * g) / (bernExp p f * bernExp p g)

/-- The normalized pair moments of nonnegative functions are nonnegative. -/
theorem pairMoments_nonneg (hp : IsBias p) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hh0 : 0 ≤ h) :
    0 ≤ pairMoments p f g h := by
  have h0 : ∀ {u : (ι → Bool) → ℝ}, 0 ≤ u → 0 ≤ bernExp p u := fun hu => bernExp_nonneg hp hu
  have := h0 hf0
  have := h0 hg0
  have := h0 hh0
  have := h0 (mul_nonneg hg0 hh0)
  have := h0 (mul_nonneg hf0 hh0)
  have := h0 (mul_nonneg hf0 hg0)
  unfold pairMoments
  positivity

/-- The moments of the normalized functions. -/
private theorem moments_normalize (p : ι → ℝ) (f g h : (ι → Bool) → ℝ) :
    bernExp p ((bernExp p g)⁻¹ • g * (bernExp p h)⁻¹ • h) +
        bernExp p ((bernExp p f)⁻¹ • f * (bernExp p h)⁻¹ • h) +
        bernExp p ((bernExp p f)⁻¹ • f * (bernExp p g)⁻¹ • g) = pairMoments p f g h ∧
      bernExp p ((bernExp p f)⁻¹ • f * (bernExp p g)⁻¹ • g * (bernExp p h)⁻¹ • h) =
        bernExp p (f * g * h) / (bernExp p f * bernExp p g * bernExp p h) := by
  have hs : ∀ (c : ℝ) (u : (ι → Bool) → ℝ), bernExp p (c • u) = c * bernExp p u :=
    fun c u => bernExp_const_mul p c u
  simp only [smul_mul_smul_comm, hs, pairMoments, div_eq_inv_mul, mul_inv]
  exact ⟨trivial, trivial⟩

/-- **The curve**: for nonnegative increasing functions of independent bits with positive means,
`d ≥ s² / (2 s + 3)`, where `s` is the sum of the normalized pair moments and
`d = E[f g h] / (E f E g E h)`. -/
theorem sq_div_le_normalized (hp : IsBias p) (hf : Monotone f) (hg : Monotone g) (hh : Monotone h)
    (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hh0 : 0 ≤ h) (hEf : 0 < bernExp p f) (hEg : 0 < bernExp p g)
    (hEh : 0 < bernExp p h) :
    pairMoments p f g h ^ 2 / (2 * pairMoments p f g h + 3) ≤
      bernExp p (f * g * h) / (bernExp p f * bernExp p g * bernExp p h) := by
  obtain ⟨hX, hX0, hEX⟩ := normalize hf hf0 hEf
  obtain ⟨hY, hY0, hEY⟩ := normalize hg hg0 hEg
  obtain ⟨hZ, hZ0, hEZ⟩ := normalize hh hh0 hEh
  have h1 := sq_le_mul_of_mean_eq_one hp hX hY hZ hX0 hY0 hZ0 hEX hEY hEZ
  obtain ⟨h2, h3⟩ := moments_normalize p f g h
  rw [h2, h3] at h1
  have hs := pairMoments_nonneg hp hf0 hg0 hh0
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- `E₃` in the normalized moments: `E₃(f, g, h) = (2 d + 1 - s) E f E g E h`. -/
theorem sahiThree_eq_normalized (p : ι → ℝ) (hEf : bernExp p f ≠ 0) (hEg : bernExp p g ≠ 0)
    (hEh : bernExp p h ≠ 0) :
    sahiThree (bernWeight p) f g h =
      (2 * (bernExp p (f * g * h) / (bernExp p f * bernExp p g * bernExp p h)) + 1 -
        pairMoments p f g h) * (bernExp p f * bernExp p g * bernExp p h) := by
  rw [sahiThree_bernWeight, pairMoments]
  field_simp
  ring

/-- **The curve for Sahi's functional**: for nonnegative increasing functions of independent bits
with positive means, `E₃(f, g, h) ≥ -(s - 3) / (2 s + 3) · E f E g E h`. -/
theorem neg_div_mul_le_sahiThree (hp : IsBias p) (hf : Monotone f) (hg : Monotone g)
    (hh : Monotone h) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hh0 : 0 ≤ h) (hEf : 0 < bernExp p f)
    (hEg : 0 < bernExp p g) (hEh : 0 < bernExp p h) :
    -((pairMoments p f g h - 3) / (2 * pairMoments p f g h + 3)) *
        (bernExp p f * bernExp p g * bernExp p h) ≤ sahiThree (bernWeight p) f g h := by
  rw [sahiThree_eq_normalized p hEf.ne' hEg.ne' hEh.ne']
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 := sq_div_le_normalized hp hf hg hh hf0 hg0 hh0 hEf hEg hEh
  set s := pairMoments p f g h
  have hs : 2 * s + 3 ≠ 0 := (by linarith [pairMoments_nonneg hp hf0 hg0 hh0] : 0 < 2 * s + 3).ne'
  have h2 : (s - 3) / (2 * s + 3) = s - 1 - 2 * (s ^ 2 / (2 * s + 3)) := by
    rw [eq_sub_iff_add_eq, ← mul_div_assoc, ← add_div, div_eq_iff hs]
    ring
  linarith

/-! ### One pair pays a third -/

/-- **One pair pays a third** of a violation: for nonnegative increasing functions of independent
bits, `E₃(f, g, h) ≥ -(1/3) E f Cov(g, h)`. By symmetry the same holds for the other two pairs. -/
theorem neg_third_mul_cov_le_sahiThree (hp : IsBias p) (hf : Monotone f) (hg : Monotone g)
    (hh : Monotone h) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hh0 : 0 ≤ h) :
    -(1 / 3 : ℝ) * bernExp p f * bernCov p g h ≤ sahiThree (bernWeight p) f g h := by
  have hw : 0 ≤ bernWeight p := bernWeight_nonneg hp
  have hcov : 0 ≤ bernExp p f * bernCov p g h :=
    mul_nonneg (bernExp_nonneg hp hf0) (bernCov_nonneg hp hg hh)
  -- if one of the means vanishes, then so does `E₃`
  obtain h0 | hEf := (bernExp_nonneg hp hf0).eq_or_lt
  · rw [sahiThree_eq_zero_of_mean_eq_zero hw hf0 h0.symm]
    linarith
  obtain h0 | hEg := (bernExp_nonneg hp hg0).eq_or_lt
  · rw [sahiThree_swap_left, sahiThree_eq_zero_of_mean_eq_zero hw hg0 h0.symm]
    linarith
  obtain h0 | hEh := (bernExp_nonneg hp hh0).eq_or_lt
  · rw [sahiThree_swap_right, sahiThree_swap_left,
      sahiThree_eq_zero_of_mean_eq_zero hw hh0 h0.symm]
    linarith
  obtain ⟨hX, hX0, hEX⟩ := normalize hf hf0 hEf
  obtain ⟨hY, hY0, hEY⟩ := normalize hg hg0 hEg
  obtain ⟨hZ, hZ0, hEZ⟩ := normalize hh hh0 hEh
  have key := neg_third_mul_cov_le_of_mean_eq_one hp hX hY hZ hX0 hY0 hZ0 hEX hEY hEZ
  have hc : bernCov p ((bernExp p g)⁻¹ • g) ((bernExp p h)⁻¹ • h) =
      (bernExp p g)⁻¹ * (bernExp p h)⁻¹ * bernCov p g h := by
    simp only [← cov_bernWeight, cov, smul_mul_smul_comm, mean_smul]
    ring
  rw [sahiThree_smul_smul_smul, hc, ← sub_nonneg] at key
  have := mul_nonneg (mul_pos (mul_pos hEf hEg) hEh).le key
  field_simp at this
  linarith

/-! ### A violation is less than `19/100` -/

/-- **The product bound.** If `x, y, z ≤ m` with `0 ≤ z` and `0 ≤ m`, then
`m² (x + y + z - 2m) ≤ xyz`: for a given sum the product is least if two of the numbers are `m`. -/
theorem sq_mul_sub_le_mul_mul {x y z m : ℝ} (hz : 0 ≤ z) (hm : 0 ≤ m) (hxm : x ≤ m)
    (hym : y ≤ m) (hzm : z ≤ m) : m ^ 2 * (x + y + z - 2 * m) ≤ x * y * z := by
  have h1 : 0 ≤ (m - x) * (m - y) * z :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 hxm) (sub_nonneg.2 hym)) hz
  have h2 : 0 ≤ m * ((m - (x + y - m)) * (m - z)) :=
    mul_nonneg hm (mul_nonneg (by linarith) (sub_nonneg.2 hzm))
  linarith

/-- The polynomial inequality behind the constant `19/100`. -/
private theorem quadratic_pos {e d : ℝ} (he : 19 / 100 ≤ e) (hd : 0 ≤ d) :
    0 < 4 * e ^ 2 * d ^ 2 + 2 * d * (1 + e) * (e ^ 2 + 2 * e - 1) + 2 * (1 + e) ^ 3 := by
  rcases le_total 0 (e ^ 2 + 2 * e - 1) with h | h
  · positivity
  · -- `4 e²` times the quadratic polynomial is a square plus a multiple of `D`
    have he0 : 0 < e := by linarith
    have he1 : e ≤ 1 / 2 := by nlinarith
    have hD : 0 < -1 + 4 * e + 6 * e ^ 2 + 4 * e ^ 3 - e ^ 4 := by
      have h2 : (19 / 100 : ℝ) ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (by norm_num) he 2
      have h3 : (19 / 100 : ℝ) ^ 3 ≤ e ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
      have h4 : e ^ 4 ≤ 1 / 2 * e ^ 3 := by
        rw [pow_succ' e 3]
        exact mul_le_mul_of_nonneg_right he1 (by positivity)
      norm_num at h2 h3
      linarith
    refine (mul_pos_iff_of_pos_left (by positivity : 0 < 4 * e ^ 2)).1 ?_
    calc 0 < (4 * e ^ 2 * d + (1 + e) * (e ^ 2 + 2 * e - 1)) ^ 2 +
          (1 + e) ^ 2 * (-1 + 4 * e + 6 * e ^ 2 + 4 * e ^ 3 - e ^ 4) := by positivity
      _ = _ := by ring

/-- For nonnegative increasing functions of independent bits with mean one,
`E₃(X, Y, Z) > -19/100`. -/
theorem neg_lt_sahiThree_of_mean_eq_one (hp : IsBias p) (hX : Monotone X) (hY : Monotone Y)
    (hZ : Monotone Z) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hZ0 : 0 ≤ Z) (hEX : bernExp p X = 1)
    (hEY : bernExp p Y = 1) (hEZ : bernExp p Z = 1) :
    -(19 / 100) < sahiThree (bernWeight p) X Y Z := by
  by_contra! hcon
  obtain ⟨h1, h2, h3⟩ := payments hp hX hY hZ hX0 hY0 hZ0 hEX hEY hEZ
  have h4 : sahiThree (bernWeight p) X Y Z = 2 * bernExp p (X * Y * Z) + 1 -
    (bernExp p (Y * Z) + bernExp p (X * Z) + bernExp p (X * Y)) :=
      sahiThree_of_mean_eq_one hEX hEY hEZ
  have h5 := crossedTail_le_of_monotone hp hX hY hZ hX0 hY0 hZ0 hEX hEY hEZ
  have ha : 0 < bernExp p (Y * Z) := zero_lt_one.trans_le <| by
    simpa [hEY, hEZ] using bernExp_mul_bernExp_le_bernExp_mul hp hY hZ
  have hb : 0 < bernExp p (X * Z) := zero_lt_one.trans_le <| by
    simpa [hEX, hEZ] using bernExp_mul_bernExp_le_bernExp_mul hp hX hZ
  have hc : 0 < bernExp p (X * Y) := zero_lt_one.trans_le <| by
    simpa [hEX, hEY] using bernExp_mul_bernExp_le_bernExp_mul hp hX hY
  -- `e` is the violation
  obtain ⟨e, he⟩ : ∃ e, sahiThree (bernWeight p) X Y Z = -e := ⟨_, (neg_neg _).symm⟩
  rw [he] at hcon h1 h2 h3 h4
  generalize bernExp p (Y * Z) = a at *
  generalize bernExp p (X * Z) = b at *
  generalize bernExp p (X * Y) = c at *
  generalize bernExp p (X * Y * Z) = d at *
  have he0 : 19 / 100 ≤ e := by linarith
  have he1 : 0 < 1 + e := by linarith
  have hd : 0 < d := (mul_pos (by linarith) ha).trans_le h1
  have hs : a + b + c = 2 * d + 1 + e := by linarith
  -- the three payments bound the product of the pair moments from below
  have h6 := sq_mul_sub_le_mul_mul (x := a) (y := b) (m := d / (1 + e)) hc.le (by positivity)
    ((le_div_iff₀ he1).2 (by linarith)) ((le_div_iff₀ he1).2 (by linarith))
    ((le_div_iff₀ he1).2 (by linarith))
  rw [hs] at h5 h6
  -- the crossed-tail bound without division
  have h7 : (3 + e * (2 * d + 1 + e + 3)) * (a * b * c) ≤ d ^ 2 * (2 * d + 1 + e) := by
    rw [← le_div_iff₀ (by positivity)]
    linarith
  have h8 : (3 + e * (2 * d + 1 + e + 3)) *
      ((d / (1 + e)) ^ 2 * (2 * d + 1 + e - 2 * (d / (1 + e)))) ≤ d ^ 2 * (2 * d + 1 + e) :=
    (mul_le_mul_of_nonneg_left h6 (by positivity)).trans h7
  have h9 : d ^ 2 * (4 * e ^ 2 * d ^ 2 + 2 * d * (1 + e) * (e ^ 2 + 2 * e - 1) +
      2 * (1 + e) ^ 3) ≤ 0 := by
    have := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ (1 + e) ^ 3)
    have e1 : (1 + e) ^ 3 * ((3 + e * (2 * d + 1 + e + 3)) *
        ((d / (1 + e)) ^ 2 * (2 * d + 1 + e - 2 * (d / (1 + e))))) =
        d ^ 2 * ((3 + e * (2 * d + 1 + e + 3)) * ((2 * d + 1 + e) * (1 + e) - 2 * d)) := by
      field_simp
    rw [e1] at this
    linarith
  exact absurd h9 (not_le.2 (mul_pos (by positivity) (quadratic_pos he0 hd.le)))

/-- **A violation of Sahi's inequality is less than `19/100`**: for nonnegative increasing functions
of independent bits with positive means, `E₃(f, g, h) > -(19/100) E f E g E h`. -/
theorem neg_mul_lt_sahiThree (hp : IsBias p) (hf : Monotone f) (hg : Monotone g) (hh : Monotone h)
    (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hh0 : 0 ≤ h) (hEf : 0 < bernExp p f) (hEg : 0 < bernExp p g)
    (hEh : 0 < bernExp p h) :
    -(19 / 100) * (bernExp p f * bernExp p g * bernExp p h) < sahiThree (bernWeight p) f g h := by
  obtain ⟨hX, hX0, hEX⟩ := normalize hf hf0 hEf
  obtain ⟨hY, hY0, hEY⟩ := normalize hg hg0 hEg
  obtain ⟨hZ, hZ0, hEZ⟩ := normalize hh hh0 hEh
  have h1 := neg_lt_sahiThree_of_mean_eq_one hp hX hY hZ hX0 hY0 hZ0 hEX hEY hEZ
  rwa [sahiThree_smul_smul_smul, ← mul_inv, ← mul_inv, ← div_eq_inv_mul,
    lt_div_iff₀ (by positivity)] at h1

end PosetLaws.Sahi
