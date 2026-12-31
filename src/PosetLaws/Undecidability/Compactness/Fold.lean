/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Compactness.FairReadings
public import BernoulliCube.WalshBessel
public import Mathlib.Order.Fin.Tuple

/-!
# The drift-free fold of a pair of bits of a fair reading

Outline: GUIDE.md §7.

Statement in words: for a map `f : Cube n → P` code its output by the unit vector `Y = e_{f(ω)}`
of `ℝ^P`. Its first- and second-order Fourier coefficients under `n` independent fair bits are
the vectors `aᵢ = E[Y ξᵢ]` (`linCoeff f i`) and `b_ij = E[Y ξᵢ ξⱼ]` (`pairCoeff f i j`), where
`ξᵢ = walsh {i}` is the sign `±1` of the bit `i`; the cost of folding the pair `i, j` is
`‖b_ij‖² + ½ ‖aᵢ - aⱼ‖²` (`foldCost`). For `f : Cube (n + 1) → P` and a pair of bits `i`,
`k = i.succAbove j`, three maps on `n` fair bits are read off `f`: identify the two bits
(`foldId`), or pin them to `(true, false)` or `(false, true)` (`foldPin`; the bit `j` of the
smaller cube is then unused). They are monotone when `f` is. Their fair laws are `v + b_ik` and
`v - b_ik ± (aᵢ - aₖ)`, where `v` is the fair law of `f` (`fairImageLaw_comp_foldId`,
`fairImageLaw_comp_foldPin`). With weights `1/2, 1/4, 1/4` they average exactly to `v`
(`fold_mean`), and their mean squared distance to `v` is `foldCost f i k` (`fold_sq`).
Route: summing over the smaller cube is summing over the points of the larger cube with the
prescribed pattern at `i, k` (once for the identification, twice for a pin), and the indicators
of the patterns are `(1 + ξᵢ ξₖ) / 2` and `(1 ± ξᵢ)(1 ∓ ξₖ) / 4`.
-/

@[expose] public section

open Finset BernoulliCube

namespace PosetLaws.Undecidability

section Fold

variable {P : Type*} [DecidableEq P] {n : ℕ}

/-- The first-order Fourier coefficient `aᵢ = E[Y ξᵢ]` of the output of `f` under fair bits: at
`v`, the sum of the signs `ξᵢ` over the points sent to `v`, divided by `2 ^ n`. -/
noncomputable def linCoeff (f : Cube n → P) (i : Fin n) (v : P) : ℝ :=
  (∑ ω with f ω = v, walsh {i} ω) / 2 ^ n

/-- The second-order Fourier coefficient `b_ij = E[Y ξᵢ ξⱼ]` of the output of `f` under fair
bits. -/
noncomputable def pairCoeff (f : Cube n → P) (i j : Fin n) (v : P) : ℝ :=
  (∑ ω with f ω = v, walsh {i} ω * walsh {j} ω) / 2 ^ n

/-- The cost `‖b_ij‖² + ½ ‖aᵢ - aⱼ‖²` of folding the pair of bits `i, j` of `f`. -/
noncomputable def foldCost [Fintype P] (f : Cube n → P) (i j : Fin n) : ℝ :=
  ∑ v, pairCoeff f i j v ^ 2 + (∑ v, (linCoeff f i v - linCoeff f j v) ^ 2) / 2

/-- Identify the bit `i` of `Cube (n + 1)` with the bit `i.succAbove j`: the point of
`Cube (n + 1)` whose bit `i` is a copy of the bit `j` of `y : Cube n`. -/
def foldId (i : Fin (n + 1)) (j : Fin n) (y : Cube n) : Cube (n + 1) :=
  Fin.insertNth i (y j) y

/-- Pin the bit `i` of `Cube (n + 1)` to `b` and the bit `i.succAbove j` to `!b`; the bit `j` of
`y : Cube n` is unused. -/
def foldPin (i : Fin (n + 1)) (j : Fin n) (b : Bool) (y : Cube n) : Cube (n + 1) :=
  Fin.insertNth i b (Function.update y j (!b))

theorem monotone_foldId (i : Fin (n + 1)) (j : Fin n) : Monotone (foldId i j) := fun y y' h => by
  simp only [foldId, Fin.insertNth_le_iff, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]
  exact ⟨h j, h⟩

theorem monotone_foldPin (i : Fin (n + 1)) (j : Fin n) (b : Bool) :
    Monotone (foldPin i j b) := fun y y' h => by
  simp only [foldPin, Fin.insertNth_le_iff, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]
  exact ⟨le_rfl, update_le_update_iff.2 ⟨le_rfl, fun k _ => h k⟩⟩

/-- Summing over the identified cube is summing over the points whose bits `i` and
`i.succAbove j` agree. -/
theorem sum_comp_foldId (i : Fin (n + 1)) (j : Fin n) (φ : Cube (n + 1) → ℝ) :
    ∑ y, φ (foldId i j y) = ∑ x with x i = x (i.succAbove j), φ x := by
  refine sum_nbij' (foldId i j) (fun x k => x (i.succAbove k)) ?_ ?_ ?_ ?_ ?_
  · intro y _
    simp only [mem_filter, mem_univ, true_and, foldId, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]
  · intro x _
    exact mem_univ _
  · intro y _
    funext k
    simp only [foldId, Fin.insertNth_apply_succAbove]
  · intro x hx
    rw [mem_filter] at hx
    simp only [foldId]
    rw [← hx.2]
    exact Fin.insertNth_self_removeNth i x
  · intro y _
    rfl

/-- Summing over the pinned cube counts each point with bits `b`, `!b` at `i`,
`i.succAbove j` twice (the bit `j` of `y` is unused). -/
theorem sum_comp_foldPin (i : Fin (n + 1)) (j : Fin n) (b : Bool) (φ : Cube (n + 1) → ℝ) :
    ∑ y, φ (foldPin i j b y) = 2 * ∑ x with x i = b ∧ x (i.succAbove j) = !b, φ x := by
  calc ∑ y, φ (foldPin i j b y)
      = ∑ p ∈ (univ.filter fun x : Cube (n + 1) =>
          x i = b ∧ x (i.succAbove j) = !b) ×ˢ (univ : Finset Bool), φ p.1 := by
        refine sum_nbij' (fun y => (foldPin i j b y, y j))
          (fun p => Function.update (fun k => p.1 (i.succAbove k)) j p.2) ?_ ?_ ?_ ?_ ?_
        · intro y _
          simp only [mem_product, mem_filter, mem_univ, and_true,
            foldPin, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
            Function.update_self]
        · intro p _
          exact mem_univ _
        · intro y _
          simp only [foldPin, Fin.insertNth_apply_succAbove, Function.update_idem,
            Function.update_eq_self]
        · rintro ⟨x, c⟩ hp
          have hx : x i = b ∧ x (i.succAbove j) = !b :=
            (mem_filter.1 (mem_product.1 hp).1).2
          obtain ⟨hx1, hx2⟩ := hx
          simp only [foldPin, Function.update_idem, Function.update_self, Prod.mk.injEq,
            and_true]
          rw [← hx2, ← hx1]
          simp only [Function.update_eq_self]
          exact Fin.insertNth_self_removeNth i x
        · intro y _
          rfl
    _ = 2 * ∑ x with x i = b ∧ x (i.succAbove j) = !b, φ x := by
        rw [sum_product, mul_sum]
        exact sum_congr rfl fun x _ => by rw [Fintype.sum_bool]; ring

/-- A sum over a filter is a sum of indicators. -/
private theorem sum_filter_eq_sum_mul_ite {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (g : α → ℝ) :
    ∑ x with p x, g x = ∑ x, g x * (if p x then (1 : ℝ) else 0) := by
  simp only [sum_filter, mul_boole]

/-- The indicator of agreement of two bits is `(1 + ξᵢ ξₖ) / 2`. -/
private theorem ite_eq_half_add_walsh {m : ℕ} (x : Cube m) (i k : Fin m) :
    (if x i = x k then (1 : ℝ) else 0) = (1 + walsh {i} x * walsh {k} x) / 2 := by
  simp only [walsh_singleton]
  by_cases a : x i <;> by_cases c : x k <;> norm_num [a, c]

/-- The indicator of the pattern `x i = b`, `x k = !b` is `(1 + s ξᵢ) (1 - s ξₖ) / 4`, expanded,
where `s = ±1` according to `b`. -/
private theorem ite_pin_eq_walsh {m : ℕ} (x : Cube m) (i k : Fin m) (b : Bool) :
    (if x i = b ∧ x k = !b then (1 : ℝ) else 0) =
      (1 + (if b then 1 else -1) * (walsh {i} x - walsh {k} x) - walsh {i} x * walsh {k} x) /
        4 := by
  simp only [walsh_singleton]
  cases b <;> by_cases a : x i <;> by_cases c : x k <;> norm_num [a, c]

/-- The identification in Fourier terms: `∑_y Y(foldId y) = (∑ Y + ∑ ξᵢ ξₖ Y) / 2`. -/
theorem sum_comp_foldId_eq_walsh (i : Fin (n + 1)) (j : Fin n) (Y : Cube (n + 1) → ℝ) :
    ∑ y, Y (foldId i j y) =
      (∑ x, Y x + ∑ x, walsh {i} x * walsh {i.succAbove j} x * Y x) / 2 := by
  rw [sum_comp_foldId, sum_filter_eq_sum_mul_ite, ← sum_add_distrib, sum_div]
  exact sum_congr rfl fun x _ => by rw [ite_eq_half_add_walsh x i (i.succAbove j)]; ring

/-- The pin in Fourier terms: `∑_y Y(foldPin y) = (∑ Y ± (∑ ξᵢ Y - ∑ ξₖ Y) - ∑ ξᵢ ξₖ Y) / 2`. -/
theorem sum_comp_foldPin_eq_walsh (i : Fin (n + 1)) (j : Fin n) (b : Bool)
    (Y : Cube (n + 1) → ℝ) :
    ∑ y, Y (foldPin i j b y) =
      (∑ x, Y x + (if b then 1 else -1) * (∑ x, walsh {i} x * Y x -
        ∑ x, walsh {i.succAbove j} x * Y x) -
        ∑ x, walsh {i} x * walsh {i.succAbove j} x * Y x) / 2 := by
  have h : ∀ x, Y x * (if x i = b ∧ x (i.succAbove j) = !b then (1 : ℝ) else 0) =
      (Y x + (if b then 1 else -1) * (walsh {i} x * Y x) -
        (if b then 1 else -1) * (walsh {i.succAbove j} x * Y x) -
        walsh {i} x * walsh {i.succAbove j} x * Y x) / 4 := fun x => by
    rw [ite_pin_eq_walsh x i (i.succAbove j) b]; ring
  rw [sum_comp_foldPin, sum_filter_eq_sum_mul_ite, sum_congr rfl fun x _ => h x]
  simp only [← sum_div, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  ring

/-- The law after identifying a pair: `v + b_ij`. -/
theorem fairImageLaw_comp_foldId (f : Cube (n + 1) → P) (i : Fin (n + 1)) (j : Fin n) (v : P) :
    fairImageLaw (f ∘ foldId i j) v = fairImageLaw f v + pairCoeff f i (i.succAbove j) v := by
  rw [fairImageLaw_eq_sum_ite, fairImageLaw_eq_sum_ite, pairCoeff, sum_filter_eq_sum_mul_ite,
    show (∑ y, if (f ∘ foldId i j) y = v then (1 : ℝ) else 0) = _ from
      sum_comp_foldId_eq_walsh i j fun x => if f x = v then 1 else 0, pow_succ]
  ring

/-- The law after pinning a pair to `(b, !b)`: `v - b_ij ± (aᵢ - aⱼ)`. -/
theorem fairImageLaw_comp_foldPin (f : Cube (n + 1) → P) (i : Fin (n + 1)) (j : Fin n) (b : Bool)
    (v : P) :
    fairImageLaw (f ∘ foldPin i j b) v = fairImageLaw f v - pairCoeff f i (i.succAbove j) v +
      (if b then 1 else -1) * (linCoeff f i v - linCoeff f (i.succAbove j) v) := by
  rw [fairImageLaw_eq_sum_ite, fairImageLaw_eq_sum_ite, pairCoeff, linCoeff, linCoeff,
    show (∑ y, if (f ∘ foldPin i j b) y = v then (1 : ℝ) else 0) = _ from
      sum_comp_foldPin_eq_walsh i j b fun x => if f x = v then 1 else 0, pow_succ]
  simp only [sum_filter_eq_sum_mul_ite]
  ring

/-- **The fold is drift-free**: the three folded laws with weights `1/2, 1/4, 1/4` average to the
law of `f`. -/
theorem fold_mean (f : Cube (n + 1) → P) (i : Fin (n + 1)) (j : Fin n) (v : P) :
    1 / 2 * fairImageLaw (f ∘ foldId i j) v + 1 / 4 * fairImageLaw (f ∘ foldPin i j true) v +
      1 / 4 * fairImageLaw (f ∘ foldPin i j false) v = fairImageLaw f v := by
  rw [fairImageLaw_comp_foldId, fairImageLaw_comp_foldPin, fairImageLaw_comp_foldPin]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- **The second moment of the fold** (4): `‖b_ij‖² + ½ ‖aᵢ - aⱼ‖²`. -/
theorem fold_sq [Fintype P] (f : Cube (n + 1) → P) (i : Fin (n + 1)) (j : Fin n) :
    1 / 2 * ∑ v, (fairImageLaw (f ∘ foldId i j) v - fairImageLaw f v) ^ 2 +
      1 / 4 * ∑ v, (fairImageLaw (f ∘ foldPin i j true) v - fairImageLaw f v) ^ 2 +
      1 / 4 * ∑ v, (fairImageLaw (f ∘ foldPin i j false) v - fairImageLaw f v) ^ 2 =
      foldCost f i (i.succAbove j) := by
  have h1 : ∀ v,
      fairImageLaw (f ∘ foldId i j) v - fairImageLaw f v = pairCoeff f i (i.succAbove j) v :=
    fun v => by rw [fairImageLaw_comp_foldId]; ring
  have h2 : ∀ v, fairImageLaw (f ∘ foldPin i j true) v - fairImageLaw f v =
      -pairCoeff f i (i.succAbove j) v + (linCoeff f i v - linCoeff f (i.succAbove j) v) :=
    fun v => by rw [fairImageLaw_comp_foldPin]; simp only [↓reduceIte]; ring
  have h3 : ∀ v, fairImageLaw (f ∘ foldPin i j false) v - fairImageLaw f v =
      -pairCoeff f i (i.succAbove j) v - (linCoeff f i v - linCoeff f (i.succAbove j) v) :=
    fun v => by rw [fairImageLaw_comp_foldPin]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  simp only [h1, h2, h3]
  rw [foldCost, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, sum_div,
    ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by ring

end Fold

end PosetLaws.Undecidability
