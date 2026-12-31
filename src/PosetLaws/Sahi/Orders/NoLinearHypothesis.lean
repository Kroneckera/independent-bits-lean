/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Sahi.Orders.PowerMeans
public import Mathlib.Analysis.Convex.Basic

/-!
# No list of linear inequalities survives the removal of a bit

Take the series `G = ∑ j, f_j t_j` for functions `f_j` on the cube, and remove the bits one after
the other by geometric means. One would like to prove Sahi's inequality for three functions by
induction, where the hypothesis is a list of linear inequalities between the coefficients of `G` at
the points of the cube. There is no such list, not even an infinite one
(`exists_coeff_eq_of_convex_of_removeAt`): suppose that for every `k` a *convex* set `W k` of
functions on the cube with `k` bits is given, whose values are power series in three variables, that
`W k` contains `t₁ 1_{A₁} + t₂ 1_{A₂} + t₃ 1_{A₃}` for all up-sets `A₁, A₂, A₃`, and that the
removal of a fair bit leads from `W (k + 1)` to `W k`. Then `W 0` contains a series in which the
coefficient of `t₁ t₂ t₃` is `-1/512`.

The witness: three fair coins and the events "one of the other two coins shows one". Remove two
bits, multiply the result by `1/2`, and remove the last bit.

The mathematics is in *Monotone Functions of Independent Bits*, the chapter on more than three
increasing functions.
-/

@[expose] public section

namespace PosetLaws.Sahi

open Finset Finpartition MvPowerSeries

/-- The geometric mean of `1 - u` and `1 - w` with equal weights, subtracted from one. -/
noncomputable def fairMean {ι : Type*} (u w : MvPowerSeries ι ℝ) : MvPowerSeries ι ℝ :=
  1 - onePlusPow (-u) (1 / 2) * onePlusPow (-w) (1 / 2)

/-- **Removing the fair bit `i`** from a function on the cube with `k + 1` bits, and renumbering the
others: the geometric mean of `1 - G` over the two values of the bit, subtracted from one. -/
noncomputable def removeAt {ι : Type*} {k : ℕ} (i : Fin (k + 1))
    (G : (Fin (k + 1) → Bool) → MvPowerSeries ι ℝ) (x : Fin k → Bool) : MvPowerSeries ι ℝ :=
  fairMean (G (i.insertNth false x)) (G (i.insertNth true x))

/-! ### The squarefree coefficients in three variables -/

/-- The seven squarefree coefficients of a series in three variables. -/
private structure Jet where
  (a b c ab ac bc abc : ℝ)

private noncomputable def jet (F : MvPowerSeries (Fin 3) ℝ) : Jet where
  a := polarCoeff id {0} F
  b := polarCoeff id {1} F
  c := polarCoeff id {2} F
  ab := polarCoeff id {0, 1} F
  ac := polarCoeff id {0, 2} F
  bc := polarCoeff id {1, 2} F
  abc := polarCoeff id {0, 1, 2} F

/-- The coefficients of `1 - (1 - u)^(1/2)`. -/
private noncomputable def Jet.half (J : Jet) : Jet where
  a := J.a / 2
  b := J.b / 2
  c := J.c / 2
  ab := J.ab / 2 + J.a * J.b / 4
  ac := J.ac / 2 + J.a * J.c / 4
  bc := J.bc / 2 + J.b * J.c / 4
  abc := J.abc / 2 + (J.ab * J.c + J.ac * J.b + J.bc * J.a) / 4 + 3 / 8 * (J.a * J.b * J.c)

/-- The coefficients of `s + t - s t`. -/
private noncomputable def Jet.join (J K : Jet) : Jet where
  a := J.a + K.a
  b := J.b + K.b
  c := J.c + K.c
  ab := J.ab + K.ab - (J.a * K.b + J.b * K.a)
  ac := J.ac + K.ac - (J.a * K.c + J.c * K.a)
  bc := J.bc + K.bc - (J.b * K.c + J.c * K.b)
  abc := J.abc + K.abc - (J.a * K.bc + J.b * K.ac + J.c * K.ab + J.ab * K.c + J.ac * K.b +
    J.bc * K.a)

private theorem factorial_mul_choose_half :
    (Nat.factorial 1 : ℝ) * Ring.choose (1 / 2 : ℝ) 1 = 1 / 2 ∧
      (Nat.factorial 2 : ℝ) * Ring.choose (1 / 2 : ℝ) 2 = -1 / 4 ∧
      (Nat.factorial 3 : ℝ) * Ring.choose (1 / 2 : ℝ) 3 = 3 / 8 := by
  simp only [Ring.factorial_mul_choose_eq_prod, prod_range_succ, prod_range_zero]
  push_cast
  exact ⟨by ring, by ring, by ring⟩

private theorem jet_half {u : MvPowerSeries (Fin 3) ℝ} (hu : constantCoeff u = 0) :
    jet (1 - onePlusPow (-u) (1 / 2)) = (jet u).half := by
  obtain ⟨h1, h2, h3⟩ := factorial_mul_choose_half
  have key : ∀ S : Finset (Fin 3), S ≠ ∅ → polarCoeff id S (1 - onePlusPow (-u) (1 / 2)) =
      -weightedSum (fun k => (k.factorial : ℝ) * Ring.choose (1 / 2 : ℝ) k)
        (fun B => -polarCoeff id B u) S := by
    intro S hS
    rw [polarCoeff_sub, polarCoeff_one, ite_eq_right hS, zero_sub, onePlusPow,
      polarCoeff_subst id (by simp [hu])]
    simp [polarCoeff_neg]
  simp only [jet, Jet.half, Jet.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [key _ (by decide)] <;>
    first
    | rw [weightedSum_singleton]
    | rw [weightedSum_pair (by decide)]
    | rw [weightedSum_triple (by decide) (by decide) (by decide)]
  all_goals simp only [h1, h2, h3]
  all_goals ring

private theorem jet_join {s t : MvPowerSeries (Fin 3) ℝ} (hs : constantCoeff s = 0)
    (ht : constantCoeff t = 0) : jet (1 - (1 - s) * (1 - t)) = (jet s).join (jet t) := by
  have h : 1 - (1 - s) * (1 - t) = s + t - s * t := by ring
  have hs' : polarCoeff id ∅ s = 0 := by rw [polarCoeff_empty, hs]
  have ht' : polarCoeff id ∅ t = 0 := by rw [polarCoeff_empty, ht]
  have pair : ∀ {i j : Fin 3}, i ≠ j → polarCoeff id {i, j} (s * t) =
      polarCoeff id {i} s * polarCoeff id {j} t + polarCoeff id {j} s * polarCoeff id {i} t := by
    intro i j hij
    have e : ∀ i j : Fin 3, i ≠ j → ({i, j} : Finset (Fin 3)).powerset = {∅, {i}, {j}, {i, j}} ∧
        ({i, j} : Finset (Fin 3)) \ {i} = {j} ∧ ({i, j} : Finset (Fin 3)) \ {j} = {i} ∧
        ({i, j} : Finset (Fin 3)) \ {i, j} = ∅ ∧
        ∅ ∉ ({{i}, {j}, {i, j}} : Finset (Finset (Fin 3))) ∧
        {i} ∉ ({{j}, {i, j}} : Finset (Finset (Fin 3))) ∧
        {j} ∉ ({{i, j}} : Finset (Finset (Fin 3))) := by decide
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e i j hij
    rw [polarCoeff_mul, e1, sum_insert e5, sum_insert e6, sum_insert e7, sum_singleton, e2, e3, e4,
      hs', ht']
    ring
  have triple : polarCoeff id {0, 1, 2} (s * t) =
      polarCoeff id {0} s * polarCoeff id {1, 2} t + polarCoeff id {1} s * polarCoeff id {0, 2} t +
        polarCoeff id {2} s * polarCoeff id {0, 1} t +
        polarCoeff id {0, 1} s * polarCoeff id {2} t +
        polarCoeff id {0, 2} s * polarCoeff id {1} t +
        polarCoeff id {1, 2} s * polarCoeff id {0} t := by
    rw [polarCoeff_mul, show ({0, 1, 2} : Finset (Fin 3)).powerset =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} by decide]
    repeat rw [sum_insert (by decide)]
    rw [sum_singleton, show ({0, 1, 2} : Finset (Fin 3)) \ {0, 1, 2} = ∅ by decide, hs', ht',
      show ({0, 1, 2} : Finset (Fin 3)) \ {0} = {1, 2} by decide,
      show ({0, 1, 2} : Finset (Fin 3)) \ {1} = {0, 2} by decide,
      show ({0, 1, 2} : Finset (Fin 3)) \ {2} = {0, 1} by decide,
      show ({0, 1, 2} : Finset (Fin 3)) \ {0, 1} = {2} by decide,
      show ({0, 1, 2} : Finset (Fin 3)) \ {0, 2} = {1} by decide,
      show ({0, 1, 2} : Finset (Fin 3)) \ {1, 2} = {0} by decide]
    ring
  have single : ∀ i : Fin 3, polarCoeff id {i} (s * t) = 0 := by
    intro i
    rw [polarCoeff_mul, ← insert_empty_eq i, sum_powerset_insert (notMem_empty i)]
    simp [hs', ht']
  simp only [jet, Jet.join, h, polarCoeff_sub, polarCoeff_add, single, triple,
    pair (show (0 : Fin 3) ≠ 1 by decide), pair (show (0 : Fin 3) ≠ 2 by decide),
    pair (show (1 : Fin 3) ≠ 2 by decide), sub_zero]

private theorem constantCoeff_one_sub_onePlusPow {v : MvPowerSeries (Fin 3) ℝ}
    (hv : constantCoeff v = 0) : constantCoeff (onePlusPow (-v) (1 / 2)) = 1 := by
  rw [onePlusPow, PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by simp [hv])]
  simp

private theorem constantCoeff_fairMean {u w : MvPowerSeries (Fin 3) ℝ} (hu : constantCoeff u = 0)
    (hw : constantCoeff w = 0) : constantCoeff (fairMean u w) = 0 := by
  rw [fairMean, map_sub, map_mul, constantCoeff_one_sub_onePlusPow hu,
    constantCoeff_one_sub_onePlusPow hw]
  simp

private theorem jet_fairMean {u w : MvPowerSeries (Fin 3) ℝ} (hu : constantCoeff u = 0)
    (hw : constantCoeff w = 0) : jet (fairMean u w) = (jet u).half.join (jet w).half := by
  have h0 : ∀ v : MvPowerSeries (Fin 3) ℝ, constantCoeff v = 0 →
      constantCoeff (1 - onePlusPow (-v) (1 / 2)) = 0 := fun v hv => by
    rw [map_sub, constantCoeff_one_sub_onePlusPow hv, map_one, sub_self]
  rw [← jet_half hu, ← jet_half hw, ← jet_join (h0 u hu) (h0 w hw), sub_sub_cancel, sub_sub_cancel,
    fairMean]

/-! ### The witness -/

/-- The event that a coin other than `j` shows one. -/
private def otherOne (j : Fin 3) : Set (Fin 3 → Bool) := {x | ∃ i ≠ j, x i = true}

private theorem isUpperSet_otherOne (j : Fin 3) : IsUpperSet (otherOne j) := by
  rintro x y hxy ⟨i, hi, hx⟩
  exact ⟨i, hi, Bool.eq_true_of_true_le (hx ▸ hxy i)⟩

private noncomputable def witness (x : Fin 3 → Bool) : MvPowerSeries (Fin 3) ℝ :=
  linearSeries fun j => (otherOne j).indicator 1 x

private theorem jet_witness (x : Fin 3 → Bool) : jet (witness x) =
    ⟨if x 1 || x 2 then 1 else 0, if x 0 || x 2 then 1 else 0, if x 0 || x 1 then 1 else 0,
      0, 0, 0, 0⟩ := by
  have h0 : x ∈ otherOne 0 ↔ (x 1 || x 2) = true := by simp [otherOne, Fin.exists_fin_succ]
  have h1 : x ∈ otherOne 1 ↔ (x 0 || x 2) = true := by simp [otherOne, Fin.exists_fin_succ]
  have h2 : x ∈ otherOne 2 ↔ (x 0 || x 1) = true := by simp [otherOne, Fin.exists_fin_succ]
  have hind : ∀ (A : Set (Fin 3 → Bool)) (b : Bool), (x ∈ A ↔ b = true) →
      A.indicator (1 : (Fin 3 → Bool) → ℝ) x = if b then 1 else 0 := fun A b h => by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, ite_eq_left (h.1 hx), Pi.one_apply]
    · rw [Set.indicator_of_notMem hx, ite_eq_right (fun hb => hx (h.2 hb))]
  rw [jet, Jet.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (polarCoeff_linearSeries_singleton _ id 0).trans (hind _ _ h0)
  · exact (polarCoeff_linearSeries_singleton _ id 1).trans (hind _ _ h1)
  · exact (polarCoeff_linearSeries_singleton _ id 2).trans (hind _ _ h2)
  · exact polarCoeff_linearSeries_of_one_lt_card _ id (B := {0, 1}) (by decide)
  · exact polarCoeff_linearSeries_of_one_lt_card _ id (B := {0, 2}) (by decide)
  · exact polarCoeff_linearSeries_of_one_lt_card _ id (B := {1, 2}) (by decide)
  · exact polarCoeff_linearSeries_of_one_lt_card _ id (B := {0, 1, 2}) (by decide)

private theorem constantCoeff_witness (x : Fin 3 → Bool) : constantCoeff (witness x) = 0 :=
  constantCoeff_linearSeries _

/-- The coefficients after two bits are removed. -/
private theorem jet_removeAt_removeAt (x : Fin 1 → Bool) :
    jet (removeAt 0 (removeAt 0 witness) x) =
      if x 0 then ⟨1, 1, 3 / 4, 0, 0, 0, 0⟩ else ⟨1 / 2, 1 / 2, 3 / 4, 0, 1 / 8, 1 / 8, 0⟩ := by
  have h0 := constantCoeff_witness
  have e0 : ∀ b b' : Bool,
      (Fin.insertNth 0 b (Fin.insertNth 0 b' x : Fin 2 → Bool) : Fin 3 → Bool) 0 = b :=
    fun _ _ => rfl
  have e1 : ∀ b b' : Bool,
      (Fin.insertNth 0 b (Fin.insertNth 0 b' x : Fin 2 → Bool) : Fin 3 → Bool) 1 = b' :=
    fun _ _ => rfl
  have e2 : ∀ b b' : Bool,
      (Fin.insertNth 0 b (Fin.insertNth 0 b' x : Fin 2 → Bool) : Fin 3 → Bool) 2 = x 0 :=
    fun _ _ => rfl
  simp only [removeAt]
  rw [jet_fairMean (constantCoeff_fairMean (h0 _) (h0 _)) (constantCoeff_fairMean (h0 _) (h0 _)),
    jet_fairMean (h0 _) (h0 _), jet_fairMean (h0 _) (h0 _)]
  simp only [jet_witness, e0, e1, e2]
  cases x 0 <;> norm_num [Jet.half, Jet.join]

/-- **No linear hypothesis.** For every `k` let `W k` be a convex set of functions on the cube with
`k` bits whose values are power series in three variables. Suppose that `W k` contains
`t₁ 1_{A₁} + t₂ 1_{A₂} + t₃ 1_{A₃}` for all up-sets `A₁, A₂, A₃`, and that the removal of any fair
bit leads from `W (k + 1)` to `W k`. Then `W 0` contains a series in which the coefficient of
`t₁ t₂ t₃` is `-1/512`. -/
theorem exists_coeff_eq_of_convex_of_removeAt
    (W : ∀ k, Set ((Fin k → Bool) → MvPowerSeries (Fin 3) ℝ)) (hconv : ∀ k, Convex ℝ (W k))
    (hup : ∀ k (A : Fin 3 → Set (Fin k → Bool)), (∀ j, IsUpperSet (A j)) →
      (fun x => linearSeries fun j => (A j).indicator 1 x) ∈ W k)
    (hrem : ∀ k, ∀ G ∈ W (k + 1), ∀ i, removeAt i G ∈ W k) :
    ∃ G ∈ W 0, ∀ x, coeff (∑ j, Finsupp.single j 1) (G x) = -1 / 512 := by
  have h1 : removeAt 0 (removeAt 0 witness) ∈ W 1 :=
    hrem 1 _ (hrem 2 _ (hup 3 otherOne isUpperSet_otherOne) 0) 0
  have h2 : (0 : (Fin 1 → Bool) → MvPowerSeries (Fin 3) ℝ) ∈ W 1 := by
    have h := hup 1 (fun _ => ∅) fun _ => isUpperSet_empty
    simpa [linearSeries, Pi.zero_def] using h
  -- half of the series after two steps
  have h3 := hconv 1 h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [smul_zero, add_zero] at h3
  refine ⟨_, hrem 0 _ h3 0, fun x => ?_⟩
  have h0 := constantCoeff_witness
  have hc : ∀ y, constantCoeff (((1 / 2 : ℝ) • removeAt 0 (removeAt 0 witness)) y) = 0 := by
    intro y
    have : constantCoeff (removeAt 0 (removeAt 0 witness) y) = 0 :=
      constantCoeff_fairMean (constantCoeff_fairMean (h0 _) (h0 _))
        (constantCoeff_fairMean (h0 _) (h0 _))
    rw [Pi.smul_apply, constantCoeff_smul, this, smul_zero]
  have hj : ∀ y, jet (((1 / 2 : ℝ) • removeAt 0 (removeAt 0 witness)) y) =
      if y 0 then ⟨1 / 2, 1 / 2, 3 / 8, 0, 0, 0, 0⟩
      else ⟨1 / 4, 1 / 4, 3 / 8, 0, 1 / 16, 1 / 16, 0⟩ := fun y => by
    have h : ∀ F, jet ((1 / 2 : ℝ) • F) = ⟨1 / 2 * (jet F).a, 1 / 2 * (jet F).b, 1 / 2 * (jet F).c,
        1 / 2 * (jet F).ab, 1 / 2 * (jet F).ac, 1 / 2 * (jet F).bc, 1 / 2 * (jet F).abc⟩ := by
      intro F
      simp only [jet, polarCoeff_smul]
    rw [Pi.smul_apply, h, jet_removeAt_removeAt]
    cases y 0 <;> norm_num
  have h4 := congrArg Jet.abc
    (jet_fairMean (hc (Fin.insertNth 0 false x)) (hc (Fin.insertNth 0 true x)))
  rw [hj, hj] at h4
  refine (polarCoeff_id univ _).symm.trans (Eq.trans h4 ?_)
  norm_num [Jet.half, Jet.join]

end PosetLaws.Sahi
