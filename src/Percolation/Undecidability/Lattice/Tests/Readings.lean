/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Phase.Test
public import Percolation.Undecidability.Lattice.Tests.Defs

/-!
# The values of the tests at a placement

Outline: `GUIDE.md` §10.13.

A placement `x : ℕ → ℤ^d` of the labels carries a clock at the first label `o` (`ClockAt m o x c`)
and a reader (`ReaderAt`): the labels of the clock `c`, or of the reader `a`, are the sites `x i`.
Every placement carries them (`exists_clockAt`, `exists_readerAt`), so an accepted placement gives
an accepted reader; conversely a reader gives a placement.

The remaining theorems compute the values of all expressions of the list of tests at the readings
`pairReading p x` of a placement: they are the real numbers that occur in the phase test, in
`shortStepResidual`, in `Clock.Accepts` and in `Reader.Accepts`.
-/

@[expose] public section

open Finset

namespace Percolation.Lattice

variable {d : ℕ}

/-! ### Labels of clocks and readers -/

/-- The labels from `o` on of the placement `x` are the labels of the clock `c`, for the side
`m`. -/
structure ClockAt (m o : ℕ) (x : ℕ → Site d) (c : Clock d) : Prop where
  /-- The grid labels, numbered by the digits in base `m + 1`. -/
  grid : ∀ k < (m + 1) ^ d, x (o + k) = c.grid fun i => digit (m + 1) k i
  /-- The sensors `T_i^±`, with the sign `(-1) ^ s`. -/
  sensor : ∀ i : Fin d, ∀ s < 2, x (sensorLabel o d m i s) = c.sensor i ((-1) ^ s)

/-- The labels of the placement `x` with the first labels `o₁`, `o₂` for the clocks, `o` for the
grid, `o'` for the probes and `o₃` for the unknowns are the labels of the reader `a`, for the side
`m` of the clocks and the side `l` of the grid. -/
structure ReaderAt {n : ℕ} (m l o₁ o₂ o o' o₃ : ℕ) (x : ℕ → Site d) (a : Reader d (Fin n)) :
    Prop where
  /-- The first clock. -/
  clock₁ : ClockAt m o₁ x a.clock₁
  /-- The second clock. -/
  clock₂ : ClockAt m o₂ x a.clock₂
  /-- The grid. -/
  grid : ∀ k < (l + 1) ^ d, x (o + k) = a.grid fun i => digit (l + 1) k i
  /-- The probes `Y_i`. -/
  probe : ∀ i : Fin d, x (o' + 2 * i) = a.probe i
  /-- The probes `Y_i'`. -/
  probe' : ∀ i : Fin d, x (o' + 2 * i + 1) = a.probe' i
  /-- The unknowns. -/
  var : ∀ j : Fin n, x (o₃ + j) = a.var j

/-- The number of the grid point `z` in base `n`. -/
private def pointCode (n : ℕ) (z : Fin d → ℕ) : ℕ :=
  ∑ i, z i * n ^ (i : ℕ)

private theorem pointCode_digit {n k : ℕ} (hk : k < n ^ d) :
    pointCode n (fun i : Fin d => digit n k i) = k :=
  sum_digit_mul_pow hk

/-- The digits of the number of a grid point are its coordinates. -/
theorem exists_lt_digit_eq {n : ℕ} {z : Fin d → ℕ} (hz : ∀ i, z i ≤ n) :
    ∃ k < (n + 1) ^ d, (fun i : Fin d => digit (n + 1) k i) = z := by
  have h := sum_mul_pow_lt_and_digit_eq fun i => Nat.lt_succ_of_le (hz i)
  exact ⟨_, h.1, funext h.2⟩

/-- Every sign is `(-1) ^ s` for some `s < 2`. -/
theorem exists_lt_two_neg_one_pow_eq (u : ℤˣ) : ∃ s < 2, (-1) ^ s = u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  exacts [⟨0, two_pos, pow_zero _⟩, ⟨1, one_lt_two, pow_one _⟩]

/-- Every placement carries a clock at every first label. -/
theorem exists_clockAt (m o : ℕ) (x : ℕ → Site d) : ∃ c, ClockAt m o x c :=
  ⟨{  grid := fun z => x (o + pointCode (m + 1) z)
      sensor := fun i s => x (sensorLabel o d m i (if s = 1 then 0 else 1)) },
    fun k hk => by simp only [pointCode_digit hk], fun i s hs => by interval_cases s <;> simp⟩

/-- Every placement carries a reader. -/
theorem exists_readerAt (n m l o₁ o₂ o o' o₃ : ℕ) (x : ℕ → Site d) :
    ∃ a : Reader d (Fin n), ReaderAt m l o₁ o₂ o o' o₃ x a := by
  obtain ⟨c₁, h₁⟩ := exists_clockAt m o₁ x
  obtain ⟨c₂, h₂⟩ := exists_clockAt m o₂ x
  exact ⟨{  clock₁ := c₁
            clock₂ := c₂
            grid := fun z => x (o + pointCode (l + 1) z)
            probe := fun i => x (o' + 2 * i)
            probe' := fun i => x (o' + 2 * i + 1)
            var := fun j => x (o₃ + j) },
    h₁, h₂, fun k hk => by simp only [pointCode_digit hk], fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The digits of `n ^ j` are the coordinates of the unit vector. -/
theorem digit_pow_eq_single {n : ℕ} (hn : 1 < n) (j : Fin d) :
    (fun i : Fin d => digit n (n ^ (j : ℕ)) i) = Pi.single j 1 := by
  funext i
  have h := digit_add_pow (n := n) (k := 0) (j := j) (by simpa using hn) i
  rw [zero_add, digit_zero, zero_add] at h
  rw [h, Pi.single_apply]
  simp only [Fin.val_inj]

private theorem digit_zero_eq (n : ℕ) : (fun i : Fin d => digit n 0 i) = 0 :=
  funext fun i => digit_zero n i

/-- The label `X_0`. -/
theorem ClockAt.grid_zero {m o : ℕ} {x : ℕ → Site d} {c : Clock d} (h : ClockAt m o x c) :
    x (o + 0) = c.grid 0 := by
  rw [h.grid 0 (Nat.pow_pos m.succ_pos), digit_zero_eq]

/-- The label of the origin. -/
theorem ReaderAt.origin {m l o₁ o₂ o o' o₃ n : ℕ} {x : ℕ → Site d} {a : Reader d (Fin n)}
    (h : ReaderAt m l o₁ o₂ o o' o₃ x a) : x (o + 0) = a.origin := by
  rw [h.grid 0 (Nat.pow_pos l.succ_pos), digit_zero_eq, Reader.origin_def]

/-- The label of the grid point `e_j`. -/
theorem ReaderAt.grid_single {m l o₁ o₂ o o' o₃ n : ℕ} {x : ℕ → Site d} {a : Reader d (Fin n)}
    (h : ReaderAt m l o₁ o₂ o o' o₃ x a) (hl : 0 < l) (j : Fin d) :
    x (o + (l + 1) ^ (j : ℕ)) = a.grid (Pi.single j 1) := by
  rw [h.grid _ (Nat.pow_lt_pow_right (by omega) j.isLt), digit_pow_eq_single (by omega)]

/-! ### Values at an arbitrary placement -/

section Values

variable (p : unitInterval)

/-- The value of `massForm` is `z (1 - z) / (2 d)` for the two-point function `z` at the first two
labels. -/
theorem eval_massForm (o d' : ℕ) (x : ℕ → Site d) : (massForm o d').eval (pairReading p x) =
    twoPoint p (x o) (x (o + 1)) * (1 - twoPoint p (x o) (x (o + 1))) / (2 * d') := by
  simp [massForm]

/-- The value of `scaleForm` is the scale `w` of the phase test. -/
theorem eval_scaleForm (o : ℕ) (x : ℕ → Site d) : (scaleForm o d).eval (pairReading p x) =
    chainScale p (x o) (x (o + 1)) fun j => x (o + 2 + j) := by
  simp [scaleForm, chainScale, anchorMass, eval_massForm, chainStep, RatForm.eval_list_prod,
    List.map_map, Function.comp_def, List.prod_map_range]

/-- The value of `boundForm` is the right side of an inequality of the phase test. -/
theorem eval_boundForm (o j : ℕ) (x : ℕ → Site d) : (boundForm o d j).eval (pairReading p x) =
    chainBound p (x o) (x (o + 1)) (fun j => x (o + 2 + j)) j := by
  simp [boundForm, chainBound, anchorMass, eval_massForm, chainStep]

/-- The value of `pairLog i j` is the logarithmic distance. -/
theorem eval_pairLog_eq_logDist (i j : ℕ) (x : ℕ → Site d) :
    (pairLog i j).eval (pairReading p x) = logDist p (x i) (x j) :=
  eval_pairLog p x i j

variable {p}

/-- The value of `ratioForm` at the label of a site is the reading of the probe. -/
theorem ReaderAt.eval_ratioForm {m l o₁ o₂ o o' o₃ n : ℕ} {x : ℕ → Site d}
    {a : Reader d (Fin n)} (h : ReaderAt m l o₁ o₂ o o' o₃ x a) (i : Fin d) (v : ℕ) :
    (ratioForm o' i v).eval (pairReading p x) = a.ratio p i (x v) := by
  rw [ratioForm, RatForm.eval_div, eval_pairVar, eval_pairVar, h.probe, h.probe', Reader.ratio_def]

/-- A reading is defined at a positive bias. -/
theorem defined_ratioForm (hp : 0 < p) (o' i v : ℕ) (x : ℕ → Site d) :
    (ratioForm o' i v).Defined (pairReading p x) := by
  rw [ratioForm, RatForm.defined_div, eval_pairVar]
  exact ⟨defined_pairVar _ _ _, defined_pairVar _ _ _, (twoPoint_pos hp _ _).ne'⟩

/-- An increment is defined at a positive bias. -/
theorem defined_slopeForm (hp : 0 < p) (o o' l i j : ℕ) (x : ℕ → Site d) :
    (slopeForm o o' l i j).Defined (pairReading p x) :=
  RatForm.defined_sub.2 ⟨defined_ratioForm hp _ _ _ _, defined_ratioForm hp _ _ _ _⟩

/-- The value of `slopeForm` is the matrix of the increments. -/
theorem ReaderAt.eval_slopeForm {m l o₁ o₂ o o' o₃ n : ℕ} {x : ℕ → Site d} {a : Reader d (Fin n)}
    (h : ReaderAt m l o₁ o₂ o o' o₃ x a) (hp : 0 < p) (hl : 0 < l) (i j : Fin d) :
    (slopeForm o o' l i j).eval (pairReading p x) = a.slope p i j := by
  rw [slopeForm, RatForm.eval_sub (defined_ratioForm hp _ _ _ _) (defined_ratioForm hp _ _ _ _),
    h.eval_ratioForm, h.eval_ratioForm, h.grid_single hl, h.origin, Reader.slope_apply]

end Values

/-! ### Labels with special numbers -/

private theorem digit_one_eq_single [NeZero d] {n : ℕ} (hn : 1 < n) :
    (fun i : Fin d => digit n 1 i) = Pi.single 0 1 := by
  simpa using digit_pow_eq_single hn (0 : Fin d)

private theorem digit_two_eq_single [NeZero d] {n : ℕ} (hn : 2 < n) :
    (fun i : Fin d => digit n 2 i) = Pi.single 0 2 := by
  funext i
  have h₁ := fun i => congrFun (digit_one_eq_single (d := d) (by omega : 1 < n)) i
  have h₀ : digit n 1 0 = 1 := by simpa using h₁ 0
  have h := digit_add_pow (n := n) (k := 1) (j := 0) (by omega) i
  rw [pow_zero, one_add_one_eq_two] at h
  rw [h, h₁ i]
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    simp [hi, hi']

section Labels

variable {m o : ℕ} {x : ℕ → Site d}

/-- The label `X_e`. -/
theorem ClockAt.grid_one [NeZero d] {c : Clock d} (h : ClockAt m o x c) (hm : 0 < m) :
    x (o + 1) = c.grid (Pi.single 0 1) := by
  rw [h.grid 1 (Nat.one_lt_pow (NeZero.ne d) (by omega)), digit_one_eq_single (by omega)]

/-- The label `X_{2 e}`. -/
theorem ClockAt.grid_two [NeZero d] {c : Clock d} (h : ClockAt m o x c) (hm : 2 ≤ m) :
    x (o + 2) = c.grid (Pi.single 0 2) := by
  rw [h.grid 2 ((by omega : 2 < m + 1).trans_le (Nat.le_self_pow (NeZero.ne d) _)),
    digit_two_eq_single (by omega)]

end Labels

/-! ### Values at the labels of a clock and of a reader -/

section Values

variable {p : unitInterval} {m l o o₁ o₂ o₃ o' n : ℕ} {x : ℕ → Site d} {c : Clock d}

/-- The value of `unitForm` is the unit of the clock. -/
theorem ClockAt.eval_unitForm [NeZero d] (h : ClockAt m o x c) (hm : 0 < m) :
    (unitForm o d m).eval (pairReading p x) = c.unit p := by
  rw [unitForm, LogForm.eval_sub, eval_pairLog_eq_logDist, eval_pairLog_eq_logDist, h.grid_zero,
    h.grid_one hm, Clock.unit_def]
  have h₁ := h.sensor 0 0 two_pos
  rw [Fin.val_zero, pow_zero] at h₁
  rw [h₁]

/-- The value of `timeForm` is the time of the clock. -/
theorem ClockAt.eval_timeForm [NeZero d] (h : ClockAt m o x c) (hm : 2 ≤ m) :
    (timeForm o).eval (pairReading p x) = c.time p := by
  rw [timeForm, LogForm.eval_sub, LogForm.eval_smul, eval_pairLog_eq_logDist,
    eval_pairLog_eq_logDist, h.grid_zero, h.grid_one (by omega), h.grid_two hm, Clock.time_def,
    Rat.cast_ofNat]

/-- The value of the comparison `ℓ(X_0, X_z) < 2 d m R`. -/
theorem ClockAt.eval_spreadForm [NeZero d] (h : ClockAt m o x c) (hm : 0 < m) {k : ℕ}
    (hk : k < (m + 1) ^ d) : (spreadForm o d m k).eval (pairReading p x) =
      2 * d * m * c.unit p - logDist p (c.grid 0) (c.grid fun i => digit (m + 1) k i) := by
  rw [spreadForm, LogForm.eval_sub, LogForm.eval_smul, eval_pairLog_eq_logDist, h.eval_unitForm hm,
    h.grid_zero, h.grid k hk]
  push_cast
  rfl

/-- The value of the error of a sensor. -/
theorem ClockAt.eval_sensorForm [NeZero d] (h : ClockAt m o x c) (hm : 0 < m) {k s : ℕ}
    (hk : k < (m + 1) ^ d) (hs : s < 2) (i : Fin d) :
    (sensorForm o d m k i s).eval (pairReading p x) =
      logDist p (c.sensor i ((-1) ^ s)) (c.grid fun i => digit (m + 1) k i) -
        logDist p (c.sensor i ((-1) ^ s)) (c.grid 0) -
          ((((-1) ^ s : ℤˣ) : ℤ) : ℝ) * c.unit p * digit (m + 1) k i := by
  have hsign : (1 - 2 * s : ℤ) = (((-1) ^ s : ℤˣ) : ℤ) := by interval_cases s <;> simp
  rw [sensorForm, LogForm.eval_sub, LogForm.eval_sub, LogForm.eval_smul, eval_pairLog_eq_logDist,
    eval_pairLog_eq_logDist, h.eval_unitForm hm, h.grid_zero, h.grid k hk, h.sensor i s hs, hsign,
    Int.cast_mul, Rat.cast_mul, Rat.cast_intCast, Int.cast_natCast, Rat.cast_natCast]
  ring

variable {a : Reader d (Fin n)}

/-- The matrix of the values of the increments is the matrix `A` of the reader. -/
theorem ReaderAt.evalMatrix_slopeForm (h : ReaderAt m l o₁ o₂ o o' o₃ x a) (hp : 0 < p)
    (hl : 0 < l) : evalMatrix d (slopeForm o o' l) (pairReading p x) = a.slope p := by
  ext i j
  rw [evalMatrix_apply, h.eval_slopeForm hp hl]

/-- The inverse matrix is defined exactly if the determinant of the increments is nonzero. -/
theorem ReaderAt.defined_invForm (h : ReaderAt m l o₁ o₂ o o' o₃ x a) (hp : 0 < p) (hl : 0 < l)
    (i j : ℕ) : (invForm d (slopeForm o o' l) i j).Defined (pairReading p x) ↔
      (a.slope p).det ≠ 0 := by
  rw [Percolation.defined_invForm, h.evalMatrix_slopeForm hp hl]
  exact and_iff_right fun i _ j _ => defined_slopeForm hp _ _ _ _ _ _

/-- The value of an entry of the inverse matrix. -/
theorem ReaderAt.eval_invForm (h : ReaderAt m l o₁ o₂ o o' o₃ x a) (hp : 0 < p) (hl : 0 < l)
    (i j : Fin d) : (invForm d (slopeForm o o' l) i j).eval (pairReading p x) =
      (a.slope p)⁻¹ i j := by
  rw [Percolation.eval_invForm (fun i _ j _ => defined_slopeForm hp _ _ _ _ _ _),
    h.evalMatrix_slopeForm hp hl]

/-- The error of the affine approximation of a reading. -/
theorem ReaderAt.eval_fit (h : ReaderAt m l o₁ o₂ o o' o₃ x a) (hp : 0 < p) (hl : 0 < l) {k : ℕ}
    (hk : k < (l + 1) ^ d) (i : Fin d) :
    (ratioForm o' i (o + k) - ratioForm o' i (o + 0) - ((List.range d).map fun j =>
      slopeForm o o' l i j * .const (digit (l + 1) k j)).sum).eval (pairReading p x) =
      a.ratio p i (a.grid fun i => digit (l + 1) k i) - a.ratio p i a.origin -
        ∑ j : Fin d, a.slope p i j * digit (l + 1) k j := by
  have hd : ∀ j < d, (slopeForm o o' l i j * .const (digit (l + 1) k j)).Defined
      (pairReading p x) := fun j _ =>
    RatForm.defined_mul.2 ⟨defined_slopeForm hp _ _ _ _ _ _, RatForm.defined_const _⟩
  rw [RatForm.eval_sub (RatForm.defined_sub.2
      ⟨defined_ratioForm hp _ _ _ _, defined_ratioForm hp _ _ _ _⟩)
      (RatForm.defined_list_sum.2 (by simpa using hd)),
    RatForm.eval_sub (defined_ratioForm hp _ _ _ _) (defined_ratioForm hp _ _ _ _),
    RatForm.eval_sum_range hd, sum_range, h.eval_ratioForm, h.eval_ratioForm, h.grid k hk, h.origin]
  simp only [RatForm.eval_mul, h.eval_slopeForm hp hl, RatForm.eval_const, Rat.cast_natCast]

/-- The value of an unknown is defined if the determinant of the increments is nonzero. -/
theorem ReaderAt.defined_valueForm (h : ReaderAt m l o₁ o₂ o o' o₃ x a) (hp : 0 < p) (hl : 0 < l)
    (hdet : (a.slope p).det ≠ 0) (j : ℕ) :
    (valueForm o o' o₃ d l j).Defined (pairReading p x) := by
  simp only [valueForm, RatForm.defined_list_sum, List.forall_mem_map, RatForm.defined_mul,
    RatForm.defined_sub, h.defined_invForm hp hl]
  exact fun i _ => ⟨hdet, defined_ratioForm hp _ _ _ _, defined_ratioForm hp _ _ _ _⟩

/-- The value of `valueForm` is the value that the reader assigns to an unknown. -/
theorem ReaderAt.eval_valueForm [NeZero d] (h : ReaderAt m l o₁ o₂ o o' o₃ x a) (hp : 0 < p)
    (hl : 0 < l) (hdet : (a.slope p).det ≠ 0) (j : Fin n) :
    (valueForm o o' o₃ d l j).eval (pairReading p x) = a.value p j := by
  have hd := RatForm.defined_list_sum.1 (h.defined_valueForm hp hl hdet j)
  rw [valueForm, RatForm.eval_sum_range (by simpa using hd), sum_range, Reader.value_def,
    Matrix.mulVec, dotProduct]
  refine sum_congr rfl fun i _ => ?_
  have h₀ := h.eval_invForm hp hl 0 i
  rw [Fin.val_zero] at h₀
  rw [RatForm.eval_mul, h₀, RatForm.eval_sub (defined_ratioForm hp _ _ _ _)
    (defined_ratioForm hp _ _ _ _), h.eval_ratioForm, h.eval_ratioForm, h.var, h.origin]

end Values

end Percolation.Lattice
