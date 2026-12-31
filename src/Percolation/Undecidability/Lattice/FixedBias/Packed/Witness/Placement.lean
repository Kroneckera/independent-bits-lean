/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.FixedBias.Packed.AxialMixed
public import Percolation.Undecidability.Lattice.FixedBias.Packed.Eval

/-!
# The axial placement of a solution

Place the stations on rays and the unknowns in blocks of coordinates. Compute the limits
of the reference response, calibration and coordinate readings at a fixed mark.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Percolation.Lattice.Packed

variable {d : ℕ} {K : Site d → ℝ}

/-- The kernel has the same value at equal distances along all positive axes. -/
theorem kernel_nsmul_step_eq (E : KernelExpansion d K) (n : ℕ) (i j : Fin d) :
    K (n • step i) = K (n • step j) := by
  have h := E.signedPerm (Equiv.swap i j) 1 (n • step i)
  rw [map_nsmul, signedPerm_step] at h
  simpa using h.symm

/-- Finite tests eventually fit a budget if their limiting squares fit strict bounds. -/
private theorem eventually_acceptsWithin_of_bound {V : Type*} {L : List (RatForm V)}
    {ν : ℕ → V → ℝ} {bound : RatForm V → ℝ} {c : ℝ} (hc : 0 < c)
    (hmem : ∀ u ∈ L, (∀ᶠ n in atTop, u.Defined (ν n)) ∧
      ∃ a : ℝ, Tendsto (fun n => u.eval (ν n)) atTop (𝓝 a) ∧ a ^ 2 < bound u)
    (hsum : (L.map bound).sum ≤ c) :
    ∀ᶠ n in atTop, AcceptsWithin c L (ν n) := by
  have hev : ∀ u ∈ L, ∀ᶠ n in atTop, u.Defined (ν n) ∧ u.eval (ν n) ^ 2 < bound u := fun u hu => by
    obtain ⟨hd, a, hlim, hlt⟩ := hmem u hu
    exact hd.and ((hlim.pow 2).eventually (gt_mem_nhds hlt))
  have hall : ∀ᶠ n in atTop, ∀ u ∈ L, u.Defined (ν n) ∧ u.eval (ν n) ^ 2 < bound u := by
    simpa using (L.finite_toSet.eventually_all (l := atTop)
      (p := fun u n => u.Defined (ν n) ∧ u.eval (ν n) ^ 2 < bound u)).2 hev
  filter_upwards [hall] with n hn
  refine ⟨fun u hu => (hn u hu).1, ?_⟩
  cases L with
  | nil => simpa using hc
  | cons u₀ L' =>
    exact (List.sum_lt_sum (fun u => u.eval (ν n) ^ 2) bound
      (fun u hu => (hn u hu).2.le) ⟨u₀, List.mem_cons_self .., (hn u₀ (List.mem_cons_self ..)).2⟩
      ).trans_le hsum

/-- Uniform slack in the limiting readings suffices for eventual acceptance. -/
theorem eventually_acceptsWithin_const_bound {V : Type*} {L : List (RatForm V)}
    {ν : ℕ → V → ℝ} {ε c : ℝ} (hc : 0 < c)
    (hmem : ∀ u ∈ L, (∀ᶠ n in atTop, u.Defined (ν n)) ∧
      ∃ a : ℝ, Tendsto (fun n => u.eval (ν n)) atTop (𝓝 a) ∧ |a| < ε)
    (hlen : (L.length : ℝ) * ε ^ 2 ≤ c) :
    ∀ᶠ n in atTop, AcceptsWithin c L (ν n) := by
  refine eventually_acceptsWithin_of_bound (bound := fun _ => ε ^ 2) hc (fun u hu => ?_) ?_
  · obtain ⟨hd, a, hlim, hlt⟩ := hmem u hu
    refine ⟨hd, a, hlim, ?_⟩
    rw [← sq_abs a]
    exact pow_lt_pow_left₀ hlt (abs_nonneg a) (by norm_num)
  · simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul] using hlen

/-- Canonical axial witness placement at scale `n` for a positive integer solution `sol`. -/
def axialWitness (param : PackedParam) (d r : ℕ) (hd : 2 ≤ d) (hr : 2 ≤ r) (hrd : r ≤ d)
    (sol : ℕ → ℕ) (n : ℕ) (u : ℕ) : Site d :=
  if u = 0 then 0
  else if h1 : u < 1 + r then
    n • step ⟨u - 1, by omega⟩
  else if h2 : u < 1 + 2 * r then
    n • step ⟨basePerm r (u - (1 + r)), (basePerm_lt hr (by omega)).trans_le hrd⟩ +
      step ⟨u - (1 + r), by omega⟩
  else if r = 3 ∧ u = zStarLabel r then
    n • step (axis₀ hd) + step (axis₁ hd)
  else if r < d ∧ u = bPosLabel r then
    param.boxL • step (axis₀ hd) + param.boxL • step (axis₁ hd)
  else if r < d ∧ u = bNegLabel r then
    -(param.boxL • step (axis₀ hd) + param.boxL • step (axis₁ hd))
  else if markStart d r ≤ u then
    ∑ j : Fin r, (sol ((u - markStart d r) * r + j.val) : ℤ) • step (j.castLE hrd)
  else 0

/-- The anchor is at the origin. -/
theorem axialWitness_zero (param : PackedParam) (hd : 2 ≤ d) {r : ℕ} (hr : 2 ≤ r)
    (hrd : r ≤ d) (sol : ℕ → ℕ) (n : ℕ) :
    axialWitness param d r hd hr hrd sol n 0 = 0 := by
  simp [axialWitness]

/-- Station `i` lies at distance `n` on axis `i`. -/
theorem axialWitness_yLabel (param : PackedParam) (hd : 2 ≤ d) {r : ℕ} (hr : 2 ≤ r)
    (hrd : r ≤ d) (sol : ℕ → ℕ) (n : ℕ) {i : ℕ} (hi : i < r) :
    axialWitness param d r hd hr hrd sol n (yLabel i) = n • step ⟨i, hi.trans_le hrd⟩ := by
  unfold axialWitness yLabel
  have h1 : 1 + i ≠ 0 := by omega
  have h2 : 1 + i < 1 + r := by omega
  simp only [h1, ↓reduceIte, h2, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- Step mark `i` is one step along axis `i` from its base station. -/
theorem axialWitness_zLabel (param : PackedParam) (hd : 2 ≤ d) {r : ℕ} (hr : 2 ≤ r)
    (hrd : r ≤ d) (sol : ℕ → ℕ) (n : ℕ) {i : ℕ} (hi : i < r) :
    axialWitness param d r hd hr hrd sol n (zLabel r i) =
      n • step ⟨basePerm r i, (basePerm_lt hr hi).trans_le hrd⟩ + step ⟨i, hi.trans_le hrd⟩ := by
  unfold axialWitness zLabel
  have h0 : 1 + r + i ≠ 0 := by omega
  have h1 : ¬(1 + r + i < 1 + r) := by omega
  have h2 : 1 + r + i < 1 + 2 * r := by omega
  simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- For the three-cycle the extra step starts at station zero. -/
theorem axialWitness_zStarLabel (param : PackedParam) (hd : 2 ≤ d) {r : ℕ} (hr : 2 ≤ r)
    (hrd : r ≤ d) (sol : ℕ → ℕ) (n : ℕ) (h3 : r = 3) :
    axialWitness param d r hd hr hrd sol n (zStarLabel r) =
      n • step (axis₀ hd) + step (axis₁ hd) := by
  subst h3
  simp [axialWitness, zStarLabel]

/-- The calibration step always starts at station zero and points along axis one. -/
private lemma axialWitness_jLabel (param : PackedParam) (hd : 2 ≤ d) {r : ℕ} (hr : 2 ≤ r)
    (hrd : r ≤ d) (sol : ℕ → ℕ) (n : ℕ) :
    axialWitness param d r hd hr hrd sol n (jLabel r) =
      n • step (axis₀ hd) + step (axis₁ hd) := by
  unfold jLabel
  split_ifs with h3
  · exact axialWitness_zStarLabel param hd hr hrd sol n h3
  · rw [axialWitness_zLabel param hd hr hrd sol n (by omega : 1 < r)]
    have hbp : basePerm r 1 = 0 := by unfold basePerm; simp [h3]
    simp only [hbp]

/-- The positive auxiliary mark lies on the diagonal of the first two axes. -/
theorem axialWitness_bPosLabel (param : PackedParam) (hd : 2 ≤ d) {r : ℕ} (hr : 2 ≤ r)
    (hrd : r ≤ d) (sol : ℕ → ℕ) (n : ℕ) (hlt : r < d) :
    axialWitness param d r hd hr hrd sol n (bPosLabel r) =
      param.boxL • step (axis₀ hd) + param.boxL • step (axis₁ hd) := by
  have h0 : bPosLabel r ≠ 0 := by unfold bPosLabel; omega
  have h1 : ¬(bPosLabel r < 1 + r) := by unfold bPosLabel; omega
  have h2 : ¬(bPosLabel r < 1 + 2 * r) := by unfold bPosLabel; omega
  have h3 : ¬(r = 3 ∧ bPosLabel r = zStarLabel r) := by
    unfold bPosLabel zStarLabel; rintro ⟨rfl, h⟩; simp at h
  unfold axialWitness
  simp only [h0, h1, h2, h3, hlt, ↓reduceIte, ↓reduceDIte, and_self]

/-- The negative auxiliary mark is the opposite diagonal point. -/
theorem axialWitness_bNegLabel (param : PackedParam) (hd : 2 ≤ d) {r : ℕ} (hr : 2 ≤ r)
    (hrd : r ≤ d) (sol : ℕ → ℕ) (n : ℕ) (hlt : r < d) :
    axialWitness param d r hd hr hrd sol n (bNegLabel r) =
      -(param.boxL • step (axis₀ hd) + param.boxL • step (axis₁ hd)) := by
  have h0 : bNegLabel r ≠ 0 := by unfold bNegLabel bPosLabel; omega
  have h1 : ¬(bNegLabel r < 1 + r) := by unfold bNegLabel bPosLabel; omega
  have h2 : ¬(bNegLabel r < 1 + 2 * r) := by unfold bNegLabel bPosLabel; omega
  have h3 : ¬(r = 3 ∧ bNegLabel r = zStarLabel r) := by
    unfold bNegLabel bPosLabel zStarLabel; rintro ⟨rfl, h⟩; simp at h
  have h4 : bNegLabel r ≠ bPosLabel r := by unfold bNegLabel; omega
  unfold axialWitness
  simp only [h0, h1, h2, h3, h4, hlt, ↓reduceIte, ↓reduceDIte, and_false, and_self]

/-- A variable mark contains one consecutive block of the solution. -/
theorem axialWitness_markLabel (param : PackedParam) (hd : 2 ≤ d) {r : ℕ} (hr : 2 ≤ r)
    (hrd : r ≤ d) (sol : ℕ → ℕ) (n k : ℕ) :
    axialWitness param d r hd hr hrd sol n (markLabel d r k) =
      ∑ j : Fin r, (sol (k * r + j.val) : ℤ) • step (j.castLE hrd) := by
  have h0 : markLabel d r k ≠ 0 := by unfold markLabel markStart; omega
  have h1 : ¬(markLabel d r k < 1 + r) := by unfold markLabel markStart; omega
  have h2 : ¬(markLabel d r k < 1 + 2 * r) := by unfold markLabel markStart; omega
  have h3 : ¬(r = 3 ∧ markLabel d r k = zStarLabel r) := by
    unfold markLabel markStart zStarLabel; rintro ⟨rfl, h⟩; simp at h; omega
  have h4 : ¬(r < d ∧ markLabel d r k = bPosLabel r) := by
    unfold markLabel markStart bPosLabel; rintro ⟨hlt, h⟩; simp [hlt] at h; omega
  have h5 : ¬(r < d ∧ markLabel d r k = bNegLabel r) := by
    unfold markLabel markStart bNegLabel bPosLabel; rintro ⟨hlt, h⟩; simp [hlt] at h; omega
  have h6 : markStart d r ≤ markLabel d r k := by unfold markLabel; omega
  unfold axialWitness
  simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte, ↓reduceDIte]
  simp only [markLabel, Nat.add_sub_cancel_left]

/-- Coordinate `i` in block `k` stores the unknown with index `k * r + i`. -/
theorem axialWitness_markLabel_apply (param : PackedParam) (hd : 2 ≤ d) {r : ℕ}
    (hr : 2 ≤ r) (hrd : r ≤ d) (sol : ℕ → ℕ) (n k : ℕ) {i : ℕ} (hi : i < r) :
    axialWitness param d r hd hr hrd sol n (markLabel d r k) ⟨i, hi.trans_le hrd⟩ =
      (sol (k * r + i) : ℤ) := by
  rw [axialWitness_markLabel, Finset.sum_apply, Finset.sum_eq_single ⟨i, hi⟩]
  · simp
  · intro j _ hji
    have hne : (⟨i, hi.trans_le hrd⟩ : Fin d) ≠ (j.castLE hrd) := fun h =>
      hji (Fin.ext (congrArg Fin.val h).symm)
    simp [step_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Limit of `n * q_i(u)` along `axialWitness` when `w n u = X` is constant in `n`. -/
theorem tendsto_witness_qForm (hd : 2 ≤ d) (E : KernelExpansion d K) {r : ℕ} (hr : 2 ≤ r)
    (hrd : r ≤ d) (param : PackedParam) (sol : ℕ → ℕ) {i u : ℕ} (hi : i < r) (X : Site d)
    (hu_eq : ∀ n, axialWitness param d r hd hr hrd sol n u = X)
    (huz : u ≠ zLabel r i) (huy : u ≠ yLabel (basePerm r i)) :
    (∀ n, (qForm r i u).Defined (pairReadingK K (axialWitness param d r hd hr hrd sol n))) ∧
    Tendsto (fun n : ℕ =>
      (n : ℝ) * (qForm r i u).eval (pairReadingK K (axialWitness param d r hd hr hrd sol n)))
      atTop (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
        ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] *
        (1 / 2 - (X ⟨i, hi.trans_le hrd⟩ : ℝ)))) := by
  let ν : ℕ → ℕ × ℕ → ℝ := fun n => pairReadingK K (axialWitness param d r hd hr hrd sol n)
  let e0 : Fin d → ℝ := Pi.single (axis₀ hd) 1
  let e1 : Fin d → ℝ := Pi.single (axis₁ hd) 1
  let κ : ℝ := iteratedFDeriv ℝ 2 E.norm e1 ![e0, e0]
  have hdef : ∀ n, (qForm r i u).Defined (ν n) := fun n => defined_qForm E _ huy
  refine ⟨hdef, ?_⟩
  let piFin : Fin d := ⟨basePerm r i, (basePerm_lt hr hi).trans_le hrd⟩
  let iFin : Fin d := ⟨i, hi.trans_le hrd⟩
  have hne : piFin ≠ iFin := fun h => basePerm_ne hi (congrArg Fin.val h)
  have hκ_eq : iteratedFDeriv ℝ 2 E.norm (Pi.single piFin 1) ![Pi.single iFin 1, Pi.single iFin 1] =
      κ := E.norm_hessian_single_eq hne (by simp [Fin.ext_iff])
  have hlim := tendsto_scaled_step_response E hne X
  rw [hκ_eq] at hlim
  refine hlim.congr fun n => ?_
  have hev : (qForm r i u).eval (ν n) =
      1 - K (n • step piFin + step iFin - X) / K (n • step piFin - X) := by
    rw [eval_qForm E _ huz huy, hu_eq n, axialWitness_zLabel param hd hr hrd sol n hi,
      axialWitness_yLabel param hd hr hrd sol n (basePerm_lt hr hi)]
  rw [hev]

/-- Limit of `n * sForm r` along `axialWitness`. -/
theorem tendsto_witness_sForm (hd : 2 ≤ d) (E : KernelExpansion d K) {r : ℕ} (hr : 2 ≤ r)
    (hrd : r ≤ d) (param : PackedParam) (sol : ℕ → ℕ) :
    (∀ n, (sForm r).Defined (pairReadingK K (axialWitness param d r hd hr hrd sol n))) ∧
    Tendsto (fun n : ℕ =>
      (n : ℝ) * (sForm r).eval (pairReadingK K (axialWitness param d r hd hr hrd sol n)))
      atTop (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
        ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1])) := by
  let ν : ℕ → ℕ × ℕ → ℝ := fun n => pairReadingK K (axialWitness param d r hd hr hrd sol n)
  have hdef : ∀ n, (sForm r).Defined (ν n) := fun n => defined_sForm E _ hr
  refine ⟨hdef, ?_⟩
  have h01 := axis₀_ne_axis₁ hd
  refine tendsto_scaled_calibration hd E hr tendsto_natCast_atTop_atTop ?_ ?_ ?_ ?_
  · refine (tendsto_axis (axis₀ hd)).congr fun n => ?_
    rw [axialWitness_yLabel param hd hr hrd sol n (i := 0) (by omega)]
    rfl
  · refine (tendsto_axis (axis₁ hd)).congr fun n => ?_
    rw [axialWitness_yLabel param hd hr hrd sol n (i := 1) (by omega)]
    rfl
  · intro n
    have hbp0 : basePerm r 0 = 1 := basePerm_zero r
    rw [axialWitness_zLabel param hd hr hrd sol n (i := 0) (by omega),
      axialWitness_yLabel param hd hr hrd sol n (i := 1) (by omega)]
    simp only [hbp0, add_sub_cancel_left]
  · intro n
    rw [axialWitness_jLabel param hd hr hrd sol n,
      axialWitness_yLabel param hd hr hrd sol n (i := 0) (by omega), add_sub_cancel_left]

/-- Limit of `zForm r i u` along `axialWitness` for a fixed label `u`. -/
theorem tendsto_witness_zForm (hd : 2 ≤ d) (E : KernelExpansion d K) {r : ℕ} (hr : 2 ≤ r)
    (hrd : r ≤ d) (param : PackedParam) (sol : ℕ → ℕ) {i u : ℕ} (hi : i < r) (X : Site d)
    (hu_eq : ∀ n, axialWitness param d r hd hr hrd sol n u = X)
    (huz : u ≠ zLabel r i) (huy : u ≠ yLabel (basePerm r i)) :
    (∀ᶠ n in atTop,
      (zForm r i u).Defined (pairReadingK K (axialWitness param d r hd hr hrd sol n))) ∧
    Tendsto (fun n : ℕ =>
      (zForm r i u).eval (pairReadingK K (axialWitness param d r hd hr hrd sol n)))
      atTop (𝓝 (X ⟨i, hi.trans_le hrd⟩ : ℝ)) := by
  let ν : ℕ → ℕ × ℕ → ℝ := fun n => pairReadingK K (axialWitness param d r hd hr hrd sol n)
  obtain ⟨_, _, _, hκ_pos, _⟩ := calibration_bounds hd E
  have hqX := tendsto_witness_qForm hd E hr hrd param sol hi X hu_eq huz huy
  have hq0 := tendsto_witness_qForm hd E hr hrd param sol hi 0
    (fun n => axialWitness_zero param hd hr hrd sol n)
    (by unfold zLabel; omega) (by unfold yLabel; omega)
  simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at hq0
  have hq0_pos : ∀ᶠ n in atTop, 0 < (qForm r i 0).eval (ν n) := by
    filter_upwards [eventually_ge_atTop 1,
      hq0.2.eventually (lt_mem_nhds (by positivity : 0 < iteratedFDeriv ℝ 2 E.norm
        (Pi.single (axis₁ hd) 1) ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] *
        (1 / 2)))] with n hn hpos
    have hnp : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    exact pos_of_mul_pos_right hpos hnp.le
  have hdef : ∀ᶠ n in atTop, (zForm r i u).Defined (ν n) := by
    filter_upwards [hq0_pos] with n hpos
    simp only [zForm, RatForm.defined_mul, RatForm.defined_const, RatForm.defined_sub,
      RatForm.defined_one, RatForm.defined_div, true_and]
    exact ⟨hqX.1 n, hq0.1 n, hpos.ne'⟩
  refine ⟨hdef, ?_⟩
  have hdiv : Tendsto (fun n : ℕ => (qForm r i u).eval (ν n) / (qForm r i 0).eval (ν n)) atTop
      (𝓝 (1 - 2 * (X ⟨i, hi.trans_le hrd⟩ : ℝ))) := by
    have h1 := hqX.2.div hq0.2 (by positivity)
    have hlim_eq : iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
          ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] *
          (1 / 2 - (X ⟨i, hi.trans_le hrd⟩ : ℝ)) /
        (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
          ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] * (1 / 2)) =
        1 - 2 * (X ⟨i, hi.trans_le hrd⟩ : ℝ) := by
      field_simp [hκ_pos.ne']
    rw [hlim_eq] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnp : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    exact mul_div_mul_left _ _ hnp
  have hfin := ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (1 - (1 - 2 * (X ⟨i, hi.trans_le hrd⟩ : ℝ))) =
      (X ⟨i, hi.trans_le hrd⟩ : ℝ) := by
    ring
  rw [hval] at hfin
  refine hfin.congr' ?_
  filter_upwards [hq0_pos] with n hpos
  exact (eval_zForm E _ huy hpos.ne').symm

/-- Limit of `W_{ii}` (diagonal cross response) along `axialWitness`. -/
theorem tendsto_witness_diagonal (hd : 2 ≤ d) (E : KernelExpansion d K)
    {a b : Fin d} (hab : a ≠ b) :
    Tendsto (fun n : ℕ => K (n • step a + step b - n • step b) / K (n • step a - n • step b))
      atTop
        (𝓝 (Real.exp (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2))) := by
  have hlog : Tendsto (fun n : ℕ =>
      Real.log (K (n • step a + step b - n • step b) / K (n • step a - n • step b))) atTop
      (𝓝 (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2)) := by
    have h := tendsto_log_ratio_of_direction E (f := step b) tendsto_natCast_atTop_atTop
      (single_sub_single_ne_zero hab) (tendsto_diagonal a b)
    have hvec : (fun k => (step b k : ℝ)) = Pi.single b 1 := by
      change siteVec (step b) = _
      simpa using siteVec_nsmul_step 1 b
    rw [hvec, E.fderiv_norm_sub_single_right hab, neg_neg,
      E.norm_sub_single_eq hab (k := axis₀ hd) (l := axis₁ hd) (axis₀_ne_axis₁ hd)] at h
    exact h.congr fun n => by rw [show n • step a - n • step b + step b =
      n • step a + step b - n • step b by abel]
  exact ((Real.continuous_exp.tendsto _).comp hlog).congr fun n =>
    Real.exp_log (div_pos (E.pos _) (E.pos _))

/-- Limit of `n * (K(n e_a + e_c - n e_b) / K(n e_a - n e_b) - 1)` for distinct `a, b, c`. -/
theorem tendsto_witness_off_diagonal (E : KernelExpansion d K)
    {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      (K (n • step a + step c - n • step b) / K (n • step a - n • step b) - 1)) atTop
      (𝓝 (-iteratedFDeriv ℝ 2 E.norm (Pi.single a 1 - Pi.single b 1)
        ![Pi.single c 1, Pi.single c 1] / 2)) := by
  have h := tendsto_transverse_fixed E (k := c) (a := 0) (norm_sub_axes hab)
    (by simp [hac.symm, hbc.symm]) (tendsto_diagonal a b)
    (fun n => by simp [step_of_ne hac.symm, step_of_ne hbc.symm])
  rw [zero_add, mul_one_div, ← neg_div] at h
  exact h.congr fun n => by rw [show n • step a - n • step b + step c =
    n • step a + step c - n • step b by abel]

end Percolation.Lattice.Packed
