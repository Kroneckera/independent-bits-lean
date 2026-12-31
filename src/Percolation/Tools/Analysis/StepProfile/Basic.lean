/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Sort

/-!
# Monotone step profiles and discrete laws

A finite partition into open cells suffices for the moment and ordered-increment formulas.
Knot values do not enter the discrete push-forward law.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped Topology

namespace Percolation

/-- A nondecreasing finite step profile on `[0, 1]` with values in `[0, 1]`. -/
def IsStepProfile (x : ℝ → ℝ) : Prop :=
  MonotoneOn x (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ Icc (0 : ℝ) 1) ∧
  ∃ (m : ℕ) (a : Fin (m + 1) → ℝ) (v : Fin m → ℝ),
    a 0 = 0 ∧ a (Fin.last m) = 1 ∧ StrictMono a ∧
    ∀ j : Fin m, ∀ t ∈ Ioo (a j.castSucc) (a j.succ), x t = v j

/-- The increasing midpoint step profile `X_k` with values `(j + 1 / 2) / k` on
`[j / k, (j + 1) / k)`. -/
noncomputable def midpointProfile (k : ℕ) (t : ℝ) : ℝ :=
  if t < 0 then 0
  else if 1 ≤ t then 1
  else ((⌊(k : ℝ) * t⌋₊ : ℝ) + 1 / 2) / (k : ℝ)

/-- Right-continuous distribution function `F(t) = ∑_{a ∈ S, a ≤ t} w a` of a finitely supported
measure on `[0, 1]`. -/
noncomputable def discreteCDF (S : Finset ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ a ∈ S, if a ≤ t then w a else 0

/-- The distribution function of the uniform midpoint law on `{(i + 1 / 2) / k | 0 ≤ i < k}`. -/
noncomputable def midpointCDF (k : ℕ) (t : ℝ) : ℝ :=
  discreteCDF ((Finset.range k).image fun i : ℕ => ((i : ℝ) + 1 / 2) / (k : ℝ))
    (fun _ => 1 / (k : ℝ)) t

/-- Distribution function of a step profile `x` under Lebesgue measure on `[0, 1]`. -/
noncomputable def stepCDF (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  volume.real {u ∈ Icc (0 : ℝ) 1 | x u ≤ t}

/-- The first ordered increment `∫_{0 < u < v < 1} (x(v) - x(u)) du dv`. -/
noncomputable def orderedInc1 (x : ℝ → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, ∫ v in u..1, (x v - x u)

/-- The cubic ordered increment `∫_{0 < u < v < 1} (x(v)-x(u))(y(v)-y(u))(z(v)-z(u)) du dv`. -/
noncomputable def orderedInc3 (x y z : ℝ → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, ∫ v in u..1, (x v - x u) * (y v - y u) * (z v - z u)

/-- The primitive contrast `T_j(g) = -∫_{0 < u < v < 1} g(u) g(v) (x_j(v) - x_j(u)) du dv`. -/
noncomputable def primitiveContrast (xj g : ℝ → ℝ) : ℝ :=
  -(∫ u in (0 : ℝ)..1, ∫ v in u..1, g u * g v * (xj v - xj u))

/-- Symmetry of `orderedInc3` in its first two arguments. -/
theorem orderedInc3_comm_left (a b c : ℝ → ℝ) : orderedInc3 a b c = orderedInc3 b a c := by
  unfold orderedInc3
  refine intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun v _ => ?_
  ring

/-- Symmetry of `orderedInc3` in its last two arguments. -/
theorem orderedInc3_comm_right (a b c : ℝ → ℝ) : orderedInc3 a b c = orderedInc3 a c b := by
  unfold orderedInc3
  refine intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun v _ => ?_
  ring

/-- Gluing of a piecewise constant function: the integral over one piece. -/
theorem grid_intervalIntegrable_of_const {φ : ℝ → ℝ} {a b w : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, φ t = w) : IntervalIntegrable φ volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact (integrableOn_const (by finiteness)).congr_fun (fun t ht => (h t ht).symm) measurableSet_Ioo

/-- The integral of a function equal to a constant on an open interval. -/
theorem grid_integral_of_const {φ : ℝ → ℝ} {a b w : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, φ t = w) : ∫ t in a..b, φ t = (b - a) * w := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun t ht => h t ht)]
  simp [Measure.real, Real.volume_Ioo, hab, mul_comm]

/-- On the unit interval the profile is nondecreasing. -/
theorem IsStepProfile.monotoneOn {x : ℝ → ℝ} (hx : IsStepProfile x) :
    MonotoneOn x (Icc 0 1) := hx.1

/-- A step profile takes the unit interval into itself. -/
theorem IsStepProfile.mapsTo {x : ℝ → ℝ} (hx : IsStepProfile x) :
    MapsTo x (Icc 0 1) (Icc 0 1) := fun _ ht => hx.2.1 _ ht

/-- A step profile is integrable over the unit interval. -/
theorem IsStepProfile.intervalIntegrable {x : ℝ → ℝ} (hx : IsStepProfile x) :
    IntervalIntegrable x volume 0 1 :=
  (hx.monotoneOn.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable

/-- The integral of `g ∘ x` over `[A i, 1]` is the sum over the knot pieces `k ∈ [i, m)`. -/
theorem integral_Ico_pieces {x : ℝ → ℝ} {A V : ℕ → ℝ} {m : ℕ} (g : ℝ → ℝ) {i : ℕ}
    (hi : i ≤ m) (hA1 : A m = 1) (hAI : ∀ k ≤ m, A k ∈ Icc (0 : ℝ) 1)
    (hAlt : ∀ k < m, A k < A (k + 1))
    (hpiece : ∀ k < m, ∀ u ∈ Ioo (A k) (A (k + 1)), x u = V k)
    (hint : IntervalIntegrable (fun u => g (x u)) volume 0 1) :
    ∫ u in A i..1, g (x u) = ∑ k ∈ Finset.Ico i m, (A (k + 1) - A k) * g (V k) := by
  have hsub : ∀ k ∈ Set.Ico i m,
      IntervalIntegrable (fun u => g (x u)) volume (A k) (A (k + 1)) := by
    intro k hk
    have hk' : k < m := hk.2
    refine hint.mono_set (Set.uIcc_subset_uIcc ?_ ?_)
    · rw [Set.uIcc_of_le zero_le_one]; exact hAI k (by omega)
    · rw [Set.uIcc_of_le zero_le_one]; exact hAI (k + 1) (by omega)
  have hs : ∑ k ∈ Finset.Ico i m, ∫ u in A k..A (k + 1), g (x u)
      = ∫ u in A i..A m, g (x u) :=
    intervalIntegral.sum_integral_adjacent_intervals_Ico hi hsub
  rw [hA1] at hs
  rw [← hs]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < m := (Finset.mem_Ico.1 hk).2
  exact grid_integral_of_const (hAlt k hk').le (fun u hu => by
    show g (x u) = g (V k)
    rw [hpiece k hk' u hu])

/-- Fiber sums: grouping the pieces by the value `V k` gives a sum over the finite set of values. -/
private theorem sum_fiber_eq {m : ℕ} (V L : ℕ → ℝ) (h : ℝ → ℝ) :
    ∑ y ∈ (range m).image V, (∑ k ∈ (range m).filter (fun k => V k = y), L k) * h y
      = ∑ k ∈ range m, L k * h (V k) := by
  have e1 : ∀ y ∈ (range m).image V,
      (∑ k ∈ (range m).filter (fun k => V k = y), L k) * h y
        = ∑ k ∈ (range m).filter (fun k => V k = y), L k * h (V k) := by
    intro y _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.1 hk).2]
  rw [Finset.sum_congr rfl e1]
  exact Finset.sum_fiberwise_of_maps_to (fun k hk => Finset.mem_image_of_mem V hk) _

/-- The `L¹` integrand `∫ (g ∘ x)` of a monotone `g` composed with a monotone `x` is integrable. -/
private theorem integrable_comp_of_monotoneOn {x : ℝ → ℝ} (hmono : MonotoneOn x (Icc 0 1))
    (hrange : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ Icc (0 : ℝ) 1) {g : ℝ → ℝ}
    (hg : MonotoneOn g (Icc 0 1)) : IntervalIntegrable (fun u => g (x u)) volume 0 1 := by
  apply MonotoneOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  intro u hu u' hu' huu'
  exact hg (hrange u hu) (hrange u' hu') (hmono hu hu' huu')

/-- The same for an antitone `g`. -/
theorem integrable_comp_of_antitoneOn {x : ℝ → ℝ} (hmono : MonotoneOn x (Icc 0 1))
    (hrange : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ Icc (0 : ℝ) 1) {g : ℝ → ℝ}
    (hg : AntitoneOn g (Icc 0 1)) : IntervalIntegrable (fun u => g (x u)) volume 0 1 := by
  apply AntitoneOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  intro u hu u' hu' huu'
  exact hg (hrange u hu) (hrange u' hu') (hmono hu hu' huu')

/-- The Lebesgue measure of `{u ∈ [0,1] | x u ≤ t}` (for monotone `x`) as an interval integral. -/
theorem measureReal_eq_integral_step {x : ℝ → ℝ} (hmono : MonotoneOn x (Icc 0 1))
    (t : ℝ) :
    volume.real {u ∈ Icc (0:ℝ) 1 | x u ≤ t}
      = ∫ u in (0:ℝ)..1, (if x u ≤ t then (1:ℝ) else 0) := by
  set E := {u ∈ Icc (0:ℝ) 1 | x u ≤ t} with hE
  have hord : E.OrdConnected := by
    refine ⟨fun u hu u' hu' z hz => ?_⟩
    have hz0 : (0:ℝ) ≤ z := le_trans hu.1.1 hz.1
    have hz1 : z ≤ 1 := le_trans hz.2 hu'.1.2
    exact ⟨⟨hz0, hz1⟩, le_trans (hmono ⟨hz0, hz1⟩ hu'.1 hz.2) hu'.2⟩
  have hmeas : MeasurableSet E := hord.measurableSet
  have hpt : ∀ u ∈ Icc (0:ℝ) 1, E.indicator (1 : ℝ → ℝ) u = if x u ≤ t then 1 else 0 := by
    intro u hu
    by_cases h : x u ≤ t
    · simp [hE, h, hu.1, hu.2]
    · simp [hE, h]
  calc volume.real E = ∫ u, E.indicator (1 : ℝ → ℝ) u := (integral_indicator_one hmeas).symm
    _ = ∫ u in Icc (0:ℝ) 1, E.indicator (1 : ℝ → ℝ) u := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
        have hnot : u ∉ E := fun hmem => hu (by rw [hE] at hmem; exact hmem.1)
        exact Set.indicator_of_notMem hnot _
    _ = ∫ u in (0:ℝ)..1, E.indicator (1 : ℝ → ℝ) u := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
    _ = ∫ u in (0:ℝ)..1, (if x u ≤ t then (1:ℝ) else 0) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le zero_le_one] at hu
        exact hpt u hu

/-- On a knot piece `(A i, A (i+1))` the inner increment `∫_u^1 ψ(x v - x u) dv` is constant. -/
private theorem inner_piece {x : ℝ → ℝ} {A V : ℕ → ℝ} {m : ℕ} {ψ : ℝ → ℝ} {i : ℕ}
    (hi : i < m) (hA1 : A m = 1) (hAI : ∀ k ≤ m, A k ∈ Icc (0 : ℝ) 1)
    (hAlt : ∀ k < m, A k < A (k + 1))
    (hpiece : ∀ k < m, ∀ u ∈ Ioo (A k) (A (k + 1)), x u = V k) (hψ0 : ψ 0 = 0)
    (hint : ∀ c : ℝ, IntervalIntegrable (fun v => ψ (x v - c)) volume 0 1)
    {u : ℝ} (hu : u ∈ Ioo (A i) (A (i + 1))) :
    ∫ v in u..1, ψ (x v - x u)
      = ∑ k ∈ Finset.Ico (i + 1) m, (A (k + 1) - A k) * ψ (V k - V i) := by
  have hA0i : A i ∈ Icc (0:ℝ) 1 := hAI i (by omega)
  have hA1i : A (i + 1) ∈ Icc (0:ℝ) 1 := hAI (i + 1) (by omega)
  have hu1 : u ∈ Icc (0:ℝ) 1 := ⟨le_trans hA0i.1 hu.1.le, le_trans hu.2.le hA1i.2⟩
  have hf := hint (V i)
  have hf1 : IntervalIntegrable (fun v => ψ (x v - V i)) volume u (A (i + 1)) :=
    hf.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le zero_le_one]; exact hu1)
      (by rw [Set.uIcc_of_le zero_le_one]; exact hA1i))
  have hf2 : IntervalIntegrable (fun v => ψ (x v - V i)) volume (A (i + 1)) 1 :=
    hf.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le zero_le_one]; exact hA1i)
      (Set.right_mem_uIcc))
  have hfirst : ∫ v in u..A (i + 1), ψ (x v - V i) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ))]
    · simp
    · filter_upwards [(Set.countable_singleton (A (i + 1))).ae_notMem volume]
        with v hv hmem
      rw [Set.uIoc_of_le hu.2.le] at hmem
      have hvI : v ∈ Ioo (A i) (A (i + 1)) :=
        ⟨lt_trans hu.1 hmem.1, lt_of_le_of_ne hmem.2 (fun h => hv (Set.mem_singleton_iff.mpr h))⟩
      change ψ (x v - V i) = 0
      rw [hpiece i hi v hvI, sub_self, hψ0]
  have hsecond : ∫ v in A (i + 1)..1, ψ (x v - V i)
      = ∑ k ∈ Finset.Ico (i + 1) m, (A (k + 1) - A k) * ψ (V k - V i) :=
    integral_Ico_pieces (fun y => ψ (y - V i)) (by omega) hA1 hAI hAlt hpiece (hint (V i))
  rw [hpiece i hi u hu, ← intervalIntegral.integral_add_adjacent_intervals hf1 hf2, hfirst,
    hsecond, zero_add]

/-- Ordered increment of a step profile, as a sum over the knot pieces. -/
private theorem ordered_sum {x : ℝ → ℝ} {A V : ℕ → ℝ} {m : ℕ} {ψ : ℝ → ℝ}
    (hA0 : A 0 = 0) (hA1 : A m = 1) (hAI : ∀ k ≤ m, A k ∈ Icc (0 : ℝ) 1)
    (hAlt : ∀ k < m, A k < A (k + 1))
    (hpiece : ∀ k < m, ∀ u ∈ Ioo (A k) (A (k + 1)), x u = V k) (hψ0 : ψ 0 = 0)
    (hint : ∀ c : ℝ, IntervalIntegrable (fun v => ψ (x v - c)) volume 0 1) :
    ∫ u in (0:ℝ)..1, ∫ v in u..1, ψ (x v - x u)
      = ∑ i ∈ Finset.range m, (A (i + 1) - A i)
          * ∑ k ∈ Finset.Ico (i + 1) m, (A (k + 1) - A k) * ψ (V k - V i) := by
  have hG : ∀ i < m, IntervalIntegrable (fun u => ∫ v in u..1, ψ (x v - x u)) volume
      (A i) (A (i + 1)) := by
    intro i hi
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hAlt i hi).le]
    have hconst : IntegrableOn (fun _ : ℝ => ∑ k ∈ Finset.Ico (i + 1) m,
        (A (k + 1) - A k) * ψ (V k - V i)) (Ioo (A i) (A (i + 1))) volume :=
      integrableOn_const (by simp)
    have hcongr := hconst.congr_fun
      (fun u hu => (inner_piece hi hA1 hAI hAlt hpiece hψ0 hint hu).symm) measurableSet_Ioo
    exact (integrableOn_Ioc_iff_integrableOn_Ioo).2 hcongr
  have hs := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun u => ∫ v in u..1, ψ (x v - x u)) (a := A) (n := m) hG
  rw [hA0, hA1] at hs
  rw [← hs]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < m := Finset.mem_range.1 hi
  exact grid_integral_of_const (hAlt i hi').le
    (fun u hu => inner_piece hi' hA1 hAI hAlt hpiece hψ0 hint hu)

/-- Symmetric triangle identity: a symmetric double sum with zero diagonal is twice its upper
triangle. -/
private theorem sum_triangle (m : ℕ) (F : ℕ → ℕ → ℝ) (hsym : ∀ i k, F i k = F k i)
    (hdiag : ∀ i, F i i = 0) :
    ∑ i ∈ range m, ∑ k ∈ range m, F i k = 2 * ∑ i ∈ range m, ∑ k ∈ Finset.Ico (i + 1) m, F i k := by
  have hsplit : ∀ i ∈ range m, ∑ k ∈ range m, F i k
      = ∑ k ∈ range i, F i k + ∑ k ∈ Finset.Ico (i + 1) m, F i k := by
    intro i hi
    have hi' : i < m := Finset.mem_range.1 hi
    rw [← Finset.sum_range_add_sum_Ico (F i) hi'.le, Finset.sum_eq_sum_Ico_succ_bot hi' (F i),
      hdiag i, zero_add]
  have hswap : ∑ i ∈ range m, ∑ k ∈ range i, F i k
      = ∑ i ∈ range m, ∑ k ∈ Finset.Ico (i + 1) m, F i k := by
    rw [Finset.sum_comm' (t' := range m) (s' := fun k => Finset.Ico (k + 1) m) (by
      intro x y
      simp only [Finset.mem_range, Finset.mem_Ico]
      omega)]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => hsym x y
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hswap]
  ring

/-- The ordered-increment sum as half the full symmetric double sum over the knot pieces. -/
private theorem ordered_half (m : ℕ) (A V : ℕ → ℝ) (ψ κ : ℝ → ℝ)
    (hκ : ∀ i k, i < k → k < m → ψ (V k - V i) = κ (V i - V k))
    (hκs : ∀ d, κ (-d) = κ d) (hκ0 : κ 0 = 0) :
    ∑ i ∈ range m, (A (i + 1) - A i) * ∑ k ∈ Finset.Ico (i + 1) m,
        (A (k + 1) - A k) * ψ (V k - V i)
      = 1 / 2 * ∑ i ∈ range m, ∑ k ∈ range m,
          (A (i + 1) - A i) * (A (k + 1) - A k) * κ (V i - V k) := by
  have hsym : ∀ i k, (A (i + 1) - A i) * (A (k + 1) - A k) * κ (V i - V k)
      = (A (k + 1) - A k) * (A (i + 1) - A i) * κ (V k - V i) := by
    intro i k
    rw [show V k - V i = -(V i - V k) by ring, hκs]
    ring
  have hdiag : ∀ i, (A (i + 1) - A i) * (A (i + 1) - A i) * κ (V i - V i) = 0 := by
    intro i
    rw [sub_self, hκ0, mul_zero]
  have hL : ∑ i ∈ range m, (A (i + 1) - A i) * ∑ k ∈ Finset.Ico (i + 1) m,
        (A (k + 1) - A k) * ψ (V k - V i)
      = ∑ i ∈ range m, ∑ k ∈ Finset.Ico (i + 1) m,
          (A (i + 1) - A i) * (A (k + 1) - A k) * κ (V i - V k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hik : i < k := by have := (Finset.mem_Ico.1 hk).1; omega
    have hkm : k < m := (Finset.mem_Ico.1 hk).2
    rw [hκ i k hik hkm]
    ring
  have key := sum_triangle m (fun i k => (A (i + 1) - A i) * (A (k + 1) - A k) * κ (V i - V k))
    hsym hdiag
  beta_reduce at key
  rw [hL, key]
  ring

/-- The double sum over pieces equals the double sum over the finite set of values. -/
private theorem sum_fiber_pair {m : ℕ} (V L : ℕ → ℝ) (h : ℝ → ℝ → ℝ) :
    ∑ y ∈ (range m).image V, ∑ z ∈ (range m).image V,
        (∑ i ∈ (range m).filter (fun i => V i = y), L i)
          * (∑ k ∈ (range m).filter (fun k => V k = z), L k) * h y z
      = ∑ i ∈ range m, ∑ k ∈ range m, L i * L k * h (V i) (V k) := by
  have e1 : ∀ y : ℝ, ∑ z ∈ (range m).image V,
        (∑ i ∈ (range m).filter (fun i => V i = y), L i)
          * (∑ k ∈ (range m).filter (fun k => V k = z), L k) * h y z
      = (∑ i ∈ (range m).filter (fun i => V i = y), L i)
          * ∑ z ∈ (range m).image V, (∑ k ∈ (range m).filter (fun k => V k = z), L k) * h y z := by
    intro y
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [Finset.sum_congr rfl fun y _ => e1 y, sum_fiber_eq V L]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_fiber_eq V L, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Every step profile `x` has a finitely supported law `(S, w)` on `[0, 1]` whose moments,
ordered increments, and CDF agree with those of `x`. -/
theorem IsStepProfile.exists_discrete_law {x : ℝ → ℝ} (hx : IsStepProfile x) :
    ∃ (S : Finset ℝ) (w : ℝ → ℝ),
      (∀ a ∈ S, a ∈ Icc (0 : ℝ) 1) ∧ (∀ a ∈ S, 0 ≤ w a) ∧ ∑ a ∈ S, w a = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, stepCDF x t = discreteCDF S w t) ∧
      (∀ d : ℕ, ∫ t in (0 : ℝ)..1, x t ^ d = ∑ a ∈ S, w a * a ^ d) ∧
      orderedInc1 x = 1 / 2 * ∑ a ∈ S, ∑ b ∈ S, w a * w b * |a - b| ∧
      orderedInc3 x x x = 1 / 2 * ∑ a ∈ S, ∑ b ∈ S, w a * w b * |a - b| ^ 3 := by
  obtain ⟨hmono, hrange, m, a, v, ha0, haM, haS, hpc⟩ := hx
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, ∀ j : Fin (m + 1), A j = a j :=
    ⟨fun k => if h : k < m + 1 then a ⟨k, h⟩ else 1, fun j => by simp [j.isLt]⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ, ∀ j : Fin m, V j = v j :=
    ⟨fun k => if h : k < m then v ⟨k, h⟩ else 0, fun j => by simp [j.isLt]⟩
  have hAa : ∀ k (hk : k < m + 1), A k = a ⟨k, hk⟩ := fun k hk => hA ⟨k, hk⟩
  have hA0 : A 0 = 0 := by simpa [ha0] using hA 0
  have hA1 : A m = 1 := by simpa [haM] using hA (Fin.last m)
  have hAI : ∀ k ≤ m, A k ∈ Icc (0:ℝ) 1 := by
    intro k hk
    rw [hAa k (by omega)]
    constructor
    · have h0 : a 0 ≤ a ⟨k, by omega⟩ := haS.monotone (Fin.zero_le _)
      rwa [ha0] at h0
    · have h1 : a ⟨k, by omega⟩ ≤ a (Fin.last m) := haS.monotone (Fin.le_last _)
      rwa [haM] at h1
  have hAlt : ∀ k < m, A k < A (k + 1) := by
    intro k hk
    rw [hAa k (by omega), hAa (k + 1) (by omega)]
    exact haS (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))
  have hAmono : ∀ i k, i ≤ k → k ≤ m → A i ≤ A k := by
    intro i k hik hkm
    rw [hAa i (by omega), hAa k (by omega)]
    exact haS.monotone (Fin.mk_le_mk.2 hik)
  have hpiece : ∀ k < m, ∀ u ∈ Ioo (A k) (A (k + 1)), x u = V k := by
    intro k hk u hu
    have e1 : A k = a (Fin.castSucc ⟨k, hk⟩) := hAa k (by omega)
    have e2 : A (k + 1) = a (Fin.succ ⟨k, hk⟩) := hAa (k + 1) (by omega)
    rw [e1, e2] at hu
    rw [hpc ⟨k, hk⟩ u hu]
    exact (hV ⟨k, hk⟩).symm
  have hmid : ∀ k < m, (A k + A (k + 1)) / 2 ∈ Ioo (A k) (A (k + 1)) := fun k hk =>
    ⟨by linarith [hAlt k hk], by linarith [hAlt k hk]⟩
  have hmid01 : ∀ k < m, (A k + A (k + 1)) / 2 ∈ Icc (0:ℝ) 1 := fun k hk =>
    ⟨by linarith [(hAI k (by omega)).1, (hAI (k + 1) (by omega)).1],
      by linarith [(hAI k (by omega)).2, (hAI (k + 1) (by omega)).2]⟩
  have hVI : ∀ k < m, V k ∈ Icc (0:ℝ) 1 := by
    intro k hk
    have := hrange _ (hmid01 k hk)
    rwa [hpiece k hk _ (hmid k hk)] at this
  have hVmono : ∀ i k, i < k → k < m → V i ≤ V k := by
    intro i k hik hkm
    have hi : i < m := by omega
    have hle : (A i + A (i + 1)) / 2 ≤ (A k + A (k + 1)) / 2 := by
      have := hAmono (i + 1) k (by omega) hkm.le
      linarith [hAlt i hi, hAlt k hkm]
    have := hmono (hmid01 i hi) (hmid01 k hkm) hle
    rwa [hpiece i hi _ (hmid i hi), hpiece k hkm _ (hmid k hkm)] at this
  have hxint : IntervalIntegrable x volume 0 1 := by
    apply MonotoneOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hmono
  have hint3 : ∀ c : ℝ, IntervalIntegrable (fun u => (x u - c) ^ 3) volume 0 1 := by
    intro c
    have hcube : MonotoneOn (fun y : ℝ => (y - c) ^ 3) (Icc 0 1) :=
      (((Odd.strictMono_pow (⟨1, by norm_num⟩ : Odd 3)).monotone).comp
        (fun p q hpq => sub_le_sub_right hpq c)).monotoneOn _
    exact integrable_comp_of_monotoneOn hmono hrange hcube
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, ∀ y, W y
      = ∑ k ∈ (range m).filter (fun k => V k = y), (A (k + 1) - A k) :=
    ⟨_, fun y => rfl⟩
  refine ⟨(range m).image V, W, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    exact hVI k (Finset.mem_range.1 hk)
  · intro y _
    rw [hW y]
    exact Finset.sum_nonneg fun k hk =>
      sub_nonneg.2 (hAlt k (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)).le
  · calc ∑ y ∈ (range m).image V, W y
        = ∑ y ∈ (range m).image V,
            (∑ k ∈ (range m).filter (fun k => V k = y), (A (k + 1) - A k)) * (1:ℝ) :=
          Finset.sum_congr rfl fun y _ => by rw [mul_one, hW y]
      _ = ∑ k ∈ range m, (A (k + 1) - A k) * (1:ℝ) :=
          sum_fiber_eq V (fun k => A (k + 1) - A k) (fun _ => (1:ℝ))
      _ = A m - A 0 := by
          simp only [mul_one]
          exact Finset.sum_range_sub A m
      _ = 1 := by rw [hA1, hA0, sub_zero]
  · intro t _
    have hanti : AntitoneOn (fun y : ℝ => if y ≤ t then (1:ℝ) else 0) (Icc 0 1) := by
      intro p _ q _ hpq
      dsimp only
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (le_trans hpq h1) h2
      · exact zero_le_one
      · exact le_rfl
    have hs : ∫ u in (0:ℝ)..1, (if x u ≤ t then (1:ℝ) else 0)
        = ∑ k ∈ Finset.range m, (A (k + 1) - A k) * (if V k ≤ t then (1:ℝ) else 0) := by
      have h := integral_Ico_pieces (x := x) (A := A) (V := V) (m := m)
        (fun y => if y ≤ t then (1:ℝ) else 0) (i := 0) (Nat.zero_le m) hA1 hAI hAlt hpiece
        (integrable_comp_of_antitoneOn hmono hrange hanti)
      rw [hA0] at h
      rw [Finset.range_eq_Ico]
      exact h
    have hd : discreteCDF ((range m).image V) W t
        = ∑ y ∈ (range m).image V, W y * (if y ≤ t then (1:ℝ) else 0) := by
      unfold discreteCDF
      exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    have hfib : ∑ y ∈ (range m).image V, W y * (if y ≤ t then (1:ℝ) else 0)
        = ∑ k ∈ range m, (A (k + 1) - A k) * (if V k ≤ t then (1:ℝ) else 0) := by
      have e1 : ∑ y ∈ (range m).image V, W y * (if y ≤ t then (1:ℝ) else 0)
          = ∑ y ∈ (range m).image V,
              (∑ k ∈ (range m).filter (fun k => V k = y), (A (k + 1) - A k))
                * (if y ≤ t then (1:ℝ) else 0) :=
        Finset.sum_congr rfl fun y _ => by rw [hW y]
      rw [e1]
      exact sum_fiber_eq V (fun k => A (k + 1) - A k) (fun y => if y ≤ t then (1:ℝ) else 0)
    unfold stepCDF
    rw [measureReal_eq_integral_step hmono t, hs, hd, hfib]
  · intro d
    have hmon : MonotoneOn (fun y : ℝ => y ^ d) (Icc 0 1) :=
      fun p hp q _ hpq => pow_le_pow_left₀ hp.1 hpq d
    have hs : ∫ u in (0:ℝ)..1, x u ^ d = ∑ k ∈ Finset.range m, (A (k + 1) - A k) * V k ^ d := by
      have h := integral_Ico_pieces (x := x) (A := A) (V := V) (m := m) (fun y => y ^ d)
        (i := 0) (Nat.zero_le m) hA1 hAI hAlt hpiece
        (integrable_comp_of_monotoneOn hmono hrange hmon)
      rw [hA0] at h
      rw [Finset.range_eq_Ico]
      exact h
    rw [hs]
    calc ∑ k ∈ range m, (A (k + 1) - A k) * V k ^ d
        = ∑ y ∈ (range m).image V,
            (∑ k ∈ (range m).filter (fun k => V k = y), (A (k + 1) - A k)) * y ^ d :=
          (sum_fiber_eq V (fun k => A (k + 1) - A k) (fun y => y ^ d)).symm
      _ = ∑ y ∈ (range m).image V, W y * y ^ d :=
          Finset.sum_congr rfl fun y _ => by rw [hW y]
  · have hO1 : orderedInc1 x = ∑ i ∈ range m, (A (i + 1) - A i)
        * ∑ k ∈ Finset.Ico (i + 1) m, (A (k + 1) - A k) * (V k - V i) := by
      unfold orderedInc1
      exact ordered_sum (ψ := fun d => d) hA0 hA1 hAI hAlt hpiece rfl
        (fun c => hxint.sub intervalIntegrable_const)
    have hH1 : ∑ i ∈ range m, (A (i + 1) - A i)
        * ∑ k ∈ Finset.Ico (i + 1) m, (A (k + 1) - A k) * (V k - V i)
        = 1 / 2 * ∑ i ∈ range m, ∑ k ∈ range m,
            (A (i + 1) - A i) * (A (k + 1) - A k) * |V i - V k| := by
      refine ordered_half m A V (fun d => d) (fun e => |e|) ?_ ?_ ?_
      · intro i k hik hkm
        show V k - V i = |V i - V k|
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hVmono i k hik hkm))]
      · intro d
        exact abs_neg d
      · exact abs_zero
    have hfp := sum_fiber_pair (m := m) V (fun k => A (k + 1) - A k) (fun y z => |y - z|)
    beta_reduce at hfp
    have hWsum : ∑ a ∈ (range m).image V, ∑ b ∈ (range m).image V, W a * W b * |a - b|
        = ∑ i ∈ range m, ∑ k ∈ range m, (A (i + 1) - A i) * (A (k + 1) - A k) * |V i - V k| := by
      rw [← hfp]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by
        rw [hW y, hW z]
    rw [hO1, hH1, hWsum]
  · have hO3 : orderedInc3 x x x = ∑ i ∈ range m, (A (i + 1) - A i)
        * ∑ k ∈ Finset.Ico (i + 1) m, (A (k + 1) - A k) * (V k - V i) ^ 3 := by
      unfold orderedInc3
      simp only [show ∀ u v' : ℝ, (x v' - x u) * (x v' - x u) * (x v' - x u)
        = (x v' - x u) ^ 3 from fun u v' => by ring]
      exact ordered_sum (ψ := fun d => d ^ 3) hA0 hA1 hAI hAlt hpiece (by norm_num) hint3
    have hH3 : ∑ i ∈ range m, (A (i + 1) - A i)
        * ∑ k ∈ Finset.Ico (i + 1) m, (A (k + 1) - A k) * (V k - V i) ^ 3
        = 1 / 2 * ∑ i ∈ range m, ∑ k ∈ range m,
            (A (i + 1) - A i) * (A (k + 1) - A k) * |V i - V k| ^ 3 := by
      refine ordered_half m A V (fun d => d ^ 3) (fun e => |e| ^ 3) ?_ ?_ ?_
      · intro i k hik hkm
        show (V k - V i) ^ 3 = |V i - V k| ^ 3
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hVmono i k hik hkm))]
      · intro d
        show |-d| ^ 3 = |d| ^ 3
        rw [abs_neg]
      · show |(0:ℝ)| ^ 3 = 0
        simp
    have hfp3 := sum_fiber_pair (m := m) V (fun k => A (k + 1) - A k) (fun y z => |y - z| ^ 3)
    beta_reduce at hfp3
    have hWsum3 : ∑ a ∈ (range m).image V, ∑ b ∈ (range m).image V, W a * W b * |a - b| ^ 3
        = ∑ i ∈ range m, ∑ k ∈ range m,
            (A (i + 1) - A i) * (A (k + 1) - A k) * |V i - V k| ^ 3 := by
      rw [← hfp3]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by
        rw [hW y, hW z]
    rw [hO3, hH3, hWsum3]

end Percolation
