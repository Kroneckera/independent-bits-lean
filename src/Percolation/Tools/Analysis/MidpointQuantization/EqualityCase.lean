/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.MidpointQuantization.Moments
public import Percolation.Tools.Analysis.MidpointQuantization.DistInt
public import Percolation.Tools.Analysis.StepProfile.LayerCake

/-!
# The zero set of the energy

Vanishing forces the orientations of successive arcs to alternate and every arc to have
the same length. Recover the atom weights from the distribution function.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped Topology

namespace Percolation

/-- A discrete CDF is locally constant from the right. -/
private theorem discreteCDF_eventually_nhdsGE (S : Finset ℝ) (w : ℝ → ℝ) (t : ℝ) :
    ∀ᶠ s in 𝓝[≥] t, discreteCDF S w s = discreteCDF S w t := by
  have hS : ∀ᶠ s in 𝓝[≥] t, ∀ a ∈ S, (a ≤ s ↔ a ≤ t) := by
    rw [Filter.eventually_all_finset S]
    intro a _
    rcases le_or_gt a t with hat | hat
    · exact eventually_nhdsWithin_of_forall fun s hs =>
        ⟨fun _ => hat, fun _ => hat.trans (Set.mem_Ici.1 hs)⟩
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hat)] with s hs
      exact ⟨fun h' => absurd h' (not_le.2 hs), fun h' => absurd h' (not_le.2 hat)⟩
  filter_upwards [hS] with s hs
  unfold discreteCDF
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases hat : a ≤ t
  · simp only [hat, (hs a ha).2 hat, ↓reduceIte]
  · have hns : ¬ a ≤ s := fun h' => hat ((hs a ha).1 h')
    simp only [hat, hns, ↓reduceIte]

/-- If `F` is monotone, right-locally constant, and `|F - c|` has zero integral on `[a, b]`,
then `F = c` on `[a, b)`. -/
private theorem eq_of_integral_abs_eq_zero (F : ℝ → ℝ) (hF : Monotone F)
    (hloc : ∀ t : ℝ, ∀ᶠ s in 𝓝[≥] t, F s = F t) {a b c : ℝ}
    (h0 : ∫ t in a..b, |F t - c| = 0) : ∀ t ∈ Ico a b, F t = c := by
  have hI : ∀ x y : ℝ, IntervalIntegrable (fun t => |F t - c|) volume x y := fun x y =>
    ((hF.intervalIntegrable).sub intervalIntegrable_const).abs
  intro t₀ ht₀
  by_contra hne
  have hη : 0 < |F t₀ - c| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨u, hu, hsub⟩ := (nhdsGE_basis t₀).mem_iff.1 (hloc t₀)
  set t₁ := min ((t₀ + u) / 2) b
  have ht₀t₁ : t₀ < t₁ := lt_min (by linarith) ht₀.2
  have ht₁b : t₁ ≤ b := min_le_right _ _
  have hconst : ∫ t in t₀..t₁, |F t₀ - c| ≤ ∫ t in t₀..t₁, |F t - c| := by
    refine intervalIntegral.integral_mono_on ht₀t₁.le intervalIntegrable_const (hI t₀ t₁)
      fun t ht => ?_
    have htu : t < u := lt_of_le_of_lt (ht.2.trans (min_le_left _ _)) (by linarith)
    rw [hsub ⟨ht.1, htu⟩]
  have hsplitA := intervalIntegral.integral_add_adjacent_intervals (hI a t₀) (hI t₀ b)
  have hsplitB := intervalIntegral.integral_add_adjacent_intervals (hI t₀ t₁) (hI t₁ b)
  have hA : 0 ≤ ∫ t in a..t₀, |F t - c| :=
    intervalIntegral.integral_nonneg ht₀.1 fun _ _ => abs_nonneg _
  have hC : 0 ≤ ∫ t in t₁..b, |F t - c| :=
    intervalIntegral.integral_nonneg ht₁b fun _ _ => abs_nonneg _
  have hBpos : ∫ t in t₀..t₁, |F t₀ - c| = |F t₀ - c| * (t₁ - t₀) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hBpos' : 0 < |F t₀ - c| * (t₁ - t₀) := mul_pos hη (by linarith)
  linarith

/-- A zero-energy arc has `d = h`, `l = h`, and `H = h² / 6`. -/
private theorem arc_zero_forced (d l H h : ℝ) (hh : 0 < h) (hd : 0 ≤ d) (hdl : d ≤ l) (hl : 0 < l)
    (hz : d * (H - d ^ 2 / 6) ^ 2 + d * (d ^ 2 - h ^ 2) ^ 2 / 45 + h ^ 4 / 45 * (l - d) = 0) :
    d = h ∧ l = h ∧ H = h ^ 2 / 6 := by
  have hA : 0 ≤ d * (H - d ^ 2 / 6) ^ 2 := mul_nonneg hd (sq_nonneg _)
  have hB : 0 ≤ d * (d ^ 2 - h ^ 2) ^ 2 / 45 :=
    div_nonneg (mul_nonneg hd (sq_nonneg _)) (by norm_num)
  have hC : 0 ≤ h ^ 4 / 45 * (l - d) :=
    mul_nonneg (div_nonneg (by positivity) (by norm_num)) (by linarith)
  have hC0 : h ^ 4 / 45 * (l - d) = 0 := by linarith
  have hld : l - d = 0 := by
    rcases mul_eq_zero.1 hC0 with h1 | h1
    · exfalso
      have : 0 < h ^ 4 / 45 := by positivity
      linarith
    · exact h1
  have hB0 : d * (d ^ 2 - h ^ 2) ^ 2 / 45 = 0 := by linarith
  have hB1 : d * (d ^ 2 - h ^ 2) ^ 2 = 0 :=
    (div_eq_zero_iff.1 hB0).resolve_right (by norm_num)
  have hdpos : 0 < d := by
    by_contra hcon
    have h0 : d = 0 := le_antisymm (not_lt.1 hcon) hd
    linarith
  have hsq : (d ^ 2 - h ^ 2) ^ 2 = 0 := (mul_eq_zero.1 hB1).resolve_left hdpos.ne'
  have hsq' : d ^ 2 - h ^ 2 = 0 := (pow_eq_zero_iff two_ne_zero).1 hsq
  have hdh : d = h := by
    have hfac : (d - h) * (d + h) = 0 := by linear_combination hsq'
    rcases mul_eq_zero.1 hfac with h1 | h1 <;> linarith
  have hH2 : (H - d ^ 2 / 6) ^ 2 = 0 :=
    (mul_eq_zero.1 (by linarith : d * (H - d ^ 2 / 6) ^ 2 = 0)).resolve_left hdpos.ne'
  have hH : H - d ^ 2 / 6 = 0 := (pow_eq_zero_iff two_ne_zero).1 hH2
  exact ⟨hdh, by linarith, by rw [← hdh]; linarith⟩

/-- Parity chain: a Boolean flag alternating along the arcs, starting at `true` and ending at
`false`, forces `K` even and `flag i ↔ i` even. -/
private theorem falling_chain {K : ℕ} (hK : 0 < K) (f : Fin K → Bool) (hfirst : f ⟨0, hK⟩ = true)
    (hstep : ∀ (i : Fin K) (hi : i.val + 1 < K), f ⟨i.val + 1, hi⟩ = !f i)
    (hlast : f ⟨K - 1, Nat.sub_lt hK one_pos⟩ = false) :
    K % 2 = 0 ∧ ∀ (n : ℕ) (hn : n < K), (f ⟨n, hn⟩ = true ↔ n % 2 = 0) := by
  have key : ∀ (n : ℕ) (hn : n < K), (f ⟨n, hn⟩ = true ↔ n % 2 = 0) := by
    intro n
    induction n with
    | zero => intro hn; exact ⟨fun _ => rfl, fun _ => hfirst⟩
    | succ n ih =>
      intro hn
      have hn' : n < K := Nat.lt_of_succ_lt hn
      have hstep' : f ⟨n + 1, hn⟩ = !f ⟨n, hn'⟩ := hstep ⟨n, hn'⟩ hn
      rw [hstep', Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ih hn']
      constructor <;> intro h <;> omega
  refine ⟨?_, key⟩
  have hk := key (K - 1) (Nat.sub_lt hK one_pos)
  rw [hlast] at hk
  have hne : ¬ ((K - 1) % 2 = 0) := fun h' => absurd (hk.2 h') Bool.false_ne_true
  omega

/-- A finite set of reals has a positive gap just to the left of `x`. -/
private theorem exists_gap_below (U : Finset ℝ) (x : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ U, ¬ (x - ε < a ∧ a < x) := by
  have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ U, ¬ (x - ε < a ∧ a < x) := by
    rw [Filter.eventually_all_finset U]
    intro a _
    by_cases hax : a < x
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 hax))] with ε hε
      rintro ⟨h1, _⟩
      have hε' : ε < x - a := hε
      linarith
    · exact Filter.Eventually.of_forall fun ε ⟨_, h2⟩ => absurd h2 hax
  obtain ⟨ε, hε', hε⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨ε, hε, hε'⟩

/-- Left jump of a discrete CDF across a point with no atom in a left neighbourhood. -/
private theorem discreteCDF_sub_left (S : Finset ℝ) (w : ℝ → ℝ) (x ε : ℝ) (hε : 0 < ε)
    (hno : ∀ a ∈ S, ¬ (x - ε < a ∧ a < x)) :
    discreteCDF S w x - discreteCDF S w (x - ε) = if x ∈ S then w x else 0 := by
  have hterm : ∀ a ∈ S, (if a ≤ x then w a else 0) - (if a ≤ x - ε then w a else 0) =
      if x = a then w a else 0 := by
    intro a ha
    by_cases h1 : a ≤ x - ε
    · have h2 : a ≤ x := h1.trans (by linarith)
      have h3 : x ≠ a := (lt_of_le_of_lt h1 (by linarith : x - ε < x)).ne'
      simp only [h1, h2, h3, ↓reduceIte, sub_self]
    · by_cases h2 : a ≤ x
      · have hxa : x = a := by
          by_contra hne
          exact hno a ha ⟨not_le.1 h1, lt_of_le_of_ne h2 (fun h' => hne h'.symm)⟩
        rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left hxa, sub_zero]
      · have h3 : x ≠ a := fun h' => h2 (le_of_eq h'.symm)
        simp only [h1, h2, h3, ↓reduceIte, sub_self]
  unfold discreteCDF
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm, Finset.sum_ite_eq]

/-- Two discrete CDFs with positive weights agreeing everywhere have the same atoms and weights. -/
private theorem eq_of_discreteCDF_eq (S T : Finset ℝ) (w v : ℝ → ℝ)
    (hF : ∀ t, discreteCDF S w t = discreteCDF T v t)
    (hw : ∀ a ∈ S, 0 < w a) (hv : ∀ a ∈ T, 0 < v a) : S = T ∧ ∀ a ∈ S, w a = v a := by
  have hjump : ∀ x : ℝ, (if x ∈ S then w x else 0) = (if x ∈ T then v x else 0) := by
    intro x
    obtain ⟨ε, hε, hno⟩ := exists_gap_below (S ∪ T) x
    rw [← discreteCDF_sub_left S w x ε hε (fun a ha => hno a (Finset.mem_union_left _ ha)),
      ← discreteCDF_sub_left T v x ε hε (fun a ha => hno a (Finset.mem_union_right _ ha)),
      hF x, hF (x - ε)]
  have hST : ∀ x, x ∈ S ↔ x ∈ T := by
    intro x
    have hx := hjump x
    constructor
    · intro hxS
      rw [ite_eq_left hxS] at hx
      by_contra hxT
      rw [ite_eq_right hxT] at hx
      exact (hw x hxS).ne' hx
    · intro hxT
      rw [ite_eq_left hxT] at hx
      by_contra hxS
      rw [ite_eq_right hxS] at hx
      exact (hv x hxT).ne hx
  refine ⟨Finset.ext hST, fun x hx => ?_⟩
  have hx' := hjump x
  rw [ite_eq_left hx, ite_eq_left ((hST x).1 hx)] at hx'
  exact hx'

/-- The value of `energyU` at `0` is the constant `(s / 2)² / 6`. -/
theorem energyU_zero_val (F : ℝ → ℝ) (s : ℝ) : energyU F s 0 = (s / 2) ^ 2 / 6 := by
  unfold energyU
  rw [intervalIntegral.integral_same, add_zero]

/-- Endpoint values of `energyU` on a zero-energy arc. -/
private theorem arc_flag_values {F : ℝ → ℝ} {s : ℝ} (A : EnergyArcData F s) (h : ℝ)
    (hH : A.H = h ^ 2 / 6) (hd : A.d = h) :
    (A.falling = true → energyU F s A.a = h ^ 2 / 6 ∧ energyU F s A.b = h ^ 2 / 6 - h ^ 2 / 2) ∧
    (A.falling = false →
      energyU F s A.a = h ^ 2 / 6 - h ^ 2 / 2 ∧ energyU F s A.b = h ^ 2 / 6) := by
  constructor
  · intro hf
    have hHa := A.hH
    have hlw := A.hlow
    rw [ite_eq_left hf] at hHa hlw
    exact ⟨by linarith [hHa, hH], by rw [hlw, hH, hd]⟩
  · intro hf
    have hf' : ¬ (A.falling = true) := by rw [hf]; exact Bool.false_ne_true
    have hHb := A.hH
    have hlw := A.hlow
    rw [ite_eq_right hf'] at hHb hlw
    exact ⟨by rw [hlw, hH, hd], by linarith [hHb, hH]⟩

/-- The midpoint CDF is a counting function of the atoms at or below `k t`. -/
theorem midpointCDF_eq_count (k : ℕ) (hk : 0 < k) (t : ℝ) :
    midpointCDF k t =
      (((Finset.range k).filter (fun i : ℕ => (i : ℝ) + 1 / 2 ≤ t * k)).card : ℝ) / k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [midpointCDF_eq_sum hk]
  simp only [div_le_iff₀ hkpos]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Counting the atoms in the first half of a cell. -/
private theorem card_filter_low (k m : ℕ) (x : ℝ) (hm : m ≤ k) (hx1 : (m : ℝ) ≤ x)
    (hx2 : x < (m : ℝ) + 1 / 2) :
    ((Finset.range k).filter (fun i : ℕ => (i : ℝ) + 1 / 2 ≤ x)).card = m := by
  have hset : (Finset.range k).filter (fun i : ℕ => (i : ℝ) + 1 / 2 ≤ x) = Finset.range m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hix⟩
      by_contra hcon
      have hmi : (m : ℝ) ≤ (i : ℝ) := by exact_mod_cast (not_lt.1 hcon)
      linarith
    · intro hi
      refine ⟨lt_of_lt_of_le hi hm, ?_⟩
      have hi1 : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hi
      linarith
  rw [hset, Finset.card_range]

/-- Counting the atoms of a full cell. -/
private theorem card_filter_high (k m : ℕ) (x : ℝ) (hm : m + 1 ≤ k) (hx1 : (m : ℝ) + 1 / 2 ≤ x)
    (hx2 : x < (m : ℝ) + 1) :
    ((Finset.range k).filter (fun i : ℕ => (i : ℝ) + 1 / 2 ≤ x)).card = m + 1 := by
  have hset : (Finset.range k).filter (fun i : ℕ => (i : ℝ) + 1 / 2 ≤ x) =
      Finset.range (m + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hix⟩
      by_contra hcon
      have hmi : (m : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (not_lt.1 hcon)
      linarith
    · intro hi
      refine ⟨lt_of_lt_of_le hi hm, ?_⟩
      have hi1 : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 hi
      linarith
  rw [hset, Finset.card_range]

/-- The midpoint CDF on the first half of the cell `[m / k, (m + 1) / k)`. -/
theorem midpointCDF_cell_low (k : ℕ) (hk : 0 < k) (t : ℝ) (m : ℕ) (hm : m ≤ k)
    (h1 : (m : ℝ) / k ≤ t) (h2 : t < ((m : ℝ) + 1 / 2) / k) :
    midpointCDF k t = (m : ℝ) / k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [midpointCDF_eq_count k hk t,
    card_filter_low k m (t * k) hm ((div_le_iff₀ hkpos).1 h1) ((lt_div_iff₀ hkpos).1 h2)]

/-- The midpoint CDF on the second half of the cell `[m / k, (m + 1) / k)`. -/
theorem midpointCDF_cell_high (k : ℕ) (hk : 0 < k) (t : ℝ) (m : ℕ) (hm : m + 1 ≤ k)
    (h1 : ((m : ℝ) + 1 / 2) / k ≤ t) (h2 : t < ((m : ℝ) + 1) / k) :
    midpointCDF k t = ((m : ℝ) + 1) / k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [midpointCDF_eq_count k hk t,
    card_filter_high k m (t * k) hm ((div_le_iff₀ hkpos).1 h1) ((lt_div_iff₀ hkpos).1 h2)]
  norm_num

/-- The midpoint CDF vanishes to the left of `0`. -/
private theorem midpointCDF_zero_of_neg (k : ℕ) (hk : 0 < k) (t : ℝ) (ht : t < 0) :
    midpointCDF k t = 0 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hempty : (Finset.range k).filter (fun i : ℕ => (i : ℝ) + 1 / 2 ≤ t * k) = ∅ := by
    apply Finset.filter_false_of_mem
    intro i _ hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have htk : t * k < 0 := mul_neg_of_neg_of_pos ht hkpos
    linarith
  rw [midpointCDF_eq_count k hk t, hempty, Finset.card_empty]
  simp

/-- The midpoint CDF equals one to the right of `1`. -/
private theorem midpointCDF_one_of_ge (k : ℕ) (hk : 0 < k) (t : ℝ) (ht : 1 ≤ t) :
    midpointCDF k t = 1 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hall : (Finset.range k).filter (fun i : ℕ => (i : ℝ) + 1 / 2 ≤ t * k) = Finset.range k := by
    apply Finset.filter_true_of_mem
    intro i hi
    have hi2 : (i : ℝ) + 1 ≤ k := by exact_mod_cast (Finset.mem_range.1 hi)
    have hk2 : (k : ℝ) ≤ t * k := by nlinarith
    linarith
  rw [midpointCDF_eq_count k hk t, hall, Finset.card_range]
  exact div_self hkpos.ne'

/-- Zero energy and mean `1 / 2` force `K = 2 k` uniform-length alternating arcs with
`s = 1 / k` and constant CDF values on each half-cell. -/
private theorem eq_zero_arc_geometry {S : Finset ℝ} {w : ℝ → ℝ}
    (hS : ∀ a ∈ S, a ∈ Icc (0 : ℝ) 1) (hw : ∀ a ∈ S, 0 ≤ w a) (hsum : ∑ a ∈ S, w a = 1)
    (hmean : ∑ a ∈ S, w a * a = 1 / 2) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (h0 : midpointEnergy (discreteCDF S w) s = 0) :
    ∃ k : ℕ, 0 < k ∧ s = 1 / (k : ℝ) ∧
      ∀ (n : ℕ), n < 2 * k → ∀ t ∈ Ico ((n : ℝ) * (s / 2)) (((n : ℝ) + 1) * (s / 2)),
        discreteCDF S w t = if n % 2 = 0 then (n : ℝ) * (s / 2) else ((n : ℝ) + 1) * (s / 2) := by
  obtain ⟨K, hK, arcs, ha0, hbK, hcont, hEq⟩ := exists_energy_arcs S w hS hw hsum s
  have hh : 0 < s / 2 := by linarith [hs.1]
  have hM : (0 : ℝ) < (s / 2) ^ 2 := by positivity
  obtain ⟨L, hLdef⟩ : ∃ L : Fin K → ℝ, ∀ i, L i =
      (arcs i).d * ((arcs i).H - (arcs i).d ^ 2 / 6) ^ 2 +
      (arcs i).d * ((arcs i).d ^ 2 - (s / 2) ^ 2) ^ 2 / 45 +
      (s / 2) ^ 4 / 45 * ((arcs i).b - (arcs i).a - (arcs i).d) := ⟨_, fun i => rfl⟩
  have hL0 : ∀ i, 0 ≤ L i := fun i => by
    rw [hLdef i]
    have h1 := mul_nonneg (arcs i).valid.hd0 (sq_nonneg ((arcs i).H - (arcs i).d ^ 2 / 6))
    have h2 := div_nonneg (mul_nonneg (arcs i).valid.hd0 (sq_nonneg ((arcs i).d ^ 2 - (s / 2) ^ 2)))
      (by norm_num : (0 : ℝ) ≤ 45)
    have h3 := mul_nonneg
      (div_nonneg (by positivity : (0 : ℝ) ≤ (s / 2) ^ 4) (by norm_num : (0 : ℝ) ≤ 45))
      (by linarith [(arcs i).valid.hdl] : (0 : ℝ) ≤ (arcs i).b - (arcs i).a - (arcs i).d)
    linarith
  have hLI : ∀ i, L i ≤ ∫ t in (arcs i).a..(arcs i).b, (energyU (discreteCDF S w) s t ^ 2 -
      2 * (s / 2) ^ 2 / 15 * energyV (discreteCDF S w) t ^ 2 + (s / 2) ^ 4 / 45) := fun i => by
    rw [hLdef i]; linarith [(arcs i).henergy]
  have hLsum : ∑ i, L i = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => hL0 i)
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin K))) => hLI i
    rw [← hEq, h0] at h1
    exact h1
  have harc : ∀ i : Fin K, (arcs i).d = s / 2 ∧ (arcs i).b - (arcs i).a = s / 2 ∧
      (arcs i).H = (s / 2) ^ 2 / 6 := fun i => by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hL0 j).1 hLsum i (Finset.mem_univ i)
    rw [hLdef i] at hz
    exact arc_zero_forced (arcs i).d ((arcs i).b - (arcs i).a) (arcs i).H (s / 2) hh
      (arcs i).valid.hd0 (arcs i).valid.hdl (sub_pos.2 (arcs i).valid.hab) hz
  have hval : ∀ i : Fin K,
      ((arcs i).falling = true → energyU (discreteCDF S w) s (arcs i).a = (s / 2) ^ 2 / 6 ∧
        energyU (discreteCDF S w) s (arcs i).b = (s / 2) ^ 2 / 6 - (s / 2) ^ 2 / 2) ∧
      ((arcs i).falling = false →
        energyU (discreteCDF S w) s (arcs i).a = (s / 2) ^ 2 / 6 - (s / 2) ^ 2 / 2 ∧
        energyU (discreteCDF S w) s (arcs i).b = (s / 2) ^ 2 / 6) := fun i =>
    arc_flag_values (arcs i) (s / 2) (harc i).2.2 (harc i).1
  have hu0 : energyU (discreteCDF S w) s 0 = (s / 2) ^ 2 / 6 := energyU_zero_val _ s
  have hu1 : energyU (discreteCDF S w) s 1 = (s / 2) ^ 2 / 6 := by
    have h1 := energyU_one_sub_zero S w hS hw hsum s
    rw [hmean] at h1; linarith
  have hfirst : (arcs ⟨0, hK⟩).falling = true := by
    cases hf : (arcs ⟨0, hK⟩).falling
    · exfalso; have h1 := ((hval ⟨0, hK⟩).2 hf).1; rw [ha0, hu0] at h1; linarith
    · rfl
  have hstep : ∀ (i : Fin K) (hi : i.val + 1 < K),
      (arcs ⟨i.val + 1, hi⟩).falling = !(arcs i).falling := by
    intro i hi
    have hub : energyU (discreteCDF S w) s (arcs i).b =
        energyU (discreteCDF S w) s (arcs ⟨i.val + 1, hi⟩).a := by rw [hcont i hi]
    cases hfi : (arcs i).falling <;> cases hfj : (arcs ⟨i.val + 1, hi⟩).falling
    · exfalso; linarith [((hval i).2 hfi).2, ((hval ⟨i.val + 1, hi⟩).2 hfj).1]
    · rfl
    · rfl
    · exfalso; linarith [((hval i).1 hfi).2, ((hval ⟨i.val + 1, hi⟩).1 hfj).1]
  have hlast : (arcs ⟨K - 1, Nat.sub_lt hK one_pos⟩).falling = false := by
    cases hf : (arcs ⟨K - 1, Nat.sub_lt hK one_pos⟩).falling
    · rfl
    · exfalso; have h1 := ((hval ⟨K - 1, Nat.sub_lt hK one_pos⟩).1 hf).2; rw [hbK, hu1] at h1
      linarith
  obtain ⟨hKeven, hpar⟩ := falling_chain hK (fun i => (arcs i).falling) hfirst hstep hlast
  obtain ⟨k, hk2⟩ : ∃ k, K = 2 * k := ⟨K / 2, by omega⟩
  have hkpos : 0 < k := by omega
  have hpos_a : ∀ (n : ℕ) (hn : n < K), (arcs ⟨n, hn⟩).a = (n : ℝ) * (s / 2) := by
    intro n
    induction n with
    | zero => intro _; rw [Nat.cast_zero, zero_mul]; exact ha0
    | succ n ih =>
      intro hn
      have hn' : n < K := Nat.lt_of_succ_lt hn
      have e1 : (arcs ⟨n, hn'⟩).b = (arcs ⟨n + 1, hn⟩).a := hcont ⟨n, hn'⟩ hn
      have e3 : (arcs ⟨n, hn'⟩).b = (arcs ⟨n, hn'⟩).a + s / 2 := by linarith [(harc ⟨n, hn'⟩).2.1]
      rw [← e1, e3, ih hn']; push_cast; ring
  have hpos_b : ∀ (n : ℕ) (hn : n < K), (arcs ⟨n, hn⟩).b = ((n : ℝ) + 1) * (s / 2) := fun n hn => by
    have e := (harc ⟨n, hn⟩).2.1; rw [hpos_a n hn] at e; linarith
  have hs_eq : s = 1 / (k : ℝ) := by
    have h1 := hpos_b (K - 1) (Nat.sub_lt hK one_pos)
    rw [hbK, show ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) by exact_mod_cast Nat.sub_add_cancel hK,
      show (K : ℝ) = 2 * (k : ℝ) by rw [hk2]; push_cast; ring] at h1
    have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
    field_simp; linarith
  refine ⟨k, hkpos, hs_eq, fun n hn t ht => ?_⟩
  have hnK : n < K := by omega
  have hl1 := (arcs ⟨n, hnK⟩).valid.hl1
  have hz : ((arcs ⟨n, hnK⟩).b - (arcs ⟨n, hnK⟩).a) ^ 2 - (arcs ⟨n, hnK⟩).d ^ 2 = 0 := by
    rw [(harc ⟨n, hnK⟩).2.1, (harc ⟨n, hnK⟩).1]; ring
  rw [hz, zero_div] at hl1
  have hcongr : ∫ x in (arcs ⟨n, hnK⟩).a..(arcs ⟨n, hnK⟩).b,
      |discreteCDF S w x -
        (if (arcs ⟨n, hnK⟩).falling then (arcs ⟨n, hnK⟩).a else (arcs ⟨n, hnK⟩).b)| = 0 := by
    rw [← hl1]
    refine intervalIntegral.integral_congr fun x _ => ?_
    unfold energyV
    cases (arcs ⟨n, hnK⟩).falling <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      congr 1 <;> ring
  have hin : t ∈ Ico (arcs ⟨n, hnK⟩).a (arcs ⟨n, hnK⟩).b := by
    rw [hpos_a n hnK, hpos_b n hnK]; exact ht
  have heq := eq_of_integral_abs_eq_zero _ (discreteCDF_monotone_of_nonneg S w hw)
    (discreteCDF_eventually_nhdsGE S w) hcongr t hin
  rw [heq, hpos_a n hnK, hpos_b n hnK]
  by_cases hp : n % 2 = 0
  · rw [ite_eq_left hp, ite_eq_left ((hpar n hnK).2 hp)]
  · have hnf : ¬ ((arcs ⟨n, hnK⟩).falling = true) := fun h' => hp ((hpar n hnK).1 h')
    rw [ite_eq_right hp, ite_eq_right hnf]

/-- **Equality characterization**: for a finitely supported probability law with mean
`1 / 2` and positive weights on `S ⊆ [0, 1]`, `E_* = 0` iff `s = 1 / k` for some `k ≥ 1` and the
law is uniform on the `k` midpoints `{(i + 1 / 2) / k | 0 ≤ i < k}`. -/
theorem midpointEnergy_eq_zero_iff {S : Finset ℝ} {w : ℝ → ℝ} (hS : ∀ a ∈ S, a ∈ Icc (0 : ℝ) 1)
    (hw : ∀ a ∈ S, 0 < w a) (hsum : ∑ a ∈ S, w a = 1) (hmean : ∑ a ∈ S, w a * a = 1 / 2)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    midpointEnergy (discreteCDF S w) s = 0 ↔
      ∃ k : ℕ, 0 < k ∧ s = 1 / (k : ℝ) ∧
        S = (Finset.range k).image (fun i : ℕ => ((i : ℝ) + 1 / 2) / (k : ℝ)) ∧
        ∀ a ∈ S, w a = 1 / (k : ℝ) := by
  constructor
  · intro h0
    have hw0 : ∀ a ∈ S, 0 ≤ w a := fun a ha => (hw a ha).le
    obtain ⟨k, hkpos, hs_eq, hcell⟩ := eq_zero_arc_geometry hS hw0 hsum hmean hs h0
    have hh : 0 < s / 2 := by linarith [hs.1]
    have hKs : (2 * k : ℝ) * (s / 2) = 1 := by
      have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
      rw [hs_eq]; field_simp
    have hFG01 : ∀ t ∈ Ico (0 : ℝ) 1, discreteCDF S w t = midpointCDF k t := by
      intro t ⟨ht0, ht1⟩
      have hdiv0 : 0 ≤ t / (s / 2) := div_nonneg ht0 hh.le
      have hn1 : ((⌊t / (s / 2)⌋₊ : ℕ) : ℝ) ≤ t / (s / 2) := Nat.floor_le hdiv0
      have hn2 : t / (s / 2) < ((⌊t / (s / 2)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hnK : ⌊t / (s / 2)⌋₊ < 2 * k := by
        rw [Nat.floor_lt hdiv0, div_lt_iff₀ hh]
        have : ((2 * k : ℕ) : ℝ) * (s / 2) = 1 := by push_cast; exact hKs
        linarith
      generalize hn_def : ⌊t / (s / 2)⌋₊ = n at hn1 hn2 hnK
      have hin : t ∈ Ico ((n : ℝ) * (s / 2)) (((n : ℝ) + 1) * (s / 2)) :=
        ⟨(le_div_iff₀ hh).1 hn1, (div_lt_iff₀ hh).1 hn2⟩
      rw [hcell n hnK t hin]
      obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
      · have hmk : m < k := by omega
        have e_a : (n : ℝ) * (s / 2) = (m : ℝ) / k := by rw [hm, hs_eq]; push_cast; ring
        have e_b : ((n : ℝ) + 1) * (s / 2) = ((m : ℝ) + 1 / 2) / k := by
          rw [hm, hs_eq]; push_cast; ring
        rw [ite_eq_left (by omega : n % 2 = 0), e_a,
          midpointCDF_cell_low k hkpos t m hmk.le (by linarith [hin.1, e_a])
            (by linarith [hin.2, e_b])]
      · have hmk : m + 1 ≤ k := by omega
        have e_a : (n : ℝ) * (s / 2) = ((m : ℝ) + 1 / 2) / k := by rw [hm, hs_eq]; push_cast; ring
        have e_b : ((n : ℝ) + 1) * (s / 2) = ((m : ℝ) + 1) / k := by
          rw [hm, hs_eq]; push_cast; ring
        rw [ite_eq_right (by omega : ¬ n % 2 = 0), e_b,
          midpointCDF_cell_high k hkpos t m hmk (by linarith [hin.1, e_a])
            (by linarith [hin.2, e_b])]
    have hFG : ∀ t, discreteCDF S w t = midpointCDF k t := by
      intro t
      rcases lt_or_ge t 0 with ht | ht
      · have hF0 : discreteCDF S w t = 0 := Finset.sum_eq_zero fun a ha =>
          ite_eq_right (not_le.2 (lt_of_lt_of_le ht (hS a ha).1))
        rw [hF0, midpointCDF_zero_of_neg k hkpos t ht]
      · rcases lt_or_ge t 1 with ht1 | ht1
        · exact hFG01 t ⟨ht, ht1⟩
        · have hF1 : discreteCDF S w t = 1 := by
            unfold discreteCDF
            calc ∑ a ∈ S, (if a ≤ t then w a else 0) = ∑ a ∈ S, w a :=
                  Finset.sum_congr rfl fun a ha => ite_eq_left (le_trans (hS a ha).2 ht1)
              _ = 1 := hsum
          rw [hF1, midpointCDF_one_of_ge k hkpos t ht1]
    have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
    obtain ⟨hST, hw'⟩ := eq_of_discreteCDF_eq S ((Finset.range k).image
        (fun i : ℕ => ((i : ℝ) + 1 / 2) / (k : ℝ))) w (fun _ => 1 / (k : ℝ)) hFG hw
        (fun _ _ => one_div_pos.2 hkR)
    exact ⟨k, hkpos, hs_eq, hST, fun a ha => hw' a ha⟩
  · rintro ⟨k, hk, rfl, hSk, hwk⟩
    rw [midpointEnergy_eq_energyOfMoments S w hS (fun a ha => (hw a ha).le) hsum]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := midGrid_law_identities hk hSk hwk
    rw [MomentData.ofFinset, h1, h2, h3, h4, h5, h6]
    exact energyOfMoments_target _

end Percolation
