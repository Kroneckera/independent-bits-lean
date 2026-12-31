/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Renewal.Travel

/-!
# Few marks in a connected set

How many sets of `j` sites can be marked in the connected sets of sites that contain `0`? A
connected set with at most `N + 1` sites can be visited by a walk of length `2 N` from `0`, and the
marks in the order of their first visit have travel at most `2 N`. The lists of `j` sites with
travel at most `N` are at most `exp (s N) (∑_δ exp (-s ‖δ‖₁)) ^ j` in number, for every `s ≥ 0`
(`Lattice.encard_setOf_travel_le`).

Hence sparse marks have a small entropy (`Lattice.exists_encard_marks_le`): for every `K` and
`ε > 0`, if `L` is large, then at most `exp (ε n)` sets of at most `2 n / L` sites lie in some
connected set of at most `K n` sites that contains `0`. A connected set is given here as the
open cluster of `0` in some configuration.

Source: the chapter on the subcritical two-point function of the book *Monotone Functions of
Independent Bits*.
-/

@[expose] public section

open BernoulliCube MeasureTheory
open scoped ENNReal

namespace Percolation.Lattice

variable {d : ℕ}

/-- **The number of the lists of `j` sites with travel at most `N`** is at most
`exp (s N) (∑_δ exp (-s ‖δ‖₁)) ^ j`, for every `s ≥ 0`. -/
theorem encard_setOf_travel_le (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (j N : ℕ) :
    (({z : Fin j → Site d | travel 0 (List.ofFn z) ≤ N}.encard : ℕ∞) : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (s * N)) * stepSum d s ^ j := by
  let U : Site d → Set (Bond d → Bool) := fun _ => Set.univ
  have hone : ∀ x : Site d, ∑' k : {k : Site d // id k = x}, law d 0 (U k) ≤ 1 := fun x => by
    rw [tsum_eq_single (⟨x, rfl⟩ : {k : Site d // id k = x})
      fun k hk => absurd (Subtype.ext k.property) hk]
    exact prob_le_one
  have h := tsum_exp_travel_mul_prod_le (p := 0) (pos := id) (U := U) hone s j 0
  simp only [U, Function.id_comp, measure_univ, Finset.prod_const_one, mul_one] at h
  set T := {z : Fin j → Site d | travel 0 (List.ofFn z) ≤ N}
  calc ((T.encard : ℕ∞) : ℝ≥0∞) = ∑' _ : T, (1 : ℝ≥0∞) := (ENNReal.tsum_set_one T).symm
    _ ≤ ∑' z : T, ENNReal.ofReal (Real.exp (s * N)) *
          ENNReal.ofReal (Real.exp (-(s * travel 0 (List.ofFn z.val)))) := tsum_le_tsum fun z => by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ENNReal.one_le_ofReal,
          Real.one_le_exp_iff, ← sub_eq_add_neg, ← mul_sub]
        exact mul_nonneg hs (sub_nonneg.2 (by exact_mod_cast z.property))
    _ ≤ ∑' z : Fin j → Site d, ENNReal.ofReal (Real.exp (s * N)) *
          ENNReal.ofReal (Real.exp (-(s * travel 0 (List.ofFn z)))) :=
        tsum_comp_le_tsum_of_injective (f := ((↑) : T → Fin j → Site d))
          Subtype.val_injective fun z => ENNReal.ofReal (Real.exp (s * N)) *
            ENNReal.ofReal (Real.exp (-(s * travel 0 (List.ofFn z))))
    _ ≤ ENNReal.ofReal (Real.exp (s * N)) * stepSum d s ^ j := by
        rw [ENNReal.tsum_mul_left]
        gcongr

/-- **The number of the sets of `j` marks in small connected sets**: at most
`exp (2 s N) (∑_δ exp (-s ‖δ‖₁)) ^ j` sets of `j` sites lie in the open cluster of `0` of some
configuration in which this cluster has at most `N` sites. -/
theorem encard_marks_le (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (j N : ℕ) :
    (({Z : Finset (Site d) | Z.card = j ∧ ∃ ω, (cluster ω (0 : Site d)).encard ≤ N ∧
        (Z : Set (Site d)) ⊆ cluster ω 0}.encard : ℕ∞) : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (s * (2 * N : ℕ))) * stepSum d s ^ j := by
  classical
  set A := {Z : Finset (Site d) | Z.card = j ∧ ∃ ω, (cluster ω (0 : Site d)).encard ≤ N ∧
        (Z : Set (Site d)) ⊆ cluster ω 0}
  -- the marks in the order of a visit
  have hex : ∀ Z ∈ A, ∃ z : Fin j → Site d,
      travel 0 (List.ofFn z) ≤ 2 * N ∧ Finset.univ.image z = Z := by
    rintro Z ⟨rfl, ω, hN, hZ⟩
    have hfin : (cluster ω (0 : Site d)).Finite := Set.finite_of_encard_le_coe hN
    have h0 : (0 : Site d) ∈ cluster ω (0 : Site d) := ((network d).conn ω).refl' 0
    obtain ⟨n, hn⟩ : ∃ n, (cluster ω (0 : Site d)).ncard = n + 1 :=
      Nat.exists_eq_add_one.2 ((Set.ncard_pos hfin).2 ⟨0, h0⟩)
    have henc : (cluster ω (0 : Site d)).encard = (n + 1 : ℕ) := by
      rw [← hn, hfin.cast_ncard_eq]
    obtain ⟨l, -, hcard, hl, htr⟩ := exists_list_covering (n := n) (by rw [henc]; norm_cast)
    -- the walk visits the whole cluster
    have hall : (l.toFinset : Set (Site d)) = cluster ω 0 :=
      (Set.Finite.eq_of_subset_of_encard_le l.toFinset.finite_toSet
        (fun x hx => hl x (List.mem_toFinset.1 hx))
        (by rw [henc, Set.encard_coe_eq_coe_finsetCard, hcard]))
    obtain ⟨z, hinj, hzZ, hz⟩ := exists_list_marks l (M := Z) (by rwa [← Finset.coe_subset, hall])
    refine ⟨z, hz.trans (htr.trans ?_), Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun i _ => hzZ i) ?_⟩
    · have : n + 1 ≤ N := by
        rw [henc] at hN
        exact_mod_cast hN
      omega
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  choose! f hf hfZ using hex
  refine le_trans ?_ (encard_setOf_travel_le d hs j (2 * N))
  rw [ENat.toENNReal_le]
  exact Set.encard_le_encard_of_injOn (f := f) (fun Z hZ => hf Z hZ) fun Z hZ Z' hZ' h => by
    rw [← hfZ Z hZ, ← hfZ Z' hZ', h]

/-- **Sparse marks have a small entropy.** For every `K` and `ε > 0` there is `L₀` such that, for
`L ≥ L₀` and all `n`, at most `exp (ε n)` sets of at most `2 n / L` sites lie in some connected set
of at most `K n` sites that contains `0`. -/
theorem exists_encard_marks_le (d K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ,
      (({Z : Finset (Site d) | Z.card * L ≤ 2 * n ∧
        ∃ ω, (cluster ω (0 : Site d)).encard ≤ (K * n : ℕ) ∧
          (Z : Set (Site d)) ⊆ cluster ω 0}.encard : ℕ∞) : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp (ε * n)) := by
  set s := ε / (4 * (K + 1)) with hsdef
  have hs : 0 < s := by positivity
  set G : ℝ := (1 + 2 / s) ^ d with hG
  have hG1 : 1 ≤ G := one_le_pow₀ (by linarith [show 0 < 2 / s by positivity])
  have hlogG : 0 ≤ Real.log G := Real.log_nonneg hG1
  refine ⟨⌈4 * (1 + Real.log G) / ε⌉₊ + 1, fun L hL n => ?_⟩
  have hL0 : 0 < L := by omega
  have hLε : 4 * (1 + Real.log G) ≤ ε * L := by
    rw [← div_le_iff₀' hε]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hL)
  set M := 2 * n / L with hM
  have hML : (M : ℝ) * L ≤ 2 * n := by exact_mod_cast Nat.div_mul_le_self (2 * n) L
  set A : ℕ → Set (Finset (Site d)) := fun j => {Z | Z.card = j ∧
    ∃ ω, (cluster ω (0 : Site d)).encard ≤ (K * n : ℕ) ∧ (Z : Set (Site d)) ⊆ cluster ω 0}
  have hsub : {Z : Finset (Site d) | Z.card * L ≤ 2 * n ∧
      ∃ ω, (cluster ω (0 : Site d)).encard ≤ (K * n : ℕ) ∧ (Z : Set (Site d)) ⊆ cluster ω 0} ⊆
        ⋃ j ∈ Finset.range (M + 1), A j := fun Z ⟨hZ, h⟩ =>
    Set.mem_iUnion₂.2 ⟨Z.card, Finset.mem_range.2 (Nat.lt_succ_of_le
      ((Nat.le_div_iff_mul_le hL0).2 hZ)), rfl, h⟩
  have hexp : (M + 1 : ℝ) * (Real.exp (s * (2 * (K * n) : ℕ)) * G ^ M) ≤ Real.exp (ε * n) := by
    calc (M + 1 : ℝ) * (Real.exp (s * (2 * (K * n) : ℕ)) * G ^ M)
        ≤ Real.exp M * (Real.exp (s * (2 * (K * n) : ℕ)) * Real.exp (M * Real.log G)) := by
          rw [Real.exp_natCast_mul, Real.exp_log (by linarith)]
          gcongr
          exact Real.add_one_le_exp _
      _ = Real.exp (M * (1 + Real.log G) + s * (2 * (K * n) : ℕ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf
      _ ≤ Real.exp (ε * n) := Real.exp_le_exp.2 ?_
    have h1 : (M : ℝ) * (1 + Real.log G) ≤ ε * n / 2 := by
      have h2 := mul_le_mul_of_nonneg_left hLε (Nat.cast_nonneg (α := ℝ) M)
      have h3 := mul_le_mul_of_nonneg_left hML hε.le
      linarith
    have h4 : s * (2 * (K * n) : ℕ) ≤ ε * n / 2 := by
      have h5 : s * (4 * (K + 1)) = ε := by rw [hsdef]; field_simp
      have h6 : 0 ≤ s * n := by positivity
      calc s * (2 * (K * n) : ℕ) = s * (4 * K) * n / 2 := by push_cast; ring
        _ ≤ s * (4 * (K + 1)) * n / 2 := by gcongr; linarith
        _ = ε * n / 2 := by rw [h5]
    linarith
  calc _ ≤ ((⋃ j ∈ Finset.range (M + 1), A j).encard : ℝ≥0∞) :=
        ENat.toENNReal_le.2 (Set.encard_le_encard hsub)
    _ ≤ ∑ j ∈ Finset.range (M + 1), ((A j).encard : ℝ≥0∞) := by
        simp only [← ENNReal.tsum_set_one]
        exact tsum_biUnion_le (fun _ => (1 : ℝ≥0∞)) _ _
    _ ≤ ∑ _j ∈ Finset.range (M + 1),
          ENNReal.ofReal (Real.exp (s * (2 * (K * n) : ℕ)) * G ^ M) := by
        refine Finset.sum_le_sum fun j hj => (encard_marks_le d hs.le j (K * n)).trans ?_
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_pow (by linarith)]
        refine mul_le_mul_right ?_ _
        exact (pow_le_pow_left (stepSum_le d hs) j).trans (pow_le_pow_right₀
          (ENNReal.one_le_ofReal.2 hG1) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
    _ = ENNReal.ofReal ((M + 1 : ℝ) * (Real.exp (s * (2 * (K * n) : ℕ)) * G ^ M)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_succ]
    _ ≤ ENNReal.ofReal (Real.exp (ε * n)) := ENNReal.ofReal_le_ofReal hexp

end Percolation.Lattice
