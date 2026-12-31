/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.ArmEvent
public import Percolation.Lattice.Subcritical.Renewal.ClusterWeight
public import Percolation.Lattice.Subcritical.Renewal.Travel

/-!
# Exponential tail of the size of a subcritical cluster

Outline: `GUIDE.md` §12.12.

If the two-point function decays exponentially, `τ(0, y) ≤ exp (-κ ‖y‖)`, then the number of sites
of the open cluster of `0` has an exponential tail with an explicit rate:

`P(|C(0)| ≥ n) ≤ exp (1 - n / (4 R + 1) ^ d)`,

as soon as the radius `R` is so large that `κ R` dominates the logarithms of the volumes of the
boxes of radius `R` and `2 R` (`Lattice.law_le_encard_cluster_le`).

The proof does not use the tree-graph inequality. A cluster with `n` sites contains at least
`m = n / (4 R + 1) ^ d` sites whose mutual distances exceed `2 R` (`exists_separated_subset`). If
`m ≥ 2`, each of them is connected to the sphere of radius `R` around it inside its own box, and the
boxes are disjoint. So `m` events of probability at most `(2 R + 1) ^ d exp (-κ R)` occur
disjointly, at marks with travel at most `2 n`, and `Lattice.law_iUnion_boxAll_le` applies.
-/

@[expose] public section

open BernoulliCube MeasureTheory
open scoped ENNReal

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval} {ω : Bond d → Bool}

/-- A finite set of sites contains a subset with mutual distances greater than `2 R` that has at
least the `(4 R + 1) ^ d`-th part of its sites. -/
theorem exists_separated_subset (T : Finset (Site d)) (R : ℕ) :
    ∃ X ⊆ T, (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 * R < supNorm (x - y)) ∧
      T.card ≤ X.card * (4 * R + 1) ^ d := by
  classical
  let 𝒳 := T.powerset.filter fun X => ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 * R < supNorm (x - y)
  obtain ⟨X, hX, hmax⟩ := 𝒳.exists_max_image Finset.card ⟨∅, by simp [𝒳]⟩
  obtain ⟨hXT, hsep⟩ := Finset.mem_filter.1 hX
  rw [Finset.mem_powerset] at hXT
  refine ⟨X, hXT, hsep, ?_⟩
  have hcover : T ⊆ X.biUnion fun x => (box d (2 * R)).map (addLeftEmbedding x) := fun t ht => by
    by_contra hno
    have hfar : ∀ x ∈ X, 2 * R < supNorm (t - x) := fun x hx => by
      by_contra! hle
      exact hno (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_map.2
        ⟨t - x, mem_box.2 hle, by simp⟩⟩)
    have htX : t ∉ X := fun h => by simpa using hfar t h
    have hins : insert t X ∈ 𝒳 := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset ht hXT), ?_⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.1 hx with rfl | hxX <;>
        rcases Finset.mem_insert.1 hy with rfl | hyX
      · exact absurd rfl hxy
      · exact hfar y hyX
      · rw [← supNorm_neg, neg_sub]
        exact hfar x hxX
      · exact hsep x hxX y hyX hxy
    have h := hmax _ hins
    rw [Finset.card_insert_of_notMem htX] at h
    omega
  calc T.card ≤ _ := Finset.card_le_card hcover
    _ ≤ X.card * (4 * R + 1) ^ d := Finset.card_biUnion_le_card_mul _ _ _ fun x _ => by
        rw [Finset.card_map, card_box, show 2 * (2 * R) + 1 = 4 * R + 1 by ring]

/-! ### Arms -/

/-- The bonds with both ends in the box of radius `R` around `z`. -/
def boxBonds (R : ℕ) (z : Site d) : Finset (Bond d) :=
  (touchingBonds ((box d R).map (addLeftEmbedding z))).filter fun e =>
    ∀ x ∈ (network d).members e, supNorm (x - z) ≤ R

/-- A bond belongs to `boxBonds R z` when both ends lie in the box. -/
theorem mem_boxBonds {R : ℕ} {z : Site d} {e : Bond d} :
    e ∈ boxBonds R z ↔ ∀ x ∈ (network d).members e, supNorm (x - z) ≤ R := by
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
  have he : e.1 ∈ (network d).members e := by simp [members_network]
  exact mem_touchingBonds.2 ⟨e.1, Finset.mem_map.2 ⟨e.1 - z, mem_box.2 (h _ he), by simp⟩, he⟩

/-- An arm is certified by the bonds in its box. -/
theorem certifies_armEvent {R : ℕ} {z y : Site d} (h : (network d).conn ω z y)
    (hy : R ≤ supNorm (y - z)) : Certifies (armEvent z R) (boxBonds R z) ω := by
  obtain ⟨w, hw, hzw⟩ := exists_conn_inside_of_le_supNorm h hy
  intro ω' hω'
  refine ⟨w, hw, (network d).conn_mono (fun e => Bool.le_iff_imp.2 fun he => ?_) hzw⟩
  obtain ⟨he, hsub⟩ := Network.inside_eq_true.1 he
  exact (hω' e (mem_boxBonds.2 fun x hx => hsub hx)).trans he

/-- Boxes around sites at distance greater than `2 R` have no common bond. -/
theorem disjoint_boxBonds {R : ℕ} {z z' : Site d} (h : 2 * R < supNorm (z - z')) :
    Disjoint (boxBonds R z) (boxBonds R z') := by
  refine Finset.disjoint_left.2 fun e he he' => ?_
  have hx : e.1 ∈ (network d).members e := by simp [members_network]
  have h1 := mem_boxBonds.1 he _ hx
  have h2 := mem_boxBonds.1 he' _ hx
  have h3 := supNorm_sub_le (e.1 - z') (e.1 - z)
  rw [sub_sub_sub_cancel_left] at h3
  omega

/-- The probability of an arm under exponential decay of the two-point function. -/
theorem law_armEvent_le {κ : ℝ} (hκ : ∀ y : Site d, twoPoint p 0 y ≤ Real.exp (-(κ * supNorm y)))
    (R : ℕ) (z : Site d) :
    law d p (armEvent z R) ≤ ENNReal.ofReal ((2 * R + 1) ^ d * Real.exp (-(κ * R))) := by
  rw [← ofReal_measureReal, measureReal_armEvent]
  exact ENNReal.ofReal_le_ofReal (armProb_le_of_twoPoint_le hκ R)

/-! ### The tail -/

/-- A cluster with at least `n` sites contains `m` arms that occur disjointly, at marks with travel
at most `2 n`, for every `m ≥ 2` with `(m - 1) (4 R + 1) ^ d < n`. -/
theorem exists_marks_armEvent {R m n : ℕ} (hm : 2 ≤ m) (hmn : (m - 1) * (4 * R + 1) ^ d < n)
    (hn : (n : ℕ∞) ≤ (cluster ω (0 : Site d)).encard) :
    ∃ z : Fin m → Site d, travel 0 (List.ofFn z) ≤ 2 * n ∧
      ω ∈ boxAll fun i => armEvent (z i) R := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨l, -, hcard, hl, htr⟩ := exists_list_covering (by exact_mod_cast hn)
  obtain ⟨X, hXT, hsep, hX⟩ := exists_separated_subset l.toFinset R
  have hmX : m ≤ X.card := by
    by_contra! hlt
    have h := Nat.mul_le_mul_right ((4 * R + 1) ^ d) (show X.card ≤ m - 1 by omega)
    omega
  obtain ⟨M, hMX, rfl⟩ := Finset.exists_subset_card_eq hmX
  obtain ⟨z, hinj, hzM, hz⟩ := exists_list_marks l (hMX.trans hXT)
  refine ⟨z, by omega, fun i => boxBonds R (z i), fun i j hij => ?_, fun i => ?_⟩
  · exact disjoint_boxBonds (hsep _ (hMX (hzM i)) _ (hMX (hzM j)) (hinj.ne hij))
  · -- another mark is connected to `z i` and lies outside its box
    have : Nontrivial (Fin M.card) := Fin.nontrivial_iff_two_le.2 hm
    obtain ⟨j, hj⟩ := exists_ne i
    have hmem : ∀ i, (network d).conn ω 0 (z i) := fun i =>
      hl _ (List.mem_toFinset.1 (hXT (hMX (hzM i))))
    refine certifies_armEvent (y := z j) (Setoid.trans' _ (Setoid.symm' _ (hmem i)) (hmem j)) ?_
    have h := hsep _ (hMX (hzM j)) _ (hMX (hzM i)) (hinj.ne hj)
    omega

/-- **Exponential tail of the cluster size.** Let `τ(0, y) ≤ exp (-κ ‖y‖)` for all `y`, and let `R`
be so large that `e² (1 + 4 (4 R + 1) ^ d) ^ d (2 R + 1) ^ d ≤ exp (κ R)`. Then
`P(|C(0)| ≥ n) ≤ exp (1 - n / (4 R + 1) ^ d)` for all `n`. -/
theorem law_le_encard_cluster_le {κ : ℝ}
    (hκ : ∀ y : Site d, twoPoint p 0 y ≤ Real.exp (-(κ * supNorm y))) {R : ℕ}
    (hR : Real.exp 2 * ((1 + 4 * (4 * R + 1) ^ d) ^ d * (2 * R + 1) ^ d) ≤ Real.exp (κ * R))
    (n : ℕ) : law d p {ω | (n : ℕ∞) ≤ (cluster ω (0 : Site d)).encard} ≤
      ENNReal.ofReal (Real.exp (1 - n / (4 * R + 1) ^ d)) := by
  set N : ℝ := (4 * R + 1) ^ d with hN
  have hN0 : 0 < N := by positivity
  rcases le_or_gt (n : ℝ) N with hnN | hnN
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 (Real.one_le_exp ?_))
    rw [sub_nonneg]
    exact (div_le_one hN0).2 hnN
  -- `m` is the number of the marks
  let m := ⌈(n : ℝ) / N⌉₊
  have hm1 : (n : ℝ) / N ≤ m := Nat.le_ceil _
  have hm : 2 ≤ m := by
    have h : 1 < (n : ℝ) / N := (one_lt_div hN0).2 hnN
    exact Nat.lt_ceil.2 (by simpa using h)
  have hmn : (m - 1) * (4 * R + 1) ^ d < n := by
    have h : ((m - 1 : ℕ) : ℝ) < (n : ℝ) / N := Nat.lt_ceil.1 (by omega)
    rw [lt_div_iff₀ hN0, hN] at h
    exact_mod_cast h
  have hε : ∀ x : Site d, ∑' k : {k : Site d // id k = x}, law d p (armEvent (k : Site d) R) ≤
      ENNReal.ofReal ((2 * R + 1) ^ d * Real.exp (-(κ * R))) := fun x => by
    rw [tsum_eq_single (⟨x, rfl⟩ : {k : Site d // id k = x})
      fun k hk => absurd (Subtype.ext k.property) hk]
    exact law_armEvent_le hκ R x
  have hs : 0 < 1 / (2 * N) := by positivity
  have hsub : {ω | (n : ℕ∞) ≤ (cluster ω (0 : Site d)).encard} ⊆
      {ω | ∃ k : Fin m → Site d, travel 0 (List.ofFn (id ∘ k)) ≤ 2 * n ∧
        ω ∈ boxAll fun i => armEvent (k i) R} := fun ω hω =>
    exists_marks_armEvent hm hmn hω
  refine (measure_mono hsub).trans
    ((law_iUnion_boxAll_le (U := fun x => armEvent x R) hε hs.le m (2 * n)).trans ?_)
  -- the numerical part
  have hstep : stepSum d (1 / (2 * N)) ≤ ENNReal.ofReal ((1 + 4 * N) ^ d) := by
    refine (stepSum_le d hs).trans_eq ?_
    congr 3
    field_simp
    ring
  have hfac : (1 + 4 * N) ^ d * ((2 * R + 1) ^ d * Real.exp (-(κ * R))) ≤ Real.exp (-2) := by
    rw [← mul_assoc, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h := mul_le_mul_of_nonneg_left hR (Real.exp_nonneg (-2))
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h
  calc ENNReal.ofReal (Real.exp (1 / (2 * N) * (2 * n : ℕ))) *
        (stepSum d (1 / (2 * N)) * ENNReal.ofReal ((2 * R + 1) ^ d * Real.exp (-(κ * R)))) ^ m
      ≤ ENNReal.ofReal (Real.exp m) * ENNReal.ofReal (Real.exp (-2)) ^ m := by
        gcongr
        · rw [show 1 / (2 * N) * (2 * n : ℕ) = n / N by push_cast; field_simp]
          exact hm1
        · refine (mul_le_mul_left hstep _).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal hfac
    _ = ENNReal.ofReal (Real.exp (-m)) := by
        rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
          ← Real.exp_natCast_mul, ← Real.exp_add]
        congr 2
        ring
    _ ≤ ENNReal.ofReal (Real.exp (1 - n / N)) := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        linarith

/-- Under exponential decay of the two-point function the open cluster of `0` is almost surely
finite. -/
theorem law_infinite_cluster_eq_zero {κ : ℝ}
    (hκ : ∀ y : Site d, twoPoint p 0 y ≤ Real.exp (-(κ * supNorm y))) {R : ℕ}
    (hR : Real.exp 2 * ((1 + 4 * (4 * R + 1) ^ d) ^ d * (2 * R + 1) ^ d) ≤ Real.exp (κ * R)) :
    law d p {ω | (cluster ω (0 : Site d)).Infinite} = 0 := by
  have hlim : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (1 - n / (4 * R + 1) ^ d)))
      Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp ?_)
    simp only [sub_eq_add_neg]
    refine Filter.tendsto_atBot_add_const_left _ _ (Filter.tendsto_neg_atTop_atBot.comp ?_)
    exact tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  refine nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim fun n => ?_)
  refine (measure_mono fun ω hω => ?_).trans (law_le_encard_cluster_le hκ hR n)
  have hω : (cluster ω (0 : Site d)).Infinite := hω
  change (n : ℕ∞) ≤ _
  rw [hω.encard_eq]
  exact le_top

end Percolation.Lattice
