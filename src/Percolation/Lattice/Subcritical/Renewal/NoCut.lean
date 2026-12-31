/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.CorrelationLength
public import Percolation.Lattice.Subcritical.DecayNorm
public import Percolation.Lattice.Subcritical.Renewal.DoubleCrossing
public import Percolation.Lattice.Subcritical.Renewal.Estimates
public import Percolation.Lattice.Subcritical.Renewal.Insertion
public import Percolation.Lattice.Subcritical.Renewal.Volume
public import Percolation.Lattice.Subcritical.Scale

/-!
# Clusters without a clean site are exponentially rare

Outline: `GUIDE.md` §12.12.

Let `t` be a supporting tilt of the decay rate and `r` its height. The tilted two-point function
`exp (t · v) τ(0, v)` is bounded by `1` and does not decay in the direction of the tilt. This file
shows that its part `exp (t · v) D(v)`, the weight of the clusters of `0` that contain `v` and have
no clean site strictly between `0` and `v`, does decay, with an explicit rate.

Let `H = r(v)` be large, and cut the space between `0` and `v` into `m ≈ H / L` slabs. A cluster of
`0` that contains `v` and has no clean site between them belongs to one of three classes.

* It has more than `V H` sites. This has probability at most `exp (1 - V H / (4 R + 1) ^ d)`
  (`Lattice.law_le_encard_cluster_le`), which is smaller than `exp (-‖t‖ H)` by a factor `exp (-H)`.
* It crosses at least `8 m / 10` slabs twice, with few sites in each of them. The energy of the
  double crossings exceeds the gain `exp (‖t‖ H)` of the tilt (`Height.clusterMass_isDouble_le`).
* Otherwise at least `m / 10` slabs are crossed once and contain few sites. In each of them a local
  surgery would produce a clean site, so clusters without a clean site have a small weight compared
  with all clusters that contain `v` (`Height.clusterMass_forall_not_isCutSlab_le`).

The result is `Lattice.exp_mul_direct_le`, a bound with the explicit scale `decayScale d β`.
-/

@[expose] public section

open BernoulliCube MeasureTheory
open scoped ENNReal

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval}

namespace Height

variable {r : Height d} {L Q : ℕ} {A : Finset (Bond d)}

open Classical in
/-- **The three classes.** A cluster with at most `n ≤ m Q / 10` sites that crosses the slabs
`0, …, m - 1` has at least `8 m / 10` double slabs or at least `m / 10` available slabs, among the
slabs with at most `Q` sites of the cluster. -/
theorem le_card_isDouble_or_le_card_isAvailable (hA : IsCluster 0 A) (hL : 0 < L) {m n : ℕ}
    {v : Site d} (hv : v ∈ clusterSites 0 A) (hm : (m * L : ℝ) ≤ r v)
    (hn : (clusterSites 0 A).card ≤ n) (hQ : 10 * n ≤ m * Q) (hQ0 : 0 < Q) :
    (8 * m + 9) / 10 ≤ ((Finset.range m).filter fun i =>
        r.IsDouble L A i ∧ (r.slabSites L A i).card ≤ Q).card ∨
      (m + 9) / 10 ≤ ((Finset.range m).filter fun i => r.IsAvailable L A i Q).card := by
  let bad := (Finset.range m).filter fun i => Q < (r.slabSites L A i).card
  have hbad : 10 * bad.card ≤ m := by
    have h1 : bad.card * Q ≤ n := calc
      bad.card * Q ≤ ∑ i ∈ bad, (r.slabSites L A i).card :=
        Finset.card_nsmul_le_sum _ _ _ fun i hi => (Finset.mem_filter.1 hi).2.le
      _ ≤ (clusterSites 0 A).card := r.sum_card_slabSites_le L A bad
      _ ≤ n := hn
    refine Nat.le_of_mul_le_mul_right ?_ hQ0
    calc 10 * bad.card * Q = 10 * (bad.card * Q) := by ring
      _ ≤ 10 * n := Nat.mul_le_mul_left _ h1
      _ ≤ m * Q := hQ
  have hcover : Finset.range m ⊆ bad ∪ (((Finset.range m).filter fun i =>
        r.IsDouble L A i ∧ (r.slabSites L A i).card ≤ Q) ∪
      (Finset.range m).filter fun i => r.IsAvailable L A i Q) := fun i hi => by
    have him : i < m := Finset.mem_range.1 hi
    have hfl : ((i + 1) * L : ℤ) ≤ ⌊r v⌋ := by
      refine Int.le_floor.2 (le_trans ?_ hm)
      push_cast
      gcongr
      exact_mod_cast him
    simp only [Finset.mem_union, Finset.mem_filter, bad]
    by_cases hcard : (r.slabSites L A i).card ≤ Q
    · rcases isSingle_or_isDouble hA hL hv hfl with h | h
      · exact .inr (.inr ⟨hi, h, hcard⟩)
      · exact .inr (.inl ⟨hi, h, hcard⟩)
    · exact .inl ⟨hi, not_le.1 hcard⟩
  have h := (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  rw [Finset.card_range] at h
  omega

open Classical in
/-- The weight of the clusters without a cut is at most the sum of the weights of the three
classes. -/
theorem direct_le_add_add (r : Height d) (p : unitInterval) (hL : 9 ≤ L) (hQ0 : 0 < Q) {m n : ℕ}
    {v : Site d} (hm : (m * L : ℝ) ≤ r v) (hQ : 10 * n ≤ m * Q) :
    r.direct p false v ≤ clusterMass p (fun A : Finset (Bond d) => n < (clusterSites 0 A).card) +
      (clusterMass p (fun A => (clusterSites 0 A).card ≤ n ∧ (8 * m + 9) / 10 ≤
          ((Finset.range m).filter fun i =>
            r.IsDouble L A i ∧ (r.slabSites L A i).card ≤ Q).card) +
        clusterMass p (fun A => v ∈ clusterSites 0 A ∧ (∀ i < m, ¬r.IsCutSlab L A i) ∧
          (m + 9) / 10 ≤ ((Finset.range m).filter fun i => r.IsAvailable L A i Q).card)) := by
  refine (clusterMass_mono fun A hA hP => ?_).trans ((clusterMass_or_le p _ _).trans
    (add_le_add_right (clusterMass_or_le p _ _) _))
  obtain ⟨⟨hv, -, -⟩, hcut⟩ := hP
  rcases lt_or_ge n (clusterSites 0 A).card with hn | hn
  · exact .inl hn
  refine .inr ((le_card_isDouble_or_le_card_isAvailable hA (by omega) hv hm hn hQ hQ0).imp
    (fun h => ⟨hn, h⟩) fun h => ⟨hv, fun i hi => hcut.not_isCutSlab (by omega) ?_, h⟩)
  refine Int.le_floor.2 (le_trans ?_ hm)
  push_cast
  gcongr
  exact_mod_cast hi

end Height

/-! ### The pointwise bound -/

section Pointwise

variable {r : Height d} {β : ℕ} {lam a : ℝ}

/-- The first class: clusters with many sites. -/
theorem exp_mul_clusterMass_card_le (hd : 1 ≤ d) (hβ : 4 ≤ β) (hlam : (β : ℝ)⁻¹ ≤ lam)
    (h2 : ∀ y : Site d, twoPoint p 0 y ≤ Real.exp (-(lam * supNorm y))) (ha : a ≤ β) {H : ℝ}
    (hH : 0 ≤ H) {n : ℕ} (hn : (scaleBase d β : ℝ) ^ (4 * d + 1) * H ≤ n + 1) :
    ENNReal.ofReal (Real.exp (a * H)) *
        clusterMass p (fun A : Finset (Bond d) => n < (clusterSites 0 A).card) ≤
      ENNReal.ofReal (Real.exp (1 - H)) := by
  set X : ℝ := ((scaleBase d β : ℕ) : ℝ) with hX
  have hN0 : (0 : ℝ) < (4 * (scaleBase d β ^ 3 : ℕ) + 1) ^ d := by positivity
  have hN : (4 * (scaleBase d β ^ 3 : ℕ) + 1 : ℝ) ^ d ≤ X ^ (4 * d) := by
    rw [hX]
    exact_mod_cast box_volume_le hd hβ
  have hX0 : 0 < X := by
    rw [hX]
    exact_mod_cast (show 0 < scaleBase d β from by have := le_scaleBase hd hβ; omega)
  have hle : clusterMass p (fun A : Finset (Bond d) => n < (clusterSites 0 A).card) ≤
      law d p {ω | ((n + 1 : ℕ) : ℕ∞) ≤ (cluster ω (0 : Site d)).encard} := by
    refine clusterMass_le_law fun A hA hn ω hω => ?_
    rw [Set.mem_ofPred_eq, cluster_eq_of_mem_clusterCylinder hA hω,
      Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hn
  have hvol := hle.trans (law_le_encard_cluster_le h2 (radius_le_exp hd hβ hlam) (n + 1))
  refine (mul_le_mul_right hvol _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  -- `(β + 1) H ≤ (n + 1) / N`
  have hβX : (β : ℝ) + 1 ≤ X := by
    have h1 := mul_beta_le_scaleBase (β := β) hd
    rw [hX]
    exact_mod_cast (show β + 1 ≤ scaleBase d β by omega)
  have hkey : ((β : ℝ) + 1) * H ≤ ((n + 1 : ℕ) : ℝ) / (4 * (scaleBase d β ^ 3 : ℕ) + 1) ^ d := by
    rw [le_div_iff₀ hN0]
    calc ((β : ℝ) + 1) * H * (4 * (scaleBase d β ^ 3 : ℕ) + 1) ^ d
        ≤ X * H * X ^ (4 * d) := by gcongr
      _ = X ^ (4 * d + 1) * H := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  have haH : a * H ≤ β * H := mul_le_mul_of_nonneg_right ha hH
  linarith

open Classical in
/-- The second class: clusters that cross most slabs twice. -/
theorem exp_mul_clusterMass_isDouble_le (hd : 1 ≤ d) (hβ : 4 ≤ β) (ha : ((d : ℝ) * β)⁻¹ ≤ a)
    (h1 : ∀ y, Real.exp (a * r y) * twoPoint p 0 y ≤ 1) {H : ℝ} {m n : ℕ}
    (hm : 19 / 20 * H ≤ m * slabHeight d β) (hH : 0 ≤ H)
    (hn : (n : ℝ) ≤ (scaleBase d β : ℝ) ^ (4 * d + 1) * H) :
    ENNReal.ofReal (Real.exp (a * H)) * clusterMass p (fun A => (clusterSites 0 A).card ≤ n ∧
        (8 * m + 9) / 10 ≤ ((Finset.range m).filter fun i =>
          r.IsDouble (slabHeight d β) A i ∧
            (r.slabSites (slabHeight d β) A i).card ≤ slabVolume d β).card) ≤
      ENNReal.ofReal (Real.exp (-(a * H / 4))) := by
  have hX := le_scaleBase hd hβ
  have ha0 : 0 < a := lt_of_lt_of_le (inv_pos.2 (by positivity)) ha
  set V : ℝ := (scaleBase d β : ℝ) ^ (4 * d + 1) with hV
  have hV0 : 0 < V := pow_pos (by exact_mod_cast (show 0 < scaleBase d β by omega)) _
  have hs : 0 < a / (20 * V) := by positivity
  have hL40 : (40 : ℝ) ≤ slabHeight d β := by
    have h : scaleBase d β ^ 1 ≤ scaleBase d β ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at h
    exact_mod_cast (show 40 ≤ scaleBase d β ^ 4 by omega)
  have hL0 : 0 < slabHeight d β := by exact_mod_cast (show (0 : ℝ) < slabHeight d β by linarith)
  refine (mul_le_mul_right (Height.clusterMass_isDouble_le ha0.le h1 hL0 (slabVolume d β) m n
    ((8 * m + 9) / 10) hs.le) _).trans ?_
  set L : ℝ := ((slabHeight d β : ℕ) : ℝ) with hL
  set j := (8 * m + 9) / 10 with hj
  -- one crossing
  have hone : stepSum d (a / (20 * V)) *
      ENNReal.ofReal ((2 * (slabVolume d β : ℝ) + 1) ^ d * Real.exp (-(a * (L - 2)))) ≤
        ENNReal.ofReal (Real.exp (-(9 / 10 * (a * L)))) := by
    refine (mul_le_mul_left (stepSum_le d hs) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 + 2 / (a / (20 * V))) ^ d * (2 * (slabVolume d β : ℝ) + 1) ^ d *
          Real.exp (-(a * (L - 2)))
        ≤ Real.exp (a * L / 20) * Real.exp (-(a * (L - 2))) := by
          gcongr
          exact entropy_le_exp hd hβ ha
      _ ≤ Real.exp (-(9 / 10 * (a * L))) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left hL40 ha0.le
          linarith
  have hjm : (8 * m : ℝ) ≤ 10 * j := by exact_mod_cast (show 8 * m ≤ 10 * j by omega)
  calc ENNReal.ofReal (Real.exp (a * H)) *
        (ENNReal.ofReal (Real.exp (a / (20 * V) * (2 * n : ℕ))) * (stepSum d (a / (20 * V)) *
          ENNReal.ofReal ((2 * (slabVolume d β : ℝ) + 1) ^ d *
            Real.exp (-(a * (L - 2))))) ^ (2 * j))
      ≤ ENNReal.ofReal (Real.exp (a * H)) * (ENNReal.ofReal (Real.exp (a * H / 10)) *
          ENNReal.ofReal (Real.exp (-(9 / 10 * (a * L)))) ^ (2 * j)) := by
        gcongr
        calc a / (20 * V) * (2 * n : ℕ) = a * n / (10 * V) := by
              push_cast
              field_simp
              ring
          _ ≤ a * (V * H) / (10 * V) := by gcongr
          _ = a * H / 10 := by field_simp
    _ = ENNReal.ofReal (Real.exp (a * H + (a * H / 10 +
          (2 * j : ℕ) * -(9 / 10 * (a * L))))) := by
        rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_natCast_mul,
          ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
          ← Real.exp_add, ← Real.exp_add]
    _ ≤ ENNReal.ofReal (Real.exp (-(a * H / 4))) := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have hL0' : 0 ≤ a * L := mul_nonneg ha0.le (by linarith)
        have h3 := mul_le_mul_of_nonneg_right hjm hL0'
        have h4 := mul_le_mul_of_nonneg_left hm ha0.le
        have h5 := mul_nonneg ha0.le hH
        push_cast
        linarith

/-- The third class: clusters without a cut, although many slabs admit a surgery. -/
private theorem inv_pow_le_exp {K : ℕ} (hK : 0 < K) {L H : ℝ} (hL : 0 < L) {m : ℕ}
    (hm : 19 / 20 * H ≤ m * L) :
    ((1 + (K : ℝ)⁻¹) ^ ((m + 9) / 10))⁻¹ ≤ Real.exp (-(H / (100 * K * L))) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set h := (m + 9) / 10
  have hmh : (m : ℝ) ≤ 10 * h := by exact_mod_cast (show m ≤ 10 * h by omega)
  -- `log (1 + 1 / K) ≥ 1 / (K + 1) ≥ 1 / (2 K)`
  have hlog : (2 * K : ℝ)⁻¹ ≤ Real.log (1 + (K : ℝ)⁻¹) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
    rw [show 1 - (1 + (K : ℝ)⁻¹)⁻¹ = (K + 1 : ℝ)⁻¹ by field_simp; ring]
    exact inv_anti₀ (by positivity) (by linarith)
  rw [← Real.exp_log (show 0 < 1 + (K : ℝ)⁻¹ by positivity), ← Real.exp_natCast_mul, ← Real.exp_neg]
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  calc H / (100 * K * L) ≤ (20 / 19 * (m * L)) / (100 * K * L) := by
        gcongr
        linarith
    _ = m / 95 * (K : ℝ)⁻¹ := by
        field_simp
        ring
    _ ≤ h / 2 * (K : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = h * (2 * K : ℝ)⁻¹ := by
        rw [mul_inv]
        ring
    _ ≤ h * Real.log (1 + (K : ℝ)⁻¹) := by gcongr

/-- The bounds of the three classes add up: `exp (1 - H) + exp (-a H / 4) + exp (-y) ≤ 6 exp (-y)`
for `y = H / (100 K L)`. -/
private theorem three_classes_le {K L H : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hH : 0 ≤ H)
    (haL : 1 ≤ a * L) :
    Real.exp (1 - H) + (Real.exp (-(a * H / 4)) + Real.exp (-(H / (100 * K * L)))) ≤
      6 * Real.exp (-(H / (100 * K * L))) := by
  have hL0 : 0 < L := by linarith
  have hKL : L ≤ K * L := le_mul_of_one_le_left hL0.le hK
  have h1 : Real.exp (1 - H) ≤ 3 * Real.exp (-(H / (100 * K * L))) := by
    have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h4 : H / (100 * K * L) ≤ H := div_le_self hH (by linarith)
    calc Real.exp (1 - H) = Real.exp 1 * Real.exp (-H) := by rw [← Real.exp_add]; ring_nf
      _ ≤ 3 * Real.exp (-(H / (100 * K * L))) := by gcongr
  have h2 : Real.exp (-(a * H / 4)) ≤ Real.exp (-(H / (100 * K * L))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [div_le_iff₀ (by positivity)]
    calc H ≤ H * (a * L) := le_mul_of_one_le_right hH haL
      _ = a * H * L := by ring
      _ ≤ a * H * (25 * (K * L)) := by
          have ha : 0 ≤ a := (pos_of_mul_pos_left (zero_lt_one.trans_le haL) hL0.le).le
          exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ha hH)
      _ = a * H / 4 * (100 * K * L) := by ring
  linarith [Real.exp_pos (-(H / (100 * K * L)))]

/-- The number `m` of the slabs of height `L` below the height `H`, and the number `n` of the sites
that separates the first class from the others: if every slab contained at least `Q` sites, a tenth
of the slabs would contain `n` sites. -/
private theorem exists_slab_counts (hd : 1 ≤ d) (hβ : 4 ≤ β) {H : ℝ}
    (hH : 20 * (slabHeight d β : ℝ) ≤ H) : ∃ m n : ℕ, m * (slabHeight d β : ℝ) ≤ H ∧
      19 / 20 * H ≤ m * (slabHeight d β : ℝ) ∧ (n : ℝ) ≤ (scaleBase d β : ℝ) ^ (4 * d + 1) * H ∧
      (scaleBase d β : ℝ) ^ (4 * d + 1) * H ≤ n + 1 ∧ 10 * n ≤ m * slabVolume d β := by
  have hX : (400 : ℝ) ≤ (scaleBase d β : ℕ) := by exact_mod_cast le_scaleBase hd hβ
  have hXL : ((scaleBase d β : ℕ) : ℝ) ≤ slabHeight d β := by
    exact_mod_cast Nat.le_self_pow (by omega) _
  have hL0 : (0 : ℝ) < slabHeight d β := by linarith
  have hH0 : 0 < H := by linarith
  set m := ⌊H / slabHeight d β⌋₊
  set n := ⌊((scaleBase d β : ℕ) : ℝ) ^ (4 * d + 1) * H⌋₊
  have hLm : 19 / 20 * H ≤ m * (slabHeight d β : ℝ) := by
    have h : H < (m + 1) * (slabHeight d β : ℝ) := (div_lt_iff₀ hL0).1 (Nat.lt_floor_add_one _)
    linarith
  have hn : (n : ℝ) ≤ ((scaleBase d β : ℕ) : ℝ) ^ (4 * d + 1) * H := Nat.floor_le (by positivity)
  refine ⟨m, n, (le_div_iff₀ hL0).1 (Nat.floor_le (by positivity)), hLm, hn,
    (Nat.lt_floor_add_one _).le, ?_⟩
  have h : (10 * n : ℝ) ≤ m * (slabVolume d β : ℕ) := calc
    (10 * n : ℝ) ≤ ((scaleBase d β : ℕ) : ℝ) ^ (4 * d + 1) * (10 * H) := by linarith
    _ ≤ ((scaleBase d β : ℕ) : ℝ) ^ (4 * d + 1) *
          ((scaleBase d β : ℕ) * (m * (slabHeight d β : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [mul_le_mul hX hLm (by positivity) (by linarith)]
    _ = m * (slabVolume d β : ℕ) := by
        rw [slabHeight, slabVolume]
        push_cast
        ring
  exact_mod_cast h

/-- The bound for a site `v` with many slabs between the heights of `0` and `v`. -/
private theorem exp_mul_direct_le_of_large {i₀ : Fin d} {σ : ℤˣ} (hr : r.HasAxis i₀ σ)
    (hβ : 4 ≤ β) (hp : (β : ℝ)⁻¹ ≤ p) (hq : (β : ℝ)⁻¹ ≤ 1 - p) (hlam : (β : ℝ)⁻¹ ≤ lam)
    (haβ : a ≤ β) (ha : ((d : ℝ) * β)⁻¹ ≤ a) (h1 : ∀ y, Real.exp (a * r y) * twoPoint p 0 y ≤ 1)
    (h2 : ∀ y : Site d, twoPoint p 0 y ≤ Real.exp (-(lam * supNorm y))) {v : Site d}
    (hv : 20 * (slabHeight d β : ℝ) ≤ r v) :
    ENNReal.ofReal (Real.exp (a * r v)) * r.direct p false v ≤
      ENNReal.ofReal (6 * Real.exp (-(r v /
        (100 * (surgeryCost d β (slabHeight d β) (slabVolume d β) : ℕ) * slabHeight d β)))) := by
  classical
  have hd : 1 ≤ d := i₀.pos
  have hXN := le_scaleBase hd hβ
  have hKN : 0 < surgeryCost d β (slabHeight d β) (slabVolume d β) := pow_pos (by omega) _
  have hLN : scaleBase d β ≤ slabHeight d β := Nat.le_self_pow (by omega) _
  have hX : (400 : ℝ) ≤ (scaleBase d β : ℕ) := by exact_mod_cast hXN
  have hXL : ((scaleBase d β : ℕ) : ℝ) ≤ slabHeight d β := by exact_mod_cast hLN
  have hL0 : (0 : ℝ) < slabHeight d β := by linarith
  have hH0 : 0 < r v := by linarith
  obtain ⟨m, n, hmL, hLm, hn, hn', hQ⟩ := exists_slab_counts hd hβ hv
  -- the three classes
  have hc1 := exp_mul_clusterMass_card_le hd hβ hlam h2 haβ hH0.le hn'
  have hc2 := exp_mul_clusterMass_isDouble_le hd hβ ha h1 hLm hH0.le hn
  have hc3 : ENNReal.ofReal (Real.exp (a * r v)) * clusterMass p (fun A =>
      v ∈ clusterSites 0 A ∧ (∀ i < m, ¬r.IsCutSlab (slabHeight d β) A i) ∧ (m + 9) / 10 ≤
        ((Finset.range m).filter fun i =>
          r.IsAvailable (slabHeight d β) A i (slabVolume d β)).card) ≤
      ENNReal.ofReal (Real.exp (-(r v /
        (100 * (surgeryCost d β (slabHeight d β) (slabVolume d β) : ℕ) * slabHeight d β)))) := by
    refine (mul_le_mul_right (Height.clusterMass_forall_not_isCutSlab_le hr (by omega) hp hq
      (by omega) hmL ((m + 9) / 10)) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_left_comm]
    exact ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right (by positivity) (h1 v)).trans
      (inv_pow_le_exp hKN hL0 hLm))
  refine (mul_le_mul_right (Height.direct_le_add_add r p (by omega) (pow_pos (by omega) _) hmL hQ)
    _).trans ?_
  rw [mul_add, mul_add]
  refine (add_le_add hc1 (add_le_add hc2 hc3)).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity),
    ← ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (three_classes_le (by exact_mod_cast hKN) (by linarith)
    hH0.le ?_)
  -- `a L ≥ 1`
  have hdβ : (0 : ℝ) < d * β := by exact_mod_cast Nat.mul_pos hd (show 0 < β by omega)
  have hbase : (d : ℝ) * β ≤ slabHeight d β := by
    refine le_trans ?_ hXL
    rw [scaleBase]
    push_cast
    linarith
  calc (1 : ℝ) = ((d : ℝ) * β)⁻¹ * (d * β) := (inv_mul_cancel₀ hdβ.ne').symm
    _ ≤ a * slabHeight d β := mul_le_mul ha hbase hdβ.le ((inv_pos.2 hdβ).le.trans ha)

/-- The two-point function decays with the rate `lam / 2` even after the tilt, where the tilt does
not compensate half of the decay. -/
private theorem exp_mul_twoPoint_le_of_le_half (hβ : 0 < β) (hlam : (β : ℝ)⁻¹ ≤ lam) {D : ℝ}
    (hD : 2 * (β : ℝ) ≤ D) {v : Site d} (h2 : twoPoint p 0 v ≤ Real.exp (-(lam * supNorm v)))
    (hcone : a * r v ≤ lam * supNorm v / 2) :
    Real.exp (a * r v) * twoPoint p 0 v ≤ 6 * Real.exp (-(supNorm v / D)) := by
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast hβ
  calc Real.exp (a * r v) * twoPoint p 0 v
      ≤ Real.exp (lam * supNorm v / 2) * Real.exp (-(lam * supNorm v)) :=
        mul_le_mul (Real.exp_le_exp.2 hcone) h2 (twoPoint_nonneg p 0 v) (Real.exp_nonneg _)
    _ = Real.exp (-(lam / 2 * supNorm v)) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (-(supNorm v / D)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        rw [div_eq_inv_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have h3 : D⁻¹ ≤ (2 * β : ℝ)⁻¹ := inv_anti₀ (by linarith) hD
        rw [mul_inv] at h3
        linarith
    _ ≤ 6 * Real.exp (-(supNorm v / D)) := by linarith [Real.exp_pos (-((supNorm v : ℝ) / D))]

/-- **Clusters without a clean site are exponentially rare.** Let `β ≥ 4` bound `1 / p`,
`1 / (1 - p)`, `1 / λ` and `λ`. If `exp (a r(y)) τ(0, y) ≤ 1` and `τ(0, y) ≤ exp (-λ ‖y‖)` for all
`y`, and `λ / d ≤ a ≤ λ`, then the weight of the clusters of `0` without a clean site strictly
between `0` and `v` is at most `6 exp (-a r(v) - ‖v‖ / decayScale d β)`. -/
theorem exp_mul_direct_le {i₀ : Fin d} {σ : ℤˣ} (hr : r.HasAxis i₀ σ) (hβ : 4 ≤ β)
    (hp : (β : ℝ)⁻¹ ≤ p) (hq : (β : ℝ)⁻¹ ≤ 1 - p) (hlam : (β : ℝ)⁻¹ ≤ lam) (hlamβ : lam ≤ β)
    (halam : a ≤ lam) (hda : lam ≤ d * a) (h1 : ∀ y, Real.exp (a * r y) * twoPoint p 0 y ≤ 1)
    (h2 : ∀ y : Site d, twoPoint p 0 y ≤ Real.exp (-(lam * supNorm y))) (v : Site d) :
    ENNReal.ofReal (Real.exp (a * r v)) * r.direct p false v ≤
      ENNReal.ofReal (6 * Real.exp (-(supNorm v / decayScale d β))) := by
  have hd : 1 ≤ d := i₀.pos
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast (show 0 < β by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hlam0 : 0 < lam := (inv_pos.2 hβ0).trans_le hlam
  have ha0 : 0 < a := pos_of_mul_pos_right (hlam0.trans_le hda) hd0.le
  have hv0 : (0 : ℝ) ≤ supNorm v := Nat.cast_nonneg _
  -- the decay scale is `M = 200 K L`
  have hM : (decayScale d β : ℝ) = 2 * (100 *
      (surgeryCost d β (slabHeight d β) (slabVolume d β) : ℕ) * slabHeight d β) := by
    rw [decayScale]
    push_cast
    ring
  have hMN := le_decayScale hd hβ
  have hLN : scaleBase d β ≤ slabHeight d β :=
    Nat.le_self_pow (by omega) _
  have hML : 200 * (slabHeight d β : ℝ) ≤ decayScale d β := by exact_mod_cast hMN
  have hβL : 100 * (β : ℝ) ≤ slabHeight d β := by
    exact_mod_cast (mul_beta_le_scaleBase hd).trans hLN
  -- the trivial bound by the two-point function
  have htriv : ENNReal.ofReal (Real.exp (a * r v)) * r.direct p false v ≤
      ENNReal.ofReal (Real.exp (a * r v) * twoPoint p 0 v) := by
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact mul_le_mul_right ((r.direct_le_reach p false v).trans (r.reach_le_twoPoint p false v)) _
  rcases le_or_gt (a * r v) (lam * supNorm v / 2) with hcone | hcone
  · -- the tilt does not compensate the decay
    exact htriv.trans (ENNReal.ofReal_le_ofReal
      (exp_mul_twoPoint_le_of_le_half (by omega) hlam (by linarith) (h2 v) hcone))
  -- otherwise `‖v‖ ≤ 2 r(v)`
  have hH0 : 0 < r v := pos_of_mul_pos_right
    ((by positivity : 0 ≤ lam * supNorm v / 2).trans_lt hcone) ha0.le
  have hvH : (supNorm v : ℝ) ≤ 2 * r v := by
    have h3 : a * r v ≤ lam * r v := mul_le_mul_of_nonneg_right halam hH0.le
    refine le_of_mul_le_mul_left ?_ hlam0
    linarith
  rcases lt_or_ge (r v) (20 * slabHeight d β) with hHL | hHL
  · -- few slabs
    refine htriv.trans (ENNReal.ofReal_le_ofReal ((h1 v).trans ?_))
    have hy1 : (supNorm v : ℝ) / decayScale d β ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h4 := Real.exp_le_exp.2 (neg_le_neg hy1)
    rw [Real.exp_neg 1] at h4
    have h5 : (3 : ℝ)⁻¹ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos _) h3.le
    linarith
  · -- many slabs
    have ha : ((d : ℝ) * β)⁻¹ ≤ a := by
      rw [mul_inv, ← div_eq_inv_mul, div_le_iff₀ hd0, mul_comm a]
      exact hlam.trans hda
    refine (exp_mul_direct_le_of_large hr hβ hp hq hlam (halam.trans hlamβ) ha h1 h2 hHL).trans
      (ENNReal.ofReal_le_ofReal ?_)
    gcongr 6 * Real.exp (-?_)
    rw [hM, ← div_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith

end Pointwise

end Percolation.Lattice
