/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Renewal.SurgeryCost
public import Percolation.Tools.Analysis.TsumFiber

/-!
# Clusters without cut slabs are rare

Outline: `GUIDE.md` §12.12.

Let the slabs `0, …, m - 1` lie between the heights of `0` and `v`. A cluster of `0` that contains
`v`, has at least `h` available slabs, and has no cut slab, is exponentially unlikely in `h`
compared with the event that `0` is connected to `v`: the total weight of these clusters is at most
`(1 + 1 / K) ^ (-h) τ(0, v)`, where `K = surgeryCost d β L Q`
(`Height.clusterMass_forall_not_isCutSlab_le`). So every available slab costs a constant factor.

The proof inserts cuts one at a time. Let `σ_j` be the total weight of the clusters that contain
`v`, have exactly `j` cut slabs, and have at least `h - j` slabs that are available and not cut
(`Height.cutMass`). Consider the pairs of such a cluster and a slab that is available and not cut.
The surgery `Height.HasAxis.exists_surgery` in this slab leads to a cluster of `σ_{j + 1}` with a
marked cut slab. It costs at most a factor `β ^ b`, where `b = surgeryBonds d L Q`. The new cluster
and the marked slab determine the region of the surgery, and the old cluster is determined by its at
most `b` bonds in this region, so at most `2 ^ b` pairs lead to one image. Hence, with
`K = (2 β) ^ b`,

`(h - j) σ_j ≤ K (j + 1) σ_{j + 1}`   (`Height.HasAxis.mul_cutMass_le`),

and so `C(h, j) σ_0 ≤ K ^ j σ_j`. The sum over all `j ≤ h`, that is, over all subsets of the `h`
slabs, is `(1 + 1 / K) ^ h σ_0 ≤ ∑_j σ_j ≤ τ(0, v)`.
-/

@[expose] public section

open scoped ENNReal

namespace Percolation

namespace Lattice.Height

variable {d : ℕ} {r : Height d} {L Q m h i : ℕ} {A A' : Finset (Bond d)} {i₀ : Fin d} {σ : ℤˣ}
  {v : Site d} {p : unitInterval} {β : ℕ}

open Classical in
/-- The cut slabs among the slabs `0, …, m - 1`. -/
noncomputable def cutSlabs (r : Height d) (L : ℕ) (A : Finset (Bond d)) (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter (r.IsCutSlab L A ·)

open Classical in
/-- The slabs among `0, …, m - 1` that are available and not cut. -/
noncomputable def freeSlabs (r : Height d) (L : ℕ) (A : Finset (Bond d)) (m Q : ℕ) : Finset ℕ :=
  (Finset.range m).filter fun i => r.IsAvailable L A i Q ∧ ¬r.IsCutSlab L A i

/-- The total weight of the clusters of `0` that contain `v`, have exactly `j` cut slabs among the
slabs `0, …, m - 1`, and have at least `h - j` slabs among them that are available and not cut. -/
noncomputable def cutMass (r : Height d) (p : unitInterval) (L Q m h : ℕ) (v : Site d) (j : ℕ) :
    ℝ≥0∞ :=
  clusterMass p fun A => v ∈ clusterSites 0 A ∧ (r.cutSlabs L A m).card = j ∧
    h ≤ j + (r.freeSlabs L A m Q).card

/-- Membership in `Height.cutSlabs`. -/
@[simp]
theorem mem_cutSlabs : i ∈ r.cutSlabs L A m ↔ i < m ∧ r.IsCutSlab L A i := by
  classical
  rw [cutSlabs, Finset.mem_filter, Finset.mem_range]

/-- Membership in `Height.freeSlabs`. -/
@[simp]
theorem mem_freeSlabs :
    i ∈ r.freeSlabs L A m Q ↔ i < m ∧ r.IsAvailable L A i Q ∧ ¬r.IsCutSlab L A i := by
  classical
  rw [freeSlabs, Finset.mem_filter, Finset.mem_range]

/-- The slabs `0, …, m - 1` lie below a site of height at least `m L`. -/
theorem add_one_mul_le_floor (hv : (m * L : ℝ) ≤ r v) (hi : i < m) :
    ((i + 1) * L : ℤ) ≤ ⌊r v⌋ := by
  refine Int.le_floor.2 (le_trans ?_ hv)
  exact_mod_cast Nat.mul_le_mul_right L (Nat.succ_le_of_lt hi)

/-- **One insertion.** The surgery in a slab that is available and not cut makes it a cut slab and
leaves the other slabs as they are. The old cluster is determined by the new one, the number of the
slab, and the bonds of the old cluster in the region of the surgery. -/
theorem HasAxis.exists_insertion (hr : r.HasAxis i₀ σ) (hβ : 0 < β) (hp : (β : ℝ)⁻¹ ≤ p)
    (hq : (β : ℝ)⁻¹ ≤ 1 - p) (hL : 9 ≤ L) (hv : (m * L : ℝ) ≤ r v) (hA : IsCluster 0 A)
    (hvA : v ∈ clusterSites 0 A) (hi : i ∈ r.freeSlabs L A m Q) :
    ∃ A', IsCluster 0 A' ∧ v ∈ clusterSites 0 A' ∧ i ∈ r.cutSlabs L A' m ∧
      (r.cutSlabs L A' m).card = (r.cutSlabs L A m).card + 1 ∧
      (r.freeSlabs L A' m Q).card + 1 = (r.freeSlabs L A m Q).card ∧
      (r.surgeryRegion L A' i Q).card ≤ surgeryBonds d L Q ∧
      (∀ e ∉ r.surgeryRegion L A' i Q, e ∈ A' ↔ e ∈ A) ∧
      clusterWeight p 0 A ≤ β ^ surgeryBonds d L Q * clusterWeight p 0 A' := by
  classical
  obtain ⟨him, hav, hcut⟩ := mem_freeSlabs.1 hi
  obtain ⟨A', hA', hvA', hcut', hF, hE, hS, hw⟩ :=
    hr.exists_surgery hL hA hav hvA (add_one_mul_le_floor hv him)
  have h₁ : r.cutSlabs L A' m = insert i (r.cutSlabs L A m) := by
    ext i'
    rw [Finset.mem_insert, mem_cutSlabs, mem_cutSlabs]
    rcases eq_or_ne i' i with rfl | hne
    · simp only [him, hcut', and_self, true_or]
    · simp only [(hS i' hne).1, hne, false_or]
  have h₂ : r.freeSlabs L A' m Q = (r.freeSlabs L A m Q).erase i := by
    ext i'
    rw [Finset.mem_erase, mem_freeSlabs, mem_freeSlabs]
    rcases eq_or_ne i' i with rfl | hne
    · simp only [hcut', not_true_eq_false, and_false, ne_eq, false_and]
    · simp only [(hS i' hne).1, (hS i' hne).2, ne_eq, hne, not_false_eq_true, true_and]
  refine ⟨A', hA', hvA', mem_cutSlabs.2 ⟨him, hcut'⟩, ?_, ?_, ?_, hF ▸ hE, hw hβ hp hq⟩
  · rw [h₁, Finset.card_insert_of_notMem fun h => hcut (mem_cutSlabs.1 h).2]
  · rw [h₂, Finset.card_erase_add_one hi]
  · rw [hF]
    exact card_surgeryRegion_le hav.2

/-- The sum of the weights over the clusters with a marked slab. -/
theorem tsum_sigma_clusterWeight (p : unitInterval) (S : Set (Finset (Bond d)))
    (s : Finset (Bond d) → Finset ℕ) :
    ∑' x : (A : S) × s A.val, clusterWeight p 0 x.1.val =
      ∑' A : S, (s A.val).card * clusterWeight p 0 A.val := by
  rw [tsum_sigma']
  refine tsum_congr fun A => (tsum_fintype _).trans
    ((Finset.sum_const (clusterWeight p 0 A.val)).trans ?_)
  rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

/-- **The insertion of one cut**: `(h - j) σ_j ≤ K (j + 1) σ_{j + 1}`. -/
theorem HasAxis.mul_cutMass_le (hr : r.HasAxis i₀ σ) (hβ : 0 < β) (hp : (β : ℝ)⁻¹ ≤ p)
    (hq : (β : ℝ)⁻¹ ≤ 1 - p) (hL : 9 ≤ L) (hv : (m * L : ℝ) ≤ r v) (h j : ℕ) :
    ((h - j : ℕ) : ℝ≥0∞) * r.cutMass p L Q m h v j ≤
      (surgeryCost d β L Q * (j + 1) : ℕ) * r.cutMass p L Q m h v (j + 1) := by
  classical
  let S : ℕ → Set (Finset (Bond d)) := fun j => {A | IsCluster 0 A ∧ v ∈ clusterSites 0 A ∧
    (r.cutSlabs L A m).card = j ∧ h ≤ j + (r.freeSlabs L A m Q).card}
  -- the surgery maps clusters with a marked free slab to clusters with a marked cut slab
  have key : ∀ x : (A : S j) × r.freeSlabs L A.val m Q,
      ∃ y : (A : S (j + 1)) × r.cutSlabs L A.val m, y.2.val = x.2.val ∧
        (r.surgeryRegion L y.1.val y.2.val Q).card ≤ surgeryBonds d L Q ∧
        (∀ e ∉ r.surgeryRegion L y.1.val y.2.val Q, e ∈ y.1.val ↔ e ∈ x.1.val) ∧
        clusterWeight p 0 x.1.val ≤ β ^ surgeryBonds d L Q * clusterWeight p 0 y.1.val := by
    rintro ⟨⟨A, hA, hvA, hcut, hfree⟩, i, hi⟩
    obtain ⟨A', hA', hvA', hi', h₁, h₂, hF, hE, hw⟩ :=
      hr.exists_insertion hβ hp hq hL hv hA hvA hi
    exact ⟨⟨⟨A', hA', hvA', by omega, by omega⟩, i, hi'⟩, rfl, hF, hE, hw⟩
  choose φ hφi hφF hφE hφw using key
  -- the old cluster is determined by its bonds in the region
  have hfib : ∀ y, (φ ⁻¹' {y}).encard ≤ (2 ^ surgeryBonds d L Q : ℕ) := fun y => by
    rcases (φ ⁻¹' {y}).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
    · rw [he, Set.encard_empty]
      exact zero_le
    let F := r.surgeryRegion L y.1.val y.2.val Q
    have hF : F.card ≤ surgeryBonds d L Q := by
      obtain rfl : φ x₀ = y := hx₀
      exact hφF x₀
    have hinj : Set.InjOn (fun x : (A : S j) × r.freeSlabs L A.val m Q => x.1.val ∩ F)
        (φ ⁻¹' {y}) := fun x hx x' hx' hxx' => by
      have hi : x.2.val = x'.2.val := by
        rw [← hφi x, ← hφi x', show φ x = y from hx, show φ x' = y from hx']
      have hA : x.1.val = x'.1.val := by
        ext e
        by_cases he : e ∈ F
        · simpa [he] using Finset.ext_iff.1 hxx' e
        · obtain rfl : φ x = y := hx
          have h' := hφE x' e
          rw [show φ x' = φ x from hx'] at h'
          exact (hφE x e he).symm.trans (h' he)
      obtain ⟨⟨A, hA₁⟩, i, hi₁⟩ := x
      obtain ⟨⟨A', hA₂⟩, i', hi₂⟩ := x'
      obtain rfl : A = A' := hA
      obtain rfl : i = i' := hi
      rfl
    calc (φ ⁻¹' {y}).encard ≤ (F.powerset : Set (Finset (Bond d))).encard :=
          Set.encard_le_encard_of_injOn
            (fun x _ => Finset.mem_coe.2 (Finset.mem_powerset.2 Finset.inter_subset_right)) hinj
      _ ≤ (2 ^ surgeryBonds d L Q : ℕ) := by
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_powerset]
        exact_mod_cast Nat.pow_le_pow_right two_pos hF
  calc ((h - j : ℕ) : ℝ≥0∞) * r.cutMass p L Q m h v j
      = ∑' A : S j, ((h - j : ℕ) : ℝ≥0∞) * clusterWeight p 0 A.val := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' A : S j, (r.freeSlabs L A.val m Q).card * clusterWeight p 0 A.val :=
      tsum_le_tsum fun A => by
        have := A.property.2.2.2
        gcongr
        omega
    _ = ∑' x : (A : S j) × r.freeSlabs L A.val m Q, clusterWeight p 0 x.1.val :=
      (tsum_sigma_clusterWeight p (S j) fun A => r.freeSlabs L A m Q).symm
    _ ≤ (2 ^ surgeryBonds d L Q : ℕ) * β ^ surgeryBonds d L Q *
        ∑' y : (A : S (j + 1)) × r.cutSlabs L A.val m, clusterWeight p 0 y.1.val :=
      ENNReal.tsum_le_mul_tsum_of_encard_preimage_le φ hφw hfib
    _ = (2 ^ surgeryBonds d L Q : ℕ) * β ^ surgeryBonds d L Q *
        ∑' A : S (j + 1), (r.cutSlabs L A.val m).card * clusterWeight p 0 A.val := by
      rw [tsum_sigma_clusterWeight p (S (j + 1)) fun A => r.cutSlabs L A m]
    _ = (2 ^ surgeryBonds d L Q : ℕ) * β ^ surgeryBonds d L Q *
        ∑' A : S (j + 1), (j + 1 : ℕ) * clusterWeight p 0 A.val := by
      congr 1
      exact tsum_congr fun A => by rw [A.property.2.2.1]
    _ = (surgeryCost d β L Q * (j + 1) : ℕ) * r.cutMass p L Q m h v (j + 1) := by
      rw [ENNReal.tsum_mul_left, ← mul_assoc, surgeryCost_def, mul_pow]
      push_cast
      rfl

/-- **Cuts in an arbitrary set of `j` slabs**: `C(h, j) σ_0 ≤ K ^ j σ_j`. -/
theorem HasAxis.choose_mul_cutMass_zero_le (hr : r.HasAxis i₀ σ) (hβ : 0 < β)
    (hp : (β : ℝ)⁻¹ ≤ p) (hq : (β : ℝ)⁻¹ ≤ 1 - p) (hL : 9 ≤ L) (hv : (m * L : ℝ) ≤ r v) (h j : ℕ) :
    (h.choose j : ℝ≥0∞) * r.cutMass p L Q m h v 0 ≤
      (surgeryCost d β L Q : ℝ≥0∞) ^ j * r.cutMass p L Q m h v j := by
  set K := surgeryCost d β L Q
  induction j with
  | zero => simp
  | succ j ih =>
    refine (ENNReal.mul_le_mul_iff_right (a := ((j + 1 : ℕ) : ℝ≥0∞))
      (Nat.cast_ne_zero.2 j.succ_ne_zero) (ENNReal.natCast_ne_top _)).1 ?_
    calc ((j + 1 : ℕ) : ℝ≥0∞) * ((h.choose (j + 1) : ℝ≥0∞) * r.cutMass p L Q m h v 0)
        = ((h - j : ℕ) : ℝ≥0∞) * ((h.choose j : ℝ≥0∞) * r.cutMass p L Q m h v 0) := by
          rw [← mul_assoc, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, mul_comm (j + 1),
            Nat.choose_succ_right_eq, mul_comm (h - j)]
      _ ≤ ((h - j : ℕ) : ℝ≥0∞) * ((K : ℝ≥0∞) ^ j * r.cutMass p L Q m h v j) := by gcongr
      _ = (K : ℝ≥0∞) ^ j * (((h - j : ℕ) : ℝ≥0∞) * r.cutMass p L Q m h v j) := mul_left_comm ..
      _ ≤ (K : ℝ≥0∞) ^ j * ((K * (j + 1) : ℕ) * r.cutMass p L Q m h v (j + 1)) :=
          mul_le_mul_right (hr.mul_cutMass_le hβ hp hq hL hv h j) _
      _ = ((j + 1 : ℕ) : ℝ≥0∞) * ((K : ℝ≥0∞) ^ (j + 1) * r.cutMass p L Q m h v (j + 1)) := by
          rw [Nat.cast_mul, pow_succ]
          ring

/-- The clusters with different numbers of cut slabs are different: `∑_j σ_j ≤ τ(0, v)`. -/
theorem sum_cutMass_le (r : Height d) (p : unitInterval) (L Q m h : ℕ) (v : Site d)
    (s : Finset ℕ) : ∑ j ∈ s, r.cutMass p L Q m h v j ≤ ENNReal.ofReal (twoPoint p 0 v) := by
  classical
  refine le_trans ?_ (clusterMass_mem_clusterSites_le p v)
  let T : ℕ → Set (Finset (Bond d)) := fun j => {A | IsCluster 0 A ∧ v ∈ clusterSites 0 A ∧
    (r.cutSlabs L A m).card = j ∧ h ≤ j + (r.freeSlabs L A m Q).card}
  have hdisj : (s : Set ℕ).PairwiseDisjoint T := fun i _ j _ hij =>
    Set.disjoint_left.2 fun A hi hj => hij (hi.2.2.1.symm.trans hj.2.2.1)
  calc ∑ j ∈ s, r.cutMass p L Q m h v j = ∑ j ∈ s, ∑' A : T j, clusterWeight p 0 A.val := rfl
    _ = ∑' A : ⋃ j ∈ s, T j, clusterWeight p 0 A.val :=
        (Summable.tsum_finset_bUnion_disjoint hdisj fun _ _ => CompleteLattice.summable).symm
    _ ≤ clusterMass p fun A => v ∈ clusterSites 0 A :=
        tsum_mono_subtype (fun A => clusterWeight p 0 A) fun A hA => by
          obtain ⟨j, -, hA⟩ := Set.mem_iUnion₂.1 hA
          exact ⟨hA.1, hA.2.1⟩

open Classical in
/-- **Every available slab costs a constant factor.** Let `r` be a height with an axis, `p` and
`1 - p` at least `1 / β`, and `v` a site above the slabs `0, …, m - 1` of thickness `L ≥ 9`. The
total weight of the clusters of `0` that contain `v`, have no cut slab among these slabs, and have
at least `h` available slabs among them, is at most `(1 + 1 / K) ^ (-h) τ(0, v)`, where
`K = surgeryCost d β L Q`. -/
theorem clusterMass_forall_not_isCutSlab_le (hr : r.HasAxis i₀ σ) (hβ : 0 < β)
    (hp : (β : ℝ)⁻¹ ≤ p) (hq : (β : ℝ)⁻¹ ≤ 1 - p) (hL : 9 ≤ L) (hv : (m * L : ℝ) ≤ r v) (h : ℕ) :
    clusterMass p (fun A => v ∈ clusterSites 0 A ∧ (∀ i < m, ¬r.IsCutSlab L A i) ∧
        h ≤ ((Finset.range m).filter fun i => r.IsAvailable L A i Q).card) ≤
      ENNReal.ofReal (((1 + (surgeryCost d β L Q : ℝ)⁻¹) ^ h)⁻¹ * twoPoint p 0 v) := by
  set K := surgeryCost d β L Q
  have hK : 0 < K := Nat.pow_pos (Nat.mul_pos two_pos hβ)
  have hK0 : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hKt : (K : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top K
  have hzero : clusterMass p (fun A => v ∈ clusterSites 0 A ∧ (∀ i < m, ¬r.IsCutSlab L A i) ∧
      h ≤ ((Finset.range m).filter fun i => r.IsAvailable L A i Q).card) ≤
        r.cutMass p L Q m h v 0 := clusterMass_mono fun A _ ⟨hvA, hcut, hfree⟩ => by
    refine ⟨hvA, ?_, ?_⟩
    · exact Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun i hi =>
        hcut i (mem_cutSlabs.1 hi).1 (mem_cutSlabs.1 hi).2)
    · rw [zero_add]
      refine hfree.trans (Finset.card_le_card fun i hi => ?_)
      obtain ⟨him, hav⟩ := Finset.mem_filter.1 hi
      have him := Finset.mem_range.1 him
      exact mem_freeSlabs.2 ⟨him, hav, hcut i him⟩
  -- the sum over the subsets of the available slabs
  have hsum : (1 + (K : ℝ≥0∞)⁻¹) ^ h * r.cutMass p L Q m h v 0 ≤
      ENNReal.ofReal (twoPoint p 0 v) := by
    calc (1 + (K : ℝ≥0∞)⁻¹) ^ h * r.cutMass p L Q m h v 0
        = ∑ j ∈ Finset.range (h + 1),
            (K : ℝ≥0∞)⁻¹ ^ j * ((h.choose j : ℝ≥0∞) * r.cutMass p L Q m h v 0) := by
          rw [add_comm, add_pow, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one, mul_assoc]
      _ ≤ ∑ j ∈ Finset.range (h + 1),
            (K : ℝ≥0∞)⁻¹ ^ j * ((K : ℝ≥0∞) ^ j * r.cutMass p L Q m h v j) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_right (hr.choose_mul_cutMass_zero_le hβ hp hq hL hv h j) _
      _ = ∑ j ∈ Finset.range (h + 1), r.cutMass p L Q m h v j :=
          Finset.sum_congr rfl fun j _ => by
            rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel hK0 hKt, one_pow, one_mul]
      _ ≤ ENNReal.ofReal (twoPoint p 0 v) := sum_cutMass_le r p L Q m h v _
  have hc : 0 < (1 + (K : ℝ)⁻¹) ^ h := by positivity
  have hcast : ENNReal.ofReal ((1 + (K : ℝ)⁻¹) ^ h) = (1 + (K : ℝ≥0∞)⁻¹) ^ h := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_one, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hK), ENNReal.ofReal_natCast]
  refine hzero.trans ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hc.le), ENNReal.ofReal_inv_of_pos hc, hcast,
    ← ENNReal.div_eq_inv_mul]
  refine (ENNReal.le_div_iff_mul_le (.inl ?_) (.inl ?_)).2 ((mul_comm _ _).trans_le hsum)
  · rw [← hcast]
    exact (ENNReal.ofReal_pos.2 hc).ne'
  · rw [← hcast]
    exact ENNReal.ofReal_ne_top

open Classical in
/-- **Surgery**: for `0 < p < 1`, a thickness `L ≥ 9`, and a bound `Q` there is `η > 0`, the same
for all heights with an axis, such that, for every number `m` of slabs below the height of `v` and
every `h`, the clusters of `0` that contain `v`, have no cut slab among the `m` slabs, and have at
least `h` available slabs among them, have total weight at most `(1 + η) ^ (-h) τ(0, v)`. -/
theorem exists_clusterMass_forall_not_isCutSlab_le (d : ℕ) {p : unitInterval} (hp0 : 0 < p)
    (hp1 : p < 1) {L : ℕ} (hL : 9 ≤ L) (Q : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (r : Height d) (i₀ : Fin d) (σ : ℤˣ), r.HasAxis i₀ σ →
      ∀ (m : ℕ) (v : Site d), (m * L : ℝ) ≤ r v → ∀ h : ℕ,
        clusterMass p (fun A => v ∈ clusterSites 0 A ∧ (∀ i < m, ¬r.IsCutSlab L A i) ∧
            h ≤ ((Finset.range m).filter fun i => r.IsAvailable L A i Q).card) ≤
          ENNReal.ofReal (((1 + η) ^ h)⁻¹ * twoPoint p 0 v) := by
  have hp0' : (0 : ℝ) < p := hp0
  have hp1' : (0 : ℝ) < 1 - p := sub_pos.2 hp1
  set c := min (p : ℝ) (1 - p)
  have hc : 0 < c := lt_min hp0' hp1'
  have hβ : 0 < ⌈c⁻¹⌉₊ := Nat.ceil_pos.2 (inv_pos.2 hc)
  have hle : ((⌈c⁻¹⌉₊ : ℕ) : ℝ)⁻¹ ≤ c := inv_le_of_inv_le₀ hc (Nat.le_ceil _)
  refine ⟨(surgeryCost d ⌈c⁻¹⌉₊ L Q : ℝ)⁻¹, inv_pos.2 (Nat.cast_pos.2
    (Nat.pow_pos (Nat.mul_pos two_pos hβ))), fun r i₀ σ hr m v hv h => ?_⟩
  exact clusterMass_forall_not_isCutSlab_le hr hβ (hle.trans (min_le_left _ _))
    (hle.trans (min_le_right _ _)) hL hv h

end Lattice.Height

end Percolation
